import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 7583703057) (lf 53332287348821) (lf 3277107)) (node (lf 14161240211) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3506535)) (node (lf 120407194820755) (lf 5973286921) (lf 68726792478765) (lf 102264782405656)) (node (lf 7046766601) (lf 62127843434513) (lf 139104664527069) (lf 128656685744206))) (node (node (lf 9740205152083657170950) (lf 102816485367955) (lf 51133398278171) (lf 3375425)) (node (lf 30238247673863) (lf 33539064504349) (lf 15101305049) (lf 3457393)) (node (lf 1302559) (lf 58829979607051) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 10994736881380184383498) (lf 8265082710607389065360) (lf 3187075) (lf 131956025983066))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 120410617757850) (lf 3244363)) (node (lf 118208171532423) (lf 175925887434800) (lf 1612345298024710182) (lf 3219847)) (node (lf 15100747921) (lf 7315497035) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 7315234859) (lf 1089988771796639890) (lf 3178765) (lf 133056611369066))) (node (node (lf 13892968607) (lf 1396146124410372118) (lf 123709890977997) (lf 3391835)) (node (lf 32437673615379) (lf 56630687883271) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 127005338443943) (lf 1504246261309063238) (lf 139104664330421) (lf 131953610063926)) (node (lf 166029477404710) (lf 16443482325) (lf 3522847) (lf 166029477404710)))) (node (node (node (lf 1204363) (lf 132503030833297) (lf 53332287234073) (lf 3473719)) (node (lf 15944596496403) (lf 103916399648939) (lf 6510338079) (lf 3309929)) (node (lf 120409073868947) (lf 13490512009) (lf 139104396091627) (lf 126454038577176)) (node (lf 12416589993) (lf 123709085573325) (lf 139104597409980) (lf 138552290541646))) (node (node (lf 1812045835) (lf 133603213598867) (lf 12765570287955625000986) (lf 3506497)) (node (lf 30238650327047) (lf 8389107765) (lf 1859683) (lf 3359091)) (node (lf 10671579287) (lf 129206509478091) (lf 132506990739664) (lf 100066161770526)) (node (lf 129205167038635) (lf 63228026200147) (lf 3260675) (lf 126458870415456))) (node (node (lf 10671497351) (lf 12416622741) (lf 68725987057755) (lf 3457359)) (node (lf 48932092846103) (lf 175930450837552) (lf 1044962122311188646) (lf 3539325)) (node (lf 160532187676712) (lf 7315628109) (lf 134706483585203) (lf 123156980039726)) (node (lf 11879686315) (lf 7852433491) (lf 3522833) (lf 1966192))) (node (node (lf 1225023082331250696) (lf 3825655849) (lf 121510733455517) (lf 3539291)) (node (lf 50031738740763) (lf 113812943986823) (lf 130307900137643) (lf 119856431841296)) (node (lf 127005875364007) (lf 114912858300615) (lf 1990887) (lf 117660227125306)) (node (lf 11745452199) (lf 48934106488855) (lf 3260709) (lf 11745452199)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 123709622509769) (lf 3359035)) (node (lf 810733705035423890) (lf 103366643826842) (lf 6376054863) (lf 3441003)) (node (lf 8043618172539877081226) (lf 15638012041) (lf 139104127639725) (lf 138548666662936)) (node (lf 58827026571307) (lf 132506252353743) (lf 25636634718) (lf 128657222615126))) (node (node (lf 1269899) (lf 3825639475) (lf 121510733439179) (lf 3195205)) (node (lf 84023517438318590189256710) (lf 139100906021045) (lf 15705358563) (lf 3506547)) (node (lf 10671595665) (lf 129206509461643) (lf 132506722107568) (lf 119857371365406)) (node (lf 129205167022219) (lf 12470404365078758055954) (lf 3350935) (lf 1835104))) (node (node (lf 13892837521) (lf 1499191) (lf 68725718605853) (lf 3359063)) (node (lf 7969822186296669536392) (lf 1745097) (lf 1621353597059530792) (lf 3441023)) (node (lf 12081004712) (lf 13758980237) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 11879686285) (lf 5973385237) (lf 3244315) (lf 2064508))) (node (node (lf 1812127763) (lf 11511025036863824265240) (lf 139103322218709) (lf 3375457)) (node (lf 102815008792731) (lf 1035941177416278150) (lf 129758144315562) (lf 131951059927056)) (node (lf 1384489) (lf 114363102478534) (lf 1892535) (lf 128655343566906)) (node (lf 3288719401) (lf 12617996332616565440534) (lf 3244331) (lf 3288719401)))) (node (node (node (lf 1368199) (lf 63225610002451) (lf 123709622395033) (lf 3506491)) (node (lf 30238247673875) (lf 4094124085) (lf 53332555800657) (lf 3244397)) (node (lf 10478164998020038606860) (lf 58829040082955) (lf 1080994218401956012) (lf 113260167282716)) (node (lf 58827026554891) (lf 132505178579089) (lf 8657969249) (lf 138552827412566))) (node (node (lf 13624369291) (lf 3825639445) (lf 120960977617098) (lf 3162439)) (node (lf 118208171548823) (lf 139100905906333) (lf 56631493189671) (lf 3342709)) (node (lf 15100797073) (lf 1053962173263995018) (lf 64329148424243) (lf 131951999451166)) (node (lf 1417261) (lf 120410819158163) (lf 3514795) (lf 133056342933606))) (node (node (lf 13892968587) (lf 30239992635415) (lf 53332555702301) (lf 3490135)) (node (lf 32437673631771) (lf 47834058006599) (lf 128108608430249) (lf 83572547584016)) (node (lf 56628540203047) (lf 15906480269) (lf 1675403390463148084) (lf 119858981978166)) (node (lf 1433647) (lf 16443416787) (lf 3408159) (lf 1433647))) (node (node (lf 14161191059) (lf 33539064487979) (lf 139103053717661) (lf 3359079)) (node (lf 102814874558603) (lf 5973286983) (lf 68727060930667) (lf 85772107743256)) (node (lf 7046766631) (lf 53331750412361) (lf 68727329366109) (lf 117661569302606)) (node (lf 3288702993) (lf 14430134471) (lf 3440943) (lf 3288702993))))) (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 53332287348809) (lf 3309875)) (node (lf 14161436819) (lf 1414163272303001626) (lf 6510338139) (lf 3539303)) (node (lf 102815008776331) (lf 14027399367) (lf 13429734148749316948012) (lf 113259898847256)) (node (lf 11879653543) (lf 62128917192781) (lf 139104664395965) (lf 131955220676686))) (node (node (lf 110511187370119) (lf 133603213615283) (lf 52232909905995) (lf 3408193)) (node (lf 47832447000599) (lf 68723570860077) (lf 15101305041) (lf 3482023)) (node (lf 1288081172555055126) (lf 12175328513094859710474) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3195139) (lf 133055537627226))) (node (node (lf 10671497355) (lf 12148170901) (lf 1810525) (lf 3359055)) (node (lf 1253401) (lf 1441222253529727024) (lf 15638257891) (lf 3375485)) (node (lf 86871888822416) (lf 6241787981) (lf 16443662563) (lf 113261375242286)) (node (lf 3288702989) (lf 1089990970819895442) (lf 3326221) (lf 1917034))) (node (node (lf 783713206245867654) (lf 828762948696850582) (lf 139103322218715) (lf 3440987)) (node (lf 50029859659795) (lf 12027664488512367419398) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 100616656707719) (lf 1504253957957607498) (lf 138554908754100) (lf 1490998)) (node (lf 166029410254886) (lf 9003002018649834406036) (lf 3178789) (lf 166029410254886)))) (node (node (node (lf 9799024774) (lf 132503030800529) (lf 12691792317210304249880) (lf 3506487)) (node (lf 46731190542357) (lf 103916399648923) (lf 6376087639) (lf 3342697)) (node (lf 120409073868939) (lf 14564335817) (lf 132507057873101) (lf 128653061865496)) (node (lf 15637815465) (lf 132505178595533) (lf 139104597278908) (lf 119861129461846))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3522881)) (node (lf 47830836371463) (lf 8389107757) (lf 63229100089443) (lf 3391859)) (node (lf 1302683) (lf 129207314784459) (lf 132506990739632) (lf 102265185058846)) (node (lf 102816082649227) (lf 63228026216531) (lf 3285391) (lf 128657893703776))) (node (node (lf 11745239175) (lf 16443187381) (lf 53332555816989) (lf 3490127)) (node (lf 10330573028832560988180) (lf 1441222253529727024) (lf 1908841) (lf 3359103)) (node (lf 1417385) (lf 14027432139) (lf 16309313747) (lf 126455514972206)) (node (lf 12684992683) (lf 5704933397) (lf 3277079) (lf 138554572243056))) (node (node (lf 1450129) (lf 3825655833) (lf 139103053766861) (lf 3244381)) (node (lf 85232590957988797898440714) (lf 127007083520135) (lf 129207851638955) (lf 123154966773776)) (node (lf 819750800968704134) (lf 14027448523) (lf 1990871) (lf 119859250413626)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 3309861) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 63225610018867) (lf 123709622509721) (lf 3391803)) (node (lf 954862087250813074) (lf 103366643761306) (lf 6376054815) (lf 3457387)) (node (lf 1286173) (lf 1663051) (lf 139104396091597) (lf 86871887822876)) (node (lf 58827831877675) (lf 123709085573265) (lf 8658067569) (lf 131955757547606))) (node (node (lf 1400971) (lf 4094074931) (lf 121510733439131) (lf 3227973)) (node (lf 100615582834835) (lf 139100906021037) (lf 16242229475) (lf 3539315)) (node (lf 15100797085) (lf 129207314768011) (lf 1085497268139327664) (lf 123155906297886)) (node (lf 837765199746654346) (lf 120410953392339) (lf 3416479) (lf 138553498501216))) (node (node (lf 13892968593) (lf 31339772796967) (lf 68725987057749) (lf 3408215)) (node (lf 1269787) (lf 1745101) (lf 1621357445551554600) (lf 3473791)) (node (lf 1368103) (lf 14832771277) (lf 2007157) (lf 102266795671606)) (node (lf 15906250925) (lf 7852499029) (lf 3490077) (lf 15906250925))) (node (node (lf 3422740499) (lf 101717107974297) (lf 139103322218701) (lf 3490145)) (node (lf 120407194837147) (lf 1035945575462789254) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 3288670247) (lf 1712209) (lf 1761463) (lf 131953878499386)) (node (lf 3288719377) (lf 119311441748167) (lf 3309867) (lf 3288719377)))) (node (node (node (lf 1630343) (lf 11289668611578937106450) (lf 1008925627905638600) (lf 3522875)) (node (lf 17044108140551) (lf 4094124077) (lf 12987084341976450695256) (lf 3342701)) (node (lf 12684861595) (lf 58829979639883) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 58827831861259) (lf 132506252353737) (lf 1056881) (lf 123159932829786))) (node (node (lf 13624500363) (lf 7852204085) (lf 120960977617050) (lf 3211591)) (node (lf 100615985488019) (lf 851282596235411612) (lf 1612345848116297798) (lf 3252619)) (node (lf 10537345169) (lf 1679437) (lf 1666395641519816786) (lf 133051511095326)) (node (lf 3288703019) (lf 133605361377491) (lf 3547567) (lf 1884262))) (node (node (lf 11745353863) (lf 1396146674501828646) (lf 68725987057693) (lf 3539287)) (node (lf 50029859676187) (lf 56630687948871) (lf 132506789159081) (lf 85771570872336)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 1675407238955171892) (lf 123157516910646)) (node (lf 26941189349415) (lf 14832836821) (lf 3440927) (lf 26941189349415))) (node (node (lf 12013723795) (lf 33539064487963) (lf 139103053652125) (lf 3408231)) (node (lf 120407060603019) (lf 7047028807) (lf 62129722712141) (lf 86871619387416)) (node (lf 3825606697) (lf 44535523123217) (lf 14020102025498824900668) (lf 119860592590926)) (node (lf 7583703085) (lf 14430134423) (lf 3457327) (lf 7583703085))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 53332287348761) (lf 3359031)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 6510338135) (lf 3178857)) (node (lf 120407194820747) (lf 14564270279) (lf 13429788191944845393964) (lf 117657945423896)) (node (lf 12416524455) (lf 62128917192777) (lf 139104127525053) (lf 133054732320846))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 50033349713947) (lf 3440961)) (node (lf 30238650327059) (lf 68723570860061) (lf 15101272273) (lf 3506545)) (node (lf 157236471259162) (lf 12175328519691929477130) (lf 132507057856721) (lf 1277980)) (node (lf 129204361732267) (lf 1728595) (lf 3219847) (lf 1785946))) (node (node (lf 11745239179) (lf 16443154611) (lf 53332555817045) (lf 3408207)) (node (lf 31337759301653) (lf 175930450870328) (lf 15504007367) (lf 3391869)) (node (lf 123155772539024) (lf 7315529805) (lf 16443662547) (lf 117659421818926)) (node (lf 7315267629) (lf 1744981) (lf 3457297) (lf 138554169589866))) (node (node (lf 927837190414745734) (lf 1515577) (lf 123709890977949) (lf 3473755)) (node (lf 32437673615371) (lf 118211393167559) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 127004935774343) (lf 1504253957957607494) (lf 134706416484532) (lf 138550679928886)) (node (lf 11879702699) (lf 1761367) (lf 3195173) (lf 11879702699)))) (node (node (node (lf 1105927) (lf 797232803100295312) (lf 123709622509781) (lf 3522871)) (node (lf 86321931657363) (lf 103916399583387) (lf 6376087631) (lf 3359083)) (node (lf 6862900449933387776138) (lf 15638077641) (lf 132507057873069) (lf 131951596797976)) (node (lf 1400875) (lf 123709085573321) (lf 139104060407996) (lf 123159664394326))) (node (node (lf 5033385995) (lf 1089973376486105234) (lf 12765561280206010400794) (lf 3547567)) (node (lf 47832447049751) (lf 8389107741) (lf 194620672491619) (lf 3424627)) (node (lf 1302679) (lf 129207314800843) (lf 1085497268139327664) (lf 113260301500446)) (node (lf 129205167055019) (lf 63227757748243) (lf 3293443) (lf 131956428636256))) (node (node (lf 13892722823) (lf 12685058197) (lf 51133398294557) (lf 3539279)) (node (lf 10330573028832560988168) (lf 178126521466952) (lf 62129454243913) (lf 3383707)) (node (lf 1482921) (lf 14832738507) (lf 16309313715) (lf 131953073193006)) (node (lf 15906218155) (lf 6241853525) (lf 3375385) (lf 1982578))) (node (node (lf 1712273) (lf 3825639449) (lf 121510733389981) (lf 3342685)) (node (lf 87421711769747) (lf 118211393151111) (lf 129758144512202) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 14027448519) (lf 1990839) (lf 123157785346106)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3326245) (lf 1450033)))) (node (node (node (lf 13355786375) (lf 63225878454323) (lf 119311441666201) (lf 3440955)) (node (lf 954862087519248530) (lf 102816283967642) (lf 6375989279) (lf 3506539)) (node (lf 51129237069837) (lf 50033081294923) (lf 139104396091565) (lf 100066027552796)) (node (lf 32438747488267) (lf 132505178595473) (lf 8658067553) (lf 133055269191766))) (node (node (lf 1663115) (lf 7852171315) (lf 121510733373595) (lf 3293509)) (node (lf 118207768879251) (lf 139100906021021) (lf 16242262243) (lf 3277173)) (node (lf 10671562897) (lf 981897982156300426) (lf 1990771) (lf 126454441230366)) (node (lf 1053937981860438154) (lf 118211795902611) (lf 3449251) (lf 128658296356966))) (node (node (lf 11745353867) (lf 31339772796951) (lf 53332555767837) (lf 3424599)) (node (lf 17044376608787) (lf 14228750536) (lf 132506789404873) (lf 3506559)) (node (lf 56628003282983) (lf 15906513101) (lf 68727329415253) (lf 113261912113206)) (node (lf 15906349229) (lf 14564368595) (lf 3522845) (lf 15906349229))) (node (node (lf 5570224147) (lf 101717107875993) (lf 123709890863261) (lf 3514795)) (node (lf 102814874558611) (lf 1646665) (lf 129207784521898) (lf 1179664)) (node (lf 3825541159) (lf 53331750412365) (lf 133056343752886) (lf 1523770)) (node (lf 7583703087) (lf 14564384979) (lf 3359023) (lf 7583703087)))) (node (node (node (lf 13745036271623) (lf 11289920815357093109778) (lf 977398781112287384) (lf 3277117)) (node (lf 30238650343447) (lf 4094124061) (lf 12987084341976450695248) (lf 3285391)) (node (lf 14832607389) (lf 50033081278475) (lf 1135039063399170220) (lf 119857237147676)) (node (lf 10994520702001000833034) (lf 132505178546321) (lf 1056865) (lf 126458467762266))) (node (node (lf 9887797121271134789642) (lf 7852236853) (lf 120960977551514) (lf 3260743)) (node (lf 118208171532435) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3449251)) (node (lf 15100780697) (lf 5436448843) (lf 1666395641519816754) (lf 1294366)) (node (lf 4094009387) (lf 120410953375891) (lf 3383707) (lf 138553901154406))) (node (node (lf 13892837511) (lf 1396146674501828630) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 32437539397643) (lf 47834057990151) (lf 128108541313192) (lf 86871082516496)) (node (lf 10847144907794660253702) (lf 1695823) (lf 139104664576213) (lf 126456051843126)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3473695) (lf 1360113478899417126))) (node (node (lf 14161207443) (lf 33539064422427) (lf 8265136760400524181660) (lf 3424615)) (node (lf 120409073885339) (lf 5973352521) (lf 62129722712109) (lf 95667712540696)) (node (lf 7046832169) (lf 62128917192783) (lf 14020102025498824769596) (lf 123159127523406)) (node (lf 3288670225) (lf 972895731106496662) (lf 3506479) (lf 3288670225))))) (node (node (node (node (lf 1204359) (lf 132503030849681) (lf 53332287332377) (lf 3424567)) (node (lf 1220629) (lf 1414162721943142426) (lf 6510338127) (lf 3211625)) (node (lf 120409073901723) (lf 15638012103) (lf 13429788193594314162220) (lf 119856968712216)) (node (lf 11342766217) (lf 62128917192721) (lf 139104597410012) (lf 1687630))) (node (node (lf 1138699) (lf 133603213631667) (lf 12765570287955625001034) (lf 3473729)) (node (lf 47830836371475) (lf 4094074909) (lf 123709823844560) (lf 3539313)) (node (lf 157236471259158) (lf 120410416455883) (lf 132506789224625) (lf 138548935098396)) (node (lf 102815948431499) (lf 63227757764691) (lf 3227907) (lf 138553095848026))) (node (node (lf 13892722827) (lf 12685090997) (lf 53332555817037) (lf 3440975)) (node (lf 48929945346057) (lf 175930450870320) (lf 15504007335) (lf 3416479)) (node (lf 368681) (lf 5436448781) (lf 16443662515) (lf 119858445107246)) (node (lf 7315365933) (lf 5973385299) (lf 3490065) (lf 133057014022256))) (node (node (lf 1225023082331250700) (lf 3825655861) (lf 139103053766869) (lf 3490139)) (node (lf 50029859659787) (lf 127007486189767) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 100617059360903) (lf 1504253957890457670) (lf 138554908508340) (lf 113262180548666)) (node (lf 11879702695) (lf 48934106587159) (lf 3227941) (lf 11879702695)))) (node (node (node (lf 2617319431) (lf 1080961228892078224) (lf 119311441764505) (lf 3211577)) (node (lf 99516071190675) (lf 103366643826858) (lf 6376087583) (lf 3391851)) (node (lf 8043492070650799079562) (lf 15638143177) (lf 139104127639757) (lf 1245208)) (node (lf 32438747504683) (lf 132505178595529) (lf 1056863) (lf 126458199326806))) (node (node (lf 13624254603) (lf 1482805) (lf 12765570287405265141786) (lf 3178821)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 133606435250403) (lf 3473779)) (node (lf 10671595673) (lf 120410416439435) (lf 132506990543024) (lf 117658348077086)) (node (lf 129204361715851) (lf 63228026183699) (lf 3326211) (lf 133055940280416))) (node (node (lf 11745353873) (lf 16443220149) (lf 51133398229021) (lf 3342675)) (node (lf 10330573028832560971784) (lf 1679561) (lf 62129454243881) (lf 3408255)) (node (lf 1482925) (lf 15906480331) (lf 133605898215603) (lf 1425454)) (node (lf 12685025453) (lf 7852466261) (lf 3424537) (lf 138554706460786))) (node (node (lf 1204243) (lf 3825541145) (lf 139103053766813) (lf 3318163)) (node (lf 87421711769739) (lf 963883583378350214) (lf 129758144512170) (lf 128652524994576)) (node (lf 1035927981128999046) (lf 13893198023) (lf 1892567) (lf 126456320278586)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3162407) (lf 3288719405)))) (node (node (node (lf 1237127) (lf 63225878470707) (lf 123709622493337) (lf 3473723)) (node (lf 1237015) (lf 1548349) (lf 1843297) (lf 3178861)) (node (lf 10478164998020038606868) (lf 58829174317131) (lf 139104127393965) (lf 102265050841116)) (node (lf 58827831894059) (lf 132506252353741) (lf 1056893) (lf 1753174))) (node (node (lf 11476885643) (lf 4094107701) (lf 120410684874907) (lf 3342661)) (node (lf 87421443301511) (lf 139100905971869) (lf 1892455) (lf 3309941)) (node (lf 15100797081) (lf 1053955576194228362) (lf 64329148555315) (lf 128653464518686)) (node (lf 1053944578930204810) (lf 133605361361107) (lf 3482023) (lf 131956831289446))) (node (node (lf 13892837515) (lf 31339772698647) (lf 68725987057741) (lf 3473751)) (node (lf 17044376608779) (lf 1630279) (lf 132506789404841) (lf 3539327)) (node (lf 56628540153895) (lf 15906611405) (lf 68727329415221) (lf 117659958689846)) (node (lf 15906218125) (lf 14832804051) (lf 3359007) (lf 15906218125))) (node (node (lf 12013707411) (lf 1531963) (lf 139103322218653) (lf 3162467)) (node (lf 120407060603027) (lf 5436416071) (lf 1941613) (lf 138548129792016)) (node (lf 2751782921) (lf 44535523155985) (lf 2072701) (lf 138550948364346)) (node (lf 62125695688721) (lf 14564384967) (lf 3408175) (lf 62125695688721)))) (node (node (node (lf 40133852274697) (lf 102816619602099) (lf 1794139) (lf 3350935)) (node (lf 47830836387863) (lf 8389107771) (lf 12987084341976450662480) (lf 3375473)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 1974385) (lf 123155772080156)) (node (lf 10994736874783114616842) (lf 132506252353681) (lf 3162371) (lf 128657491050586))) (node (node (lf 774704907479523466) (lf 12416622771) (lf 990912328639266970) (lf 3162443)) (node (lf 100615985488007) (lf 4094107697) (lf 1612345848116068390) (lf 3187075)) (node (lf 15100780689) (lf 6241755211) (lf 1666395641519685682) (lf 138549069316126)) (node (lf 3020251149) (lf 133605361344659) (lf 3211529) (lf 131957099724906))) (node (node (lf 13892968583) (lf 1396146674501730326) (lf 123709890978005) (lf 3359067)) (node (lf 50031738724379) (lf 56630151012359) (lf 1925227) (lf 95667175669776)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 139104664576181) (lf 128655075131446)) (node (lf 166029477404714) (lf 14564368533) (lf 3490079) (lf 166029477404714))) (node (node (lf 12013756563) (lf 32439015923739) (lf 9298154428528259072156) (lf 3457383)) (node (lf 102815008776339) (lf 7047159881) (lf 68726792478797) (lf 100065759117336)) (node (lf 7046897705) (lf 53331750412305) (lf 14020102025498287898684) (lf 126457662455886)) (node (lf 7583703081) (lf 1777753) (lf 3522863) (lf 7583703081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4e37581f70e91 0x1f5610081f50dbd 0x1f5e1be848706bd 0x175a33cc6cd0cf1) (w 0x1f6631085d78d9a 0x18823edc6bd0bf1 0x3a409147dd8d9a 0x1cf43ba84830fbf)) (q (w 0x16ec31547e18f4a 0x1f8e10082c88c57 0xb523f2c0e90ed9 0x1b342fa4415882a) (w 0x1b5636a85908fcf 0x49c3f4c5df0b72 0x16f436585908fd7 0x19c436686ca8fdb))) (q (q (w 0x1fc624f87ef8b22 0x17aa3f9c6cd0c21 0x1fd60a486350cde 0x16dc33f47f7859a) (w 0x17d23fdc4c10ff3 0x1ffe16487fd8fba 0x1782400c32d0871 0x1aec34c45e18b76)) (q (w 0x141616685050c66 0x1a942e3c6750b8d 0x200e0ac81dc8d4b 0x1772402c1f50591) (w 0x127a403c5fb0d46 0x12143c54809870e 0x122c3cd480b8906 0x492405c80b0f1a)))) (q (q (q (w 0x1224398480d81d2 0x123c399480f8906 0x77a407c80f0f36 0x8a40054811832e) (w 0xb0e14f82c29027 0x162240ac8070249 0x188240bc1cb039a 0xb1414088198fe6)) (q (w 0x14a240dc595053e 0x17ec0f0481d8a12 0x1424276481f8b6e 0x19ce33a86729043) (w 0x1a8c32448238c52 0x192e33a864a904b 0x188a413c5b50c0d 0x2a414c6c50d8e))) (q (q (w 0x197a415c0f701f6 0x16e430c465f8d9a 0x20be3638612905b 0x20b433348318bb2) (w 0x11841c682d4905b 0x20d61de800a9067 0xb52368c6d10b21 0x10f241bc47308e2)) (q (w 0x105241cc46b064e 0x208c163440f881e 0x1d1c030877a882b 0x2c02b877a8e8f) (w 0x20ee2db85fa9047 0x1df240fc81f0c4d 0x2a41ec00b00ae 0x12143bc883f80ae))))) (q (q (q (q (w 0x12443c64841907a 0x21064208843890e 0x1d22422c7e70d85 0x1102423c77d00c2) (w 0x1843a24835906a 0x1d1642384850ef2 0x1e9a424c38905a9 0x1812425c7b30906)) (q (w 0x213e310884d8d9a 0x16e4305485184be 0x195635e865490a7 0x215e1f788558bb6) (w 0x21662ef885304c1 0xb1c42dc7ed0c41 0x17ec35186d290bb 0x217e0f085fb8b22))) (q (q (w 0x7842ffc5bb0bfd 0x195432348618cb6 0x219623582d490c7 0x177a362c6c70d89) (w 0x184414145b98b72 0x19422efc6210b7a 0x1b042f246118fba 0x18022f2c1490c1e)) (q (w 0x8762f4821d0b56 0x17b2307c62f0599 0x1fd22d8c1490b62 0x10f211cc2cd0472) (w 0x121439945ed865e 0x1fbc24e46518926 0x1db424287688fbb 0x15c02a87428feb)))) (q (q (q (w 0x40c07f800a90cf 0x21ae0d684f090d3 0xb1a436c4af09dd 0x118c21d486f903e) (w 0x190e366864290e3 0x194c439c6c70cc1 0x21de41285dc90eb 0x16643d8487986ca)) (q (w 0x21f62ce87b090f7 0x18a3edc7db0c0d 0x49a43fc371006a 0xeac3ce488190ae) (w 0xab442e48838f72 0x1cf424787a4910b 0x1cf424a8786910f 0x1cf424987969113))) (q (q (w 0x9c62f282709117 0x19443c684890e5d 0x1cec25587368bcb 0x14ac18684dc8ca3) (w 0x364390488d8a5e 0x1f22447c76f0e6a 0xc3c298487b90f6 0x16dc35048918616)) (q (w 0x1ecc228879a9127 0x1b3434648958e3e 0x225e0f982c88d1b 0x163c0f9881f0591) (w 0x1ec244cc159103f 0x1af4356489b890a 0x1aa244fc615113b 0xd3419b46a98d9a)))))) (q (q (q (q (q (w 0x184450c43b0882 0x22960ec87471147 0x832453c2250521 0x17400548a98312) (w 0x15f441482c49157 0x22b624387869053 0xc9c1b7840f07f9 0x22be1de80b50882)) (q (w 0x22c6270868d0d85 0x1b9a459c6a90d3d 0x1ee2379c6f30ad6 0x1e5245ac56f0ad6) (w 0x22d645a878f0ad2 0x22de11f82470521 0xb1245cc6210589 0x1f6c12d45df8bbe))) (q (q (w 0x1f6e10b819703c6 0x22ee028881f0dcd 0xa5445ec1cb0369 0x17443488bf8522) (w 0xcc45e48c180ae 0x1e6a45ec291052a 0x41c461c77d091a 0x167a462c8bd1182)) (q (w 0xc2f188c78d7e 0x6440cc88c98292 0x13444c86ea9197 0x1254084877d0016) (w 0xc44628733101e 0x1ebc3ed876d117a 0x134a399c21103b2 0x33a462c14909fa)))) (q (q (q (w 0x141c2aa853b0796 0x23140a38181099e 0x139c18c82cd080e 0xc058819909c6) (w 0x1a1434b85a30b96 0x16942d585e30c5e 0x18e431d863d0b42 0x130417d801305c6)) (q (w 0x181c33e825f097a 0x16d42e6868f0d56 0x17dc2fc85bd0b66 0x122424284870bea) (w 0x14437140b18956 0x1ba2067c7670e56 0x51e08388690092 0x4240c0c04d0015))) (q (q (w 0x51c407872d0dba 0x120c06782950062 0x63440f8489090e 0x86410980b103c6) (w 0x1bca058c2110fb6 0x1cec3c28051103e 0x121c24284890162 0x23043b840b18e66)) (q (w 0x122410b87810e6e 0x2c43d587c1090e 0x1de2058c21103b2 0x179442184851176) (w 0x2c605887b10ad6 0x21a414982970589 0x18843c3858f00ba 0x121c0c686050b7a))))) (q (q (q (q (w 0x16d42fc81e30f62 0x51e058825b0c0e 0x1e04028881f0ddd 0x207c06742e3890e) (w 0x78c1718197028e 0x96c30385b50bf2 0x1ec424484870162 0x2c63d884890e7a)) (q (w 0x1aaa067c4890e79 0x33c3d841478d8e 0xc661de88a085c7 0x16c3cd800b0202) (w 0xd74246884300aa 0x22921e5c8470e92 0x16c0058101077a 0x169643387470e86))) (q (q (w 0x16942d5c0610e9d 0xf2c24184870e8a 0x2c605885b585c6 0x2c605881590b69) (w 0x1de43b480611181 0x16d624284870bca 0x1e5c2e5c56f0f75 0x2c43d884850b9b)) (q (w 0x17e62b987628163 0x65c0f140b18162 0x121405887968c0f 0x18e631088968163) (w 0x2302058c0b10f61 0x1b1c33d463b844a 0x1694396463d8d56 0x19ee2b787968b4b)))) (q (q (q (w 0x15c0058101115d 0x1e5c3c3870f00ba 0x1aae3d2873d0d0b 0x120c05886e384d6) (w 0x1ec42448485090e 0x1bce2b587968163 0x1ff416347338f9a 0x7cc14f873783be)) (q (w 0x1dc60cb87498b1e 0x2c373863b0fea 0x18402e805100ae 0x1e643bc87450eae) (w 0x2c42fc85e50f22 0x2c63d88487090a 0x167e2d0859f0005 0x97c30285bd1171))) (q (q (w 0x179636385f68b43 0x1c3a302c4850f2d 0x206414247c184d6 0x1f6e2c7829f058a) (w 0x1f0c3ba81970e9d 0x203e45687b08ffb 0x20663c484870f65 0x1dea40fc1070875)) (q (w 0x211e4618483090e 0x22963d884830f49 0x1474456c38f05a9 0xfe41d9835706e2) (w 0xa1a45cc441087a 0x5640f148bb842e 0x16ee2dd861a9183 0x186e27684f70afd))))))) (q (q (q (q (q (q (w 0x13b2461c32d101d 0x1f02462c32d0966 0x23043ce48cd825e 0x120c37148cf8e8e) (w 0x1b8e2448485090e 0x20d23edc7db1031 0x1f6c41ac32d00ba 0x233c01980b10dc6)) (q (w 0x184c2d985f70ade 0x33c2418487031a 0x16c02e87428dc7 0xcc37181010016) (w 0x16cc2fb856f119e 0x120c243818d0c26 0x73446246e3819e 0x78c0ac81b30efe))) (q (q (w 0x15bc46786e303b2 0x33c24384830162 0x17dc13b8535031a 0x1b8e01986130b66) (w 0x34c3a1c8350f0d 0x18142b786e3119e 0x184c2d985f70066 0x33c24384830162)) (q (w 0xa7c40c46e3831a 0x33c0588033106a 0x1f6c14f884a8fb7 0x1f6c14f87988fb7) (w 0x1b8c45d828101a6 0x1b8e0c68485042e 0x13b41b884c50965 0x474240835706a6)))) (q (q (q (w 0xf5c1e080830522 0xcb40838441087a 0x2c440587790ed2 0x4760678485090e) (w 0x121c05880330e85 0x33c29a86e3023a 0x4044558766823b 0x121c08e8107006e)) (q (w 0x120c3d286e3019e 0x202c2b98758823b 0xdc03081b28dc7 0x13b40e688b9020e) (w 0x15bc3aa84b3065a 0x33c29a86050ae6 0x120c08e86e3090e 0x47624287330162))) (q (q (w 0x1d0e405856b0f45 0x1e1419684b309e9 0x20660ac84c08fb7 0x110408081051155) (w 0x1de419684f50a96 0x12dc3a187db0ad6 0x121c24180b1116a 0x33e08e80cf090a)) (q (w 0x12cc27a832d0f0d 0x121c05886050ade 0x1e940678535023a 0x16dc30440b18906) (w 0x63427b84ee819f 0x2c605887b0823b 0x14ac297830d0741 0xcc01a84f48fb7))))) (q (q (q (q (w 0x1df424287789097 0x22e628484ee916b 0x22922dbc5b70c4d 0x154c2c348c39186) (w 0x163c14e85de918b 0x16de2db86a08bbf 0xb222efc2170bbd 0x14242c348cf8c42)) (q (w 0x20d602b883491a3 0xb8c24384850d09 0x1e5a342c7b104d6 0x1a143d884850bf2) (w 0x15b42b884b28bf3 0x17e62fc88a48d0b 0x85c29088b30a81 0x1d5c3c981f71167))) (q (q (w 0x234e2c786e70f2a 0x1ebc3d687d31165 0xdcc46984850eb6 0x14243fa84c506e2) (w 0x12a434284b309ee 0x163c27a84f1052a 0x230c22083a50162 0x1ffc0ef47f5914a)) (q (w 0x18142c787ad0fa6 0xb542628371071e 0x119c41c85f90966 0x229405888c3087a) (w 0x161414881b2898b 0x63426284ed0a22 0x21041df80830fea 0x110421e88350e8a)))) (q (q (q (w 0x15c02e806100a2 0x229446180b10256 0x119c43244c586ba 0x1316262880e8bf3) (w 0xb8a302c8431169 0x159440b44c5898a 0xf742b247d3829e 0xb14427825c8feb)) (q (w 0x11bc415843a8fff 0x103c05a83fc9057 0x20e6122858a906b 0x210629d84f71189) (w 0x22f414982b10455 0x22ce084843a90cb 0x185c349c6a30d25 0x163412785868c2f))) (q (q (w 0x33e067867e916b 0x16342c3824f0ac9 0xa0a461c34f0cff 0x185c14248c5842e) (w 0x1b8a30bc19709ca 0x1b1c34746e38906 0x23561ec83c091a7 0x235e2e684ab0e65)) (q (w 0x138435686bd0d21 0x11bc0a246918a76 0x23662dd82808d5b 0x132246dc4d50a51) (w 0x1ab421e48dd82a6 0x40406180510162 0x15c02e800b1016 0x1a3a356c2e30c0a)))))) (q (q (q (q (q (w 0x139c0ef85e58bca 0xa4c15a81448d1f 0x2c40c681970ed2 0x13143c888430e8a) (w 0x174005810100a2 0xb8c405860500ae 0x131446b879091bf 0x23840f9868e91c3)) (q (w 0x30c356831311be 0x210c3a284c50f22 0xb8c30280510dce 0xc4c46b868e8d5b) (w 0xa742da80830882 0x17d42de8621058e 0x13143c8858f03be 0x210c3a281f30f1a))) (q (q (w 0x4bc38d80510dce 0x15c02e800b0202 0x1c14171880b0c0a 0x1364264468f8d5a) (w 0x7840a981590f1e 0xb1c31085bd0bea 0x54425a836f0bf2 0x110421d8757052e)) (q (w 0x18ec14982b31026 0x16d43b482210106 0x7cc347818d032e 0x14400586e70202) (w 0x1e440ec805700ba 0x202c3a286050f1a 0x1314058858f1086 0x30c355422185c6)))) (q (q (q (w 0x219226cc051028a 0x1db22dac56b0ae6 0x15c2da8767090e 0x1314058800b0062) (w 0x41c14a45bd85c6 0x20f424188228beb 0x1816423835d00ba 0x16f4243805d0ecd)) (q (w 0x16d22dec2e30eda 0x2c430285bd020e 0x13622dac2e3098a 0x10ec1a6833706ba) (w 0x484262841f0882 0x229426cc2e30012 0x22f41498083056a 0x7642da84c50162))) (q (q (w 0x1db22dec7750442 0x40407f876b0906 0x65c2da85bd8b7a 0x6340ec822105c6) (w 0x13622dac4c50f86 0xef405880071056 0x120c3ce44d98442 0x1b8c3ad46058f52)) (q (w 0x136626c88a48d1f 0x22ec3d784830e85 0x23042fb85b30c26 0x34c08086050d1e) (w 0x15bc2b982e309b2 0x16f42da82210ad6 0xf842c644d985c6 0x205c0e687d30b67))))) (q (q (q (q (w 0x2426c81b50396 0x8842b584c50162 0x17440744d983b2 0x203a2dac2e30016) (w 0x13642da82e300ae 0x22bc415814489b3 0x1440058101077a 0x16943a3886700ba)) (q (w 0x13641e58483090e 0x48426280b10442 0x12ea058c89b05c6 0x7cc0ef42218996) (w 0xf2e35f863e85c7 0x129a262c45f1065 0xcb422044d98722 0x16d62c787e28b4b))) (q (q (w 0x16f63a681f30de1 0x16f22fbc1d903ea 0x13e42bf45bd8faa 0x18fe0c682948c0b) (w 0x1482347c3bb0881 0x1af433e46ab89f2 0x1ab623082d48cfb 0xb52371c4610871)) (q (w 0xb941b8474387b6 0x1d1e1a6843a8e8b 0x1372107c14f041d 0x1376294852f0316) (w 0x10343c7c41105a9 0x1f4e0e782ba8f5f 0x1ab23eac3d705a9 0x210427047e388be)))) (q (q (q (w 0x12fc067825e9017 0x203e1998440819f 0x205e2c788b10afd 0x2122411c69309c9) (w 0x21142bf482b871a 0x163c0cb84f903be 0x20f61c883709067 0xb3400188c70c5d)) (q (w 0x22400f801d0c5f 0x7606580cd0116 0x7e2c1824f0acd 0x2263c3848d0f49) (w 0xa52045c39b05a9 0xa5c2c640cb844e 0x159e1ee8586819b 0x126a2c1c1590e11))) (q (q (w 0x10f220ac59d082a 0xdc2421c46b0656 0x118c2c54845865a 0x97442782c8908f) (w 0x87610e81489093 0x48a3a3c7470881 0x1762432c493013e 0x20c409248678d8e)) (q (w 0x126a44dc29f0506 0x21cc36747ef8fde 0x22be2c88427114b 0x22c624185950892) (w 0x22ee2b5856f0965 0xc5618a831d0c5d 0x10ec21c8039066d 0x165c15682c48073)))))))) (q (q (q (q (q (q (q (w 0x9142a48564863b 0x22f61ab851a8a93 0x1502460c1070521 0x1382463c4e704fe) (w 0x219c33048df89f2 0x3a421587df0cc3 0x106420b82d490cf 0x22e1cb808a91c3)) (q (w 0x238e18d80db0855 0x14c429481d31179 0x914127828e91cb 0x239e06c8122848b) (w 0x199c29d86750d61 0x23ae28784ec91d3 0x214e12e88530cb1 0x48a476c7e90245))) (q (q (w 0x110c3f7485790ae 0x23c60c1816c91df 0x1fba367c6cf0b21 0x11243f748f388b6) (w 0x18de31b82cc91eb 0x1a8c369c6d30b21 0x23e6056812691ef 0x1b2c36686710939)) (q (w 0x196633a86588d97 0x164414385bb0dad 0x1836316860c8d9b 0x23ee2c8825d0dae) (w 0xa0a47ec01b06e1 0x23dc35048ff854a 0x24061c888fc8d43 0x1272363c6c70d9d)))) (q (q (q (w 0x23f4179490386fa 0x2b4091490586e2 0xd5c1aa84a6920f 0x18ce31982cc9213) (w 0xa14309c6c70c25 0x23d624188f48d8f 0x10aa371c32b0dc5 0x18d4166490b81d2)) (q (w 0x243624785908c6b 0x12ec260817909a5 0x199e33a866682f3 0x1922487c10b0881) (w 0x184c141464991ee 0x119e23385868c27 0x13bc276803b0669 0x2446238858691ef))) (q (q (w 0x1b2c48649138aba 0x229421446cb8892 0xb6c1af48a58b22 0x245616d87d6921b) (w 0x49248bc26b0591 0x15c455487990f2 0x7e1f0801e9233 0x20223efc48f0fbd)) (q (w 0x122440648098b32 0x21e624a88789237 0x1b2a48ec5971109 0x16b400146cb8912) (w 0x16be2d780028b5b 0xa2d1c5a30005 0x16a400145a78b4e 0x16a62f181488007))))) (q (q (q (q (w 0x5222f1c5e70291 0x17ac0a445e78bd2 0xb3631882cc8293 0x173a2c8c6d70b21) (w 0x1a8c2e245cf8d7a 0x174e33a85d28b8b 0x17522e4c62d0b91 0x1afc33b45d58c5a)) (q (w 0x17ae35f85ee8bd3 0xb322d1c6c10b45 0x1aec2d342cd8d82 0x178e35d85e28b4f) (w 0xa2f7c6bb0c65 0x1a742f340038d3a 0x16b633785ac8bcf 0x170a316c66f0c69))) (q (q (w 0x187c2d745c38c3e 0x15261ec85488b5f 0x241a161c5970585 0x123c433461f8926) (w 0x18ce2ca88f48c63 0x1b2a31ac0610c75 0xc6c486463b8b2a 0x19d606f88fe8cdf)) (q (w 0x22ba33bc29d0589 0xdc0da469d8636 0x2404088be806f 0x1a8635085208d47) (w 0x187a35dc3271209 0x144c26e46bd81b6 0x1b0601a83388d7f 0x74c28d46cb86e2)))) (q (q (q (w 0x146228dc5290a62 0x244436bc58b03aa 0x2ac05385ae90cf 0xaac2d848af824e) (w 0x23fe42d82c891eb 0x6d2324c64906c5 0xc440949078066 0x234c270490d8526)) (q (w 0x1a8627c86a09223 0x163426b81cf0419 0x247e28985290a5e 0x248606983a50875) (w 0xd2c21c492387da 0x249e16f8364924b 0x1912494c3af0629 0x199c34049119222))) (q (q (w 0xc6c16d84bb084e 0x24b642d82c49257 0xb2a497c4f70a5d 0x10a2364c6c90c56) (w 0x19d62be86750a72 0x1472498c5390af9 0x13b427a8933839a 0x24de05183ec926b)) (q (w 0x1a2249cc0190015 0x51c29d46898c5a 0x138434986569277 0xc6c16d84ab07d6) (w 0x41c21e493d8756 0xc447e800a927f 0x14043fb4437886e 0x1b5c2c344ff89fe)))))) (q (q (q (q (q (w 0xc4c069843c8daf 0x24d619689349283 0x19d24a1c29f10b9 0x12ea33ac45101be) (w 0x1144214494585b6 0x93c2c6494781b6 0x23a647484269293 0x13824a5c34d09d9)) (q (w 0x11ec16a494d8956 0x253e2c6847b88f2 0x159a4a8c5b10d35 0x254e33f856787b6) (w 0x1372281c6990a05 0xc0c29446998ade 0xc342954955860e 0x12bc276430d8a5e))) (q (q (w 0xd0c19f835e92af 0xd7e12a821a8687 0x17be2f7866b08b9 0x13b2335c37d0fe1) (w 0x127a4acc50b0656 0xcfc270495b86fa 0x16c4345433f8692 0x257e199843c92bb)) (q (w 0xacc0da49618216 0xdcc2944963852a 0x255c1a688f692cb 0x90411544af895e) (w 0xa544b3c29312af 0xc2c187881c92d3 0x1834108825c92d7 0x6c407c829292db)))) (q (q (q (w 0x10f404083c092df 0x25ce05583f092e3 0x1a8a4bac2db07d5 0x135428d46a38106) (w 0x144c33f4977859e 0x25ee19b843c92f3 0xe41e080090102 0x23dc26a84b292fb)) (q (w 0x1ae24bfc509103a 0x11a416a49818b62 0xd5c499446988da 0x67a236c4ed09ea) (w 0x202a2f8c5e30be2 0x10ec21e83a50626 0x24ce28584ec9017 0x10e24c1c50b0a51))) (q (q (w 0x31c093497192e2 0xa7c16240c780d2 0x261e07b843a930b 0x23aa4c4c29f058d) (w 0xacc2c648eb8656 0x1fc115498b8a22 0xd924c6c28f0526 0x227429d498f85b6)) (q (w 0xae42c649918da2 0x26560e4820c9327 0x24a24cbc08b1039 0xeac4ba49298752) (w 0x260e045898292eb 0x162a4ccc2090a65 0x274091499b83aa 0xd5c1a78438933b))))) (q (q (q (q (w 0x267e083829286af 0x19d24d0c5150b11 0xb4c4b84675854a 0x25c24d1c93508da) (w 0x24124d2c80107aa 0x25c24d3c371060a 0x7340d94971864e 0x134023800a9353)) (q (w 0x183c1e583229357 0x150411a855a8647 0x7f42d843cb8a76 0xf841ec8800935b) (w 0x24de2028936935f 0x10f24d1c32d1345 0x159c20d49b188d2 0xdc220dc50912d6))) (q (q (w 0xca449949b385ce 0x10f404084369267 0x11f221bc32d1002 0x7fc2d8480185a2) (w 0x1adc2ac49b583f6 0xd343a146b78c5a 0x26de1e786b68e87 0x1d12456c38b1159)) (q (w 0x159c16a49b9871e 0x26f6284896b1377 0xa523efc0ad0fbd 0xd343ea49bf8452) (w 0xa2e145843a8fab 0x139a4e0c3b90875 0xefc4c349c38336 0x25e61698978930f)))) (q (q (q (w 0xfb20b5c18302d5 0x21d41f849c58756 0x11844b84875884e 0xc144b586ca92e3) (w 0x24ec32949c7859e 0x1061a880409277 0x8e21a8c0df0851 0x5ec0e1834707a2)) (q (w 0x2a08cc119022e 0x6340ef41c381da 0xd1e14e885c8473 0xb1a1e8c1ad0529) (w 0x3bc0e149c9853a 0x272e0d882948387 0x15f22dbc5b70d55 0x273615482c50476))) (q (q (w 0x273e0f781f10b51 0x274614c826d0589 0x274e0f781f10291 0x125c058859d093d) (w 0xa4c120829493ab 0x2766238858c93af 0x5ae00c81e702d5 0x26920f3c1f91359)) (q (w 0xf6c35649a5865a 0x10f404084388d5b 0x6de0db81ea935b 0x10ea440c09f1101) (w 0x15d24edc3db07aa 0xcd24eec4b10aa2 0x277e27a84ef069e 0x16324f0c59d0da9))))))) (q (q (q (q (q (q (w 0x7aa4f1c1cf03a6 0x1fc14749e582c2 0x73c297407f8526 0x36c247812493cf) (w 0x15141ec856493d3 0x27b62fc843a93d7 0xdc201fc1d1007d 0x18f429d41d1871e)) (q (w 0x52c101888c8c7b 0x27c62ff81de93df 0x1ffe2c7826b0ffd 0x1ffa4f9c2410579) (w 0x9ac42447ff853a 0x214642882c89093 0x15ea03dc07b0015 0x6f446449f58a02))) (q (q (w 0x27e60d5896893ef 0x2622424c58f1091 0x16822dbc2010b6e 0x21422d0c58f0f82) (w 0x5640f049fb84d6 0x13d44d484ec93fb 0x17962f284e49353 0x27fe0ad81551191)) (q (w 0x14fa500c4ab0a75 0x51c29f4a03842e 0x281e2ff81dc940b 0x245a504c21704b5) (w 0x75428e491783ea 0x28360f989889417 0x1d343df87710f95 0x229a3e5c7730de2)))) (q (q (q (w 0x258c14848a7852e 0x1f9c11c829492c7 0x245c42486210422 0x10f211cc1f50b1e) (w 0x212648783c107ae 0x27b248bc3d70781 0x1ffa507c2d5076e 0xd3419c47ff842e)) (q (w 0x284618382f2869b 0x1e92509c30505e5 0x12ac29e4a158916 0x13bc1a784f4942f) (w 0x17ee2fd81e29433 0xfb242fc15910bd 0xab438f4a1b815a 0x256e2cc895a8e3f))) (q (q (w 0xa4a50ec50d09dd 0x282e50c84ef1416 0xa7c46cc8d90b21 0x28862d685f2943f) (w 0xc449c419d833a 0x40c149493983d6 0xa4c03f89389447 0xf0a512c1a31273)) (q (w 0x1812219c43307ae 0x1b2615684510d92 0x16342c483e10ac9 0x15402d800a944f) (w 0x28ae04184409453 0xa3a516c68513bd 0x6140f54a2f848e 0x16cc2b241858312))))) (q (q (q (q (w 0x16ce4cd85868313 0x28ba4cdc51513dd 0x6242b1423f847e 0xdfc1c387828313) (w 0x112422587268ac7 0x28be321836293df 0x72518c5090a55 0x7a414a401d8142)) (q (w 0x2c1de88a29467 0x6b40d5810700b6 0x1c7422d87a69147 0x12ac3ae49ef93de) (w 0x28de158828e946b 0x13d24efc1ad13bd 0x15a44ee4a39835a 0xb3c168847e93bb))) (q (q (w 0x22564f7889488ff 0xd4c41b85f908f9 0x28724f7c3e108f6 0x3ec21e4a3b834a) (w 0x3c0104a3d8666 0x1cc1af400f8602 0x22c4bb40218462 0x2524468435f85a2)) (q (w 0x27bc2c649498a12 0xc6c32449778b12 0x16743f74649891a 0x50a4f7c4970162) (w 0x22c2534a3f856a 0x290e28485889483 0xb52522c31b0855 0x18f425d4a47873a)))) (q (q (q (w 0x29260cb84e28c7b 0x23fe2ce826b11fd 0x1fee25587fb0da5 0x292e38784050f61) (w 0x293616882d30745 0x7aa525ca4b0f2d 0x8945194a4f8066 0x29462b082d49467)) (q (w 0x102040c0810865 0x5dc007402f805e 0x1062ae8466801f 0x242a0bbc5971311) (w 0x164c3554433891e 0x18162c9860488cf 0x2712355c4931435 0x1234471490b8916))) (q (q (w 0x19be246866e91c7 0x4924a3c48f128d 0x123c4064989892a 0x25d62468974901b) (w 0x23e24e2c30b138d 0x12244f048f98926 0x240e2cc8902938f 0x16da4f0c59d0589)) (q (w 0xb3c35d45b78b36 0x20a62cb88288d77 0x273243ac48b10e9 0x124c44049cd8b2e) (w 0x1b262cd86c89103 0x24aa249c493115d 0x121c4ad48af8922 0x256e24a898e9257)))))) (q (q (q (q (q (w 0x240a49bc485126d 0x165c5064487890e 0x27e600489f89207 0x25fa34ec48d0d39) (w 0x165c4a1497f859e 0x28362cb8a1e9287 0x24f2364c2010d91 0xdfc1b2493d8922)) (q (w 0x12ca50dc48505b6 0x432263c4c70a9a 0x10ea086c005000e 0x12ac25e454d8886) (w 0x1e241bf86f6943f 0x1b6c1bf871894a7 0x295e16d84be94ab 0x5b60a6857102d9))) (q (q (w 0xb4c1eb83a3094d 0xec0d94a5985a2 0x134252dc4ef09da 0xe043be44d192ba) (w 0x1640054a5d8dd6 0x1472530c05f14bf 0x162a531c4ef1432 0xc6c2734a658576)) (q (w 0xfde1fb837094cf 0x163201bc0370521 0xeac29d4a698a2a 0x14540c489a094d7) (w 0x29b603f800a9343 0x13ba352c6a500d1 0x87c0a84a6f835a 0x1c9422887a494e3)))) (q (q (q (w 0x18762f3861c94e7 0xa424d3c4a5134d 0x16ba515c1091456 0x243a06ac0d701aa) (w 0x26d431b40d78666 0x1524040858a921f 0x298c0e984ee8103 0x29d60fb86dc8a93)) (q (w 0x1cb22a6c3a50a99 0x85c12e4a7785b6 0x29ee158829094f3 0x2c2428c58f10a1) (w 0x36438e4a7d8946 0x2a06092880d14ff 0x17960cb85e51021 0x1e6a344c68909a5))) (q (q (w 0x29fa541c77d0636 0x2743824a7f81d2 0x5640674a85815a 0x37c0748712819f) (w 0x1cac04f8768950f 0x27c3ab47698e02 0x1c22542ca850dfe 0x1642544c159013a)) (q (w 0x5643dd4a07940e 0xe542984a8b8ec6 0x2a3e16d8366951b 0x14b2548c1f5058d) (w 0xd6428e452d872a 0x280e1d58a0286b3 0xd8c16d831b0f69 0x166c3e447b586ca))))) (q (q (q (q (w 0x2a562cb857e9527 0x18da47ac2a911e9 0x13d2229c45708a6 0x440ae4a978666) (w 0x14161a4850482bb 0x127254cc69309c5 0xcb44d64a9b8892 0xa144a084e6953b)) (q (w 0x1102142c7f30d1a 0x2a7e1df855109d6 0x140a550c0e50b3d 0x122449645038bc6) (w 0xec61d885408bc7 0x25c235dc3890d75 0xe1c54d497185a6 0x2a42cf45938b26))) (q (q (w 0x2a8e26b8a309537 0x17e2552c66111c5 0x112c1a84aa7861a 0x2aae1e4855a9553) (w 0x20e22f5c5eb0b51 0xe1c29048398482 0x2abe0e582ba955b 0x1f72558c2170c25)) (q (w 0x7d44a14ab38896 0x130417d84d2956b 0x3845504ab7897a 0x2a6a55cc5a91543) (w 0x11242be4a9b814a 0x23660cb88d89577 0x2aae29e8aab0a81 0x16c42f486b9095a)))) (q (q (q (w 0x63c0ee44ad8b52 0x2af62ae858a8bd3 0x1cba55fc5090a5d 0xe44298472f950a) (w 0x178e2ce85e29583 0x2b0e0e481d309e1 0xa021ccc399148d 0x91c2c44a47832e)) (q (w 0x12ac2a04ac58496 0x6de52781b6958f 0x216c4024ac982be 0x2b2e1ce88da90b7) (w 0x141a4a8c9510a0d 0xe742984acd8682 0x2b2c4a74acf89aa 0x1b3c46984e6929f))) (q (q (w 0x445504ad18956 0x16e40f181250fd6 0x2b4e369883b0daa 0xb5256ac68b156d) (w 0x18cc3ac4ad789b6 0x1f4422487a495b3 0x12741bf878695b7 0x2b7e26b8a8c95bb)) (q (w 0xa4414a81cb0579 0x2b8e49787c895c3 0x3ae2d385d101d5 0x16422e8c5b9138d) (w 0x7f416449f193e2 0x18741574ae584d2 0x18761d588a4855f 0x2062573c2ad0e31))))))))) (q (q (q (q (q (q (q (q (w 0x2b7437a481985b6 0x1c9422d87d095bb 0x1bc2575cadd15d3 0x158e2b186e506fa) (w 0x1fac32583e906c9 0x1f22576c6d50fe2 0x18e2577c49d070e 0xdfc3bd46398fda)) (q (w 0x2bce3e0876295e3 0x1bea56ccad90ec9 0x2bd61f28a850146 0x217250ec1a91439) (w 0xf9c2144af783ea 0x17844f44af98cce 0x23b257dc7250b22 0x2be63f786d515f2))) (q (q (w 0x23b432c842107d9 0x18ba210c6d50fde 0xdc14743838706 0x2bf60f986f4806f) (w 0xccc2784aff858e 0x2c0e1a983a09603 0x18ea34bc59f0d2d 0x115431b463b86fe)) (q (w 0xa9c2d84b0588b2 0x2c1e0748af8854f 0x227e462889f1405 0x1744092827d13e1) (w 0x27c62dc89e88ba3 0x2be43ee80e30705 0x10aa1c1c4010806 0x1b3c3ee8873067a)))) (q (q (q (w 0x29c453d4a03888e 0x1c0884b0982a2 0x3a43a94111800a 0x2c3622189489617) (w 0x17423fbc4470fed 0x8c413845d18b3a 0x49413e8ad2961f 0x271c2e885b9139e)) (q (w 0x2b7a2e8c2990b3a 0x136c5464ad38416 0x166c57b4a8d8416 0x1a861be86a095bf) (w 0x1eea442c59d1109 0x112c30e4af79436 0x18763cb87250f9a 0x130252bc15914ad))) (q (q (w 0xde43f84b1185b6 0x16741a34b138806 0xc4c221843e868f 0xe0e1c187ee887f) (w 0x10ba2cec3a70c5d 0x542190c0e70642 0x2c5e0c58b158392 0x1f0a58cc159143d)) (q (w 0x1ce258dc775032e 0x203439f4a7594ea 0x27c2104b1d8eee 0x27c3874421880a) (w 0x17842e480c6963f 0x2c8604f88e6818f 0x2c8e56e84490fa1 0x2bde37a8af70f2d))))) (q (q (q (q (w 0x2c9609286611489 0x1b4447686551245 0xcb44d44923813e 0x10144778922964f) (w 0x248e2848a5a91df 0x1e9a52dcb230f49 0x3a43d34b1d963a 0x28f43d24b238eee)) (q (w 0x1f44221844915d2 0x2ca62b98796947b 0x28be338837f145d 0xe2595c1b109e9) (w 0x16342b2851707b2 0x36c3b545178b16 0x23643e147178e2e 0x20540ef4b2d8eea))) (q (q (w 0x1bd455687c8902b 0x75e0eb8358955b 0x263a1acc25115e9 0x120c554498f8922) (w 0x122624488e69553 0x2a3a190c48f0641 0x166c402448f8922 0x120e2418592900b)) (q (w 0x26822c9c47110cd 0xf5452c4867829e 0x28ce07f8a329343 0x1faa245c48b0f69) (w 0x12145774495892a 0x12162428aea8f6b 0x291252cc5951575 0x15742c9448d891a)))) (q (q (q (w 0x291657b87868b27 0x2122547c37f06c5 0xb4c4bd4abb806a 0x25ee45083c107ae) (w 0x2aea575c15304c5 0x29dc39a4abb8012 0x2bbe23184a694ef 0x159425389af1499)) (q (w 0x159623188470fea 0x5b6120816d04c5 0x263a57ac2db0f39 0x1eec3c38af78702) (w 0x7545314b2f8dea 0x1c8406f879c94c7 0x2cce112800a9663 0x1cf249cc1ad1271))) (q (q (w 0x1c3c3ba87251642 0x3641414b358f2e 0x29fa59cc2a5166f 0x2cd253fc0d313da) (w 0x112c3d247e98fd2 0x1f0c27c8aac966b 0x293a556c7c90fa2 0x7d40ee4b3b82be)) (q (w 0xcbc082843c967b 0x2ec5198262967f 0xacc5844a33844a 0x69c5844b418526) (w 0xa5c39b41a79682 0x2c2614a8291031a 0x2a5a5a0cb330521 0x89414a4a97835e)))))) (q (q (q (q (q (w 0x11bc21d4b43835a 0x2d1e15a8b40968b 0x1f0c35080470f0d 0xa5c392896f155a) (w 0x1fb456f88850d3e 0x1a863e481f50fa2 0x138c55584fd1301 0x6c43e687c30956)) (q (w 0x8dc1088227031a 0xa5c40282910526 0x2b7c31088d3028e 0x69c0b887ed0d9e) (w 0x1d3c3dd86a10aee 0xa5c5a041718f92 0x1f243a7817115be 0x89e55a87d082e3))) (q (q (w 0xf3426784cd0fed 0xe1c40485230fba 0x1a863f6869f0ce2 0x1dd43fbc80d0e79) (w 0x1a8437a81310f4a 0xa6c36a85b90f4a 0xd1c3928adf0532 0x1d3c3e481f50eea)) (q (w 0x139c25c8a06900b 0x1e1c3e187fd0fae 0x10f4189832f0666 0x234c392880508de) (w 0x1b5436783470c96 0x1dd43e4874f03ea 0x1f243a787bb044e 0x1fda113c1710eea)))) (q (q (q (w 0x16e435086f50262 0x2b7c14c829b0daa 0x7d43ba83470e4a 0x1ff456844b98e9e) (w 0x24543c3832d0f86 0xc4c1de87cd0f2e 0x11bc4d6843b130e 0x1c943e884b90f4a)) (q (w 0x1b541a38ab50c96 0x2c3ba874f03ea 0x1eec3e48171044e 0x89e2b687cc82e3) (w 0x217410080450de9 0x6ac3e48293052e 0x14c37a44b982e2 0xe1c3ebc7870d43))) (q (q (w 0x19c422587dd090e 0x121c3eb48058fda 0x2d1c3e884490906 0x19c43e488050e4a) (w 0x57c0a844838fda 0x9c4059822f04c6 0x1cf43cb88ef0e1e 0x7fc1328a330ae6)) (q (w 0x68c42e82c503f6 0x1e945a08295052e 0x9443f686210906 0x12e400582250f92) (w 0x8c4487448382e2 0x280c3098385078e 0x2acc55482c50fde 0xa74225834701be))))) (q (q (q (q (w 0x1b5433387ed0c42 0xd2426685ee8973 0xd264a185210a46 0x1c922f7c13b0e1d) (w 0x1843fb47d788de 0x1e9436a85b902e2 0x263a402c4830eea 0x2014442c78706fa)) (q (w 0x1eec36a864b0f2e 0x1ed435048058f92 0x1a823dac7ed0ce2 0x8c44da46a1870e) (w 0x36458285e30c26 0x1bd2118c29d068e 0x1c941a482010276 0x292c20084030462))) (q (q (w 0x1cf43da86a10fe2 0x1e5c0b8849700c2 0x120c3ba87ed0d3e 0x201420f87c90f76) (w 0x1e5c36a864b110a 0x4ee2b987c90f76 0x1e5c47680ab0705 0x1c943d2844b0ae6)) (q (w 0x40c07c810b0e7a 0x4ec01380d30f92 0xe1420187f081f3 0x29c222862e82e3) (w 0x1cf43f08b070156 0x12e4501872501de 0x16e401380d30f4a 0x3be3ba81710daa)))) (q (q (q (w 0x5c60fd81ff161d 0xa741a386130bc6 0x3ec39e872510ca 0x1b542dc80ef020a) (w 0x15cc3ba80d30f2e 0x9443e4813b01f2 0x15cc57c879681df 0x1cf439287a50896)) (q (w 0x34c07f80f50212 0x3e609d80ef0016 0x16e439280ed0fed 0x1e943ba86d50972) (w 0x4ec077800b0f92 0x30c0b840ed81f2 0x1fa41a385e30c26 0x1dd4392829d0e7a))) (q (q (w 0x3b408080f70ae6 0x944077800b01f2 0x3b609d80d30f92 0x2b1a077c8b702d9) (w 0x2d0c00540f98756 0x4ee0f9881081f7 0x2cea0b6c6bf05a9 0x4ec36c4171840a)) (q (w 0x72c433413b8e16 0x1372118c9231172 0x1b2c1b882cf069e 0xb4c1c5816c8693) (w 0x8140af81ea8707 0x22e40e58922870b 0xec00488488907 0x2a9a25cc99f1682))))))) (q (q (q (q (q (q (w 0xc2406846a18b0a 0x5c40d346bf860a 0x1fa645683708f6b 0x29123fbcaf10dd1) (w 0x1b4c412857300ae 0x201600580430016 0xb140f1826515d5 0x2d0414a8297031a)) (q (w 0x1ff2408c009044a 0x240c0ef87d10462 0x22163ba874f03e6 0x1c9406f85730c39) (w 0x1dd444286f50262 0x164431085ff1022 0x1e9407684b30fda 0x15b43a788050176))) (q (q (w 0xd9417c83148c3b 0x192c2228a8f124e 0x1bc36a87dd0fe2 0x1e1c37a837f0f76) (w 0x201430e8061009e 0xcc4cf42f98f4a 0x7cc02186f4862b 0x2c18a829710ba)) (q (w 0x221437a43158e9e 0x164431085ff0086 0x3b425983150fda 0x10e2b6800b05f2) (w 0x10a17cc3ad0b39 0x2042021c00b00aa 0x1fb42c886210bfe 0x1fba18ac74f0176)))) (q (q (q (w 0x1e5c5258b13160a 0x7c42d88573092e 0x1e1c1a389d103de 0x4d402887250e1e) (w 0x17fc44286f50262 0x1dd43f685910c42 0x10c07684b3062a 0x2ca2021c56d0e9e)) (q (w 0x1eec36a864b131e 0x1e1c02786f506fe 0x9c2021c04300c2 0x27c11b8155037a) (w 0x21740f081df1652 0x9440f986390fd6 0x17ba0aac5910bfe 0x15cc57d87970842))) (q (q (w 0x1cf43d281550dea 0x5563a780430f76 0xc4c197848f0f0d 0x2c2b987971092) (w 0xc563dd86d50c96 0x8ec10a83a70a7d 0x124c138833d0c6e 0x27c2478aed1626)) (q (w 0x49c368889d0c96 0x27fa1d3c6d50b72 0x1ff459681e3042a 0x1dd43a785910bfe) (w 0x1f4451e861a875b 0x7bc1d682310666 0x1744092885d01c2 0x16e436183150eea))))) (q (q (q (q (w 0x1cf407686d50fda 0x1d3c00580270086 0x5543e684b30f76 0x18ec3c343158ada) (w 0x1143e886f500b2 0x26221d6c7a50f6a 0x297c3c386d50b72 0x1e941d6877501d2)) (q (w 0xc5400580430e7a 0x124c34543ad81da 0x1e5c58982db02f2 0x19f436a85b90956) (w 0x1f343e187bb0da2 0x2a5c02c85730f0e 0x1cf428f84b3075a 0xc5400580270086))) (q (q (w 0x204218ac56d01da 0x1e5c477870f0166 0x55418a873d0ae6 0x16442ff87ed0c42) (w 0x14b2059c0430e9e 0xdc450881df03da 0x2b44524831309ee 0x1d3c3e187fd0956)) (q (w 0xe543ba87cd0f76 0x12cc0048b270ae6 0x1b3c46985910bfe 0x7bc1d38b28875b) (w 0x178c42e80e502f6 0xeb43c385d1024a 0x2cc3ba88850dea 0x16442dc86210bfe)))) (q (q (q (w 0x3b412886d50fda 0x1d3c18a80430e7a 0x5543e684b30f76 0xb844b940b38ada) (w 0x8d410d86010006 0x199c44e83210a82 0x1b5436889910cb2 0x9dc07d87c30956)) (q (w 0x246a001c3ab04a2 0xc3ba89c70b72 0x10c39e87bb0f2e 0x2cc18a806f0012) (w 0x15b42b987a50f9a 0x10e4d083c08007 0x2ce3cb84910f0d 0x272425582850c41))) (q (q (w 0x163c39287cd053a 0x556123826281f7 0x86e445805d0165 0x3ea07ec0fd023d) (w 0x1f0c3fe874f03e6 0x3ee37a87750f76 0x1e5a10dc5730435 0x20dc2534285942a)) (q (w 0x117c1e042e18162 0xc560588441087a 0x14640a781d50a2d 0x118c01c83b30cfe) (w 0x15cc44543a78162 0x108625080b0875b 0x53c0ea87f5108d 0x1462247c46312a6)))))) (q (q (q (q (q (w 0x118c4a9848f134a 0x2702249c0b112e2 0x20ac080c00b0202 0x15b410d8493094e) (w 0x2c42318b3f0ae6 0x145e2b980b3075a 0x4cc09c863501f5 0x86c058800b00c2)) (q (w 0x15b425985171346 0x20ca07dc3ad167e 0x1d3c3928775055a 0x18d43e587c30fa2) (w 0xeb403081390b7a 0x15b425985171346 0x2c407d84650886 0x414197831481f7))) (q (q (w 0xeb410d80fb0016 0x2c207dc5730ada 0x3ec05940438086 0x3ee2b982850ae6) (w 0xe44206841102d9 0x23c44548262862b 0xf04041841d1122 0x4ac096843b13b6)) (q (w 0x4e4470848f00c2 0x1aec10d846309b2 0x3ec05883ad0ada 0x1ff43a4874e81f7) (w 0x18d43ba86f50fa2 0x4e410d80610016 0x2c41d680fb00ae 0x12e407782bc891f)))) (q (q (q (w 0x4ac09689a90352 0x12cc196806109ea 0x86c0998057091e 0x3ec05883ad0ada) (w 0x86e0d6820c81f7 0x3ee2b980fb0509 0x2c41c8831505c1 0x15cc07d80b2857b)) (q (w 0xcbc018843c81f7 0x123e1de88b2875b 0x12e63d7835512a5 0xe207dc57101f5) (w 0x24241d34517924a 0xd5a1d3c0b10cfe 0x2c43d7895307ea 0xe9e04583a68a33))) (q (q (w 0x16d2296c561155d 0x1eba2cec6a70c56 0x17be05885d1864e 0x17bc21c83f306e1) (w 0x222c05884a71112 0xfcc1b5843887e7 0xecc415436b9112 0x222405883f306d6)) (q (w 0x1eba1b5c8871116 0x119a1f9c3f70652 0x1cba1fbc2010b3a 0x164c415435986b2) (w 0x21ba2c9c3910712 0x1c943a782ad1516 0x167607d858f0fa2 0x205a210c42106d5))))) (q (q (q (q (w 0x50c156806b125e 0x1f0c00588d7016a 0xff400b87d10e4a 0x21141898431065e) (w 0x110c16a82e51372 0x119422f846108c6 0x2c41b5842107ca 0xa443ba40b59112)) (q (w 0x13e440b8297054a 0x1eec3e487c30956 0x1ec3e687d10e4a 0x10d419783fd002e) (w 0xb941b883130862 0x15bc05a893505aa 0x110c44484211176 0x119422f846108c6))) (q (q (w 0x128c2b5836b0162 0x2d6445836b0162 0x221a152c2ad0c09 0x1dc43a940b5816a) (w 0x1d943af86e10e82 0x2c405a813901f6 0x1d4c1c085b686d7 0x1d943aa875f0dc2)) (q (w 0x177c3ba44218ec2 0x1f0427cc7cd0e4a 0x3ec06981070842 0x2c405a81390266) (w 0x17be07d87628b6f 0x1ee439085df0edd 0x180605880b50266 0x16da000c0010039)))) (q (q (q (w 0xe41ab85190d32 0x10ec058856b0826 0x1b8c3c7401d87ea 0x2c41fa840d003a) (w 0x7605884a10112 0xa521abc13715e5 0x129c05843f59146 0x7605887e3003a)) (q (w 0x22228ccaef0161 0xedc01c401d803a 0x7405945b785a6 0x4dc579831c803b) (w 0x186e05a80fb0162 0x1b142bf84f70d31 0x186c36486230f92 0x29cc37a87c1055a))) (q (q (w 0x4cc09b81390e4a 0x1e9405a80b10b1e 0x1f0c3e880fb0ec6 0x18ee44c874c8c3b) (w 0x3ec3b080b500c2 0x2d409c86f10f6e 0x18405a46998162 0x84c26788ca8d77)) (q (w 0x77412d84bd0132 0x2a2c00084ab13f6 0x1c3c39286f50f76 0x173c3b187c30f9a) (w 0x1d3c3f3884d0cf2 0x16f416486210c4a 0xaf457986990d76 0x4cc09c856f0676)))))))) (q (q (q (q (q (q (q (w 0xb841ff84130f5e 0x2d407d80b10b1e 0x630e856b003a 0xff20eec8990e9d) (w 0xaf605a82ed0182 0x2c05e836f07f9 0x137423687d5057a 0x188c362857f09ee)) (q (w 0x1f44392861b055a 0x110c02b858f05c2 0x2c405a8133094e 0x15ac00e856f0966) (w 0xfcc00e42e18002 0x600082e10162 0x405887e3094d 0xbb6095843c85c3))) (q (q (w 0x2c42e886ad016a 0x61708001003a 0x129c3f1801d850a 0x4ac21d42858162) (w 0x10741ea801d05c3 0x405880b5026e 0x7405887e3050a 0x7615981508003)) (q (w 0x8c426d829114f6 0x2cc43b74285903a 0x1e743a5842d1612 0x18ec3b0436f8b1e) (w 0x27f436f43f381f6 0x1d8a216c0fb0dc2 0x197c1b7842d03ba 0x16f416486210fce)))) (q (q (q (w 0xe941e18083050a 0x11fc1fe856b1176 0xc4c096812b15e6 0x110c09981390ade) (w 0x129c03086cb06e2 0x3ec2c7841105ca 0x4dc04482d1059e 0x1e5c00080b1016a)) (q (w 0x28a405a41dd942a 0x15fc0ab84fe850b 0x155c33c86c5097a 0x20a431086230aaa) (w 0x1c9446b82ad0c36 0x1d8c3e887c30f9a 0x163c265856b0b96 0x2bcc09983e505ea))) (q (q (w 0x3ec05880b5026e 0xc6414241578886 0xa1605a812b00aa 0xa1418cc5bd0b39) (w 0x4cc28c815711ca 0x129c2b780b50272 0x40ee80b10822 0x4a4407800a82af)) (q (w 0x2d405e80c107f6 0xd841c087c8850b 0x10c41fe82d712aa 0x15fc27b84ed0626) (w 0x188431186430d8a 0x1bd439282ad0c36 0x22ec14287870fa2 0x163c253844302ae))))) (q (q (q (q (w 0x420881dd0a32 0x2c405a81390266 0xa16082895e82af 0x1c620abc1570165) (w 0x1921b0c71b0922 0x1e121b7c08307a2 0x129a1e1c7950922 0xdc409683fd0862)) (q (w 0x2c420881dd016a 0xf46000815705ca 0xab42d081590b55 0x1f4439287bb0146) (w 0x118c38787970ec6 0x4dc09983d102ae 0x77407d80b1016a 0xefc48c44118ad2))) (q (q (w 0x774208812b0876 0x1dda208c0b502ae 0x1d4405187ff0472 0x1d943cc87270f9e) (w 0x2c405a813301f6 0x1c9415287c28473 0x188c36287c90472 0xd7c21a85bd0592)) (q (w 0xb9c422806106e2 0xf440ab80010b1e 0x3ec57981390266 0x1c3c0ee84630886) (w 0x15d405880b5026e 0x8e61e880fb0822 0x1f9c37e813b0e01 0xb2442886210146)))) (q (q (q (w 0x124c2de879706d6 0x5ac21d88910d46 0x163c26481530016 0x2c409b8af30272) (w 0x17425a830f01f6 0x2d4182812b00ae 0xc1442280610aea 0x42088239094e)) (q (w 0x2d41e8815703ba 0x1d52000c0fb0162 0x4ee07d87570922 0x55e38184910e09) (w 0x124405187ff0ecd 0x86a09dc13b0f2e 0x13bc294818b0392 0x29f4000416b8a5e))) (q (q (w 0x41b983f683bb 0x193c35483b08437 0x37416285af0c42 0xa7404c80a101be) (w 0x163c10b87ff0bbe 0xed41fe40a1942a 0x8e61c887c881bb 0xa9600080b10112)) (q (w 0xd7e3e8821b0f85 0x3ec57982a50dea 0x405880890726 0x2bcc1af42a58186) (w 0x1b221afc0fb0186 0x1bfc36c870d0f82 0x1be438887070e16 0x2d407d8133026e)))))) (q (q (q (q (q (w 0x2c404483930722 0x164c000436b8002 0x12ac05043b18162 0x1dbc06f86008143) (w 0x2d4099879d0e42 0x2843ba43d18162 0x4cc3e687c30e4a 0x1d8c1e880b1016a)) (q (w 0xa941b540a181f6 0x84431f84e6854b 0x1aa45008a170846 0x16aa1b5c4ab0d1a) (w 0x21a41b58621112e 0xf141ec80a1057a 0x2bcc252858f1056 0xa9436b855301f6))) (q (q (w 0x15ac3e383890946 0x1e841c986f10f7e 0x4dc386856f0f6e 0x2c40448391016a) (w 0xdac31043d18002 0x1eec3e688690b6a 0x2843e187a50dea 0x2bcc2b7856b0726)) (q (w 0x154c07d80b5026e 0xf6415e83c507a2 0x128c15286d71056 0x425283890722) (w 0x4dc38780890162 0x28543cb80b1016a 0x9ac15686f88143 0x1a9c31585b5058e)))) (q (q (q (w 0x41b9858f08ce 0x22c3e442a58402 0x2c425185170766 0x1bd21b5c0a10002) (w 0x3ec21087c3054a 0x2d409c81370266 0xa52152c51f0162 0xfde4cf83d192ae)) (q (w 0xd2c1de83370076 0xa94083843d0876 0x2d407d80b10946 0x15ac1b580a10002) (w 0x12e41d3403b8fa2 0x118c28b83bb0766 0x28400080b10076 0x426280b08077))) (q (q (w 0xaf459f8100854b 0x2d416a87af0766 0x4058838d0712 0x2cc050803b054a) (w 0x405882390077 0x4043e0821a8203 0x1bd43e180fb0ec6 0x4058803b0726)) (q (w 0x86e05a80b1026e 0xe4c37b835f0201 0x86c01d80010162 0x2c409b821b0e22) (w 0x13e43b14101816a 0x4dc069810715e6 0xec41ec89ed0266 0xe3408086d71056))))) (q (q (q (q (w 0x77401d83890722 0x405a80fb0162 0x15ac059403b8142 0x148408e82808143) (w 0x1f343e48201042e 0x41b985ef0dea 0x2c405a81390076 0x189c44986210fe6)) (q (w 0x2bcc2c7829f058a 0x28405988bb01f6 0x22c1d982e08203 0x2cc0ee80890202) (w 0x1dd40588001016a 0x6c400541018fa2 0xec07d8957052a 0x282c0d68318823b))) (q (q (w 0x4045856f1176 0xec05880b5020e 0x2d409981390766 0x2d4083843b0162) (w 0x40404481dd0166 0x40609580b48167 0x2c05a80570165 0xed41b683fc8437)) (q (w 0x2d402e821b017a 0x129450a87970166 0xe2416a80b10002 0x405880b3071a) (w 0x2cfc4d688aa8437 0x2d410d832d0fc6 0x2c4059838d0076 0x285437940b38002)))) (q (q (q (w 0x2d405e80dc8437 0x2c409b80b281bb 0x142447b40b3816a 0x4a41fd843a8473) (w 0x2cc0588463016a 0x6244cd82ba8253 0x23444a485090462 0x1eda152c03b0166)) (q (w 0x224c29086f107e6 0x28a42de82c90c4e 0xc0c27b83fd077a 0xa9452683a30cfe) (w 0x425c83730b1e 0x23ac2b781390266 0x3ec05a8af31176 0x2cc01d84630252))) (q (q (w 0x4a604480a10162 0xef433f84e907ed 0x41c21e843b0766 0xec05a80fb0252) (w 0x2cc058808908c6 0x234402140fb8142 0x224231803b11aa 0xdba021c0b30162)) (q (w 0x258421d8043000e 0x4e41b0813b020e 0x118c01d80b50266 0xf0c05980b10112) (w 0x4dc05080fb02ae 0x13ba021c0b1016a 0x2cc2c3858d0a5a 0x37400540898076))))))) (q (q (q (q (q (q (w 0x10c41583690662 0x401d821b0972 0x2860ee80b10166 0x13d403080570365) (w 0x17404485110142 0x4099882b1176 0x10c059803b03ba 0x372044c0b1016a)) (q (w 0xa4c27a811d06d2 0x17401d88bb0002 0x372050c0b50086 0x2840d8800b06da) (w 0x20ac044810100ba 0x10c00080b50972 0x2cc01d81dd0436 0x650a87970162))) (q (q (w 0x4196846305d9 0x2d401d80b30086 0x12343d340018162 0x10a201dc7c50f12) (w 0x250a021c00101d2 0x28bc24e40898002 0xd8a050c00106fe 0x2c6000878914a6)) (q (w 0x2ce00081590bf5 0x1e8205ac0010fb9 0x1fba06ec77b06fa 0x43f640fb8002) (w 0x476284830c8203 0xa0a094c2cf1001 0x424d413b950e 0x6ce000885c82af)))) (q (q (q (w 0x24b20eec5970fa1 0x2b9c3c4421b8002 0xaf60008ade854b 0x1cf43b180db1339) (w 0xbb6000870f0e4a 0xc6637681590dc1 0x22fa1afc0011649 0x2a2439a43619026)) (q (w 0x442d436b82b2 0x1edc0ac876086df 0xe3600086d08713 0x22921d1c1010ce1) (w 0x25dc26e43a78002 0x409143b18a12 0x49e00081268247 0x127a1ddc00107d5))) (q (q (w 0x409243c38002 0xfae0008808824b 0x10a21f9c0010855 0x421343f78002) (w 0x1046000849c87f7 0xfc21f7c00107dd 0x41f643f18002 0x1086000842e87db)) (q (w 0xd921b1c00106c5 0x41b343658002 0x108e00087ea86cf 0x1052213c0011239) (w 0x444d44158002 0x10ae00088e68853 0x1642216c00111f5 0x4367442f8002))))) (q (q (q (q (w 0x119e00086d48863 0x23a2236c0010da5 0x4366447f8002 0x124e00088ec8923) (w 0xd0a24dc0010ce9 0x43f843438002 0x127e0008a0c893b 0x1fea1a8c00106a1)) (q (w 0x44c844b98002 0x13d600088fe899f 0x184a27cc0011501 0x446c44ff8002) (w 0x145e0008ab48a23 0x2c1a28cc0011565 0x442f452d8002 0x163e0008a028aab))) (q (q (w 0x2b722c8c0010d8d 0x41a345938002 0x31e00080c6868f 0x20522cec0011561) (w 0x454745a18002 0x172e0008b208b6b 0x23ca2e7c00114b5 0x431c45d18002)) (q (w 0x3b600080ec8bbf 0x215a2f7c0010cd5 0x400145fb8002 0xe4f884668003) (w 0xd9a300c66708cd 0x17ea309c2db0636 0x19641f745fb813e 0x2a141ac87288c37)))) (q (q (q (w 0x187642983ec86b3 0x28c0ac886107dd 0x189642a83f08c47 0x5ba30ec0a30c39) (w 0x122c3c840198032 0x102431b416f8636 0x1f640924407880e 0x1042204c0d91392)) (q (w 0xd92245c375088e 0x1e408f463990ee 0x18ee06c812480f3 0xac008817513ed) (w 0x4940f081df00e2 0x8dc2f085ff024e 0x190e28a89e68c7f 0xb1a268c17f09a1))) (q (q (w 0x18fe31582c90c7e 0x272a327c5e1085d 0xd54278465f8206 0x19ae362843086ab) (w 0x6ca33ac62b085d 0x15bc178468d83da 0x1aa614b81b28d33 0x2282356c1f703bd)) (q (w 0x282a35dc10900fa 0xe9a286c4ef0a1a 0x135c0b646c78756 0xb3c16983971306) (w 0x1b3656b89968d93 0x1f0a367c3ab0841 0x198421046d18956 0x1b4e25588ae8cc3)))))) (q (q (q (q (q (w 0x2652283c6970a0d 0x27fc0ce469783ca 0x18e631c8126833b 0x1b3408e869709dd) (w 0x20dc17283490a12 0x1364231847108e6 0x21f45498391062a 0xb960ee88bb0ade)) (q (w 0x190c25985430b11 0x7744ca820d1172 0x25c31887748d2f 0x23c2c480d10562) (w 0x5440058543158a 0x1cf40a188b90966 0x266c030805f03ca 0x1e9423b84430d2e))) (q (q (w 0x14a426d8311061a 0xd2441e80350626 0x20dc46d846312aa 0x2a4c43e839109b2) (w 0x25343dd408f83ba 0x1f32188c7c30f9a 0x18c61d283ab0aa2 0x31404b80d10e1d)) (q (w 0x45c1f88265010e 0x18ac2ea86550582 0x37c1a886690cc6 0x11dc2218725053a) (w 0x7b418482d70f4a 0x118c36583071582 0x77426c883708e6 0x1e5c549887d0722)))) (q (q (q (w 0xb041ab873c810f 0x1fcc2dc86210d7a 0x15b414187630c32 0x1c943e6829d01be) (w 0x21c1d586310422 0x12c43d284770f2e 0xc1c56081ed05ce 0x20dc23984630d96)) (q (w 0x21f41c881dd09b2 0xc408740879526 0xa4c03f8869018b 0x11dc17280870eea) (w 0x1b2c17485850b02 0x11cc231808f0a12 0xe440ee84d9106e 0x6d2043ca9310fa))) (q (q (w 0x2b04043803303ca 0x145428486cb060e 0x118c2398837011e 0x21f4549839109b2) (w 0x8fc4c6408783ba 0x6600c81ea811f 0x299208bc8310c3d 0x53400589eb0d46)) (q (w 0x4ac030843b041a 0x1454448814300ba 0x2114549830f0a52 0x774231830b060a) (w 0x3f211fc0870832 0x24c2f28775056a 0x834031814d000e 0x24e0f681dd0e9e))))) (q (q (q (q (w 0x2c07b80790875 0x81402f8151056e 0x8fc09987c30126 0xb4444884630832) (w 0xc4c182884509ee 0x14a428a802f065e 0x2a4c0ee830b061e 0x1fa44e2887d010e)) (q (w 0x77416883051526 0x4ac0a14079810e 0x162c43e88e10236 0xf544f685f907ba) (w 0x1e4043832705aa 0x26b4005409383ba 0x21f42318901075a 0x24e0ee80931526))) (q (q (w 0x23843cb88810e1d 0x16402b891f0e7a 0x20dc04383ff05ca 0x21f41c8807903ba) (w 0x2bcc1d5861c81fb 0x15c410887cd0ec6 0x4ac09680850ad2 0x105c38788810e7a)) (q (w 0x4b61ff83d507be 0xd6c09e803f0a5d 0x20dc16a841d0a26 0xfc0968796807f) (w 0x1e9404380fd0016 0xb9448289010126 0x1e40ee883d05ae 0xb0201fc87d0722)))) (q (q (q (w 0xfc54940fd8c22 0xca44de8a92807f 0x4b601f808703ba 0x2a4c09683830d81) (w 0xfc049807903ba 0xba60998724847f 0xc2606f80e90e7a 0x7742c5857107a1)) (q (w 0xca62b487cc8617 0x24c169812d0d81 0x247c0ee4093807e 0x22d40a8412d9526) (w 0x14a426b812d0406 0x23843a1834f0a5e 0x774549841d0722 0xfc03c808705ca))) (q (q (w 0xfe049887d047e 0x144c03cc06b0a5d 0x24e46d89ba810f 0x4b616a806b159d) (w 0xc4c30b80530e9d 0x1c3a11fc4f70872 0x8fc36582d70bf6 0xac43cb877514fe)) (q (w 0xf741ea858b052e 0x14540a8812d05a2 0x1ebc4de87c30126 0x2a4c39e8ad3010e) (w 0x4e425383ff03ba 0x21e01f8141027e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69521278232500718107885665),(1,70374851338269),(7,1188999232510689289),(12,8486322025807343861928),(14,1139514622124392616),(15,16443482301),(16,1378133375638200343),(23,111611974123661),(27,8633923006042299809964),(28,8634067138824709456076),(29,856730678146176996341057290266),(31,13892714625),(32,1139544312226996437),(33,12765561280206010277919),(60,132506990542993),(61,98416425255046),(63,103366643761299),(64,9335142488417951441051),(67,8523409192930210603137),(68,8389091376),(69,132506252378321),(71,8929070911222122463402),(80,4722803382616337235985),(88,100954604024655382099796042),(89,576517380843626538),(90,70375254491216),(98,981871590655615122),(99,130869503854043089011417105),(101,1094477526070542490),(102,139104060407869),(103,31435871654542306642878486),(106,1841989291971141638),(107,1058466323049701515),(110,8855419053355559501905),(117,27202970889757340920266758),(118,8855473083909187567713),(119,467997858884264306003884032134),(124,111829881547431942942285874),(125,70375254491224),(126,188570271154224),(128,3383424),(134,837756402579759239),(136,981886983952621703),(139,1418681715068755994),(140,47189460052425859839010432891090083866),(142,1139543212648112304),(145,157232243359766),(146,19193389082),(147,19193389078),(148,1008927827197239452),(157,94906506713487256108621874),(163,3416435),(164,222104838832168),(170,6973693518111768363158),(171,1585337444088905816),(174,10847144907794660253719),(181,72846488553454369890590864),(182,9335137995265295384776),(183,827014676889547573699134742603),(184,1085468127255666827),(187,175930249535536),(188,108816532138533191454097478),(192,113809252556938),(194,101716571013289),(196,1103514965451964596),(206,2089231805938338319923346554306566),(211,9334894775043940892811),(217,8590426160),(219,8633913992795529773222),(225,87421711769734),(232,1085481323207401670),(235,138554573168781),(238,2064513),(243,224853617942545),(263,1080963428250878096),(269,8590426168),(270,34456525915544702910005266),(272,1612416766616289350),(275,1499250),(280,76473487400253688703828142),(284,76473450479738995181469900),(287,39382842047522149552400008283198808090),(290,134702725243050),(312,2103172047373022330904),(322,1058466873409265803),(325,8117553796212002873523),(338,1135020366264647741),(339,1842005785652297757),(343,37478951172067865624117276),(350,7583793199),(353,1441220604195176496),(358,216059672625224),(368,120960977617055),(369,166029410254865),(372,15100796956),(374,10552357352165933776987),(380,34759827421229969580310534),(388,123701165514779),(389,4949507176093605199900046674509953),(390,132506990485680),(392,13356532709133835403338),(394,76473450457220447221768399),(396,8486322008206566809616),(398,175930249510941),(400,12765628834200420605963),(401,32039633624114613744893962),(404,1892466),(415,1630361895557636173),(417,1504253408134668358),(419,53330273763357),(420,72846414743955678869184710),(422,1053963823470960778),(426,1058460825156141226),(427,123707273240633),(428,963870386419859479),(431,3948017612972643049498),(432,73450877460084016599351430),(433,183623811194954),(434,183623811194950),(435,183623744045126),(437,69519064483545852848431127),(439,70376327938095),(450,1085468127255675049),(452,8855473083357954695207),(454,3440768),(460,132505379938449),(465,2891904),(467,576511335945879578),(472,9335137998015282348220),(477,1540279456911474758),(481,1585337444088873040),(485,112443752373284640605765714),(501,1585329197751664657),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(505,1558296054712582170),(506,66196621566123641020866714),(507,1558296054712647706),(509,1558296054712647754),(515,1837521980254421017),(516,576493191117922333),(519,119311441690777),(520,1585337444088905808),(522,436899747295887408),(525,9335137998014879834326),(528,1558295504352788506),(529,8590188566),(531,8389001245),(532,562982392370028570),(533,1288061931101593622),(534,576491542320398358),(535,3539072),(536,3408000),(537,12765561280205473407007),(539,1058466873409667279),(543,986403777450582091),(553,1837537373954220104),(563,3506304),(564,121510733349021),(566,3473536),(573,139103053611165),(575,35063091961364546388115530),(577,76473450479738993235148974),(578,871585957584304634250622935127),(579,1585329197751697487),(580,10551974491763392094230),(581,12987084341976249262157),(582,12765628834750780792858),(583,990912328974688403),(584,576493191252230170),(585,70370824765462),(586,70374046031894),(589,7708172398800220013494626989596701),(590,70375254458448),(591,68723436568618),(598,7504798597241389314228625806295080),(599,73450951463264434129682638),(604,4722884455657577693222),(610,1013431426891784399),(611,15235178663),(615,576524531696156754),(616,3874275662227241861164),(620,1085491220020134095),(622,1085497268005109960),(634,53330005327897),(636,1288149350664855583),(639,576493741612089370),(641,33853944816841031007174696),(642,37480722275694266527842348),(643,307042983687456023622700843014),(646,76170997623352613229904026),(648,4722848401019082522671),(651,68727060521007),(652,576514084724932637),(653,9298244509318241714380),(662,38689205310399632579715103),(676,9298240006267967250602),(678,120406858768467),(682,576517380843634735),(689,1080977169931051089),(690,5132048865247106901334425022660752),(691,139104060383445),(705,8486186851289478258712),(711,576514084724908058),(712,576493741612023834),(713,12987435648588190589020),(718,4722884429816101527578),(719,213856219643910),(720,216198623455862810),(721,216055242899462),(722,1058466323049865370),(723,218254266155014),(724,213308745809960),(725,13892837422),(726,222652312666118),(727,224851335921670),(728,224853617901608),(729,139104597278893),(730,1504255607157899281),(731,8966171583096624423118),(732,3514655),(733,3547451),(734,131953073455153),(737,3350797),(738,3481873),(739,3514641),(740,3547409),(741,10551929455767118389273),(742,835670),(743,106394770266998495117312097),(744,576529478290440221),(745,3514653),(747,3383583),(751,70372502659089),(752,3547423),(753,53330340937759),(755,220455571390504),(756,11142099159290017587238),(757,162181455118376),(758,990912328437547147),(759,576522881220673615),(760,32038452888361113923944458),(762,986391134678106271),(763,131951059410991),(764,139103053766856),(767,3547439),(768,2842752),(770,14020088508102268911676),(771,1360145915297783846),(774,3547447),(775,213310893555784),(777,12322906983029065572431),(781,1932092624492609558),(785,255042247670868609510232416281),(786,1292580927314640918),(789,3547457),(790,222656742391880),(791,3099395317538511470598),(792,9003029019348689412179),(793,68725987041368),(794,8634008574435555270803),(795,224306009833544),(796,360331405596811286),(797,157234122448925),(798,35063091988392191936053318),(799,1950129010617212959),(801,1139543210836074669),(804,576519582283071567),(805,3514703),(807,2351232),(808,8929278060856559296542),(810,3449175),(812,3514711),(815,1058448728715944075),(816,1292583126337929242),(819,3514715),(821,3121280),(823,100949254004974105169363023),(825,3514721),(826,2629760),(827,1441222253462618141),(828,3383655),(829,1892438),(830,3449191),(831,1139543762471190740),(834,1859767),(836,4132543596656402694184),(838,11879317564),(839,1094495120404332698),(840,35063092006408789468790858),(841,3481963),(844,968387183005720710),(846,4722848418613416312911),(848,9335137990317962666160),(849,1053958323832209555),(850,1661872246186188808),(852,12684623920),(853,12617969311018801094687),(854,1360149213027319825),(859,4317051569790144544820),(861,70730241049204429214081162),(863,7416487435122425118868),(866,3416445),(867,4722884447410435317786),(868,9335137998014946844841),(869,8634058125577939419334),(870,76473450479738445022986409),(871,12765664862997775466522),(872,128650578813027),(873,2332742055024220923773504356761679),(875,9335151511563212128460),(889,1990742),(907,8043618171433854951451),(911,1008892086827352125),(921,933974),(923,576493740873867306),(930,968388282987135177),(931,120410617782426),(948,7896044219949998620695),(983,123709622509772),(992,10201014327),(1001,851282596235452572),(1003,139103053766684),(1005,72846488503903778604712080),(1007,10551947485560669921311),(1008,10552519497145815670806),(1009,123709890977992),(1010,8264979067335235330075),(1012,1085484072322023622),(1017,3383611),(1018,134706416525492),(1019,8043708236831950323793),(1020,3481959),(1022,128655344123947),(1025,11142297321521979711530),(1027,2482463),(1029,7505387898412236316570225952514146),(1030,157236270161951),(1033,1094477525801844870),(1036,108202661326189092844003375),(1037,4612122900030594367530),(1038,1139543212648366288),(1039,990912328639144095),(1040,1139543212648317130),(1041,1914089222441615402),(1042,3481935),(1043,3449143),(1046,2842939),(1047,3416379),(1048,2580767),(1050,7933045819780329840787),(1051,139103322218696),(1052,139102986346675),(1053,3481903),(1054,1085491219147604166),(1055,113810124980358),(1056,111834973357709642949214290),(1057,1139539913039519898),(1058,1058466322915647686),(1059,1139544861244612796),(1061,15772434571),(1063,2629943),(1068,1292563332980850710),(1073,2810191),(1074,1288077324264357913),(1075,1139543762806472877),(1076,102815008776326),(1077,1062978718233223343),(1078,1094504467595583658),(1080,1139534415481421978),(1081,3416411),(1082,27808651550416138681237526),(1083,2744607),(1084,360331405596811290),(1085,16107962497),(1086,1835137),(1087,62871780463815627174445190),(1089,8929260079443331440723),(1094,1085497268004847784),(1095,8486340030308973068315),(1096,132505715417264),(1097,3481969),(1098,1135030266030686301),(1099,1441222253261217809),(1102,3449203),(1103,287236849089221411937397956634),(1104,8634062630277010899082),(1107,842273745968193597),(1108,833263249520951440),(1110,132505379938511),(1112,563003285842837578),(1113,990912328639144083),(1114,139104060407989),(1116,1139543212648317098),(1117,1859799),(1118,1135037413930541228),(1119,8633918497494601515146),(1120,986391685037965471),(1121,9335142493367364591819),(1122,11585073225236054728730),(1123,7505387856700126030729720984199195),(1124,1918659564040838266886),(1125,32340684347767820887670790),(1126,87421710966839),(1127,226507985715248),(1128,1139544862318485724),(1129,3416427),(1130,1103514963975757970),(1131,7181459542),(1133,1085497268072218825),(1134,1044962122311188519),(1135,13356005721448725102666),(1136,123709622419609),(1137,104576031414278396255133725),(1141,1139539913509396685),(1146,224858516987944),(1147,8707921672962785788108),(1148,157236001693727),(1150,114363102478471),(1153,1441220604195102737),(1154,8486466158589753508040),(1155,128654538801323),(1157,12618090910408166268950),(1158,8965964399369138815110),(1160,1508765255978467402),(1161,1139544312227045589),(1163,1089992620221554834),(1168,120960976576539),(1169,76473450479738993033724076),(1172,34759974995184208725999622),(1173,1585329197751664719),(1176,940873120095320660024565923891),(1177,1085496717980852429),(1179,12618009843415447429145),(1180,1058449279075877039),(1181,1544798451580813394),(1182,284758853980834210783664201807),(1183,990912328102273183),(1184,120960976511003),(1186,13208337187768711700559),(1187,12765709898993713274909),(1188,1139543212648267957),(1189,1062978719844114637),(1191,76473450484245341574242449),(1192,37480832969660159670714408),(1193,1139543762471190745),(1194,132506990485703),(1195,1089975025887764626),(1196,1085496717980950733),(1197,12322888959833724805151),(1198,198465338834984),(1201,76473192009122789901680778),(1202,132506990739537),(1203,73146911988722182323912850),(1204,8929066404872709161106),(1205,1139543212648243401),(1206,1950157048700657686),(1210,103367400792108542938767439),(1211,1139540462124204220),(1212,1139543762806735053),(1213,599233709255209296722970951818),(1214,599233709292125307270466224332),(1215,626470808782878213465190285513),(1218,1441222257891827768),(1220,157235464626202),(1221,1139539913106481325),(1222,8929070911221921120426),(1223,1504258906229702735),(1225,1139540462862180509),(1226,797232803033186448),(1227,9335137998015416770772),(1228,8892393620597372199057),(1229,1139543212312354989),(1231,986391685037899935),(1232,8855450582408893153424),(1235,8486515703133926711498),(1237,13892731025),(1239,1103511116020621519),(1240,986399382491603098),(1241,1040445877025063113),(1242,224857711607857),(1243,4317051572538923614260),(1246,1139543212648243404),(1247,1094477525197996179),(1249,13355924648406880313355),(1251,28723388447),(1254,1711543788650594357),(1255,213308745850927),(1256,1441222253462593561),(1257,222104838873135),(1258,193520556769360),(1259,102816485294234),(1260,1139540463198052540),(1262,73753441168072177142382770),(1263,71032730812578761746538634),(1264,175928370495544),(1265,139102986313901),(1266,1040428282691272873),(1268,157236269932573),(1270,1139531116342476954),(1271,6510313560),(1273,1135011021960085660),(1274,114852675792886373519163437),(1276,8929066404873044705419),(1277,4722614207239979999254),(1279,31131758528153741401669642),(1282,1878064824006098994),(1284,11437499272096421175334),(1287,9335146996416699236506),(1288,1049465171377447046),(1289,1035947225669755014),(1291,13651113095330943262770),(1292,129207784546474),(1293,12322888965331752706065),(1294,1085496717980688557),(1295,13208386729564038815782),(1296,164378196393990),(1297,846779545692659851),(1298,846779546095444141),(1299,1139543762470928564),(1301,986399381686542483),(1302,8670951612624236003466),(1304,1139543212648366256),(1305,6899911046515867771027),(1306,8486321992267675230262),(1307,1139513522210095274),(1308,1058470170803527855),(1309,1085496717980590253),(1311,9334903784441547784336),(1312,1085491220020134100),(1313,1139544862318485692),(1315,11585037196439035723823),(1317,123159664853081),(1319,96768768655499),(1320,1139545409590984885),(1321,9298086833846011830353),(1322,7600761199081552486428),(1323,108202698242195238399959087),(1324,14020088509750865256508),(1326,8265069165717538734161),(1328,13892968594),(1329,76171182140359338062487722),(1331,13355924648408021327914),(1332,1139543211641372845),(1333,13651113095330339184727),(1334,846779545692487814),(1335,1062978719843836079),(1336,842273747646120104),(1337,119857237434461),(1338,8855148803289835233310),(1339,8486430102296889712670),(1340,11437499272096421175318),(1341,1139513522210095258),(1345,8265123242997524987979),(1349,126456051392551),(1350,1085481323140030609),(1352,1441222257086529583),(1353,1966209),(1354,1711436585126035516),(1355,1058470171944280203),(1356,1914089222441812010),(1357,1751930493697449994),(1358,1058466873409659027),(1359,604188190085763263703031169171),(1360,1751932692720738310),(1361,9335137998015349260457),(1362,86744375574962615928217629),(1365,112443752373284640605503538),(1371,108816532138533191453835302),(1372,17833574498879822037737478),(1373,8929210537654111912075),(1374,1139544311153205436),(1375,1139543212648169648),(1376,1085495068646301872),(1377,129206173704365),(1380,70729023460506727251017897),(1381,1085497268072161425),(1382,13429788193594314154028),(1383,1085494517279621265),(1386,123323641973908741550309414),(1388,9298140897930449190966),(1389,138553095626845),(1392,9298001285247925452954),(1393,114361021366381),(1394,1441222253194059793),(1396,138548934877277),(1401,12215058489),(1402,8486484108109022879815),(1403,12322934004626561294353),(1406,9664077871),(1407,1441231054186184751),(1408,1062978719373934731),(1409,8265136755452319170704),(1413,6863008500583537827867),(1414,1139543212647948381),(1416,13208332681419566997542),(1418,98967926169768),(1419,128105185681579),(1420,108203104088588605979025455),(1421,128655343083563),(1422,10552672637127211860092),(1423,83568722436119),(1425,9298140900131283918875),(1427,71032730817082911062605962),(1428,1499222),(1429,1058470170803527819),(1431,12323460982411637956695),(1433,842273747645841542),(1434,119853277749277),(1435,11584825526706189361181),(1436,11585118260681968443421),(1438,1360149213027319846),(1440,6936818045460759527558),(1442,1139531116342124698),(1443,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c01f823f0ee9 0xf742c582970f86 0xd419c89ed01a6 0x26f40438315134e) (w 0x129c1ea82d105a6 0x602049ca9303ba 0x26f419c80931166 0xfc16983d5006a)) (q (w 0x2a4c0ee8315134e 0x2242049c087094e 0xc54049841d00d6 0x50425381dd1526) (w 0x21e43e8087007e 0xfc1ca839310f5 0xc1c0358ac08127 0x20dc03c85090d96))) (q (q (w 0x21f42398463007e 0x2a4c0ee8093010e 0x277203cc787007f 0x21f2043c5510d0a) (w 0x28c3b14093894a 0x2bcc12e412d8e1e 0x196c30681818ec6 0x1eec16d812d07de)) (q (w 0x21c10885690ada 0x105c1ea83dd07fe 0x77416989bd00f2 0x8fe43e840d0f2e) (w 0xc2c264800705dd 0x63426b85310306 0x24f427281510f76 0x162c27b85150562)))) (q (q (q (w 0x34c184877512a6 0x194c34988730842 0xf7416883ff0cae 0x1f0c03c831b0126) (w 0x8fc3e683ab096a 0xe43d2840d0f2e 0xf6c16983d5137a 0x60e43e81dd007e)) (q (w 0x105c48585710259 0x1e40c189750f76 0x1f341ff840d0f2e 0x26f401c87a5047e) (w 0x77401f83db07aa 0x25f203cc2d310fa 0x110c1fd418388c6 0x194c27b887312a6))) (q (q (w 0xc6c4ba893d0756 0x1eec3cb81830f4a 0x21f41ff81dd0f5e 0x8fe3e1803f0f0e) (w 0x1d8a169c47312f1 0x242c32d860d04be 0x15c40a98af3025a 0x1e5c0c184c90f4a)) (q (w 0x238425a830f060a 0x26f411f82d50f5e 0xffc01f81dd05a6 0x60e43e87cd00f2) (w 0x5b211fc13915f9 0x24c03c81dd096e 0x190c0a842e5861e 0x24c17287bb09ae))))) (q (q (q (q (w 0x14a40ee858d116a 0xb6c31142e58126 0xc2e2b487ba860b 0xfc3c383ff060a) (w 0x60c3d787970ec6 0x7b4448430590fa 0x1c3c03c82d5060a 0x144c2b6887d11c2)) (q (w 0x1d3c0c181dd05ca 0xc3e31582c0860b 0xb6c57980fd0775 0xe942b487bb0ada) (w 0x20e42c58087052e 0x7b410281510abe 0xb543cb83051122 0x145428987af11c2))) (q (q (w 0x77403c83ff05ca 0x21f40c1803f0f0e 0x16340e7815081fb 0x207455f894909ae) (w 0x3f44b5816d0a12 0x1e60ee80790126 0x21d432d896d0c61 0x1d8c579812d07de)) (q (w 0x24e3cb87a50ada 0x2a4c43e84a100f1 0x3f649d83ba80f3 0xd8a0b6c86307e1) (w 0x110c253818386e6 0xc6c3258667091a 0x9c0ce825e85cb 0x2c57982170426)))) (q (q (q (w 0x2f406080b90302 0xb5c16f83fd012e 0x2e63b183a500f2 0xe6c0a888371169) (w 0x14ac294899b040a 0x12ec54584cb0e9e 0x13dc0e080b90982 0x182c34084e709c2)) (q (w 0xc6c46b82e50d2a 0xb4c3dd82390f86 0x15cc2b788bb10fa 0x2a4c03c803f03ba) (w 0xebc1d58535083e 0x8e41a5816a8173 0xfc0ee850909da 0xeac05c879682d7))) (q (q (w 0x139c0c689688173 0x56412f86090d26 0x30400589f90e9e 0x6063b18097017a) (w 0x25541b384f71221 0xff416b801b05e2 0x5ac3e184ab0302 0x15bc45d8af30f76)) (q (w 0xc243ba81370ae6 0xfc43e87970272 0x14d420f8a9300f2 0x2e4212816b81a6) (w 0x1a0a05cc3a50756 0x18c425484bb061e 0x157c2c482970482 0x33c3a7899b02a2)))))) (q (q (q (q (q (w 0x4b426584db03da 0x14a4297876315e6 0x1e5c3dd82db0ada 0x290441b856b11b6) (w 0x4dc3e689130116 0x2e443e81dd00f2 0x20e404840cf9526 0x15741f1808700ee)) (q (w 0x2094309409188e2 0xf9c579825d0c12 0x12c4049856d0ec6 0x1f0c18d841f096e) (w 0x2a4c03c8a410886 0xf94043821110fa 0x29042c0830b074a 0x4dc28483e50122))) (q (q (w 0x1e443e87cd0266 0xe9405c81dd019e 0xb6c18540879526 0x1bcc05c87cd010e) (w 0x2232043c0b90f9a 0x278c45c8a310986 0x276415d81cb0296 0xd2c01c85091292)) (q (w 0x10e440f8a41094e 0x21f43d2813308c6 0x24603c803f03ba 0x21e54983a5010e) (w 0x1d8a049c31b08fd 0xac42b98775042e 0x136c36981510f2e 0x162429486430996)))) (q (q (q (w 0x12ac270854109ee 0x199434981dd1526 0xc6c1fd8663113a 0xb5c46e40b9810e) (w 0x2bcc09683f104be 0x1e5c2b880cf8ec6 0x2e43dd84d50ade 0x19a4331860d0caa)) (q (w 0x1f0c25a831b07f6 0x110c41b84a312fe 0x2a4c09b8087007e 0x1e9429a887d03ba) (w 0x209c32a80ce8173 0x33c3238362819f 0x4dc04385710303 0xc6c33d819d90fa))) (q (q (w 0x1a5432583628383 0x7043dd84ab09c2 0x1f0c25a84f70636 0x23442c383730a4a) (w 0x2a4c43e80b9094e 0x1e9429a81dd00f2 0x19bc0b584208173 0x209433383d906e6)) (q (w 0x1abc358867f094e 0x24c29d84f70886 0x1f0c18d84ab0d22 0xfc25b84b30472) (w 0x14d4169808700f2 0x1e940ee8a9310fa 0x602049c0b90aa6 0x15c4159815109ae))))) (q (q (q (q (w 0x21c0b583090eea 0x21f40ee8a93026e 0x1f0c18d8535096a 0x135c067879682d7) (w 0x15c415981510ade 0x227c331877503ba 0x25dc14b816b0842 0x1d8c2a98137010e)) (q (w 0x12d404987bb0ae2 0x1e943e1831b0a6a 0x15841ec839b06e6 0x2e443e8a930116) (w 0x14940ce416b83ba 0x12d404987bb02d6 0x1e943e1831b0a6a 0x1eec33d8a9306e6))) (q (q (w 0x236c41b416b8126 0x1d3a0c0c4a70b02 0x21ac0f6818d03be 0x54419a8aa309e2) (w 0x1dd4108898b0cbe 0x1e5c0968a7904ba 0x1acc2ff860d0ade 0x142411c84a90a76)) (q (w 0x128c045816b0ac2 0x15c43b18af30302 0x21c01f80930f76 0x14d41698079026e) (w 0x154c0ee8a9310fa 0x1a1c0bc40938172 0xc5c35782cd0ff2 0x3f4348853b05fe)))) (q (q (q (w 0x2e625582db0c7a 0xb0207ec825131d 0xf2c06486b903ce 0x150411a870f0dea) (w 0x195c35783f10776 0x12ac05c80fd0c4e 0x21c28f857705b6 0x77454981370272)) (q (w 0x23143ba40b990fa 0x185421e893f01a6 0x6743b180cf0626 0x149405c87bb0ae2) (w 0xa5c3e184b509ee 0x211c46885870f2e 0xdcc1e283d90766 0x118c04884a71482))) (q (q (w 0x21c29a8093083e 0x77403c8a93026e 0x24e194809190fa 0x19bc09682db02d9) (w 0x15ac3d2856d0f2e 0x129c52083730b6e 0x2a4c09b8087007e 0x2443e6887d00f2)) (q (w 0x2e604987c30f76 0x21d4064c56d0259 0x15ac18d879705b6 0x2e422184630f4a) (w 0x77409b80870f86 0x1eec04887cd10fa 0x3241f840b98126 0xb6c25d86810cb2))))))) (q (q (q (q (q (q (w 0x8e42b584a90f2e 0x265c23184730996 0x2e428489131482 0x2443e680930f76) (w 0x2a4c09b8087007e 0x21e43e81dd00f2 0xe4188831b0f49 0x13dc29284c911a6)) (q (w 0x163416b85d907b2 0xad431c81270b16 0x29041b9839f0286 0x21c39e803f094e) (w 0x2a4c43e82d300f2 0x24625a87c303ba 0x1e943928aa505d9 0x244221846308ee))) (q (q (w 0x97c0a981dd0f86 0x21f43e68a790eea 0x1d8c387809d15e6 0x25fa048c0870e7a) (w 0x24e23188370946 0x129c2c6839f147d 0x1dd404885090126 0x21f401f87cd14f2)) (q (w 0x1c3c04e81dd00f2 0x1d8c57980870e7a 0x49a048c56b1526 0x1cf43b1870f013a) (w 0x24430585b9010e 0x1f0c45d82388123 0x177441283630636 0x77401f87a513d2)))) (q (q (q (w 0xe5c1b980870e7a 0x21f45498079094e 0xd8c43b89888173 0x10e44f6831301a6) (w 0xe6c05c83b30193 0x1c942538a4106e6 0x77403c8a93027a 0x2e6043873d10fa)) (q (w 0x25fc06d835f0f85 0x20dc25187a50ad6 0x1c9405c844308c6 0x21c39e803f027a) (w 0x2e60ee8a9310fa 0x24605c85730121 0x102c10c85a30cb9 0x1d8c05686ab04c2))) (q (q (w 0x132418f857102a6 0x195441287bb06c6 0xb7416c80c3104e 0x176c2ee82d705b6) (w 0x46c09288790286 0x2443cb849701a6 0x162c1d283c5073e 0x1f0c1db84b50f9a)) (q (w 0xf642c3852511a2 0x1cf41b9839b0192 0x21f4251808b010e 0x1eea05cca9303ba) (w 0x202c3b184ab0ae2 0x1784469814711f2 0xc4c1b1864d0c8a 0x1f343e180b9087a))))) (q (q (q (q (w 0x3241ec83b711a2 0x2443cb80870e7a 0x774251839b06e6 0x2e643e8a930116) (w 0x30e387813d0e49 0x21f409389e9013e 0x12a453587cc8193 0x234411c89130aa6)) (q (w 0xd8c18d87c30a12 0x17642ee8147104a 0x22c05c87a50192 0xfc1b983970946) (w 0x2a4c43e80870e7a 0x2e6048879703ba 0x132c25489450f75 0x24c4cb8239095e))) (q (q (w 0x11cc238803f0a12 0x1e9406485db0cfa 0x1e5c05c84a708c6 0x1e4549887d0122) (w 0x33e043873d03ba 0x33c3e188e30e49 0x1e9406485d910e6 0x129c221846308ee)) (q (w 0x21f4043873d0172 0x2443cb81dd00f2 0x21e189836680f3 0x2032048c5151325) (w 0x173205cc0e90cc2 0x1e43c340c98756 0x404467403f807e 0x33e1d583f680f3)))) (q (q (q (w 0x108a07ec03f00f1 0xeac1f8411b807e 0x2c1dc83e28287 0xfc10d416b849a) (w 0x60601f80b482db 0x23da0cec50912ed 0xb1a0e0c4ed0696 0x224c23641dd8402)) (q (w 0x8d601f846683cf 0x4920b7c16f06c5 0x93623382418b72 0x6ca160ca050861) (w 0xe5429742cd807e 0xb76411846c85b3 0x14c2172c44902ad 0x6c17742ed89ae))) (q (q (w 0xbbe349846c8037 0x872178c59b06dd 0x8cc10e430580e6 0xc2601f8100843b) (w 0x1622185c2970599 0x6a122c2b1048a 0x58417684c90606 0x94c55b401b89ae)) (q (w 0x94e18d82dc82c3 0x49409380a901a9 0xb7601f842e81ab 0xc0e1d5831b0841) (w 0xc3e3ac87550ebe 0xa3a188c66b0afd 0x3641264315921a 0x100420186368673)))))) (q (q (q (q (q (w 0xecc4618336869f 0xcde23188a1087a 0xd462ca845b0169 0x16421adc03f0939) (w 0xb321afc0df053a 0x186c233436f853a 0x14d42ba438385b6 0xe5e26381ea8727)) (q (w 0x12321cdc03f0745 0xa7c188439f8c02 0xe8e25584ce8623 0x1c8a1d6c03f0861) (w 0x139a1dbc7c508a2 0x3a43b942ef85de 0x6c44b343b98f42 0x7c21d43c58cbe))) (q (q (w 0x7e2a385450522 0xf2e0ea85851179 0xeb21e8c03f05dd 0x14421eac53d028e) (w 0x145444643dd807e 0x85c24843df8296 0xbae17584c887c7 0x27921f8c8311671)) (q (w 0x213c4c243f7840a 0x19d44c243fb94f2 0x1036327880c8817 0xa6c20bcab90249) (w 0x1784054826704d2 0x10bc21180790366 0x26bc4684419807e 0x10761c788ad0bf2)))) (q (q (q (w 0x2408486a31141 0x8e01180d088a3 0x62e55f818b1039 0x288a239c1ed1545) (w 0x189447c447f8362 0x80c0a84491815a 0x87e10f838503d6 0x1e043bf80f90ef1)) (q (w 0xfb224bc77b0f0a 0xe3432a80fb0a9a 0x50e16d81428943 0x148a1a5c34b06a9) (w 0x6ac10f41e783ce 0x1e8c50b879e86ab 0x6ca251c53f0756 0x1eb2252c03f0b7a))) (q (q (w 0xf52257c56314ba 0xf5639d87350ca2 0x1b6a258c5f700f1 0x28c1f744c7855a) (w 0x2b240a844c9880a 0xfc61f8842a89ab 0x25e21fac10707e9 0x11c43f442b88d6)) (q (w 0x135e2cb898488d7 0xb9226dc59b1521 0x2435d42e58b2a 0xfee2cb83fa89cb) (w 0x1742235c00508d5 0x93c0b545118b2a 0x6e102801a82d7 0xb1a127c0090789))))) (q (q (q (q (w 0x175c31083c5807e 0x165c1884525824e 0x42e0858aba8623 0x1432298c5990bdd) (w 0xa8c4fa450d835a 0x113c226862c8547 0xd9457a878a889b 0xb6c043416f82de)) (q (w 0x51c2518882810f 0x20e40a8444f8582 0x147628e88f68947 0x7042978b170a51) (w 0x4920e0ca190a16 0x2d227cc4f90e2e 0x70411c450b86fe 0x14ee29887c88383))) (q (q (w 0x14fe39c82010db9 0x4241148a9f0529 0xeee16d83ba8453 0x151621e89170881) (w 0xa1a191c33d0645 0xeac10b8421105a 0x157e01f83e28aa3 0xfb43ae80a30e11)) (q (w 0xde422943ed8776 0x16a21e1c1570786 0x5ec2bf89cd038a 0x17c2163c2c7058a) (w 0xa0c140802b0376 0x1c4c14e813a8ac3 0x46617e81188277 0x11ec16a85130b19)))) (q (q (q (w 0xd8e18d83628ac7 0x1b322b3c1970b21 0x1c1a2b4c5091226 0x2c2c3ac458184d6) (w 0x165e1028aa28b2b 0xf5226dc4db0f91 0xfc0838571049a 0x34c108898b0aa6)) (q (w 0x16340e6828f0526 0x1eda1eac5b30566 0x1f1c3d087bf01f2 0x7d429045998f26) (w 0x11b444e88930b32 0x28942b8874f071a 0x8440e984f7007e 0x14544c581cd051e))) (q (q (w 0x129c1b982b30b1a 0xf540a785b30fea 0x4ac08743d58ae6 0x73403f82930062) (w 0xf5423184770566 0x15b4159814f144e 0x1e1c29d87b0821f 0x295422587f68257)) (q (w 0x1bd20e6c0fb093a 0x14ee39283d58262 0x9a44e785e90b51 0xd14270459984ce) (w 0x5d425e459b867a 0x1a94291417582fe 0x2782180c2ff0602 0x11e455e45b38f82)))))))) (q (q (q (q (q (q (q (w 0x16de51a875e88f3 0x26f22dec1971005 0x1a2c26945cd8856 0x175632583668ba3) (w 0x176e55f818b0419 0x8e20d0c5f30341 0x18ba11cc5091296 0xea4533802b05be)) (q (w 0xd9c2cd82f7075e 0xd8c34e84ab091a 0x11b434988250636 0x18fa1b1c4670cce) (w 0x90411a459b83e6 0x1c822eec0d30483 0x1bd22f2c7bd055a 0x10bc39e803f0b36))) (q (q (w 0x1b443dd45e9807e 0x17c2f4874e8bdf 0xfc25845e980ba 0x10c622784308963) (w 0x1ba437680f90ddd 0x13602685e8889f 0xbe01781d709d9 0x1c320ebc59b085d)) (q (w 0xee639c83b910ca 0x1c4439f8b2310c9 0x98c2b6822c8b37 0x68c10181ea845b) (w 0x53410745e982ce 0x17c63468a4e841f 0x13ba2f9c2d70921 0x4e437a45fb94c6)))) (q (q (q (w 0x1eac1cf877c8c03 0x12e416d8796873f 0x1eec2b687cd0ae6 0xfc0f5815302d2) (w 0x7b403087870f86 0x5a63fe873d031a 0xd941bf81370f61 0x99c0a485ad0026)) (q (w 0x5ec038876315e6 0x7ac0a9825b04c2 0x1d8c0f680610f0e 0x11b4412842f0c1a) (w 0x1bd4027873c885f 0x5a421746098ffa 0x1cf401f86090366 0x64c3fe819b031a))) (q (q (w 0x1dd413e827f0f86 0x66e4e88ab882d3 0x6b42fd85491271 0x10be2d185be84ff) (w 0x29a22a4c84b164d 0xde431b45a38566 0x101c07d849d088a 0x122e23386730916)) (q (w 0x9be0f8826f00f1 0x108224ec03f0bbd 0x199c071849300ea 0xfc0eb40e388ce) (w 0x176c0e7858c83af 0x219a2dfc509157e 0x4622edc5db0c86 0xd4410d85df8ba6))))) (q (q (q (q (w 0xd4622d84670a22 0x17ee0bf82ff0d11 0x18ea249c03f0925 0x2342304cb391062) (w 0x4740ce46118d42 0x184e0a981b6833b 0x2afa2c8c03f0b21 0xb9c0e8419d833a)) (q (w 0x185634689e483a3 0x1a7230bc56b0f99 0x2bcc03c461b807e 0x2bcc10d4079807e) (w 0x111c307461d807e 0x24841604445888a 0x1d821f1c21707c6 0x1c3a223c70d0146))) (q (q (w 0x54012461f813a 0x561fe80d10d7e 0x492012c535144d 0x22742564623900e) (w 0xa8410a82828c4b 0xa862a187cc8507 0x150e0b480d90e49 0x21a4316c0030e79)) (q (w 0x4243d280f50e4a 0x18be01f80590016 0x93639e80d30499 0x1cf2318c03f01fe) (w 0x1cf231cc061024e 0xfc030863d8846 0x191e30682dc8c8b 0x7ac0f686a900fd)))) (q (q (q (w 0xfc02c805f0016 0x2b6c15a87248c9b 0x1ec43d280fb0006 0xffc20784130e8e) (w 0x2743cb870f01a2 0xfc03b8083015a 0x182c2dc863880ef 0x84403d807704c2)) (q (w 0x1cf40c2807f052a 0x18c40c3815300c2 0x1d8c02c805f0016 0x191203bc64d02be) (w 0x642b78797015a 0x1d8c03081cf0e7a 0xa544eb822502a2 0x298403b863100fe))) (q (q (w 0xa5c34681ea8033 0x1ee01f829300ef 0x1cca068c859024d 0x54c0688187815a) (w 0x14d402a873d00f6 0xa5410880cb0ec6 0x1f0c32487a480f7 0x4fc39240d1807e)) (q (w 0x14d40c3811a881f 0x16c06587630e7a 0x1ee14a807b1026 0x255c01f816700ed) (w 0x1de149800700f6 0x15e41b140cb94da 0x8441c6889d0a7a 0x1a4c255831b09c2)))))) (q (q (q (q (q (w 0xd8a0c3c03f08da 0x61c3e885870886 0x1e1c18d84e109ee 0x14f42a9846d0d26) (w 0x1ec3e687bb0956 0x84400c838d113a 0x22843d24413807e 0x2c04187c30826)) (q (w 0x1f42209c01900ee 0x123c22185850afe 0x13dc1b382db0f2e 0x28e44ef8a6f0626) (w 0x40432586c30826 0x643dd878708ce 0x1dc005807b0966 0x1de01f80cb052e))) (q (q (w 0x1f440c3884b0f85 0x32e3d280190f0e 0xad439280550c59 0xa4c25987a50196) (w 0x1dc03d87bb0f9a 0x57c2f840cb807e 0xfc1498297034e 0x181421f88de82bf)) (q (w 0x1d40be88c8830f 0x287c0dc81b30026 0x54439e84230972 0xd540b8805502a6) (w 0x1f442ab81870f92 0x150429e83a502be 0x19f444e86c30d26 0x12ac1c6810108da)))) (q (q (q (w 0xa5c0658a970f86 0x9c4eb829313f2 0x1f343dd821100ee 0xa5401f807b0966) (w 0x275c00e8292804f 0x12dc06487a4803b 0x18540134077804e 0x6b403dc293052e)) (q (w 0x73c1cb40c9807e 0x275c14a829302a2 0x54428680c9035a 0x1ec0d689d7003a) (w 0x21a203dc03f035a 0x1ec12680c980b6 0x229c10d407b807e 0x2c0648a3304ca))) (q (q (w 0x32e01f805500b6 0x94c1b9838115c5 0xfc3e187a501a2 0xa4404188a102bf) (w 0x1c920b8c18d0f0e 0xac42424187825e 0x4dc09781510f62 0x86c25a8af30036)) (q (w 0xfd41df87970aea 0x8043e4815f1142 0xa2408081b30ce2 0x68c0f28171052e) (w 0x1843c380c9031a 0x15402d800b00f6 0xfc065804f0dea 0x228404185f48037))))) (q (q (q (q (w 0x1f440998a728197 0x1f243d883f7003a 0x34434e838106fe 0x1f3406587a500ee) (w 0x1f0c00d8027137e 0x1ec03087870192 0x1bd402a805b0016 0x1d8a00dc03f009e)) (q (w 0xb1447c826504c6 0x7a431085b9007e 0xa540808467052e 0xef404187970522) (w 0x2408488a109ca 0xfc03d801b0e7a 0x12c022800a803b 0x16d44a08988808b))) (q (q (w 0x119c22188250b72 0xfc1bf80b508da 0x110c15682c680ab 0x1f4421e80eb0b3e) (w 0xcdc0068313063e 0x6340d5800b05de 0x15bc3dd80270956 0x1ec44c480d300e2)) (q (w 0x15431086c30b72 0x1f3408084670846 0x1cf43e182770ad6 0x1bd420f807b0f0e) (w 0xfc00d801d008a 0x34c085897a804f 0x1cf423385b91312 0x6c00e807b0f0e)))) (q (q (q (w 0x1d8a00ec03f004e 0x7421180ad0ada 0x6c39e80270f2e 0x4f430f401d807e) (w 0x1eec1e983a2804f 0x1f341d485710d3a 0x183c01387630ada 0x4c39280e70b3e)) (q (w 0x1ec41b389e91312 0xdfc1bb88250b72 0x119c21180e306f6 0x1e9418d80d108da) (w 0x6c39e803f0f86 0x9e00e807b0f0e 0x183c34e83c701f5 0x4c073859f088a))) (q (q (w 0x20942dc8367024a 0x119c211837906ea 0x6c39e80d108da 0x1f0c00e87a50636) (w 0x114037878700f6 0x11601f80270dea 0x119c2dc89e9081d 0xfc3d886f50f4a)) (q (w 0x1cf400e8027008a 0xfc31e401d8036 0x1d8c39e8797015a 0x6c2b5856d004f) (w 0x156056811a808b 0x98c13a827302a1 0x27c3b1870f044a 0x1c92030c097015a))))))) (q (q (q (q (q (q (w 0x1334046863701aa 0xe941e487c9010a 0x132c2a0853d0a66 0xdb426084bb04b2) (w 0x16402f800b05ae 0x1de04e870f012e 0xfc148829703b9 0xe2c1da8834810b)) (q (w 0xdc404287c90fd2 0x14c37a81e500ee 0x1d8c04e870f0c5e 0xe3444e867d0ae6) (w 0x119c2dc81010c42 0x138c1a084f70626 0x12ac177846d0d26 0x1e5c2b787bb0f9a))) (q (q (w 0x16402f800b00c2 0x7a400d873d0346 0x63403d87c3008a 0x14e01f801d0032) (w 0x11043d284250249 0x14c10880830a82 0xbbc44e85b90626 0x1eec255838d08ce)) (q (w 0x1843cb862f0ade 0x63400d873d0f86 0x2c00c81e90346 0x1f3400e805900be) (w 0x108c01f807b008a 0x6601f801b0e7a 0x24c200dc53f01f9 0x40427f83a70d86)))) (q (q (q (w 0xb0c395401d807e 0xfc0f340458e7e 0x1860e2850280a7 0x5ec10b82670ac1) (w 0x1ee43687cc80ef 0x1f32042c2230f99 0x14d425a408d9026 0x3262a787cc816b)) (q (w 0xb22065c54b0f99 0xfc16540d5807e 0x3ae29a822a81c7 0x1f3207dc03f02ad) (w 0x14d41e041018aba 0x55e01f85208217 0x10420afc03f0af5 0xfc2be4171807e))) (q (q (w 0x69e2a387cc8347 0x148a0d5c03f0589 0x1a3c3e641b3807e 0x79e29a88d483bb) (w 0x10b20f4c5350965 0x14d433f421b807e 0x89601f838c8447 0x1f32115c03f08d9)) (q (w 0xfc24d40418082 0x94e29a897c849b 0x1cda12cc03f13a1 0xfc4fd4273807e) (w 0xa4650787cc8513 0x12e20c4c5350311 0xfc26742b1807e 0xb1629a88668587))))) (q (q (q (q (w 0x13fa040c5350101 0xfc28c42c7807e 0xb2e01f852c8593 0x1552177c03f112d) (w 0xfc24a4337807e 0xdb601f858e86ab 0x12121c0c03f15c9 0xfc2c9438b807e)) (q (w 0xe5e29a898c871b 0x15921d1c03f0b39 0xfc2e743a98a6a 0x3b601f80ec877b) (w 0x10aa118c5350461 0xfc00043bf8a6a 0x28601f80a08003 0xe9a059c03f0165))) (q (q (w 0xd843e643a7807e 0xb4e29a82d286c3 0x1b1a1e0c03f0c7d 0x14d44bd43c7807e) (w 0x23e29a808e8793 0x19da049c5350125 0xfc20443f5807e 0x102601f8afe87ef)) (q (w 0xe0a00fc01f0f99 0xfc0014383807e 0xc5618a87cc8007 0x93a19cc03f0671) (w 0xfc250424f8a6a 0x104e29a84968823 0xb02211c53512d1 0xfc15142c1807e)))) (q (q (q (w 0x109629a85448547 0x1f320e6c03f0399 0xfc1af442b8ad2 0x103601f840c86bf) (w 0x1f321e1c03f0785 0xfc18042298452 0x10b623c87cc8603 0x159a137c03f04dd)) (q (w 0xfc1cf443f807e 0xd8e01f8362873f 0x176a233c03f0a15 0xfc218446d8a6a) (w 0xfc24544318a6a 0x66e01f819a88f3 0x17321a8c03f06a1 0xfc20544858a6a))) (q (q (w 0xfe01f83e28817 0x3f21f1c36f0e49 0x2cd43d8448b8402 0x125e135816c892b) (w 0x294224dc64704bd 0x12862c6858b0a26 0x12ce11584ab1531 0x854523823d0581)) (q (w 0x89225ac2dd0b76 0x60225cc90b0caa 0x5a414044bb8892 0xf141c082a682d3) (w 0x188439286f5069e 0x1cf2153c30913de 0xdbc3ba899f03ae 0x73c3a787250dea)))))) (q (q (q (q (q (w 0x7b41048203162a 0x133e237814b029e 0xc32272c7f90455 0x133e2fc8515099e) (w 0x73c27fc32907bd 0x133e28a84cf0b1a 0xa021cec39d1331 0x16ec3ba82170ffa)) (q (w 0x7a44cd823105ba 0x133c16282b3052e 0x16ec2a182808a07 0xacc14b82dd0746) (w 0x133c10b82c50572 0x133c16282b30eea 0x142c26184ee8a17 0x73c0e585030a56))) (q (q (w 0x133e28a84cf058a 0x92277c2b90589 0x1eea159c14f0566 0x1e5a281c7750b7a) (w 0x1e1c30b84cb14ae 0xb6610482d9073a 0xe0413385bd055d 0x102437a82ef03e6)) (q (w 0x18ac2ff867d05b2 0x1eec2b182dd044a 0x15dc4cd874f0f86 0x13bc21681130372) (w 0xca2157c2b90a2a 0x12f2157c2af09de 0x22b429484cb09ca 0x1bd454580a10f0e)))) (q (q (q (w 0x1ec25487bb0f62 0x2c54189874f1172 0x67456182090406 0x52c0a78251055e) (w 0x163423b8443085a 0x1ee28a82b909de 0x604050c4950e49 0x1a2c0b08aaa8297)) (q (w 0x9a42f385b10d6a 0x6043d8416184ce 0xb542c384710886 0x2d429e834b0aa6) (w 0xdcc112889d0952 0x2d445c8542816b 0x190c4628281061a 0xb1414b81cf0396))) (q (q (w 0x1ec28a8277042e 0x1e9205ac2dd0b76 0x2d43ba42af81be 0x1c9205ac5150566) (w 0x2d427f42af855e 0xbbe0f682cc8567 0xa9e30b82a70f2d 0xaca186c67102e1)) (q (w 0x127437a42b385de 0x19f43dd82d90697 0x236c4cd874f044a 0x16241f0808b106e) (w 0x145415982970b1a 0x36c31142d9816a 0x1c943d28a8b03c2 0x4dc39e8251057e))))) (q (q (q (q (w 0x266c3a782d90f82 0x133c41b808b11b6 0x16342c483e100f6 0x22e28a82b3052e) (w 0xcec22181b9054d 0x14bc10487b103da 0x16241f0847d06a6 0x1ec2c684cf0116)) (q (w 0x2d428a82b3052e 0x9a40f880e280f7 0x86414788cb052e 0x22e0c682110426) (w 0x99c13483af1195 0x1dd4045825b0a82 0x299c260819705be 0x183431584ab02b2))) (q (q (w 0x89444e867d05ba 0x96a045c22b0d26 0x1e9205ac25d02ba 0x12b2071c0a30972) (w 0x2b6c3d8415d8536 0x826108849e8373 0x46a10cc0010f61 0xa9e39e825d812e)) (q (w 0x26ac3a78a75066d 0x15c15342b380b2 0xa9c05f807d0016 0xa9e0a587b080fb) (w 0x1db43d681f70b79 0x1d6c3d586eb0f52 0xb6616e81810bfe 0x1c3c0718ad90eb5)))) (q (q (q (w 0x49408a803c81c7 0x8d42e385b900ce 0x13f427d86370b86 0x7dc18083cd02ae) (w 0x1c4217800e822b 0x49c09280690022 0x17842e480c703c2 0x5c408a86a70bfe)) (q (w 0x3e1cd81f707d6 0xa42fe85c700cd 0x7dc0cc85a10d5a 0x1dc0bb400f801e) (w 0x2902008c29f09ae 0xa6168846312d6 0x1692034c29d166d 0x25c03e812301a6))) (q (q (w 0x31e073812480fb 0xa3a08ac3990a5d 0x20e4075415582aa 0xb7e21a858c83ef) (w 0x7140fa81f112a1 0x1c09880648603 0x8cc2d8433b8012 0x86c0b6826f03de)) (q (w 0x8ce13584f508f2 0x27bc1ad844b01b9 0xc2431084da81bb 0x20ec54581e086a7) (w 0x2a6a1c0c1f50456 0x1f221cdc2410056 0x8e44a443818702 0xe76097838a8473))))))))) (q (q (q (q (q (q (q (q (w 0x28da0e0c2390381 0x124a11cc15114e2 0x17cc42243af815a 0x8ac41d860687c3) (w 0x9ac04e83fa87d7 0x17644178068813b 0x15c4076442f8912 0x3d45a344718f5a)) (q (w 0x1d3a07ac009000e 0xe2424d447983ae 0x77a1c4c7610e9e 0x17fc09283c504fa) (w 0x8d416e85b90c56 0xb9e173846a84fb 0x241f280310849 0xf965948227065e))) (q (q (w 0x1bd2235c0d90b21 0x1b8223ec2cd0402 0x1314173447988f2 0x11e2173c0590fc6) (w 0x11e63cb811b015a 0x11e439482b30e69 0xf941978009107a 0x17b4173804700b2)) (q (w 0xcdc39a42b380ae 0x11c23c872914ea 0x1643a7805705ce 0x212a173c5ed07ca) (w 0xb9c28d80cb8196 0x1f8c08582b3060e 0x118c230845f098a 0xcbc22080090bda)))) (q (q (q (w 0x17b43f184c50e8a 0x108c16c42b3865e 0x243f4837106e6 0x212c1d98033008e) (w 0x10f4221856f03d2 0x1d3c159832f03ba 0x11041fc83e500b2 0xe1c00741dd865e)) (q (w 0x15437087610ebe 0xb5c2488762801f 0x1e5c023800f0fd2 0x10f41eb83a503ba) (w 0x1d3c1f2832f0882 0x1543ad400f80b2 0x7743cb82b3001e 0x3e02b873d07ca))) (q (q (w 0x23e41b985d70619 0x32c007404787c2 0x240ee8441084a 0x2a007c031065e) (w 0x287a018c00f153a 0xf0416e405989ca 0x11629f80448197 0x17c002868513bd)) (q (w 0x1cac09d873083bb 0x844251847709f2 0x4ee16e85bb0bc2 0x162c23b84f90035) (w 0x98c13282470496 0x4ee16e85e10276 0x11427c8475023d 0x11613282470492))))) (q (q (q (q (w 0x1d9c3b78af70f91 0xb742f08b1d093e 0x84437a82350c96 0x1474017804504c6) (w 0x44402581510276 0x15cc3cb81e900b6 0x1451681a5031a 0xb742f083090c42)) (q (w 0x5c0b3805f0ae2 0x27c36c402f83ba 0x3f400d82010236 0x8b413282750772) (w 0xb742f0802f029a 0x15cc3cb805b0096 0x774003801702ce 0x1dbc3b481428037))) (q (q (w 0x166c26b876b0ece 0x8d431085e10cb2 0xbe3cb830905ba 0x9943ba820904c5) (w 0x13e439e402f805e 0x15cc58e802f027a 0x6c0e082dd0bc2 0x140f48a2d031a)) (q (w 0x15c402f805b02ce 0x6e113801703ba 0x1092017c9a10215 0x34c3848703010e) (w 0x178408d8125013e 0x1cf411a864b05ba 0x492022c007027a 0xd9c53b82db111e)))) (q (q (q (w 0x1cb431d8718810f 0xc4c043c0870ece 0x192c022810d084a 0x1c16e82350bc2) (w 0x15c42b9801b0f2e 0x11602d805f044e 0xe1410f815502a1 0x7a2085c1670bd2)) (q (w 0x43c13f81118ae2 0x83c113818502a2 0x7ac02580170216 0x47e0b38045035a) (w 0xbc231828b0751 0x98c0f4857304fe 0x42c107811f0ae2 0x1140d6822703d6))) (q (q (w 0x5c025805f0036 0x252200bc167000e 0xc7c4e1401b88c6 0xb1c12a8492808b) (w 0xab41a882cc8217 0x4ee0a982b0823f 0x50e16d85d50469 0x13420aac1af1601)) (q (w 0x354495823705fe 0x3563108671078a 0x6042f185df0599 0x59e06d89c713de) (w 0x61615b847b0941 0x3520d2c20b05d9 0x3560d98157038e 0x156c136823d0355)))))) (q (q (q (q (q (w 0x63c0ca88c8835b 0x7b429785f6831f 0xed434c83fc835f 0xde44db40bd817a) (w 0x18cc52c801d139a 0xdb414f84490976 0xc2431083ad0d8a 0x32e0fa80ca8367)) (q (w 0x71e2d386410649 0xd3c1f782f713a9 0xf420eec45708a6 0xd920f5c02b005a) (w 0x12a4110420987d2 0x87e48587a4841f 0x50a110c3210b3d 0xeec17c8125005a))) (q (q (w 0x1954412834306f2 0x27bc1ad80ab0bc2 0xe0c16e82250456 0x1f943cd422d85b6) (w 0x1de15f8076847b 0xf1210fc655043d 0xdf44ad415d82ba 0x1e1c1be8208848f)) (q (w 0x8d432587c90236 0x29c05582208413 0x1f0c1d582cb088a 0x1dd43d287e10e7a) (w 0x274a053c7970806 0x188400842218b5a 0x461d6882f0612 0x40445642498a2e)))) (q (q (q (w 0x45610381148203 0x92e3ba84290e79 0x83205ac5eb0169 0x290c4a78189029a) (w 0x62628482c5033a 0xae41e2847302a1 0x9560c48297056e 0x231213ac42d0ac5)) (q (w 0x9fe3b187d1053e 0x1e5c3b187df0ee9 0x15c411a85b90ade 0x103c37a428b8f4a) (w 0xdd422b81708567 0xae620383c2856f 0xb1e15b826d0b62 0xb5430883d913d9))) (q (q (w 0xb2e1df819d023a 0x119a16bc5f91291 0x1ec437a8151161a 0x165c10182d98f0e) (w 0xa2c1df85090fb6 0x80c13e874e8407 0xefc28487db03da 0xf2101c7750516)) (q (w 0x19c15b85c1037e 0x17143398a9b0502 0x189c31480e50fe6 0x5dc12585250c42) (w 0x85c1bf83f7053e 0x4843b186f50fa2 0x2a6c093403d8f0e 0x18642d485b900cf))))) (q (q (q (q (w 0x7f40fc807704ce 0x2a4510819e837f 0x3840df83fb1036 0x85c0fc824b01ca) (w 0x4843b186f50fa2 0x15c43ba8203007a 0x75c37a403d89be 0xf63d8803d033f)) (q (w 0x10ea0dfc59702a1 0xb5446883d90bba 0xefc2848acb0bf2 0x1f4426f80108407) (w 0xe6c2cc424b8ec6 0x5b424f82570bfe 0xa7c125835505ba 0x1e1c3b187d1042e))) (q (q (w 0x15c401e87750406 0xa640b6403d8516 0x16ec0a38077095a 0xeb40fa81fb03fe) (w 0x1f2410b841905ba 0x12dc2b881478ec6 0x15dc3ba803d09be 0x1f2412487d08407)) (q (w 0x137c2b8824b8ec6 0xca41018775007a 0x80e065874e807b 0x34c20e811704fd) (w 0x1c9423489b1086e 0x85c3cb80ad085e 0x1dd43b187b10ade 0xa2c19681d10ae2)))) (q (q (q (w 0x17e421b4117807a 0xe9402341d1883a 0x10bc39280f70882 0x110c2b78797015a) (w 0x80c02f800b0062 0x1d8c3d887c9042e 0x45c007832d0eea 0xca4145803d0ae2)) (q (w 0x11e2848222807b 0x67c1aa8141163d 0x1f4208bc7970f0e 0x119423187250c12) (w 0x133c4a481be833f 0x2741f880c2837f 0x1d3c0cf81bf0fa2 0x1d8c08b80ad042e))) (q (q (w 0xf42b787970eea 0x92a04ec5710516 0x12dc3ba81470aee 0xca426f8571013a) (w 0x1f8c26289b2813b 0x15c41d78762815b 0x1e5c056843d01a6 0xf404e832d0ade)) (q (w 0x85c034403d8516 0x1a63ba87630e4a 0x16e42b788f90f2d 0x15c43b1809d846a) (w 0xa7408583f4815b 0x30e184862101b2 0xc440d183450d6d 0xc24361829f0302))))))) (q (q (q (q (q (q (w 0x1adc15185b08217 0x2a405285ae822f 0x32c3e441478236 0x67e19c87248197) (w 0x1b3a0dfc39f0f35 0x1e1a101c79b1506 0x406987a50606 0x1e74116877a8447)) (q (w 0x16e409080a7081a 0x7043cb82350cce 0x1eaa053c0ad03d2 0x29c11e822d8406) (w 0x8d433385730f2e 0x29e05681e90382 0x1dd405385950481 0x16e43258086814f))) (q (q (w 0xc4c0568121046a 0x15cc3cb850909da 0x2a043c0ad03d2 0x2d141d080f70096) (w 0x234416883d909ba 0xefc043846f008e 0x7a4118850902aa 0xa74235404b815a)) (q (w 0x2d140698590810f 0x23442c683d9052e 0x21c38a846f008e 0x22e40c687750096) (w 0x29c05681e90a12 0x3de0cf87748097 0x167c3e184b5139d 0x10f418983670026)))) (q (q (q (w 0x34c07280e104fa 0x8d432583550482 0x12ac42084b2833f 0x67c3c0877f032e) (w 0xe41d28225113a 0x135414b82ee832f 0xb441ec81850b16 0xe4048857304a6)) (q (w 0x65c3a7409188de 0x1dd407b846f0122 0x2b405383bf0096 0x5ac15d404b8ec6) (w 0x1f6c1cc8435021a 0x142455f82cb033a 0x81c16c4091890a 0x23ac0908091040a))) (q (q (w 0x8c40aa804b00f6 0x7a428484ed0382 0x154c01f4091815a 0x1dd4048846f11a2) (w 0x7a445c81c1031a 0x1a201fc04b015a 0x24616e85bb04a2 0x29e3ba840d0f49)) (q (w 0xe41d285ef0a81 0x24201cc225113a 0x1dd410b803908de 0x12c01f80a7077e) (w 0xeac05c4039815a 0xc4c2b987970f4a 0x1d8c0f48821065a 0xb441b484dc807f))))) (q (q (q (q (w 0x110c1d2804707fa 0x48c2198421012e 0x1e5c30c85b90cce 0x6340748551050e) (w 0x14244de83131172 0x85c0f488211266 0xcb43ba803f0f4a 0xe405681e91042)) (q (w 0x7b423783e28073 0x266c0a8888d116a 0x6343fe84f7070a 0xfe3e183d109c2) (w 0x34c06c87d70879 0xc4c025c125008f 0x5b2048c2350b72 0x1a40b0846f019a))) (q (q (w 0xfc0c984f70ec6 0x234c04883d109c2 0xeb433e889d0b76 0x1f0c255822505ba) (w 0x147c2bb80ad0f76 0xe601c8775014e 0x2a40b68299082d 0x46c03b81fb03fe)) (q (w 0x1e5c2b987630832 0x1eec3c380cb048e 0x192c2dc87c90eea 0xfe16e85bb046a) (w 0x16e401f832d0095 0x137c3ba87b1046a 0x12e0538039015a 0x4ac2b982090f2d)))) (q (q (q (w 0x51c33640918072 0x30c022833f08ba 0x1d8c2558487079a 0x1f0c3e487870256) (w 0x1dd418486710f76 0xeb446985770122 0x107c05680390096 0x32c3a74045814e)) (q (w 0x24605680ed00be 0xe9421c83270dad 0x11bc29e85410aa6 0x1d8c03484ab042e) (w 0x89444e87bb0f86 0x2443ba82dd0b76 0x2b401c804b008a 0x6ca01cc7b1014e))) (q (q (w 0x1e943e8878701d2 0x11601c87b10eea 0x15cc0a98b110f2d 0x155c2b0404b84c6) (w 0x19f402582110a7a 0xb742dd8225113a 0x14dc030815e80d3 0x6341c240618ac2)) (q (w 0x8bc10a8151093e 0x28ec12e806900c2 0x147c26f81e903b2 0x1eec16e85bb0d86) (w 0xa7c3388787056e 0x188426b817b04ca 0xb02034c0890612 0x155c10a89cd0a9a)))))) (q (q (q (q (q (w 0x7bc06982c704e2 0x5ec034874f0482 0x1f443c384d70112 0xc2436186710c42) (w 0xe6c4e7406984a2 0x44133849f06aa 0x1d8c26b8089042e 0x1e1c18486210fa2)) (q (w 0x11401c877500d2 0x1163d880ad09be 0x1e9456d80e90039 0x110c018401d8fa2) (w 0x13b427b831100be 0xa7c00e8549065a 0x2b40f487750fa2 0x7602280390f62))) (q (q (w 0x1d8c01f805f01d9 0x1f2428b82490e9e 0xe405687750fa2 0x763d8801d09be) (w 0x138a018c0390fa1 0x77201fc1930a02 0x9c42d88797013e 0x14f40d182150ae6)) (q (w 0x26c093404584a2 0x9c42d482411542 0x89444e80450aae 0xfaa022c25102f6) (w 0x394070821513fe 0x1f0c3a7843f07ba 0xa7c022816c80bf 0x19c2d440458112)))) (q (q (q (w 0x1d8c13f826701ca 0x234c0bd803f008a 0x196433986c30b76 0xeb4044816d0b72) (w 0x8d418484ab05ba 0xc414f87bb0f86 0x2b401c801d0eea 0x60c3c3401d8f62)) (q (w 0x1c9423b84d9094e 0xc4c11a80870c96 0xb4c276818d137a 0xc60f485091172) (w 0x9e42718acd07a1 0x16c434d86b91556 0x89444e82990536 0x3a443887a48073))) (q (q (w 0xb0c1d2824101a6 0x64c0e284e2807f 0x266c3098ab6808b 0x1142d8805f0d16) (w 0xb340f6803f0476 0x12ac28f81750072 0x89433e87bb0f86 0x1163ba87d10062)) (q (w 0xe40be817300b1 0x17e255816d01fa 0x1f0c1d688d3008a 0x1eec00e851f0062) (w 0xc63e88775015a 0x1c3c3cb809f024d 0xdcc253813d0f5e 0x163427b850f02ae))))) (q (q (q (q (w 0xa7415f872508ee 0x103a022c775052e 0x504594870f0b96 0x80403b86f50ec6) (w 0x1dd402282cd057a 0x8d42dc83090d3e 0x11626f82dd0b76 0x11424583f50565)) (q (w 0x11618486210eea 0x1ae4555827b0249 0x16e414c829b0b62 0x19e112889d046a) (w 0x10c18980470f49 0x14e41e98241118e 0x1ae43878aab035a 0x8ec37a89b50282))) (q (q (w 0x19c166803f0402 0xc2431087d102ea 0x227433e82350cce 0x19a01fc4ab044a) (w 0xfc0b680fd03fe 0x234c02287c30956 0x1f4401887c9075a 0x7405687bb0eea)) (q (w 0x26c0cd81248063 0xf7c15d403f824e 0xa400d83b10fa6 0x1bd40fc803e8037) (w 0x1c9409e870f027e 0x22426b817b0672 0x16e418486210eea 0x7600e8031046a)))) (q (q (q (w 0x1d8a014c6c90855 0x74113403191f2 0x210c08e8290807f 0x704107881c8087) (w 0x11e08a874e808b 0x71a033c947081d 0x263c1b3833d005a 0x16e4018402d8156)) (q (w 0xfc30b8797046a 0x7240ce401d803a 0xc624188b91246 0xc2434f80d50599) (w 0x6ec2d681a0807f 0x2a405983370056 0x110c0c0402b814a 0x14244aa884480d3))) (q (q (w 0x1092043c41d03a2 0x24600481050666 0x25e49b83ed0e05 0x1c943e8845b0719) (w 0x27e06983c68137 0x1dd43e8824d0f49 0x16e02d874e814f 0x18a032c1d900c9)) (q (w 0x7640da406383b2 0x2e60ec820c8157 0x1d3a027c04f0e9d 0x76445440c383ca) (w 0x3560ec8962819b 0x8c206cc99b0e9d 0x7642a440e183b2 0xc60ec803081cb)))))))) (q (q (q (q (q (q (w 0x22fa074c1d901dd 0x7641b040ef83b2 0x4160ec899481ef 0xda086c1d9120d) (w 0x764228403783b2 0x4760ec84a4822b 0x11b2090c1d90b7d 0x643a7412383b2)) (q (w 0x49e0db874e8033 0xe220a3c1d90675 0x5c3a7415583b2 0x57e0ec8254802f) (w 0x1cf20b5c1d90311 0x7d419b4175803a 0x5d43e487bb0b56 0x80402786f48307))) (q (q (w 0x1334282418581fa 0xb3402981570536 0x6041e6818500ee 0x137c12883810256) (w 0x1ec43c3837d0f76 0x16ec184869f0f92 0x5d40c1877505ba 0x3842d5412b8aee)) (q (w 0x55e0ba812b03d2 0x157c06980c30595 0x6340ab81c10eea 0x7a409580e11172) (w 0xfd4100853a8187 0x4ae184862101fa 0x1c9414e813508f9 0x5d409587c1025e)))) (q (q (q (w 0xd92095c7c90eea 0x10402386f506fe 0x11e11a864b05b6 0xa841b9806911a1) (w 0x19f402381c1008a 0x1e1c16d8509044a 0x1e5c3d887bb0b56 0x4ac06181750c2e)) (q (w 0x11e40c877c808b 0xe3c16682970761 0x132c518881d03da 0x1eec112867d097a) (w 0x19f440c873280d3 0x2a2c0348787044a 0x12a406182510f76 0x11609580450062))) (q (q (w 0x1cca034c40b0fa1 0x1dd43e884df0022 0x4bc57440c3808a 0x1ec426f80110216) (w 0x1ec420084030fa2 0x55e28881868217 0x1a43e082670216 0x1dd43d881750186)) (q (w 0x1022034c0450fa2 0xc24310829f026a 0x1a418486210b66 0x1dd43d887d1053e) (w 0xba2022c175008a 0xd5c184862107ea 0x1cf43ba804504a2 0xd5c26b4045803a))))) (q (q (q (q (w 0xc24310825100d3 0x42e10086008187 0x39e45880e70645 0x2d2057c0af0f2d) (w 0x282414d829902e6 0xb74306816d01fa 0x1dc0ae40b5842e 0x4405a826904ce)) (q (w 0x89431085bb113a 0x4610b830905ba 0x1f0203bc0a30e1d 0x443ba415d826e) (w 0x4602284b709be 0x9a4133829b0c49 0xbc428b82bd044a 0x11425b84df0f92))) (q (q (w 0x5ce3ba82170022 0x9a413381ef0959 0x57c39283f5068e 0x188425b84df0aee) (w 0x85c112889d0612 0x15bc057818e8307 0x99c0ed826100e2 0x5dc26b849f03e2)) (q (w 0x1ec40c187d104fe 0xb74310860d0b76 0x9443ba82170612 0x2be0b98011008a) (w 0x1c9414e81390811 0x1cf403487d102be 0x2bc3ba83090c42 0x44022803d04a2)))) (q (q (q (w 0x4e4091401182e6 0xca4022403d8722 0x5a41d140118022 0x85c00882dd0b76) (w 0x1cf414e8186808b 0x2d405680450f82 0xf3c2ac4069896e 0x2be09a85b2815b)) (q (w 0xd3c2018401022d 0x12ac0b0805e816b 0x11414d87c30f76 0x19f400e85770a3e) (w 0x89444e83ad11a6 0x1a409580110eea 0x4bc387405f8eea 0x1eec3c382db0992))) (q (q (w 0xca411a86590f62 0x5d42d586170f2e 0x11642fd406980be 0x12fc0c0835b08aa) (w 0x4d437a815306fe 0x7b42d9816d024e 0xd1c14e86210cfa 0x1c94184822505b6)) (q (w 0x1a43d887bb0f0e 0x1ec28f80110eea 0x4ac30b87970652 0x17e02f81750b56) (w 0x4cc392815d07e9 0x5d418486210eea 0x7cc1ea405f80be 0x1c9414e80ae80d3)))))) (q (q (q (q (w 0x140c0f986f500d2 0x1ec43e1877502ea 0x17fc184862100be 0x14ea034c01105ba) (w 0x17c0ba88cd093a 0x2b3c13a40af8226 0x3f437a829703da 0xca2089c49d02da)) (q (w 0x2bc392829d008a 0x1a600e877500d2 0x17fc0ba823f0a05 0x1a402f87c305ba) (w 0xa7417440af8022 0x1a40ba801d008a 0x4f43e041178eea 0x5043e041138226))) (q (q (w 0x1c9414e83f50812 0x188405781170226 0x1a402f87750612 0x2574269405f8256) (w 0x11414f87d080d3 0x7602f801d0eea 0x97c15481f10609 0x18840d580fd04b6)) (q (w 0x11616e860d0612 0x1e5a02fc05f0fa1 0x68c22b8617016a 0x7e42f386b5015a) (w 0x9a409a81570dea 0x135c3d885b304ce 0x1f0c02f829f0112 0xc243618621003a)))) (q (q (q (w 0x460ba87750022 0x5d400880c300bd 0x763b180118eea 0x16ac0ba405f8ae6) (w 0x65403789fe815b 0x6f43ba87bb0016 0x4740f081df046e 0x14402b85f70962)) (q (w 0x5d416e85ff00ba 0x1a14018406f815a 0xb2408c80fa815f 0xd1c1fa844b01be) (w 0x8d433985d3053a 0x70c39283090c42 0x39205ac0010f4a 0x7405680b50d0a))) (q (w 0x1eca05ac1750eea 0x2be3758903015e 0xf437a89030fa1 0x14405a80af044e) (w 0x2b418486210eea 0x1be0ba801d00de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486484159240810315873),(1,6107160605),(7,14698537099),(8,1523767),(10,4381532852081048213366829793575056),(11,1058469619772219438),(12,1531950),(13,626470506330039866774273867932),(14,1523894),(15,1103502317779632242),(16,1378133375638200343),(17,65289410679054060817121415),(18,1139540460714754163),(19,14362787998),(20,9335137998014946549874),(21,262474420308425731350280232983),(22,454634856566628982002629350539288587198482),(23,594279228830492691171216851059),(24,9335137998015013797935),(27,8633923006042299793455),(28,7342539320412397334309219953238056),(29,856730678146176996341057290266),(30,626470506330017338876505251887),(31,4169423581152033759280),(32,1139540462795399282),(33,76473450479735144071774322),(34,309519466347278630025425158182),(35,7261657297508378042974403312410671),(37,886420685468344603951462367311),(38,1695879),(39,10671497262),(41,62129386946608),(42,5838921759),(44,517972787999858726),(45,10671415342),(47,1761466),(48,284378441922686214143768367949206506389699641397854248),(49,711647915223859247),(50,927820697337643055),(51,104580385084589264463347743),(52,4132543590057722085416),(55,1058472370162319494),(59,83568722632727),(60,12215058480),(61,139104395567159),(62,86446867058562759610523679),(63,103366643761299),(64,9335002864184515059827),(66,102816485367922),(67,1139543212648259791),(68,8389091376),(69,34760565381073157317124143),(70,842271545871089778),(71,6936818046562150465651),(72,8670956120620299018355),(73,76473450479738445626982515),(75,56829162284100301369451494536578220087),(77,12987642848257789526113),(78,15502598175),(79,698121170335785047),(80,123159933321309),(83,940939013525975979601892892701),(85,1053936882281431087),(86,13893058606),(88,100954604024655382099796042),(89,56628540203050),(92,797231703320035375),(94,534855084593329391959903723654),(98,981871590655615122),(99,157236269932555),(100,124808731189362),(101,16106512415),(102,833263249386504239),(103,12765664863547799822362),(104,128657490837583),(106,76473192009122788559372335),(107,1058466323049701515),(108,1139543212312338478),(110,8855419053355559485469),(112,76473450479738993033240623),(113,623989487689330232623090040919),(115,170158797699032443898833092262104473526299),(116,467997858884264295008499187759),(117,819754100241612915),(118,1080990366688133217),(119,8633918497493259206703),(122,1139513522344140947),(123,70729060223369592003510319),(124,111829881547431942942285874),(125,193520556802136),(126,458800),(128,9335156015710917484658),(130,797231153564221487),(133,123705729359921),(134,128654404575279),(135,1139534413333717165),(136,15235211379),(138,8634062628076712517679),(141,253974),(142,131951059501103),(143,68725986533402),(144,76473450479735695974989871),(145,76473450479729094610018351),(146,19193389082),(147,8633913992795328397358),(148,1008927827197239452),(150,100065759387671),(157,752164366870962246),(161,56630687948874),(163,927828944950026287),(164,222104838832168),(165,1008926173768196176),(170,72544035498868365467181078),(179,3579082731497176948765),(181,626470506330044350028774793263),(182,491576),(183,100953940049995807582715983),(184,193520556802128),(186,1523870),(188,108816532138533191454097478),(192,6510313552),(197,1139543212648169641),(206,1139543212648005808),(210,1085494517749325969),(211,16443138162),(213,21475328056),(215,1062963870932803631),(220,138553499271261),(223,70730425570698803507068954),(224,9335137998015014060238),(230,8043708243432174264408),(235,3154370577),(243,1103499570611110003),(244,15436898419),(245,58830448975883),(251,9335043393282626437235),(257,7018268385895135562577349572223002),(268,8486511200081974345862),(269,30790016974870),(270,34456636623030742931537938),(271,15533140358010034118678),(272,1918682085887265816582),(273,57493776311710574947534993040299794519),(274,420),(275,1499250),(276,9003069574291767058546),(277,424),(278,7018293146509753131294524483231770),(281,29319808788890782911373334),(282,428),(284,9334894775044209459368),(288,253978),(290,1139540460647653546),(295,71031291804385585078034547),(300,175925820301337),(311,3154452505),(312,2103172047373022330904),(313,32988570443818),(321,11585073224685896048666),(322,1058466873409265803),(324,247724370334785558),(328,9335038901779036323954),(336,16443531378),(338,1135020366264647741),(339,123159933321296),(343,119857236893723),(344,517972787932479526),(347,1585335794821357645),(348,123323420671523352381849625),(350,7583793199),(354,1139543209493766259),(355,871547570167794836699942813721),(357,76473450479735144071774323),(358,491568),(361,1139543211977056371),(363,9335137998014544150709),(366,432),(367,9335115471219240435867),(368,120960977617055),(369,166029410254865),(370,1585335794821455960),(373,8560329705973458714759),(376,7583760431),(384,4575283464424284102703),(388,413),(389,1548336),(391,7018293144695921571928420030791706),(394,846779545692455026),(396,8486322008206566809616),(398,175930249510941),(404,1892466),(411,56628540211247),(420,72846414743955678869184710),(421,9664135215),(422,1053963823470960778),(425,16106618927),(426,5301854230),(428,963870386419859479),(429,6510280784),(431,50031738830877),(433,4243233078744349106255),(437,69519064483545852848431127),(439,3959816221),(448,131956831862831),(453,106394770212927811797917783),(454,1585380328196546652),(457,126458199982195),(459,6936818044912748806259),(462,871585957584318149998381113431),(467,50583642456090),(470,416),(472,9335137998015282348220),(475,9298212941231439978587),(478,12987642854858214735969),(480,238047489024031),(482,21475328048),(483,517964540790104090),(484,579422134970316159343226077299),(485,130307833176253),(488,58830449360938),(495,1139543212312363181),(497,10469466160),(505,1558296054712582170),(506,175925820325917),(516,175931524612143),(520,8080367511959618904086),(521,7505070978810781986970028349177906),(522,436899747295887408),(525,9335137998014879834326),(529,6899902032168378056819),(530,8080637785666051260531),(531,8389001245),(536,70730646931578211273465906),(547,8855256894083166822423),(550,1824008982483238941),(551,7505070978810781671668024774901776),(568,1080987068153249904),(575,1058449279075737739),(582,12765628834750780792858),(583,990912328974688403),(587,4026982425),(590,3758481425),(593,1139531664017686696),(599,1080987069696835665),(601,517973337956999210),(611,702640715096104976),(619,175930249535544),(620,1085491220020134095),(622,1085497268005109960),(643,307042983687456023622700843014),(653,9298244509318241714380),(664,62128917250127),(688,6368939076971017257972522568499240),(704,981868287690743863),(705,8486186851289478258712),(721,1139543211641364653),(726,222652312666118),(727,224851335921670),(728,224853617901608),(730,1504255607157899281),(731,8634112154473641828406),(732,3514655),(733,3547451),(744,1837530227665338408),(754,1135033560404377661),(759,128658296430691),(762,986391134678106271),(763,131951059410991),(767,3547439),(774,3547447),(779,1761394),(781,481935743771099215),(782,12215058492),(789,3547457),(794,8634008574435555270803),(805,3514703),(812,3514711),(815,1058448728715944075),(819,3514715),(825,3514721),(828,3383655),(830,3449191),(834,1859767),(841,3481963),(871,12765664862997775466522),(911,1008892086827352125),(1020,3481959),(1040,1139543212648317130),(1042,3481935),(1043,3449143),(1051,139103322218696),(1053,3481903),(1055,113810124980358),(1057,1139539913039519898),(1076,102815008776326),(1080,1139534415481421978),(1081,3416411),(1094,1085497268004847784),(1098,1135030266030686301),(1102,3449203),(1114,139104060407989),(1116,1139543212648317098),(1120,986391685037965471),(1128,1139544862318485724),(1146,224858516987944),(1150,114363102478471),(1153,1441220604195102737),(1154,8486466158589753508040),(1172,34759974995184208725999622),(1196,1085496717980950733),(1202,132506990739537),(1223,1504258906229702735),(1231,986391685037899935),(1254,1711543788650594357),(1271,6510313560),(1273,1135011021960085660),(1279,31131758528153741401669642),(1288,1049465171377447046),(1289,1035947225669755014),(1293,12322888965331752706065),(1294,1085496717980688557),(1301,986399381686542483),(1302,8670951612624236003466),(1313,1139544862318485692),(1317,123159664853081),(1321,9298086833846011830353),(1322,7600761199081552486428),(1336,842273747646120104),(1341,1139513522210095258),(1349,126456051392551),(1350,1085481323140030609),(1354,1711436585126035516),(1361,9335137998015349260457),(1375,1139543212648169648),(1376,1085495068646301872),(1381,1085497268072161425),(1386,123323641973908741550309414),(1389,138553095626845),(1392,9298001285247925452954),(1401,12215058489),(1406,9664077871),(1409,8265136755452319170704),(1420,108203104088588605979025455),(1421,128655343083563),(1428,1499222),(1429,1058470170803527819),(1431,12323460982411637956695),(1433,842273747645841542),(1438,1360149213027319846),(1440,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c6c057c2e30de9 0xb742ff8051016b 0x174056806f02ea 0x1be00e857102ea) (w 0x1e1a056c29704e5 0x16c07640c380de 0x1ec40ba801d0ae2 0x101414d827080b7)) (q (w 0x14c0bf82370eea 0xdf417882bd0a62 0x17c3cb80110186 0xfa008c05b03ea) (w 0x1f2201fc37d03ea 0xf8a008c7b10022 0x1dd400881330216 0x5d2008c7c902ea))) (q (q (w 0x29c39240538272 0x7bc163405b8262 0xae202fc08909ae 0x13c0ba4089856e) (w 0x19c41de87b0809f 0x286c37a40c380de 0x8ac41287870f76 0x15cc3cb87b100de)) (q (w 0x17a027c04f003a 0x1e1c38787d104de 0x19cc09a805f8eea 0xc41848621046a) (w 0x37e03781e90022 0xc4c05889030de9 0xe340798443087a 0x1ec406f87750136)))) (q (q (q (w 0xc2432586730c42 0x7a40088031046a 0x26e0ba804f00de 0xe418b83010789) (w 0x12cc137825909ce 0x1c3c3e18b1b0956 0x15dc3ba87870f76 0xc2431080110a3e)) (q (w 0x4d4037822b0d26 0x8d4339813500be 0x2d403783090c42 0x26c16e85ff0f62) (w 0x16a01cc175009e 0xb742dd83090d86 0x38411187c280b7 0x1e5c0f4801100b6))) (q (q (w 0x1bc11a86670ae6 0x30a02dc01d0092 0xc240f480110062 0x16c05a87b100b6) (w 0xe416e85ff0f62 0x742b88175009e 0x5d201cc0530063 0x4ec093404f8266)) (q (w 0x4400d80d90f86 0xddc4c7401b8f76 0x84405d804b00c2 0x5c04885610016) (w 0x1e1c008851f09be 0x1dd418486c300de 0x1fe441282dd0b76 0x263a00bc7970456))))) (q (q (q (q (w 0x1f0c255817906f6 0x1a2c00d87d1002e 0x1eec2d8879705b6 0x7e4132826d0ae6) (w 0x20943fc81ed03fa 0x8ac1b7816d0ae2 0x1bd403787870a3e 0x1c9414e870f0072)) (q (w 0x4409b801d0266 0x5e3ba81750062 0x5c02781f307c5 0xc401c87750dea) (w 0x6e0278030802f 0x3441b1837b0899 0x5ec0e081490f86 0xdbc1fa80a70376))) (q (q (w 0x16ec333828306be 0xabc39286210d86 0x6c18482dd046a 0x1dd400881e90f76) (w 0x5c3d2806f0f0e 0x742b880390dea 0x192008c01d044e 0x9dc00840178272)) (q (w 0x7604280108037 0x42018c1a90021 0x23400840398362 0x13e08480108097) (w 0x42029c1070021 0x3c4008405b8206 0x18607f801080bf 0x42037c28f0021)))) (q (q (q (w 0xad400840858526 0x26e14a8010811b 0x42053c28d0021 0x18d400840b190d2) (w 0x1fe03f8010816b 0x42061c0d50021 0x6c01040d1933e 0x35653880108043)) (q (w 0x4206bc0d70021 0x29ec00840d99456 0x386074801081bf 0x42072cb410021) (w 0x3bc00840e995c2 0x3c607b801081df 0x42079cb2b0021 0xe5c008408f811e))) (q (q (w 0x3fe32f801081ef 0x42081c2450021 0x7c0084037806e 0x41e18a8010803f) (w 0x42084c1150021 0x11fc008410b849e 0x45624780108227 0x4208bc4230021)) (q (w 0x23040084119943a 0x43e0878010824f 0x42095c2290021 0x64008413b8b46) (w 0x4f62fa80108033 0x420a0cb330021 0x3d400841498472 0xae00d802a8023)))))) (q (q (q (q (q (w 0x11207ac01b0439 0x16dc2a0401b8036 0x116052807300ea 0x59a039c2970109) (w 0xa5c04687250896 0x374298871880eb 0x37622583c6814b 0x12320a9c1ed00f1)) (q (w 0x1de438d81578896 0x1c620aec7910f16 0x1ba206ec77b01ba 0x57e1bf8707026a) (w 0x1c0a00ec01d01bd 0xeda0b0c2a5092e 0x59e1e386cf0636 0x1e9c38e85810639))) (q (q (w 0x8d4333816102ce 0xf220b0c2dd0c56 0x1de20b4c425006a 0xfcc1d382f51252) (w 0x199c2218837019e 0x13c0054173846a 0x1424081815082eb 0x1e9444a80ce8207)) (q (w 0x5de09a838a819f 0x209c12d836b0435 0x2a2c59e4179844a 0x643e4822b1076) (w 0xac092417b831a 0x1cc1a9402b8236 0x96a039c17b0032 0x141a0bdc21304ce)))) (q (q (q (w 0x12cc1e8815b0682 0x5fe115883b03c6 0x6411a85b90055 0x1d8c39e87bb09be) (w 0x6642d78ad48057 0x2cc02280a902fa 0x89444e811b066e 0x8ac3fc8159097a)) (q (w 0x1eec28f85ef0f86 0xac3b1873d0032 0x644034402b80e6 0x11619b80b302fa) (w 0xbec0be85af0ba1 0xac402c81e10026 0x8ac41d81de8027 0xac069812480b3))) (q (q (w 0x162015c2350b72 0x634053819d03da 0x1a60f480191172 0x142441080a705bd) (w 0x1cf2039c1c11172 0x7d4022402b8056 0x18342ff817b03c2 0x19f458c82fb05ba)) (q (w 0x1160ac82b1044a 0x1d8c39e809d0055 0xaa04ec5710057 0x32c00c40a98ae6) (w 0x4a065c73d0167 0x12ac0f5817f03b6 0x46e16e85ff00e2 0x7c416388f50355))))) (q (q (q (q (w 0x50a044c08903de 0x1eec4108b290626 0x37a092c1e90fa2 0x9206ac15101aa) (w 0x7b406a814d015a 0x14240e082cb031a 0x4943c488b900e6 0x7a4065802b0232)) (q (w 0x46a039c019013a 0x1f0c3dd83c103de 0x147c16e824106aa 0x32c03987870032) (w 0xb6c0164073813a 0x137c20f8b2900e2 0x27340068220805b 0x15dc3d881b90002))) (q (q (w 0xc0638725027e 0xf0437a802d0f4a 0x8d432585b903ae 0x34c18486c30c56) (w 0xd5412087bb00e2 0xe3c3801905ba 0x180c29e802102d9 0x27fc2d685570552)) (q (w 0x7ac0f7801302b6 0x1f0c3dd85ef0782 0xb742ff8225113a 0x1e1c1aa824100e2) (w 0x6404e80730006 0x1cf4065851f0056 0x3c0a080ee8007 0xcc407940138032)))) (q (q (q (w 0x1e9417287d08043 0xbf4073402d8f62 0x6041d583c70802 0x1ec43d28adb005a) (w 0x542038c2350ce6 0xe540708905151a 0x2c031804f01b2 0x46400c832d00fa)) (q (w 0x1b3a027c021009a 0x1e5c3d2872501b6 0x2084189800b0022 0x7a42b9804d0042) (w 0x1f4403887968023 0xeac03386f480c7 0x1e5c3e887a503ae 0x13c333801100c6))) (q (q (w 0x7a42b982350b72 0xc1ae809d09be 0x4605980190056 0x4e00781750025) (w 0x1d410882c5006d 0x1eec3d887a501f2 0x89444e87c30f2e 0x1e9404f8000809f)) (q (w 0x13c3cb87b10372 0x314042404f809a 0xf2c23b810d00fe 0xb3c26c81d30a36) (w 0xbcc5098ac10a52 0x13c1c883491422 0x44054804d0026 0xac00c80b3013a))))))) (q (q (q (q (q (q (w 0x5aa001c73d0006 0x19400c4011811a 0x2140c680588027 0x2aa027c2970057) (w 0x3bc08b80eb029e 0xc085801280c7 0x1c602782cc80cf 0x1ce004813500c9)) (q (w 0xa5c3e481f50055 0x1bd2015c01906a6 0x1e43d88135070e 0x17c15387c903ea) (w 0xc00c802b00a6 0x12dc01f87868057 0xac00c87b101da 0x39201fc02b08e2))) (q (q (w 0x15c00c82bd052e 0x1f24001802b007e 0x17dc027811c807f 0xc00c803f0092) (w 0x4d4257814a807f 0x15cc3d880a51496 0xfc029805f0056 0x2c02687c90006)) (q (w 0xc01f805b00c2 0x45c019800a8057 0x13e1568a54807f 0x109c54a84f7035d) (w 0x6041b98a55055a 0x15e18486c3112a 0x4c43e8831d0e49 0x8d43398af3077a)))) (q (q (q (w 0x2f203ac2dd0c56 0x256424082d107b6 0x1f655f8075022a 0x5b4055829700fd) (w 0x1f4084807507be 0x1ac2b781e915e6 0x24032813100da 0x1c7c0b6407d80e6)) (q (w 0x22c3cd407f8f66 0x1fc55f81090f56 0x1f43be875b0f52 0x4c4036806b0ade) (w 0x1cc579800900ca 0xa5c041812680d7 0x18ac22181ab05c2 0x292c57982dd13de))) (q (q (w 0xfc039802b00d6 0x28203ec0190006 0x1f407189ef0022 0xac0358a4b0f2e) (w 0x64001803f00e6 0x4ec0d284a280fb 0x3bc00983730886 0x4241ad89ef01c6)) (q (w 0x292c3cb800900fa 0xfc039802b00d6 0xb8203ec0190006 0x1fe2218097074a) (w 0xac035807d0725 0x1ec400c8003007e 0x1ae0f98318807f 0x1642ff81e30ade))))) (q (q (q (q (w 0x63400c804905ba 0x1f60018007022e 0x82c56582d702a1 0xe840b282ea8107) (w 0x20c09180b90a4e 0xac00c82cb0726 0x13a4275832b0062 0x20e0038117084a)) (q (w 0x4bc52580770821 0x8d4339838b0ec6 0x1f404187970092 0x78a041c03f0006) (w 0x1242b7805900d6 0x17fc0038117031a 0x25940a5406b85ba 0x70428480110986))) (q (q (w 0x38a008c02b0032 0xe72045c7971496 0x22e3cb808b026a 0x22c0e0801103d1) (w 0x20c11a867300d6 0xfc01580030032 0x1c002801900c6 0x15cc01fc7b1007e)) (q (w 0x3a4036818a80d7 0x3840e5814502a2 0x2ec0a38073027a 0x64005814101ca) (w 0x1bb40a186e480db 0x16d43c340738dce 0x8d4325857100e6 0x1c02484250626)))) (q (q (q (w 0xc035809100da 0x2035c03f0056 0x6035803f0ae2 0xef4036c6850381) (w 0x402482350ce6 0xfc015800300d6 0x15cc0b440018f62 0x401f80190212)) (q (w 0x1ce2b8821880d7 0x1bb437480f90dcd 0x227420987c306fe 0x104c0b787b1044a) (w 0x8d4112864b113a 0x12407782110ae6 0x642b88073000a 0x2bf416640738006))) (q (q (w 0x403580728107 0x14437a4001807e 0xc00c807103e6 0x2bcc1a540018002) (w 0x1ae0198116807f 0x294a038c1f3089d 0x1d409a8083009e 0x1a444a87b102e2)) (q (w 0x6411a86730ade 0xac000805300be 0x443d8404f8006 0x46001800100a6) (w 0x33a039c3c70f49 0x199c02f80d30022 0x14c0278797046a 0x1c72008c0030002)))))) (q (q (q (q (q (w 0x1e6c3d3808b823e 0x440348895078e 0x34c015804f0f2e 0xc000805300be) (w 0x292c03b821e8023 0x1ca027c797044a 0xa5c01b81f70886 0x1ec02781350812)) (q (w 0x1e5c18782dd0c56 0x1ec2027c2350cce 0xc3c027816102ee 0x199c339856f0f2e) (w 0x17c0698019046a 0xac000805300c2 0x1d7a034c0110006 0x1d5438a875902ae))) (q (q (w 0x2a2c12d40738eb6 0x5b414b80370422 0x1de16e860d15e6 0x2040a682430029) (w 0xffc01b80f7011e 0x4d420481cd052e 0xb74315805f00ee 0x16c05580c100a6)) (q (w 0x1eac02287a8802b 0x1cc058807b002a 0x14c02f82350cce 0x4d403a401581a6) (w 0x225401d81bf00ae 0x17c11a8667002a 0x22a00ac0d300a6 0x13c44a803b02ce)))) (q (q (q (w 0x543cb822d01ba 0x4403482350cce 0x17c069802b0032 0xc000805300c2) (w 0x1f4409a80568023 0x1ec44f785731496 0xac00c806d112a 0xc000805300be)) (q (w 0x15cc00840158022 0x374202815e8023 0x5c407d815d078e 0x8d43398667037e) (w 0x126402481cc8057 0x80c3c6403b8296 0x2c4015803b0f56 0x5400882350cce))) (q (q (w 0x4029805f01a6 0x2c400040118006 0x44001805d0006 0x4608481688003) (w 0x19a00ac06b00c5 0xae00080030272 0x4e400040458ae6 0x4e00980498006)) (q (w 0x11600180450122 0x17dc005830b0225 0x13e001801900da 0x27cc0ea803509e1) (w 0x2c01c80ff0226 0xd60248003009e 0x12401a800900c9 0x4cc00c80450056))))) (q (q (q (q (w 0x62015c0010006 0xc0008139007e 0x860888020806b 0x3a401e85f700b1) (w 0x4cc05d818d01c2 0x504072800b0136 0xac09c80350042 0x8600080030032)) (q (w 0x1bda00ac019002a 0xae24e816d098e 0x24009403d95e6 0x1c41664013802a) (w 0x26c14b8211002b 0x443cb8033010a 0x64112889d0ae2 0xce00180010272))) (q (q (w 0xfe3928afd084d 0xcc00540458fa2 0x4e01080130ae6 0x640098009002d) (w 0x1e2004c0010006 0x4cc01540138bee 0xc41f8008802f 0x840048035016a)) (q (w 0x8603e80098006 0x22d40a881531545 0x4c28480930726 0x1c08b80310042) (w 0xc00080090272 0x64099803d0032 0x17400180010272 0x5a010c0090006)))) (q (q (q (w 0x8403140178272 0x2400380050032 0x79c468802e8043 0x28b2015c87108c6) (w 0x1b42fb8059031a 0x142b980450056 0x4cc02e8139000e 0xc00080090042)) (q (w 0xa5c00a40078032 0x2ac1088571010a 0x89444e810f0186 0x15cc0088797008a) (w 0x8402e8133000e 0x6400480050272 0xc09b80010006 0xc05880078002))) (q (q (w 0x9405384f08013 0x14240498335116a 0x16c00c801305a6 0x124001800700a6) (w 0x2cbc3e440118002 0x8d432585730f2e 0x14c008857100da 0x1140248003000e)) (q (w 0x1c02f80190092 0x110c0fb40118006 0xa5c246807b006e 0x1bbc37286e90dc2) (w 0x199c009849d02da 0x1840698af3046a 0x12400c801100a6 0x1e92009c003000e)))))))) (q (q (q (q (q (w 0x10c42a9858b02e6 0x99414b82630422 0x1bd40f9849d078a 0xb7431585730f2e) (w 0x2fc0a481630ae2 0x43c0558009001a 0x16c06980010026 0x12400c801100a6)) (q (w 0x112006c003000e 0x64024800d00be 0x409b8003000e 0x13400440018006) (w 0xe11380018002 0xca2003c0010c2d 0x2243b240098002 0x1d52006c75b0dfe))) (q (q (w 0x1e5c1ac835500aa 0x26412f4011800e 0x1cd40bc815901ea 0x125c30681ef0012) (w 0x416e826f01fa 0x1ca437d826b0032 0x4600082270022 0xe02009c2330f41)) (q (w 0x5600c80010652 0x111c00980530821 0x1e0c3b087ad0e1a 0x1c3cb8a4b05e2) (w 0x4e008801915e6 0x1c2415581590035 0x110c20a87b08037 0x7b452188d1052e)))) (q (q (q (w 0x292c0008043003e 0x440298013000e 0x3ec02387ba8043 0x188431486790ce6) (w 0x234414b84430356 0x70425482a11486 0x9652580010032 0x1e5c3d8807f01f5)) (q (w 0x196418486711496 0x440038009046a 0x1d5400680fc8057 0x188457980210056) (w 0x3600c83090ce2 0x8618486710059 0x292c3cb8af3004a 0x3400980070012))) (q (q (w 0xac3b1400d8ec6 0x844096821a804b 0x1ec0b68297006e 0x943b180210032) (w 0x1c3cb8a4b001a 0x552006c01315e6 0x4e00c82f1088e 0x40c44681390209)) (q (w 0x64284802900f6 0x5642f240218002 0x5b4306825f0266 0x9600c80a305ba) (w 0x94388801b0c39 0x1c3cb80130042 0x3400080190652 0x4e3b1801115e6))))) (q (q (q (q (w 0x86c12d80a30b05 0x6403d80370422 0xa5c3b182dd0c1a 0x4c003879702da) (w 0x54000832915e6 0x345798019002e 0x9a001c0030022 0x360008227000e)) (q (w 0x2a2c37a81f30511 0x14438787970146 0x2400680190c2e 0x1d8c0018001044e) (w 0x982001c001044e 0x4611288271516 0x3e007805d01e1 0x4e00681350005))) (q (q (w 0x400c8053001d 0x3242c284f2801f 0x35c19982850072 0xa00bc0ff0226) (w 0x2dc011401b825e 0x2540e780cd0016 0x7414885890256 0x5c00f80410086)) (q (w 0x400c80531086 0x1424006801b0006 0x4a458184dc8017 0x2c0e082a111a2) (w 0x6c00385090836 0xfa005c00d0002 0xc00587d1025e 0x640098015001a)))) (q (q (q (w 0x20ec057400b8012 0x186a00bc0190456 0x7343d2803b07ce 0x12c00887b10f86) (w 0x34c02d821100e6 0x634068808500de 0x18ac2048297002e 0x1e1c1d682dd10e6)) (q (w 0x400d80070f2e 0x2c00c8013001a 0x40409040078012 0x2e000801911a2) (w 0x4a41d882970105 0x4c00c80870016 0x5400380090036 0xd342c54009801a))) (q (q (w 0x41c0d3800511fa 0x1ec1b9810d006e 0x6400087630296 0x18ac20482970f62) (w 0x6c004800f05ba 0x1c009800d0032 0xab43e84005802a 0x18ac204801b0e4a)) (w 0x3400c800505ba 0x3400181370026 0x1044e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h59 h60 h61 h71 h80 h95 h96 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1202 32),Z2224,Z3559⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),Z2381,Z3791⟩,⟨Z657,(R u34 Z1814 34),Z2762,Z3924⟩,⟨(R u18 Z986 18),Z2021,Z3220,Z4109⟩⟩,⟨⟨(R Z165 u2 2),Z1267,Z2283,Z3614⟩,⟨Z520,Z1506,(R u80 Z2474 80),Z3829⟩,⟨Z724,Z1872,(R Z2883 u55 55),Z3955⟩,⟨(R Z1048 u17 17),Z2059,Z3318,Z4129⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z556,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u80 Z821 80),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),Z3372,Z4159⟩⟩,⟨⟨(R u71 Z346 71),(R (R Z1367 u31 31) u59 59),Z2357,Z3735⟩,⟨Z630,Z1766,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z950,(R (R Z1981 u7 7) u55 55),Z3010,Z4046⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 Z2160 98),Z3467,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1224,Z2241,Z3577⟩,⟨Z460,Z1478,(R u63 Z2392 63),Z3799⟩,⟨Z663,(R u98 Z1829 98),Z2781,Z3934⟩,⟨(R u82 Z1007 82),Z2039,(R (R Z3225 u125 125) u128 128),Z4113⟩⟩,⟨⟨(R u1 Z199 1),Z1280,(R Z2299 u61 61),Z3618⟩,⟨Z529,(R u32 Z1513 32),Z2488,Z3833⟩,⟨(R u80 Z751 80),Z1881,(R (R Z2906 u119 119) u128 128),Z3964⟩,⟨Z1058,Z2070,Z3323,Z4135⟩⟩,⟨⟨(R u71 Z331 71),(R u82 Z1328 82),Z2332,Z3684⟩,⟨Z575,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z2643 u119 119),Z3879⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z2948,Z4025⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3399,(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u32 Z1399 32),Z2362,Z3741⟩,⟨Z634,Z1779,Z2736,Z3908⟩,⟨Z961,Z1985,(R u127 (R u123 Z3055 123) 127),Z4054⟩,⟨(R u71 Z1167 71),Z2179,Z3493,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2254,Z3589⟩,⟨(R Z506 u66 66),(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3805⟩,⟨Z670,(R u98 Z1841 98),Z2788,Z3939⟩,⟨Z1027,Z2045,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u18 Z1290 18),Z2307,Z3633⟩,⟨Z534,Z1533,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3840⟩,⟨(R u80 Z805 80),Z1894,(R (R Z2910 u119 119) u128 128),Z3971⟩,⟨Z1069,(R Z2086 u33 33),Z3328,(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z335 71),Z1341,Z2339,Z3716⟩,⟨Z615,(R u98 Z1736 98),(R (R Z2671 u50 50) u60 60),Z3883⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),(R Z2963 u125 125),Z4033⟩,⟨(R u82 Z1114 82),(R u34 Z2132 34),Z3445,(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1418 u60 60),Z2367,Z3758⟩,⟨Z647,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),Z4060⟩,⟨(R u32 Z1187 32),(R Z2196 u59 59),Z3521,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1251,Z2267,Z3595⟩,⟨Z515,(R u32 Z1501 32),Z2446,Z3813⟩,⟨(R Z695 u16 16),Z1862,(R Z2802 u114 114),Z3949⟩,⟨Z1039,Z2053,(R u63 Z3272 63),Z4123⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z545,Z1546,Z2610,Z3849⟩,⟨(R u80 Z812 80),(R Z1903 u97 97),Z2922,Z3977⟩,⟨Z1076,Z2097,Z3337,Z4155⟩⟩,⟨⟨(R u71 Z342 71),Z1355,Z2344,Z3722⟩,⟨Z621,Z1751,Z2683,Z3895⟩,⟨Z935,(R u98 Z1950 98),(R (R Z2989 u50 50) u60 60),Z4040⟩,⟨Z1129,(R u98 Z2151 98),Z3462,Z1129⟩⟩,⟨⟨(R u65 Z441 65),Z1452,Z2374,Z3784⟩,⟨Z652,(R u34 Z1801 34),Z2755,Z3918⟩,⟨(R u18 Z974 18),Z2016,Z3194,Z4103⟩,⟨(R u32 Z1196 32),(R u123 Z2210 123),Z3539,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,Z2228,Z3560⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2385 63),Z3792⟩,⟨Z658,(R u98 Z1826 98),(R Z2776 u50 50),Z3928⟩,⟨(R u82 Z997 82),Z2025,Z3222,Z4110⟩⟩,⟨⟨Z176,Z1268,Z2287,Z3615⟩,⟨Z522,Z1509,(R u80 Z2476 80),Z3830⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1875 u33 33),(R Z2884 u55 55),Z3956⟩,⟨Z1051,Z2060,Z3319,Z4130⟩⟩,⟨⟨(R u71 Z328 71),(R u82 Z1322 82),Z2329,Z3680⟩,⟨Z565,(R u32 (R Z1628 u31 31) 32),(R u123 Z2622 123),Z3873⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z1916 34),(R u123 Z2940 123),Z4022⟩,⟨(R u18 Z1088 18),(R Z2115 u97 97),Z3380,(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z347 71),(R Z1388 u95 95),Z2358,Z3737⟩,⟨Z631,(R Z1768 u33 33),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z951,(R (R Z1982 u7 7) u55 55),(R (R Z3013 u114 114) u124 124),(R (R Z4048 u60 60) u124 124)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2166,Z3488,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1227,(R Z2249 u60 60),Z3578⟩,⟨Z472,Z1479,(R u63 Z2394 63),Z3800⟩,⟨Z664,(R u98 Z1836 98),Z2782,Z3935⟩,⟨(R u82 Z1009 82),Z2040,(R (R Z3226 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),(R Z2300 u61 61),Z3619⟩,⟨Z530,(R u32 Z1515 32),Z2499,Z3835⟩,⟨(R u80 (R u71 Z752 71) 80),Z1886,(R (R Z2907 u119 119) u128 128),Z3965⟩,⟨Z1063,Z2076,Z3324,Z4136⟩⟩,⟨⟨(R u71 Z332 71),(R u82 Z1329 82),Z2333,Z3686⟩,⟨(R Z588 u16 16),(R u32 (R Z1632 u16 16) 32),Z2647,Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R u123 Z2952 123),Z4028⟩,⟨(R u82 Z1107 82),(R u34 Z2126 34),Z3427,Z4164⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),(R u32 Z1400 32),Z2363,Z3745⟩,⟨Z643,Z1782,Z2745,Z3909⟩,⟨(R Z964 u81 81),(R u71 Z1988 71),(R u127 (R u123 Z3056 123) 127),Z4055⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),Z3495,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1239,Z2256,Z3591⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),(R u63 Z2401 63),Z3806⟩,⟨Z671,Z1852,Z2793,Z3940⟩,⟨Z1032,Z2046,(R u63 Z3266 63),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u18 Z1293 18),Z2309,Z3635⟩,⟨Z541,Z1535,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3841⟩,⟨(R u80 Z807 80),Z1898,(R Z2911 u128 128),Z3972⟩,⟨(R Z1070 u81 81),Z2091,Z3331,Z4140⟩⟩,⟨⟨(R u71 Z336 71),Z1343,Z2341,Z3718⟩,⟨Z618,(R u98 Z1739 98),(R (R Z2673 u50 50) u60 60),Z3884⟩,⟨Z917,(R u98 Z1942 98),Z2965,Z4034⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3456,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1423,Z2369,Z3762⟩,⟨Z648,(R Z1796 u97 97),(R Z2751 u125 125),Z3915⟩,⟨(R u18 Z971 18),Z2011,(R u127 (R u123 Z3063 123) 127),Z4061⟩,⟨(R u32 Z1190 32),Z2198,Z3524,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1256 u17 17),(R Z2270 u124 124),Z3596⟩,⟨Z517,(R u32 Z1502 32),(R Z2458 u16 16),Z3817⟩,⟨(R u80 Z700 80),Z1866,(R Z2804 u114 114),Z3950⟩,⟨Z1043,Z2054,(R u63 (R u32 Z3273 32) 63),Z4124⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z550,(R Z1547 u96 96),(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨(R u80 Z814 80),Z1905,(R (R Z2933 u59 59) u61 61),Z3978⟩,⟨(R u18 Z1077 18),Z2102,Z3339,(R (R Z4156 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z1363 u31 31) u59 59),Z2345,Z3724⟩,⟨Z622,Z1763,Z2692,Z3896⟩,⟨Z936,Z1955,(R (R Z2991 u50 50) u60 60),Z4041⟩,⟨Z1130,(R u98 Z2154 98),Z3463,Z1130⟩⟩,⟨⟨(R u65 Z446 65),Z1453,Z2375,Z3786⟩,⟨Z653,(R u34 Z1802 34),Z2756,Z3919⟩,⟨(R u18 Z981 18),Z2018,(R Z3199 u61 61),Z4104⟩,⟨(R u32 Z1197 32),(R u123 Z2212 123),Z3540,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2230,Z3572⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3793⟩,⟨Z659,(R u98 Z1827 98),(R Z2778 u50 50),Z3929⟩,⟨(R u82 Z998 82),Z2028,Z3223,Z4111⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2294,Z3616⟩,⟨Z524,Z1510,(R u80 Z2479 80),Z3831⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R Z1877 u33 33),Z2897,(R (R Z3959 u60 60) u124 124)⟩,⟨Z1053,Z2064,Z3320,(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R u82 Z1323 82),Z2330,Z3682⟩,⟨Z568,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u123 Z2634 123),Z3874⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1917 34),(R u123 Z2941 123),Z4023⟩,⟨(R u18 Z1089 18),Z2117,Z3395,Z4161⟩⟩,⟨⟨(R u71 Z349 71),Z1394,Z2359,Z3738⟩,⟨Z632,Z1777,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨Z953,(R (R Z1983 u7 7) u55 55),(R (R Z3015 u114 114) u124 124),Z4049⟩,⟨(R u71 Z1158 71),Z2170,Z3489,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z88,(R Z1229 u96 96),Z2250,Z3579⟩,⟨Z486,Z1481,(R u63 Z2396 63),Z3801⟩,⟨Z665,(R u98 Z1837 98),Z2783,Z3936⟩,⟨Z1023,Z2042,(R (R Z3227 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u81 81),(R Z2301 u61 61),Z3620⟩,⟨Z531,(R u32 Z1516 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨(R u80 (R u71 Z755 71) 80),Z1892,(R Z2908 u119 119),Z3969⟩,⟨Z1064,Z2080,Z3325,Z4137⟩⟩,⟨⟨(R u71 Z333 71),(R u82 Z1331 82),Z2336,Z3688⟩,⟨(R Z590 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2653,Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R u123 Z2953 123),Z4030⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3432,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u80 (R u71 Z388 71) 80),(R u32 Z1406 32),Z2364,Z3749⟩,⟨Z645,Z1790,(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R Z966 u81 81),(R u71 Z1991 71),(R u127 (R u123 Z3057 123) 127),Z4056⟩,⟨Z1182,(R Z2193 u59 59),Z3496,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1242,Z2258,Z3593⟩,⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),(R u63 Z2402 63),Z3808⟩,⟨Z680,Z1854,Z2794,Z3944⟩,⟨Z1037,Z2047,(R u63 Z3267 63),Z4121⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u18 Z1297 18),Z2311,Z3639⟩,⟨Z542,Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3847⟩,⟨(R u80 Z808 80),(R Z1900 u97 97),Z2912,Z3975⟩,⟨(R Z1072 u81 81),Z2094,Z3333,Z4153⟩⟩,⟨⟨(R u71 Z340 71),Z1344,Z2342,Z3719⟩,⟨Z619,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z3885⟩,⟨Z924,(R u98 Z1943 98),Z2971,Z4038⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3458,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1428,Z2370,Z3763⟩,⟨Z650,Z1799,(R (R Z2752 u119 119) u125 125),(R (R Z3916 u60 60) u124 124)⟩,⟨(R u18 Z972 18),Z2013,(R (R u123 Z3068 123) u124 124),(R (R Z4063 u60 60) u124 124)⟩,⟨(R u32 Z1191 32),(R u123 Z2199 123),Z3536,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨Z146,(R Z1260 u17 17),(R Z2273 u124 124),Z3602⟩,⟨Z518,(R u32 Z1503 32),(R Z2459 u16 16),Z3823⟩,⟨(R u80 Z713 80),Z1867,(R Z2805 u114 114),Z3951⟩,⟨(R Z1044 u17 17),Z2056,(R u63 (R u32 Z3274 32) 63),Z4127⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3647⟩,⟨Z551,(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u80 Z816 80),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),(R (R Z3979 u60 60) u124 124)⟩,⟨(R u18 Z1081 18),Z2103,Z3341,Z4157⟩⟩,⟨⟨(R u71 Z344 71),(R (R Z1364 u31 31) u59 59),Z2354,Z3726⟩,⟨Z626,Z1764,(R (R Z2697 u114 114) u124 124),Z3897⟩,⟨(R Z940 u17 17),Z1958,Z2997,Z4044⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3464,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z1455,Z2377,Z3787⟩,⟨Z654,(R u34 Z1810 34),Z2757,Z3922⟩,⟨(R u18 Z983 18),Z2019,(R Z3200 u61 61),Z4105⟩,⟨(R u32 Z1199 32),(R Z2218 u111 111),Z3542,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1218,Z2236,Z3575⟩,⟨Z459,(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3794⟩,⟨Z660,(R u98 Z1828 98),(R Z2779 u50 50),Z3930⟩,⟨(R u82 Z999 82),Z2031,(R (R Z3224 u125 125) u128 128),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨Z194,Z1274,(R Z2297 u61 61),Z3617⟩,⟨Z525,(R u32 Z1512 32),(R (R Z2482 u111 111) u128 128),Z3832⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1880,Z2904,Z3960⟩,⟨Z1057,Z2067,Z3321,Z4132⟩⟩,⟨⟨(R u71 Z330 71),(R u82 Z1325 82),Z2331,Z3683⟩,⟨Z574,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u123 Z2635 123),Z3875⟩,⟨(R u18 Z890 18),(R u34 Z1918 34),(R u123 Z2942 123),Z4024⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3397,Z4162⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u32 Z1395 32),Z2361,Z3739⟩,⟨Z633,Z1778,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨Z960,(R (R Z1984 u7 7) u55 55),(R (R Z3017 u114 114) u124 124),Z4053⟩,⟨(R u71 Z1161 71),Z2174,Z3491,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1234 u96 96),Z2253,Z3582⟩,⟨Z488,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3803⟩,⟨Z666,(R u98 Z1839 98),Z2787,(R (R Z3938 u60 60) u124 124)⟩,⟨Z1025,Z2043,(R u63 Z3235 63),Z4118⟩⟩,⟨⟨(R u65 Z227 65),Z1288,(R Z2302 u61 61),Z3632⟩,⟨Z532,Z1525,Z2525,Z3839⟩,⟨(R u80 Z804 80),Z1893,(R (R Z2909 u119 119) u128 128),Z3970⟩,⟨Z1065,Z2083,Z3327,Z4138⟩⟩,⟨⟨(R u71 Z334 71),(R u82 Z1332 82),Z2338,Z3706⟩,⟨(R Z591 u16 16),(R u98 Z1735 98),Z2654,Z3882⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z2958,(R (R Z4032 u60 60) u124 124)⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3434,Z4166⟩⟩,⟨⟨Z406,(R u32 Z1411 32),Z2365,Z3756⟩,⟨Z646,(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R Z967 u81 81),(R u71 Z1997 71),(R u127 (R u123 Z3061 123) 127),Z4059⟩,⟨(R u32 Z1184 32),(R Z2195 u59 59),Z3498,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1248,Z2262,Z3594⟩,⟨Z512,Z1500,Z2435,Z3810⟩,⟨(R Z694 u16 16),Z1855,Z2799,Z3945⟩,⟨Z1038,Z2051,(R u63 (R u32 Z3268 32) 63),(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2320,Z3641⟩,⟨Z543,Z1545,Z2594,Z3848⟩,⟨(R u80 Z810 80),(R Z1901 u97 97),Z2921,Z3976⟩,⟨(R Z1074 u81 81),Z2096,Z3335,Z4154⟩⟩,⟨⟨(R u71 Z341 71),Z1349,Z2343,Z3721⟩,⟨Z620,Z1746,Z2680,Z3886⟩,⟨Z926,(R u98 Z1948 98),Z2972,Z4039⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3460,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1447,Z2371,Z3765⟩,⟨Z651,(R u34 Z1800 34),Z2753,Z3917⟩,⟨(R u18 Z973 18),Z2015,Z3177,Z4064⟩,⟨Z1192,(R u123 Z2204 123),Z3538,Z1192⟩⟩⟩,⟨⟨⟨Z159,Z1262,Z2276,Z3613⟩,⟨Z519,(R u32 Z1504 32),(R Z2460 u16 16),Z3826⟩,⟨Z722,Z1868,Z2859,Z3952⟩,⟨(R Z1046 u17 17),Z2057,Z3317,Z4128⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1316 82),(R Z2327 u125 125),Z3661⟩,⟨Z555,(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u80 Z818 80),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3980⟩,⟨(R u18 Z1082 18),Z2109,Z3352,Z4158⟩⟩,⟨⟨(R u71 Z345 71),(R (R Z1366 u31 31) u59 59),Z2356,Z3733⟩,⟨Z628,Z1765,Z2700,Z3900⟩,⟨Z948,(R Z1979 u55 55),Z2998,Z4045⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2158 98),Z3465,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z449 65),Z1464,Z2380,Z3789⟩,⟨Z656,(R u34 Z1813 34),Z2761,Z3923⟩,⟨(R u18 Z985 18),Z2020,(R Z3201 u61 61),Z4108⟩,⟨(R u32 Z1200 32),Z2223,Z3543,(R u32 Z1200 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
