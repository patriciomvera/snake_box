import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2561565 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362083414) (lf 90119) (lf 90119)) (lf 7315267629) (lf 1089988771796639890) (lf 3490077)) (node (lf 81605370723237347941498886) (lf 133602945163411) (lf 12839366271999003951132) (lf 3293523)) (node (lf 1269787) (lf 33539064504349) (lf 130307900334251) (lf 126453501706256)) (node (lf 1466531) (lf 8560262142083443769480) (lf 7852433461) (lf 16912449571))) (node (node (node (lf 4765048839) (lf 15436914790) (lf 4765048839) (lf 4765048839)) (lf 96218744414351) (lf 16443482325) (lf 3244331)) (node (lf 1812127763) (lf 12148170901) (lf 106390194929471084095537232) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 11806492703664571351088) (lf 110016824881924623227781164) (lf 10201374744)) (node (lf 10846892702916925472774) (lf 5436448781) (lf 7047159865) (lf 12886392896))) (node (node (node (lf 1812062219) (lf 133057014022256) (lf 1812062219) (lf 1812062219)) (lf 35737416572945) (lf 53332287348809) (lf 3391803)) (node (lf 46732801187861) (lf 4362543145) (lf 1941733) (lf 3391859)) (node (lf 1288081172622131214) (lf 11953940565911115726914) (lf 62129722499121) (lf 10469769244)) (node (lf 7046897705) (lf 12322848423038629232654) (lf 16980476124) (lf 12483076154))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 119311374549144) (lf 3342663)) (node (lf 118207768879239) (lf 32439015923739) (lf 7047274569) (lf 3408255)) (node (lf 53328528744465) (lf 127007083520135) (lf 1666395641519685682) (lf 1335363)) (node (lf 102816082665643) (lf 101553901283135817486237712) (lf 3227907) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 7852433491) (lf 3490079)) (node (lf 97316511015053) (lf 8929061901273685835922) (lf 16980353229) (lf 3244381)) (node (lf 3959644179) (lf 35738221977629) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 1384611) (lf 12175202411205714526218) (lf 1135041812513980628) (lf 11677491246))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 96768768688270) (lf 48934106488855) (lf 3506479)) (node (lf 5570256915) (lf 16443154581) (lf 1859683) (lf 3178861)) (node (lf 86322065875085) (lf 106115288670369) (lf 139104127639757) (lf 131951596797976)) (node (lf 127005338443943) (lf 15906480331) (lf 1693423835615526968) (lf 1491040))) (node (node (lf 5033385995) (lf 106114751783085) (lf 5973401625) (lf 3375425)) (node (lf 954862087250813074) (lf 106115288719541) (lf 57731273482279) (lf 3252619)) (node (lf 2214830097) (lf 1745101) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 12416589993) (lf 53331750412361) (lf 8658067569) (lf 133053390143546))) (node (node (lf 1171471) (lf 1466419) (lf 14765670602) (lf 3293515)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3539327)) (node (lf 106113677893777) (lf 5436416071) (lf 16443662515) (lf 14362632278)) (node (lf 129205167055019) (lf 131955422757064) (lf 3350935) (lf 16107044931)))) (node (node (node (node (lf 89070240874630) (lf 827488) (lf 89070240874630) (lf 89070240874630)) (lf 26941189349391) (lf 7852499029) (lf 3227941)) (node (lf 114910844690577) (lf 7852171315) (lf 139103053652125) (lf 3408225)) (node (lf 10537361555) (lf 68723839311901) (lf 62129722712141) (lf 95667712540696)) (node (lf 1876137) (lf 15772246155) (lf 1990871) (lf 11677769774))) (node (node (node (lf 84122371432583) (lf 16913309820) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 12617996333166656798742) (lf 3162419)) (node (lf 10403111059) (lf 100617327796375) (lf 1089997568963535010) (lf 3285391)) (node (lf 990879889489084556) (lf 12953452704) (lf 132507057627309) (lf 10940022812)) (node (lf 127005338427527) (lf 15906611405) (lf 14020102025498824900700) (lf 15704965226))) (node (node (lf 10403045515) (lf 132503030849705) (lf 6510288969) (lf 3522881)) (node (lf 1677910023) (lf 101717107875993) (lf 1612345848116297766) (lf 3539321)) (node (lf 4362346521) (lf 47834058006599) (lf 1085497268139327664) (lf 11677319203)) (node (lf 1400875) (lf 62127843434513) (lf 1056865) (lf 117660629778496))) (node (node (lf 3154255887) (lf 63225878437907) (lf 1810525) (lf 3490127)) (node (lf 101715094446217) (lf 12550815898) (lf 1049465172316979368) (lf 95667175669776)) (node (lf 105563922071696) (lf 7047094345) (lf 133605898215603) (lf 15435874339)) (node (lf 8633859947400709554314) (lf 63227623530515) (lf 3383707) (lf 786510)))) (node (node (node (node (lf 2617368583) (lf 16107044960) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417102) (lf 14295916693) (lf 3162407)) (node (lf 7674638256168252850312) (lf 4094074901) (lf 794719) (lf 3539297)) (node (lf 12550627475) (lf 1581121) (lf 68727060930637) (lf 10201096216)) (node (lf 1026919682631073954) (lf 6241755211) (lf 1761463) (lf 131953073193006))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 972895731106496662) (lf 3391797)) (node (lf 14161240211) (lf 1515577) (lf 893029) (lf 3482023)) (node (lf 2214780943) (lf 680003) (lf 9298240007367613317292) (lf 105563585773596)) (node (lf 2751782921) (lf 43435743043599) (lf 139104664527069) (lf 105565599039546))) (node (node (lf 13624369291) (lf 106114751766673) (lf 119311441764505) (lf 3260741)) (node (lf 10256777027746147745798) (lf 1531963) (lf 1044962122311188646) (lf 3391869)) (node (lf 6510092321) (lf 56630151012359) (lf 64329148555347) (lf 12482723875)) (node (lf 58827026554891) (lf 62128917192777) (lf 8657838145) (lf 126456722931776))) (node (node (lf 5301723147) (lf 100617462112403) (lf 53332555702301) (lf 3260753)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 1630362445917470794) (lf 9664315408)) (node (lf 417827) (lf 13490512009) (lf 7852679253) (lf 16107044899)) (node (lf 4094009387) (lf 14295916691) (lf 3277079) (lf 15704342606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315365933) (lf 1744981) (lf 3359007)) (node (lf 96216999387275) (lf 133603213598867) (lf 12839492372788570325020) (lf 3342675)) (node (lf 1946378259) (lf 68723570860085) (lf 130307900137643) (lf 128652524994576)) (node (lf 1859747) (lf 1663051) (lf 112434676543674628493180980) (lf 16912769148))) (node (node (node (lf 9597689991) (lf 15704342629) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 16443416725) (lf 3309867)) (node (lf 3422740499) (lf 16443154611) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 85837127663781805736280076) (lf 11806492703664571351072) (lf 139104396091627) (lf 15369175064)) (node (lf 10847144904496058220550) (lf 7315628109) (lf 1693423836420964440) (lf 1491011))) (node (node (node (lf 2885804043) (lf 138554572243056) (lf 2885804043) (lf 2885804043)) (lf 62126769446953) (lf 6510288983) (lf 3522875)) (node (lf 86321931657363) (lf 4362543129) (lf 2007269) (lf 3424627)) (node (lf 1288081172219478030) (lf 1679561) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 11879653543) (lf 1712209) (lf 139104597410012) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 119311240331416) (lf 3424585)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 7047274537) (lf 3441023)) (node (lf 53330676293657) (lf 117661167575174) (lf 1666395090623021106) (lf 639011)) (node (lf 129204361732267) (lf 101553901350691461164236816) (lf 3260675) (lf 14362001475)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 1062946280693907596) (lf 6241853525) (lf 3522847)) (node (lf 114909770817679) (lf 1482805) (lf 14832738461) (lf 3277149)) (node (lf 3959644171) (lf 68723839311925) (lf 129207784521898) (lf 85772107743256)) (node (lf 1417379) (lf 12175328511995280900106) (lf 1135041812513980596) (lf 11677581358))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 96768768655502) (lf 47834326425623) (lf 3522863)) (node (lf 5570453523) (lf 1098979476296319124) (lf 63229100089443) (lf 3244397)) (node (lf 720662262378037388) (lf 106115221553312) (lf 139104127639725) (lf 133051108442136)) (node (lf 100616656707719) (lf 13758980237) (lf 2072701) (lf 1491045))) (node (node (lf 5033517067) (lf 132503030849709) (lf 6510288981) (lf 3408193)) (node (lf 954862087519248530) (lf 101717107974297) (lf 57731273252903) (lf 3375481)) (node (lf 4362346525) (lf 1876181) (lf 132507057856689) (lf 131951865233436)) (node (lf 15637815465) (lf 62127843434569) (lf 8658067553) (lf 138550948364346))) (node (node (lf 1140973579) (lf 32439150206995) (lf 14765670554) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 132506789404873) (lf 83572547584016)) (node (lf 106113677861009) (lf 5973286983) (lf 134706483585203) (lf 786467)) (node (lf 129204361715851) (lf 114912656949392) (lf 3482023) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 1876064) (lf 1105927) (lf 1105927)) (lf 26941189316623) (lf 14564368595) (lf 3260709)) (node (lf 6493974569610265067656) (lf 4094107701) (lf 1135028616360984732) (lf 3440993)) (node (lf 102814874558603) (lf 68723570810909) (lf 62129722712109) (lf 12215058456)) (node (lf 1482925) (lf 128656552321162) (lf 1990839) (lf 15369355310))) (node (node (node (lf 92919001325703) (lf 128658296356966) (lf 92919001325703) (lf 92919001325703)) (lf 26941189365777) (lf 12617996332616565440534) (lf 3277107)) (node (lf 12013723795) (lf 12282388647) (lf 1089999767986790562) (lf 3375473)) (node (lf 990879889489035404) (lf 106115221553312) (lf 139104127393965) (lf 95667980976156)) (node (lf 8486322021408760414342) (lf 8707854109071898132620) (lf 14020102025498824900668) (lf 16107618416))) (node (node (lf 11476787339) (lf 106114751783057) (lf 53332287234073) (lf 3178821)) (node (lf 5838675991) (lf 106115288703129) (lf 1612345848116068390) (lf 3187075)) (node (lf 6509830169) (lf 56630151028807) (lf 132506990543024) (lf 11678277678)) (node (lf 58827026571307) (lf 62128917192781) (lf 1056833) (lf 12885688384))) (node (node (lf 5301739535) (lf 11289668610479358230546) (lf 68725987057749) (lf 3539279)) (node (lf 119307280490633) (lf 12550750362) (lf 1925227) (lf 12214992912)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 1099011914909499570) (lf 15436374118)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 3178765) (lf 827470)))) (node (node (node (node (lf 4764852231) (lf 16241279072) (lf 4764852231) (lf 4764852231)) (lf 1360113478899384334) (lf 14832836821) (lf 3211559)) (node (lf 7674638256168252833928) (lf 7852236853) (lf 6376054863) (lf 3309923)) (node (lf 12550627467) (lf 35738222010417) (lf 68727060930605) (lf 10201186328)) (node (lf 1368103) (lf 7315497035) (lf 133056343752886) (lf 133052584837166))) (node (node (node (lf 110512261177481) (lf 131957099724906) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688721) (lf 1777753) (lf 3211577)) (node (lf 14161436819) (lf 35737953542169) (lf 958565) (lf 3506545)) (node (lf 1812127759) (lf 811075) (lf 1974385) (lf 10469531676)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 139104597410012) (lf 12482887738))) (node (node (lf 13624500363) (lf 132504104607917) (lf 119311441666201) (lf 3293509)) (node (lf 100615582834835) (lf 33539064487979) (lf 1908841) (lf 3416479)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 64329148555315) (lf 12483584058)) (node (lf 58827831861259) (lf 53331750363153) (lf 3162371) (lf 128655746220096))) (node (node (lf 3154239495) (lf 133603213615283) (lf 68725987057693) (lf 3342673)) (node (lf 7969822186296669536392) (lf 35738222026797) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 811043) (lf 14564335817) (lf 7852679221) (lf 16107462768)) (node (lf 7315234859) (lf 16309215443) (lf 3293463) (lf 16107044942))))) (node (node (node (node (node (lf 1138823) (lf 15369683030) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 5973385299) (lf 3440927)) (node (lf 96216999387271) (lf 8929043885775664726162) (lf 16980353237) (lf 3424599)) (node (lf 1946378251) (lf 68723570860077) (lf 129758144512202) (lf 131951059927056)) (node (lf 434221) (lf 58829174317131) (lf 139104664576181) (lf 12215238702))) (node (node (node (lf 10134560903) (lf 15705350250) (lf 10134560903) (lf 10134560903)) (lf 96768768688294) (lf 1761367) (lf 3359023)) (node (lf 5570224147) (lf 12416622741) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 85837127663781805736230924) (lf 11806492703664571285536) (lf 132507057873101) (lf 126454038577176)) (node (lf 100617059377319) (lf 14027432139) (lf 1693423836420964408) (lf 1491022))) (node (node (node (lf 5033287691) (lf 138554706460786) (lf 5033287691) (lf 5033287691)) (lf 91882494582086001678942224) (lf 53332287348761) (lf 3326269)) (node (lf 99516339658901) (lf 3825541145) (lf 1892455) (lf 3309941)) (node (lf 1318945) (lf 1745097) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 12416524455) (lf 53331750412365) (lf 25636634718) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 132504104607889) (lf 14832787611) (lf 3162443)) (node (lf 963870385950048390) (lf 1414163272303001626) (lf 7584161865) (lf 3473791)) (node (lf 88521223381137) (lf 126457260597382) (lf 16443662563) (lf 1335374)) (node (lf 129205167038635) (lf 132505178579089) (lf 3293443) (lf 786499)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 7852466261) (lf 3178789)) (node (lf 97316510998665) (lf 3825639475) (lf 16980353181) (lf 3318163)) (node (lf 10404224881745549475850) (lf 35738221912093) (lf 1941613) (lf 10200834072)) (node (lf 1417385) (lf 15772262603) (lf 1103514964915290292) (lf 117659421818926))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 12617996333166656897094) (lf 3178801)) (node (lf 10403094675) (lf 101717107957927) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 8117288054694580748428) (lf 12953518256) (lf 139104396091597) (lf 138548666662936)) (node (lf 100617059360903) (lf 14832771277) (lf 68727329366109) (lf 1876150))) (node (node (lf 11476770955) (lf 106114751783081) (lf 53332287332377) (lf 3440961)) (node (lf 1237015) (lf 106115288719529) (lf 56631493189671) (lf 3424633)) (node (lf 6509830173) (lf 125358554317000) (lf 132506990739664) (lf 133051376877596)) (node (lf 15637881001) (lf 62128917192783) (lf 8658067521) (lf 12885450816))) (node (node (lf 1140973575) (lf 63225878454323) (lf 14765605018) (lf 3359055)) (node (lf 84122774184073) (lf 102816283967642) (lf 132506789404841) (lf 85771570872336)) (node (lf 88521156264080) (lf 7047028807) (lf 16309313715) (lf 1335392)) (node (lf 6862972516324592599178) (lf 1728595) (lf 3514795) (lf 16912449603)))) (node (node (node (node (lf 1006706695) (lf 15435874400) (lf 1006706695) (lf 1006706695)) (lf 25841409253391) (lf 14832804051) (lf 3309861)) (node (lf 7674566190327676371080) (lf 3825639445) (lf 6510338135) (lf 3490145)) (node (lf 10537361547) (lf 68723570745373) (lf 68726792478797) (lf 102264782405656)) (node (lf 1876141) (lf 1679437) (lf 1892567) (lf 126455514972206))) (node (node (node (lf 110511187370119) (lf 131956831289446) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622121) (lf 14564384979) (lf 3309875)) (node (lf 14161207443) (lf 12282388631) (lf 827491) (lf 3441009)) (node (lf 2214813719) (lf 581699) (lf 8855504637150434525356) (lf 12215091228)) (node (lf 3288670247) (lf 44535523139655) (lf 14020102025498824769596) (lf 16241836146))) (node (node (lf 13624270987) (lf 132504104607919) (lf 6510288921) (lf 3195205)) (node (lf 5838659603) (lf 106115288604825) (lf 1612345298024710182) (lf 3219847)) (node (lf 4362346513) (lf 56630687899719) (lf 132506722107568) (lf 1490979)) (node (lf 58827831877675) (lf 53331750395921) (lf 8657969249) (lf 12885729344))) (node (node (lf 43433863553039) (lf 11289920812058490978322) (lf 53332555767837) (lf 3178833)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 59930564976683) (lf 102264245534736)) (node (lf 319523) (lf 14027399367) (lf 2007157) (lf 15704342563)) (node (lf 1417261) (lf 12470386349580669698066) (lf 3244303) (lf 1876046)))) (node (node (node (node (lf 2617434119) (lf 16912449632) (lf 2617434119) (lf 2617434119)) (lf 1360112928808026126) (lf 16443449557) (lf 3260711)) (node (lf 1204243) (lf 93091568025198314593337364) (lf 778327) (lf 3424615)) (node (lf 837755303000948874) (lf 35738222010401) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 56628003282983) (lf 6241787981) (lf 7852597305) (lf 138550143057966))) (node (node (node (lf 900812294115631238) (lf 133056611369066) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416605713) (lf 53332287348821) (lf 3309881)) (node (lf 7748434236364146507923) (lf 4362543157) (lf 1876195) (lf 3539313)) (node (lf 1288081172622163990) (lf 696393) (lf 62129722695761) (lf 10469621788)) (node (lf 3288670217) (lf 12322848423588720623630) (lf 16980541676) (lf 117660227125306))) (node (node (lf 9887797121270329483274) (lf 132503030833297) (lf 119311374647496) (lf 3342661)) (node (lf 118207768879251) (lf 33539064487963) (lf 7584161895) (lf 3359103)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 1666395641519816786) (lf 12885426211)) (node (lf 90067113590792198824411146) (lf 62127843385361) (lf 3187075) (lf 131954281152576))) (node (node (lf 5301723143) (lf 102816619585683) (lf 68725718556701) (lf 3162451)) (node (lf 7969822190145161576584) (lf 35738222026781) (lf 1630362445917274154) (lf 9664462864)) (node (lf 1368227) (lf 15638077641) (lf 8389566549) (lf 16241279011)) (node (lf 4094042157) (lf 14430134419) (lf 3490073) (lf 16241279054))))) (node (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 6241820755) (lf 3473695)) (node (lf 1187857) (lf 8929061900174174208146) (lf 14832803997) (lf 3490135)) (node (lf 3959660571) (lf 68723570860061) (lf 129758144512170) (lf 133050571571216)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 139104664330421) (lf 105564793733166))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 48934106587159) (lf 3457327)) (node (lf 3422773267) (lf 16443187381) (lf 106390194929471083827036192) (lf 3457387)) (node (lf 121506840682651) (lf 11806492703664302850080) (lf 132507057873069) (lf 128653061865496)) (node (lf 96218610196615) (lf 14832738507) (lf 1693423836420833336) (lf 14362787926))) (node (node (lf 2885902347) (lf 91882494649641645356941328) (lf 5973401673) (lf 3350935)) (node (lf 117108525703317) (lf 11511056563710483300376) (lf 57731273482311) (lf 3342709)) (node (lf 2214830105) (lf 1876169) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 15637749927) (lf 62127843434573) (lf 1056893) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 8855234388183685070992) (lf 14832722075) (lf 3244363)) (node (lf 1253401) (lf 1414163272302936090) (lf 7584161833) (lf 3506559)) (node (lf 106113677893785) (lf 1646665) (lf 16443662547) (lf 14362001443)) (node (lf 102816082649227) (lf 132505178546321) (lf 3326211) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 26941189349415) (lf 5973385237) (lf 3195173)) (node (lf 114910844559501) (lf 4094074931) (lf 139103053717661) (lf 3375457)) (node (lf 102814874558611) (lf 68723839311917) (lf 68727060930667) (lf 10939990040)) (node (lf 1482921) (lf 13758980235) (lf 1990887) (lf 11677728814))) (node (node (node (lf 7305658333200028598407) (lf 16912449637) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 12617996333166656897046) (lf 3211569)) (node (lf 14161191059) (lf 12416639155) (lf 1053968771944571042) (lf 3342701)) (node (lf 990879889489084564) (lf 12953518240) (lf 139104396091565) (lf 10469269532)) (node (lf 127005875364007) (lf 15906513101) (lf 68726792364093) (lf 15436529766))) (node (node (lf 13624254603) (lf 97318524493969) (lf 5973385241) (lf 3506497)) (node (lf 1677910035) (lf 106115288719513) (lf 1612345848116297798) (lf 3449251)) (node (lf 2214797329) (lf 1630279) (lf 132506990739632) (lf 138548935098396)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 1056881) (lf 12885540928))) (node (node (lf 43431850270727) (lf 63225475784723) (lf 14094516378) (lf 3457359)) (node (lf 101715094462613) (lf 12550815914) (lf 132506789159081) (lf 10939924496)) (node (lf 105563922071704) (lf 5973352521) (lf 16309182643) (lf 1335397)) (node (lf 8633913991695816810658) (lf 63227757764691) (lf 3547567) (lf 14362001486)))) (node (node (node (node (lf 1543626759) (lf 15704342624) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417126) (lf 16443416787) (lf 3326245)) (node (lf 7674638256168252850316) (lf 7852204085) (lf 6510338127) (lf 3514795)) (node (lf 12550643867) (lf 95507501207548606221221916) (lf 68726792478765) (lf 105563317338136)) (node (lf 1876149) (lf 5436448843) (lf 1892535) (lf 128654538260526))) (node (node (node (lf 92919001391241) (lf 133056342933606) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 14430134423) (lf 3326259)) (node (lf 12013756563) (lf 828762948696850582) (lf 860261) (lf 3457393)) (node (lf 2214813711) (lf 614467) (lf 9298226494919463764140) (lf 102265050841116)) (node (lf 3825541159) (lf 44535523106831) (lf 14020102025498287898684) (lf 16912924796))) (node (node (lf 11476885643) (lf 132503030849681) (lf 5973286937) (lf 3227973)) (node (lf 5838659591) (lf 833265998702641304) (lf 15638257831) (lf 3375485)) (node (lf 6509830161) (lf 56630687948871) (lf 1990771) (lf 1491107)) (node (lf 58827831894059) (lf 62127843418129) (lf 8657969217) (lf 15369502784))) (node (node (lf 3154239499) (lf 102816619602099) (lf 68725987057741) (lf 3211601)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 58830516477995) (lf 105562780467216)) (node (lf 352291) (lf 14564270279) (lf 8389566579) (lf 15704809578)) (node (lf 3288703019) (lf 12470512450370236071954) (lf 3211543) (lf 15435874382)))) (node (node (node (node (lf 4764917767) (lf 15435874405) (lf 4764917767) (lf 4764917767)) (lf 97318524510375) (lf 14564368533) (lf 3162411)) (node (lf 1812111379) (lf 12416622771) (lf 778319) (lf 3457383)) (node (lf 1286173) (lf 35737953509409) (lf 110016824868412175078228012) (lf 10201333784)) (node (lf 56628003266567) (lf 7315529805) (lf 7852466233) (lf 12483739706))) (node (node (node (lf 1138699) (lf 138554169589866) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 5973401685) (lf 3326265)) (node (lf 46732801122323) (lf 3825639449) (lf 1908965) (lf 3359091)) (node (lf 1288081172622163982) (lf 696397) (lf 62129722695729) (lf 117658213859356)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 16980541660) (lf 12483035194))) (node (node (lf 86321394720907) (lf 106114751733905) (lf 119311374647448) (lf 3211591)) (node (lf 100615582834823) (lf 33539064422427) (lf 62129454243881) (lf 3383707)) (node (lf 53330676293661) (lf 118210990497927) (lf 1666395641519816754) (lf 12886237248)) (node (lf 90068884532266470469812234) (lf 62128917192721) (lf 3195139) (lf 133053792796736))) (node (node (lf 5301985295) (lf 133603213631667) (lf 68725718491165) (lf 3277139)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 1630361895557480490) (lf 15369109520)) (node (lf 1400995) (lf 15638143177) (lf 8389566517) (lf 16241680498)) (node (lf 3288702989) (lf 16309182611) (lf 3244315) (lf 16912449614))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211e37e823b0f1d 0xeea424c4b90a3d 0x133a425c3cd092e 0x1342426c3350676) (w 0xd32427c17502f6 0x1c410c485186f6 0x180e36f860290a7 0x192242ac4dd1029)) (q (w 0x115439448578dbe 0x17bc32848599032 0x216e36786cc8ca3 0x1b3c35a485d8c9a) (w 0x116c1a646b58d9a 0x189636f862490bf 0x1a4e36686cf0d25 0x129a366c5a7094e))) (q (q (w 0x218e0ac88618932 0x1a3a432c4dd0b45 0x1b742e248678c06 0x1b7c34745f18be2) (w 0x21ae36f86dc90d3 0x129c436c5c50d1e 0x20d41ef870090df 0x21ce2f5869e90e3)) (q (w 0x21ac365487589aa 0x214243bc5c510d7 0x1b7c3594879874a 0x17bc305487b8dba) (w 0x21fe36486aa90fb 0x195a440c51f0c22 0x147e1a0851f10fe 0xc9a43fc1e90459)))) (q (q (q (w 0x1b9c2e248838472 0x17142f786e88dcf 0x1ae4303460b8c16 0x75c10c48858c4e) (w 0x5640aa86fc910f 0x222e2d085489113 0x1a3c3598327094e 0xa0c008488d8c92)) (q (w 0x1b4c318488f8302 0x61c13a860d0c63 0x224e442813e9123 0x1f4a44ac2070b79) (w 0x148c2a6489782ce 0x1a2436486569133 0x1412240c4810682 0xb4c0cc489b8a46))) (q (q (w 0x1b6436d8690913b 0x227e3b480108d23 0x1a52450c2d101e9 0x229632788a38d2e) (w 0x1ae433748a7894a 0x22ae13083329153 0x18a4338c6970ce1 0x190636d8640915b)) (q (w 0x42453c8a70649 0x1d7c00848af8f06 0x1db63b680108ebf 0x19723adc75b0021) (w 0x22c630b83410bd2 0xcc2371c6e30b89 0x2272459c5c10412 0x116442f489d85aa))))) (q (q (q (q (w 0x217e452832488b3 0x169a313c5eb0c4d 0x130c2dd48a590ba 0x1b3c34248b58982) (w 0x10c4302c6050d0b 0x22e605880e4916f 0x1b923abc7570021 0x17bc31548bb8d72)) (q (w 0x22f612483308c57 0x1e9a45fc4890699 0x1b62460c7a90886 0x17b430448c38db6) (w 0x17b434a84a48c13 0x20143b481988bdb 0x231632983408ed3 0x231e0bf818105dd))) (q (q (w 0x232626084c30b79 0x662463c8c7113a 0x231c3c1c8310f06 0x185a418c2d305aa) (w 0x19742f4c1870bd2 0x1db214ac341052a 0x89230bc78f03ce 0x95419648cb83d2)) (q (w 0x22064408186919b 0x1a3c336c6df0cd9 0x174c2e887d2919f 0x234e2e887a891a3) (w 0x50246ac25b0661 0x127c3c548b7916e 0xbfc17e874e91af 0xc9442b86dc91b3)))) (q (q (q (w 0x236e18888578b8a 0x23763e182fd0e8d 0x4246fc4dd09a5 0x1d9400848e18ea6) (w 0x238e25588168ecb 0x154c2a7837d09e1 0x694126822a91cb 0x1f0c083874691cf)) (q (w 0x182e305814091d3 0x23ae2e785d11031 0x1172476c27705dd 0x15521a3c3470696) (w 0x1ada477c37b06fe 0x110c3c645eb8bd6 0x6340c982d68d6f 0x23ce24f87f091e3))) (q (q (w 0x5b2361c6cf0d85 0x14c04948f5822e 0x1b7c35f404d809a 0x1b7e286854e8d7f) (w 0x15542a783af0a6d 0x23ca47bc191039a 0x9a417748f38932 0x23ee36585a891f3)) (q (w 0xbc229bc4c10a6d 0x1b4c2ed48fd853e 0x61c001860d11ff 0x240e0e981d91203) (w 0x1b02482c5790b4d 0x75c10e46c18db6 0x1e9c2c9880c920f 0x16642c887b49213)))))) (q (q (q (q (q (w 0xada484c9091217 0x176c001490d84d2 0x15dc2b045db8bba 0x8ac10281f28bbb) (w 0x5fc116490f845a 0x190a487c90f02fa 0x12f425845ef8bde 0x16428546438306)) (q (w 0x14342d9491180ae 0x154c1be83ea9227 0x148c28343eb8a9e 0x245e2ba85ba922b) (w 0x152248cc5750b7d 0x16ea48dc4dd07be 0x165c258491d8a46 0x121445f44b18b26))) (q (q (w 0x163248fc469117f 0x143448b4921883a 0x46423549178aba 0x1a9e35c86a69247) (w 0x1002352c6db0d49 0xb341964925882e 0x24a628685c0924f 0x1532495c5ef05c5)) (q (w 0x8bc2aa492d89d6 0x24c621085c0925f 0x194c33ec6d30cf9 0x199636986649267) (w 0x151a49ac5770ffd 0xfec2374937845e 0x1a76367869c9273 0x15342a981cb09e1)))) (q (q (q (w 0x24f61d483929277 0x1f6a02cc0590725 0x13e249fc7d90956 0x189c10c4917922e) (w 0x1c3e38780109283 0xd0400188ff0ca5 0x6260c480108ca7 0xcc419781c905ad)) (q (w 0x250e13f82f691ff 0x16ea458c8b1030d 0x12f42574945883a 0x64401d834c895f) (w 0x64642f84a28077 0x1aea42fc3df094d 0x1c437946bb8d2e 0x11aa4a4c785128f))) (q (q (w 0x4f21d3c46f074e 0x169a4a5c49d01a6 0x15dc435c5c510d6 0x253e43684a2929b) (w 0x166235805908d1 0x2546151856b0b19 0x22962e988a50645 0x254e27f82e10ac5)) (q (w 0x255626d85750b45 0xcba4abc2610a9d 0x136c2aa495982ce 0xc9c2d4822f12b7) (w 0xc742d3495d8586 0xa8c177495f8946 0x4fc43384a692c3 0x4f2433c073079e))))) (q (q (q (q (w 0x257c2da4963820e 0x14124afc4430aee 0x1aec34a49658a52 0x1aee1c8850a8d2b) (w 0x129a4b3c3cd0a85 0x97c19949698792 0x25b637085c492d7 0x1b824b7c47b129d)) (q (w 0x1b662e286d90db6 0x19741a046e18b62 0x25ce36b85b292e3 0x133c2e288bb0d3d) (w 0x128234fc79909ba 0x1a1a36ec6dd10d2 0x17bc37446878d2e 0xba62e282e910d3))) (q (q (w 0x171244ec89d0665 0x1374267487b90f6 0x1c44132889c9177 0x55c0a987870de2) (w 0x1e4c3a9814502b2 0x195e32b83408ea7 0x147a32dc65b0681 0x1a4c2d1489d8402)) (q (w 0x1b7636e85c492eb 0x19bc35c8607027d 0x1ae649983408cdf 0x1712499c11b08dd) (w 0x1a7c3ca486990d2 0x21a643482e48d3f 0xd024bbc5d10f1d 0x4fa32ec65d0a32)))) (q (q (q (w 0x60c257497980e6 0xa1e0c08286895f 0x16322c4c4c30b11 0x60c259458d8986) (w 0xa160c082848967 0x7ba0f6c17f03d9 0x5fc0f941ef82fe 0x7c60bf81f083e7)) (q (w 0xa220d9c17d0365 0x130c2c542898302 0x14d626085348b17 0x13c229cc4c10a71) (w 0x130c49044f1897e 0x12c60c184b09243 0x2192261c4c312a1 0x12dc27448658b9e))) (q (q (w 0x160e25d858289d3 0xd72431c5d910c5 0xcdc1c5435d866a 0xe2619b83888717) (w 0x9d20efc17703bd 0x5e4139427582f2 0x6860ba81a084e7 0x1472290c4b90a41)) (q (w 0xce41fb451d8972 0xfd619c83f487ef 0x68a0eec17703b9 0xcd41ad41a382ea) (w 0x12b60bd84ac86b7 0x224242fc5d510bd 0x5dc481489182f2 0x6462ec81909207))))))) (q (q (q (q (q (q (w 0x236a433c49f10cd 0x174c44648db8b9a 0x17962f28002911b 0xa2f3c5e70005) (w 0x178400145df8bbe 0xe2f180028bc3 0x61a2f1c60d030d 0x18440c3460d8c1e)) (q (w 0x184630981868c1f 0xa720c3c615030d 0x19541a0429d8c72 0xd0632c83408c27) (w 0x17121b9c66306e5 0x1b942e246158dd2 0xa7636d829c8b8b 0x17f21b9c6cf06e5))) (q (q (w 0x1a5c30045fd8d2e 0x186636986188c03 0x177a30fc6d30c3d 0x1b5430645df8daa) (w 0x184e36a86128c1b 0x183a2f0c6c90bc1 0x1b2432b460f8d92 0x1876358861c8c73)) (q (w 0xa32ac6b10cf1 0x1ac430840038d62 0xd0635883408c23 0x19a22fdc68d0bf5) (w 0x1a3434046578d1a 0x179634685e48cb3 0x18da32dc68d0cb5 0x191c31f46378c8e)))) (q (q (q (w 0x191632386448c7f 0x422f3c6470bcd 0x60c008417d82fa 0x5ce0b980108307) (w 0x420bfc17f0021 0x62c00841818302 0x191e3b080108317 0x42331c76f0021)) (q (w 0x1dfc00846698ee6 0x1a063bd80108cf3 0x42346c7310021 0x1bbc00846978eee) (w 0x2600481988023 0x662006c00d0331 0xcec256400f801e 0x12f42594199896a))) (q (q (w 0x12ce20b84c2895b 0x1552261c15710cd 0x14dc104818d09e2 0x16cc18d85a48d63) (w 0x17ac46186cb0a8a 0x1b262e2896d0be2 0x1b3e00680090301 0x22c2369c2fd0645)) (q (w 0x138c45846d586de 0x15c0f846db89c2 0x1ba605c82f08dcb 0x151a377c5f10c91) (w 0x19bc1e0473190f6 0x35c06a85e68cdf 0xc3c2f447618282 0x1dce0df85e88edf))))) (q (q (q (q (w 0x1dde193885d0b51 0x34007800911c1 0xcc416a82d304b6 0xcb23bdc793065e) (w 0x143c398477f8572 0x4041f6846a90bb 0x182409e4867885e 0x194419148e18dce)) (q (w 0x25ee15c832e92a3 0x24da377c6ef0645 0x105c2df49378a1a 0x25fe103853892fb) (w 0x1ab24c0c02902f9 0x13a2356c51d0cb6 0x22c24c1c60d0d42 0x150a4c2c51b0a32))) (q (q (w 0x19841ad49878a1e 0x404236435b8bce 0x262613482f08cc3 0x1b724c5c2cf12b1) (w 0x70427446dd879a 0x123c248834c89d3 0x12462f486ae891f 0xc8a4a2c41b1289)) (q (w 0x143c2d8498d82c6 0x1dee3bd8786931f 0xcc228ec6ab0a39 0x1e1c378899184ca) (w 0x264e0a2816302c2 0xdf62a9837d0a9d 0x160a4cac1590f0d 0xa5e2d185a9052e)))) (q (q (q (w 0x179c1c380790781 0x129c1e483c512e2 0x148c3cb80d70ea6 0x1d443c487910a5e) (w 0x6e400a81a0932f 0x13841b983bf09a6 0x1e4430e83410792 0x1c420dcc69d0f12)) (q (w 0x1e1c1b9c95901a6 0xa4c32d8187061e 0x16cc15c81c109c2 0xfdc2bb894d0b46) (w 0x11dc39981b90cfe 0x14344cb879d08f6 0x216c3a887890f22 0x228c338896d1186))) (q (q (w 0x10c405284070dce 0xd5c3718685085a 0xe741cc83ba8c3b 0x11403785e69333) (w 0xf9c1df83bb0de2 0x1d443c4854d0786 0x1e4c1e1893a80df 0x5c2f34793898a)) (q (w 0x266e1df83bb008a 0x2944cd806f0f25 0xd5c35b8431085a 0x25c43c487510f1a) (w 0x15dc2d184db09c2 0x19fc1fb85c10f3a 0x29430e89990372 0x19c42168431080e)))))) (q (q (q (q (q (w 0x1b8c373868510b6 0x11c43c4879106ae 0x1e6a037c6b70f1a 0x1e120dcc7950b1e) (w 0xfda30ec7950b2e 0x1e4e2168431014a 0x1dea037c06f0c39 0x264c388814502be)) (q (w 0xfdc4cd86828e23 0x1dee2168431014a 0x169a35cc6b90f25 0x1e1a274c5a309d2) (w 0x264e0a2815f065e 0x1a2631c86890905 0x1a7c21685590ef5 0x1874262835710ca))) (q (q (w 0x1adc3c687510f12 0x1b8c42d8685079a 0x1bc3cc86e70ce2 0xdcc43187868c3b) (w 0x1ccc217886b0572 0x187423a84070822 0x1b8c37386851146 0x1adc0378799079a)) (q (w 0x2ac1fa406f8f1a 0x141230ec55f0aba 0xcca292c525071a 0x1d460b4869f84ca) (w 0xefc1dd80450715 0x26762c8879a8ef7 0x22724cfc5990f09 0x13742a185490746)))) (q (q (q (w 0x268629185c0913b 0x268e1d1839909f1 0x1e1a037c99f00dd 0x257c15c87878d3e) (w 0x14bc3a9495f929a 0x1bc44af879d0b82 0x228c0a284a1079e 0x1b9c4a7885b1186)) (q (w 0x1e643c686e312da 0x1cca3a9c06f0dba 0x1e744d2c48d029a 0x12841e786f112be) (w 0x216c46188a3028a 0x1b8c4b686e7129e 0x1b743cc878d0ea6 0x257e0dc875380de))) (q (q (w 0x16d415c831d0f0d 0x5144b688c310d6 0xc742be86b8863b 0x1e243c8895f06ae) (w 0x1d4c36e87990f1a 0xf243718685129e 0x12841e786f1078a 0x1ae603786e71146)) (q (w 0x264c39983731329 0x10244cb85ba86e7 0xdcc15c886b0aea 0xd5c2168431014a) (w 0x1b8c342894f0372 0x1e7437388a30ce2 0x1cca0dcc6dd0f32 0x6e41b9c48d0e22))))) (q (q (q (q (w 0x1d4c4a786b90f3a 0x1bc3c686dd0f32 0xc742bb899c8373 0x14b402c431d929e) (w 0x15741f689a50b82 0x136c44c87970956 0x1b8c42d86c30b46 0x16f2204c5950f2a)) (q (w 0xdcc2df46b98a5e 0x1e744ce84090aea 0xf0c1e786f1063a 0x1b9c4a788a30942) (w 0x6e403786dd0f32 0x16d434884a280df 0x1bc4cf86b68373 0xc762bb898e80df))) (q (q (w 0xbc21b9c46705e1 0x16ea204c5bf0ad6 0x45c178456b8a1a 0xdec1bf88988b77) (w 0x1ade32483268d23 0x1002378c11305e5 0x215a388c46d0172 0x167c2da473385fe)) (q (w 0x1ba605d86e88ea7 0x90c19047878802 0x15fc2be89850582 0xbca190c5b70b6a) (w 0x14642a1457d83ca 0x11b23c4c3c70aff 0xe4c23647918706 0x100400580b90f2b)))) (q (q (q (w 0x2464435479780b2 0x1be037878e8f33 0x1e3e24584870699 0x141428583b112fd) (w 0x9c613885608f3b 0x245a2f6c5ed0dcd 0x11ac23683ed0706 0xfcc06a8432922f)) (q (w 0x11cc21e84a092bf 0x106c1d6885092ff 0x1c46388846890a3 0xc924c9c2ff0645) (w 0xe344b2499585fe 0x259629585c0871b 0xbbc17980b70509 0x1b8c361855c932f))) (q (q (w 0x267e01b80fc933b 0xd324d2c50d0b79 0x11c433043ad875a 0x261e1e689868cc3) (w 0x18ba4d3c20703d9 0x1d824d4c2450c1a 0x11b24d5c13f020a 0x12cc2e149ad8f1e)) (q (w 0x170e2bb85b48967 0x17a2349c6930945 0xcba4d7c23f0486 0x25141a649b182d2) (w 0x1172348c5230d22 0x15424a2c3430692 0xdfc22e45518a1a 0x24ec1d486b086ff)))))))) (q (q (q (q (q (q (q (w 0x1ac6276895688bb 0x1b1249dc63304e5 0x110c25349578cb6 0x26d60ed84fe9367) (w 0x129a4dbc6cb0b45 0x14b42e0497592ea 0x26ee15e85e89373 0x15224dec3490a69)) (q (w 0xf7c42f86958d2a 0x22962bb88a4937f 0x16fa037c06f0f15 0x16142de478b8b0a) (w 0x270e2f782e69383 0x27161a683b10a99 0x1ba4e3c0bb0801 0x1a54253406f92ee))) (q (q (w 0x25de0f382f28d2b 0x7fc1d0840f0529 0x48609181210376 0x2612091c1e905ed) (w 0x1e920ffc4e509ce 0x11544a7429580fe 0x42408585e68743 0xaf41858322881f)) (q (w 0x8c411a85e29393 0x27361cf85209397 0x273e17c82bb0645 0x27461188235030d) (w 0x1eb4007800d0ead 0x27562bb855c93a7 0xbca4ebc2c10bd1 0x244e949d9822e)))) (q (q (q (w 0x276e042822a93a7 0x11a24eec1e905e5 0x22da05cc46d0172 0x9ec17748b781a6) (w 0x233e46783bc93bf 0x117e22f834508c1 0x11aa230c957052d 0x102624681170812)) (q (w 0x1ea24abc7ad13a5 0xb5419949d382a6 0xb4c19749e184be 0x279612c833093c7) (w 0x1dda4f3c10f025d 0x1e923bbc23909ba 0x6a411249e9879a 0xbcc05b82ee93d7))) (q (q (w 0xb4c16a895693db 0x159c20b858c93df 0x27c645f846a8acf 0x23924f9c2a30509) (w 0xeb24fac18d0496 0xeb6237846d082a 0x24024fbc5170b65 0x269c28241f983f2)) (q (w 0x123439f49a78a16 0x24024fdc2fd13f3 0x15824fec19f033a 0x18ac10b49ff8d82) (w 0x280e12d832c9403 0x24cc200841508d9 0x281e20a8400940b 0xd14242897d13e1))))) (q (q (q (q (w 0x256e1e1895a890b 0x177c4f8c61b0345 0x282e255855e9413 0xea628383a90a15) (w 0x283603f80710df1 0xefa46bc8d700dd 0xf442a44a0f86ae 0x284e03f860a9423)) (q (w 0x17541e688cf094d 0x1f4c0ab86f6919f 0x1eec083873c942b 0x1f1c083874a942f) (w 0x286e08387409433 0x141a50ec47b0945 0x222450a45278a4e 0x28560a2809b1113))) (q (q (w 0x259a50fc3cd0779 0x24ac30a49678baa 0x288603f87ce9257 0x7760ee85e50c45) (w 0x20b400680090cf1 0x5fc0be82248c47 0x2602511c00d0012 0x2606114822500a2)) (q (w 0x3c5114a2593da 0x289e51282f29447 0x10862de84210b19 0x3c3af4a298b82) (w 0x28ae3eb8009001a 0x153c2aa83af0a6d 0x1a4e34985a6875f 0x1f42516c4430fa1)))) (q (q (q (w 0x2592517c7d906ae 0x1632210c52b0842 0x14bc4fa49319262 0x78c295850692cb) (w 0x28ce14f82ee9463 0x1fea2c5c9310b15 0x1c2a498c3cf07be 0x148c2a74a3588aa)) (q (w 0x11bc1d38392946f 0x23f414282f09473 0x28f649a87fc9477 0x28fe38485770e0d) (w 0x1eba520c3570f49 0xec429a4a438956 0x16fc2de81e9148b 0x29261538a33148f))) (q (q (w 0xbc2525c1e90a15 0x293608c846f0176 0x29162de8a450b7d 0x29241974a4f854e) (w 0x294623285729493 0x8aa529c1a713b5 0x170252ac027005a 0x78c2934a57917e)) (q (w 0xa4c1ce86d494b3 0x16c42a181fd0376 0x16c62e485450b66 0x1b561c8811508d9) (w 0x151252dc3cd0949 0x297e11c8a5d89ba 0x9ca530c03901ed 0x16f2531c28d0146)))))) (q (q (q (q (q (w 0xf9c1a64a658a46 0x29a608b846a94cf 0x2072535c1d709f5 0x1712536c5c70ba2) (w 0x1c7243ac4ab10ea 0x1c4a537c7130b32 0x112438f4a718892 0x115438e4a738886)) (q (w 0xb341994a759002 0x29cc53a4a77849a 0x29e62cc889e94eb 0x89253dc2490659) (w 0x16645164a7d80a6 0x29f653e822a945b 0x29fe0e581c70455 0x1712540c47108d5))) (q (q (w 0x862541c5d51152 0x17141c586270096 0xcdc4bf88c50cca 0x151c25b851910da) (w 0xd4443d85d50a92 0x125c54183bd077e 0x258219bc3cd0baa 0x21dc432435183d2)) (q (w 0x11c4494854690db 0x25fe3c7813290ef 0x255a541c3cf0f49 0x1eca542c26104b6) (w 0x97c4ab4a8793d2 0x31407f495784b2 0x2a2e24687349513 0x229a2c3c5870699)))) (q (q (q (w 0x12c2453c2fd02be 0xb3c4f744b1897a 0x278e0b389e293df 0x26524f0c16b13c1) (w 0x3c36749958b9a 0x170e2e385c28d9f 0x25e24b2c19512c9 0x12744af4979893e)) (q (w 0x27262e389c892bf 0x108252dc5d514b5 0x173c52f44218326 0x26362ec898c94bf) (w 0x7724c3c5d5130d 0xd2c24241dd82ee 0x29260c98a48890b 0x2532436c5cf10d9))) (q (q (w 0x175436e494d8b8e 0x261625c89848dbb 0x27f20ffc4b703fd 0x12dc36d49fd82ea) (w 0x22de24e88b68db7 0x1d824bac5d112e9 0x171c3644761893a 0x25762e9895c8d93)) (q (w 0x287a3c4c5c90f11 0x125c52d4a1f892e 0xc762e7831c94b7 0x27d2467c497119d) (w 0x125c36e4195832a 0x1cce2e687328dbb 0x17c23bbc5d70eed 0x173c44e49f58936))))) (q (q (q (q (w 0x2a3617e8856913b 0x2a3e2f085f50101 0x472548c8f10659 0x22c208ec005000e) (w 0x13743d94a938406 0x2a5e25584d0952b 0x1c2254cc0210341 0x1cf254dc7ff079e)) (q (w 0x7ca54ec6ed079e 0x2a7e1128a7d040e 0x288c550c2c90659 0x14de1a185369547) (w 0x2a9625f84c10a9d 0x2a9e3ff83571071 0x2aa60d781a511c9 0xb1a278c53709e1))) (q (q (w 0x20e229bc60d0c76 0x16c0f64aab89ba 0x2ab628381ed8a0a 0x2abe37e83d10fe1) (w 0xea628383a90a71 0x203a29cc4dd106d 0x1412558c80d0aee 0x7a45134ab388ce)) (q (w 0x2ade093816c956b 0xbc2156c2ad05dd 0x1b941784ab98162 0x2af60c988ed1577) (w 0x249a55fc2c51161 0x14bc2e0492784c2 0x14bc2c586b89583 0xc5618a81868b17)))) (q (q (q (w 0x60a156c2ad0445 0x12f4004800d001e 0x12f613b86ce8307 0x2b0e42185771081) (w 0x2b16476821f0659 0x1692563c0730f49 0x40c2f34ac989ba 0x3442f34103820a)) (q (w 0x2b2e08b846c81a3 0xbb2566c2570451 0x21411642ed84ee 0x96412f84bc959f) (w 0x17602e812495a3 0x293a092c9af12e1 0x26f42c64a4f8326 0x28a24deca451452))) (q (q (w 0x141a569c9bd0412 0x11ba56ac3a90412 0x13c41d74ad78706 0x2a061f68a8089e3) (w 0x1b662e386d90b85 0x111c2d14ad991e6 0x2b6e2e3898503fe 0x1c8c006800f0e1d)) (q (w 0x1a5a391c7230012 0x2094007800d0012 0x20960f089ec8d2f 0x2b76007800902fd) (w 0x3c00680090ec9 0xf941a64adf8fea 0x2b8e05d8a3895c3 0x2b963cf81d70f61))))))) (q (q (q (q (q (q (w 0xe82573c5d10bd9 0x23cc40d872b0ba2 0x3c004876c8743 0x17444374ae9801a) (w 0x1c4c06987a695d7 0x53c0a986fc95db 0x2bbe0068010829f 0x19a2574c81315d1)) (q (w 0x2084006800f0012 0x188e00786229043 0x2bc610c88ad0779 0x2bce286838309f9) (w 0x19ba500ca010c29 0x17242e2466f893e 0xd5c03f83c095eb 0x2be61ab87f095ef))) (q (q (w 0x1fc2337c3570cdd 0x3840bf4afb80fe 0x221c3d840dd81ba 0x2bf61298330910f) (w 0x2bfe29182650aa5 0x4fa580c1a70455 0x23cc2f84b0380e2 0x2c1e1e687ee960b)) (q (w 0x1f44584c1591001 0x2c3610085b29617 0x2632587c4730cb5 0xc2c3b7498d8586) (w 0x15141e98a928617 0x2274252476f8a92 0x112c228897107a6 0x15fe1e9857e9623)))) (q (q (q (w 0x2c4e22584510cb5 0x1b1a58ac1d109f9 0x112c14d8583135e 0x2c5e19185a90b4a) (w 0x150c57585111625 0x61c58385c50bd6 0x11dc23989709627 0x25a622889689633)) (q (w 0x168a587c477161d 0x640d14b1b86e2 0x275a00cc2170432 0xc9444182fb05f2) (w 0x17c09549d78472 0x2c7e08782f0963b 0x2c862f186190031 0x253c00c841110c9))) (q (q (w 0x178c315844b0c32 0x275c17d861512e2 0xb0415e832503ae 0xb044c240199106) (w 0x22ec54c84d093af 0xe8c28f4a9989ba 0x2c8e35384fa8a3f 0x2c9622584511309)) (q (w 0x4fa593c8f30e65 0x42c2ed4b2980fe 0x2c1e583886e9657 0x1cfa28ec60f0a39) (w 0x2c8c57a460f820e 0x270c30a4af58a1e 0x94412587689387 0x12640ac86ee965b))))) (q (q (q (q (w 0x1b7a597c8010ddf 0x173459746df89b6 0xe41a64b2f85fe 0x2cce1da84ce9663) (w 0x1cfc23d83cf0bd9 0x2cde12a8330966b 0x17b248dc91b0df5 0x23cc40083df08f6)) (q (w 0x7441134b398b92 0xa7e14f88cc844f 0x21aa092c3d30249 0x18642f14b3b94ea) (w 0x2cee4798b3a967b 0xfaa59fc2a70b7d 0x2b221f5c3a50116 0xef43f74b418b9e))) (q (q (w 0x2cae0848b2a9687 0x157a495c1d71255 0x1a6c0c381990af6 0x1ec03b85e4968b) (w 0x2d262918552968f 0x1ef2442c8850431 0x1bba597c80f165e 0x164c3d34b4b8bb2)) (q (w 0x2c860eb8b20969b 0x21ba5a7cb0f13a1 0x17a458c84511636 0x1b2c36b85b30402) (w 0x176436c85f10e66 0x200c3f1815905fe 0x1ef440088f30ece 0xaf45a68ab1101a)))) (q (q (q (w 0x2c6e4078b2f0582 0x1f42533c3e514cd 0xa9c2de4b1b9636 0x25741e1886e965f) (w 0x1b2c324871d14ea 0x23cc40085d90be2 0x2d4624685c092bb 0x4fc052806d01b1)) (q (w 0xb6c16f856311c2 0x7c595406d89f6 0x1a42f18141027e 0x21d4268822909c6) (w 0x13ec0cd81d103aa 0xa2c472850d153e 0x1a9430a887d031e 0x12ac371869d12da))) (q (q (w 0x215c4fd89a0953f 0x2d0a4fdc7bd045e 0x23941e18a7f00d2 0xe0c4fd8b49146e) (w 0x19c440285230a0a 0x273427d49fb8dce 0x11c42af8ae705b6 0x16ac2de85c10aea)) (q (w 0x2734286806c939b 0x17a40c386af0bf6 0x1bec14582fb0582 0x95c5968857064e) (w 0x202c3b38803045e 0x1b04352861510fa 0x1b63de85d912da 0x7ce53e81f30449)))))) (q (q (q (q (q (w 0x2a7c3b485fb834a 0x27ec40484ab00da 0x17c44ae864901ce 0x12c4484880712ca) (w 0x201440187e30b2e 0x176447987bd0ece 0x1b640587a71002 0x1f42357c37d14ad)) (q (w 0xc9a036cb1b00da 0x176432486cb162e 0xbe42f48b1092bb 0x27362d48243047e) (w 0x2a624fdc0db113d 0x90c11f82f9167a 0x1a7419383230956 0x17c4371864912ba))) (q (q (w 0x1d9c401880709ba 0x22024aec7bd0bb2 0xc9c52e83d30582 0x1acc44682fb05f2) (w 0x17642f888570c92 0x1ef43b38803146f 0x27343774a7d89e6 0x1b2c359868f09ba)) (q (w 0x2c1a377c5d90be2 0x1bbc15e89af1622 0x13cc3b388030fc6 0x17642f886b30d1e) (w 0x1ef42cb880714fa 0x1e9c2d5880111e6 0x2736238894e8ddf 0x16f4225857510d9)))) (q (q (q (w 0x29741ec850d0ede 0x1acc26e8857111a 0x2c4a3b7c5d90be2 0x1d9c40187e3047e) (w 0x23cc15e82c109ba 0xaf43b788010bb2 0x1f8c403895d0582 0x200447987671006)) (q (w 0x1bbc40485970b56 0x1b458d87d10f4e 0x165c3d3406d8f1a 0x190c0f689148ddf) (w 0x148c10681931382 0x27e20f6c06d1636 0xf0c2e08471114e 0x1ef43b481cb1132))) (q (q (w 0x1f4440085d911e6 0x1dbe1178b1b0a46 0x1cfc3f783cf114d 0x170437d8471091a) (w 0x1ef4117876f04ba 0x1f4440085d911e6 0x20143578b1b0a46 0x7b60f68b1b0a46)) (q (w 0x7b2357c3e71259 0x8e451b41ed8dde 0x200c3b385ab09e6 0x2c6c40588070f7a) (w 0x1b43e888f31002 0x160a0f6c6ef03da 0x10362d285a9081a 0xb04248c4910a41))))) (q (q (q (q (w 0x215c19382fb05f2 0x18e22c1c5f10c92 0x133c3f7840306a6 0x136c1f2834d0d56) (w 0x154c1be86fb0a42 0x8bc11b82310a9e 0x13fc286839b0b06 0x2d3440684ab14d6)) (q (w 0x201440187e30a76 0x201c0eb85ab0ece 0x1b8c34e896d0d4a 0x20042ec87bd11e6) (w 0xf4c1ec801886a7 0xd4c4058239111a 0x1f8c2f886490d96 0x176447987671006))) (q (q (w 0x6640487bd1002 0xd4e27583e70aa9 0x1f440f686ef0031 0x13fa00cc06d1636) (w 0x1b6255896d0d4a 0x1f4440081590031 0x7b603081328033 0xb2416689e50ed1)) (q (w 0x6419787a70032 0x1d342bb874e89d7 0x160e0f386f08a9f 0x432377c4430945) (w 0x1bca086c5e10bfe 0x8ac03745ff9506 0x8bc034819b0426 0x129c1ed8b188de3)))) (q (q (q (w 0x904193476f8946 0x229e0f48ace8f1b 0x182a496c0470439 0x26ca4aec06f1442) (w 0x2a6c4d949c1953a 0x1bbe37789c108f6 0x24c437c83cd0e09 0x19c421483be8df3)) (q (w 0x24c6373886f0c16 0x149a4d9c2c30e25 0x1fc0a0452783ca 0x215a4fcc0d31383) (w 0x3456e4a378472 0x21ee43d854894fb 0x188a53fcabb05dd 0x140c49e4623905a))) (q (q (w 0x108c065493d80b6 0x11d44b840cb815a 0xda43c94a8388f2 0x12ec25b85a29533) (w 0x2a0c4dd8322953f 0x2b3e1858b189577 0x2b76004800f15dd 0x121e24380c70259)) (q (w 0x2682577c0c501e9 0xb444cf4b1188e2 0x17de2fb80d8933f 0x2c7a589c2fd0dd9) (w 0x175c51b4b1784fa 0x2c6e1ab84d4946f 0x1fea58fc0430bc9 0x1a32596c7f90a1e))))))))) (q (q (q (q (q (q (q (q (w 0x2cf60068009001e 0x34004800f0d01 0x17640af8a8c8013 0x209c3f488b0801b) (w 0xfbc32948b18ef2 0xe141e4819f1687 0x257c43a842d070e 0xd5c2218af7141e)) (q (w 0x1b8c34285c51152 0x2d362708296870b 0x1d7a5a9c14d0e71 0x81453e41138226) (w 0x4fc4988a1696ab 0x59c0b58a0d0df2 0x24c630a887d028a 0x5345abc107027d))) (q (q (w 0x1bec59a880e96b3 0x1d2403f8b58966b 0x1bb25acc7c50ff2 0x20ea5adc14d02ae) (w 0x99a5aec7c703ae 0x1a7a5afc18f0326 0x5344b1469f82d6 0xe9401c83e896c3)) (q (w 0x1fba1d2c0970126 0x5243a043e9966a 0x183e30787bc8293 0x1c5a59ac3910311) (w 0x1c2a38bc15902a6 0x5b25b1c153029a 0x2d96197832d04ca 0x2ca2004c8290011)))) (q (q (q (w 0x1c6a594c7ef0c1e 0x5d45044b6788aa 0x8ec2a4821b09ce 0xf3c22a86ea9413) (w 0x2da625184a516ce 0x12f45b5ca7d05dd 0x1bfc56e4b6d9192 0x2b7622a872c8dff)) (q (w 0x252e38d8a171295 0x2dbe39e847b0ffd 0x2dc6421847b0e95 0x2162581cb030df5) (w 0x128c2528b67079a 0x55c0a986ea90b3 0x22ae16688aa96e7 0x188a596cb2d0ffd))) (q (q (w 0x9641954b75929a 0x1a144334b7782d2 0x219e06986e311c2 0x1b6c2a683051225) (w 0x219a489c5a309b6 0x11140a9894f08e2 0x11862088460888b 0x2ab22c5c1930b15)) (q (w 0x162c32188678a46 0x2d925bcc597155b 0x2af44d0832f024e 0xbbc1788a7d0592) (w 0x2dee464858b097a 0x11b423785710f39 0xbc424289c68ae3 0x121608b848d14d2))))) (q (q (q (q (w 0x27924e3c3cd10dd 0xd242314b7d82d2 0x1e0e5ba878288c7 0x2dd63fe83cf0e0d) (w 0x202c4038ab110d9 0x25344204b7f94ea 0xf345b74b819086 0x233a5b7c4a3094e)) (q (w 0x1be443748cf80fe 0x1f2c0eb883e9707 0xafc2398912970b 0xf0c1ce86cb0dae) (w 0x21bc2f8886b129e 0x29d44038b7f0aee 0x203c3b387e30f7a 0x39c2cc85971212))) (q (q (w 0x244e2c9844502a6 0x219255ec2771579 0x21c64388705147e 0xcb417882610979) (w 0x11ec501873f022e 0x21b44a782b91016 0x20144038ab110d6 0x54c2cc8597101e)) (q (w 0x11544898593088a 0x23ee2f888fa9227 0x13ea51fc92716f5 0x12ac23886a51252) (w 0x20244a7896d03ae 0x201c51f88670f7a 0x165c48484b10b16 0x39c10685990b26)))) (q (q (q (w 0x1154489844502a6 0x202626e88fa8963 0x22489cb071015 0x4ba494cadf138e) (w 0x16644894adf82d2 0x12c4222815308aa 0x12c60a2832e888b 0x1b2c1e983d908c1)) (q (w 0x17c4575894f10da 0x27d4347446189ba 0x99a489c3cd094e 0x183c58149f58412) (w 0x282600e8a088c1f 0x13741ef823b0a91 0x29d43b0876e9607 0x4fc085859914de))) (q (q (w 0x17c4373868f0c12 0x1cb4375815700e2 0x1c8438687190e2a 0x1bbc307470d888a) (w 0x17c4373868f0c12 0x1c342cc895916b6 0x1c8626e887a8e1b 0x29d44a7847b0e15)) (q (w 0x1dbe39684b11362 0x1dbc43dc16b065d 0x1c36222870d0b32 0x210441d8ac31415) (w 0xae42cc8b3a8edf 0x1cb42c9872b0aee 0x1c3422282cf1417 0x42c0848a088e1b)))))) (q (q (q (q (q (w 0xf7c305813f0436 0x18240ab80710476 0x214c3754a098dce 0x29be19689b1045e) (w 0xb24166858b0e45 0x75c30a862b14de 0x1c542c98b790e4e 0x29be3868445041a)) (q (w 0x17c439286b31605 0x1ca44d886eb0b2e 0x2c1e222898b14de 0x1acc3158b031411) (w 0x2df437585f10c2a 0x2c1c16482cd0e46 0x1c6438a8a6f0e52 0x1c6a38cc4451316))) (q (q (w 0x282609f898b80fe 0x1c2c08386e70c12 0x1c64222871516c6 0x13ae0b584ea8e2b) (w 0x18245948931065d 0x13ac30749318dce 0x2de42cc893089d7 0xb3c38c870d041a)) (q (w 0x245a307c5930e2a 0x40447489178956 0x2d645068b75027e 0x253c437887b08e2) (w 0x1b042cc84eb0886 0x1b9c4b686090d4a 0x1c6438685970c1e 0x12c42c98715059e)))) (q (q (q (w 0x253a275c715059e 0x17c43478b6f16e2 0x1c3628786e08c1f 0x1c8a38ac47114d1) (w 0x744501826105da 0x4fc10c87290202 0x1acc304862b1606 0x1c42f886e70c2a)) (q (w 0xcb40b4822f0dd6 0x111439284eb065e 0x1a3c5b2885885db 0xbb4385847b0be2) (w 0x282c22285970e5a 0x279439142ed888a 0x1bac19782c9059a 0x1114176814502ae))) (q (q (w 0xc7623d831c85db 0x17c434786ef07d1 0x1c66449821887d3 0x1a7c2cc895907d1) (w 0x2cf234fc2ed059e 0xf7c5b8472d8e8a 0x1b2c4a7886f10e2 0x2ce440747458be2)) (q (w 0x110c37d880b0e7e 0xb3c4ac887b0e8a 0x1a7c2cc859305da 0xbb416784b10b2e) (w 0x26842918ab285db 0xbc453e8abd0963 0x232450184bd05de 0x2d7c4fa8a288d3f))))) (q (q (q (q (w 0x164c2cb86430d3e 0x13ac176832d041a 0x404506813e8e7f 0x110c405474585e6) (w 0x1a3c253c4a70a8e 0x181c30186f90bd6 0x514196822f0e8a 0x1acc2534745865e)) (q (w 0x86431486251146 0x1d140e886f9141a 0x164c2cc8a290a1a 0x8bc39f818f04c2) (w 0xbb41978145065a 0x262c38c44a789d6 0xbbc17881d10202 0x514253816b15a2))) (q (q (w 0x1114196832f045e 0x129e17684eb1192 0x143411d83df0e61 0x164c51f8a290e52) (w 0xbb427582c9041a 0x1cc622284a7059e 0xbcc30481011411 0x164c51482070dce)) (q (w 0x1cc43758b7d16c6 0xb2416782cd0e46 0x13ac22282ed094e 0x984321869e85db) (w 0x2a72222c32d0b2e 0x21bc253ca9b08f6 0xf7c3a544eb929e 0x15dc436469f8dda)))) (q (q (q (w 0x32e15480ca8dd7 0x2d82154c49b141d 0x2cc55c44998932 0x1cc624d8af68e47) (w 0x15fa39fc5d71105 0x125c4b4457f8b92 0x1d162e78a5c892f 0x1ab2438caa511c9)) (q (w 0x12e428e46ad8972 0x147e25c851e8a3b 0x124224dc49b13f1 0x174436644918972) (w 0x220e2ea89be8d9b 0xbca24fc49f1425 0x12744d5489388ce 0x125624a86ee893b))) (q (q (w 0x125a190c5d70641 0xb2456244978ba2 0x21762e4885c8ddf 0x1b3a472c3cf0779) (w 0x23b428382ef0982 0x1fdc51e88649263 0x1dbc41a49698ff6 0x10541a487948edf)) (q (w 0x29f21a4ca390802 0x1b3c5b54795840e 0x26ae26e88829317 0x22fc2df89b90b0d) (w 0xb241974197832e 0x26fe28788168b0f 0x1ec03b83f306b5 0x13940a0842f0862))))))) (q (q (q (q (q (q (w 0x21b42d180d30936 0x1dac3f28a730e3e 0x185443e85f10d96 0x19721adc6e30d0a) (w 0x21b43a2843f088e 0x165c0388815093a 0x225c37e88470e82 0x1acc43e835b02d6)) (q (w 0xc6410685f10c2a 0x20443b587e5028a 0x1b6a1adc2ed0aee 0x145428b83ef04da) (w 0x12ac535899d0abe 0x1b0c2e286a70aee 0x98457443ef8dc6 0x1efc5018abd075e))) (q (q (w 0x1f94106881707de 0x136c43582b90ed6 0x17c436585770b46 0x8721f7c2ed103a) (w 0x6142af81df0992 0x188431982c714c6 0x177c2f080030c76 0x1c7c44b8741020a)) (q (w 0x4fc06a80d701a6 0x1dac3f281450c16 0x185443e85c50c4e 0x126e0e086e30d86) (w 0x41c38f88970e81 0x4fc24d851781a6 0xfbc2798afb0c16 0x51418c886b0b46)))) (q (q (q (w 0x21f42f886cb0aee 0xfbe176881d0c2a 0x1b64319831304e5 0x41c23f80030ac2) (w 0x35406b8427020a 0x1274305813f12e2 0x225c37e874100e2 0x29d421f844702d6)) (q (w 0x1b8c43e86c307de 0x20642cb88150c2a 0x207440d857706b6 0x1f943b588111002) (w 0x164c0a282ed0632 0xd6e242816c8627 0x4fc0e8810105e5 0x1af4315887d0432))) (q (q (w 0x28a442a850d0a8a 0x11141178b5f1032 0x1c41ad82cf065a 0x514176820d0dfa) (w 0x127c3f843138626 0x2be457d88b687df 0xc4c0b58a750e3e 0x20040a28597102a)) (q (w 0x145c09f431385da 0x1b9c30481450c16 0x1c7c06983ee888b 0x111403886fd02d6) (w 0xc6440083130f7e 0xc4e2c9814505da 0xbba1f7c0d312c5 0x253455542af855e))))) (q (q (q (q (w 0x28443f8449b91f6 0xfb4534451790aa 0x1886167832e8ac3 0x207453a897b1299) (w 0x188418982ed1036 0xc4c197465d8626 0x1e5425e82ee8d7b 0x23245148ad30a56)) (q (w 0x139c26e8b208a57 0x23ec40b857b0c4e 0x7d42108b3b0b8a 0x20643df8ae914ea) (w 0x14ac3b588111036 0xb341678331045e 0x161c17686bd0572 0x2ba2295c3130cba))) (q (q (w 0xbb429588d51156 0xc4e2c983130b0e 0x14ae53a885511f5 0x219232ec24d11ad) (w 0x28e235ac7450d6a 0x69446546bd816a 0x20744a6881a8f2b 0x62c042816c908f)) (q (w 0xab4179811b022e 0x24c20c5c1e1104a 0x110c3df42ad83d2 0x59c53a47bd8f7a) (w 0x51437c83e910de 0x206428b86fc87d3 0x8bc2f886b307d2 0x145e1968253065a)))) (q (q (q (w 0x211c1f481690c1d 0xb3c53a82b9028a 0x165c18988d70a2e 0x145e001893a87d3) (w 0x126e47d849b0a71 0x1d2a29cc92915d1 0x1ba307c72907de 0x211a412c2cf119a)) (q (w 0x136c2aa83c310de 0x233412a82b911f6 0x209453a814500de 0x21c21f4c31307d2) (w 0x11ec2a744f189e2 0x1e0a2a7c5b70b66 0x93419782b90592 0x18841988a750492))) (q (q (w 0xfa618983e911ae 0x5265ad81490df9 0x1ba24dc49b1701 0xfbc3a345b7966e) (w 0xfbe40387c30e4a 0x183e405860f0f8d 0x1f2c3df896f0e6d 0xf761ee865a8c43)) (q (w 0x1e0e40e8443101d 0x1d021f4c59307d1 0x16641f44147828e 0x2096255883e87d3) (w 0xf760c383d707b9 0x16c2423ca350e81 0x2d5c3a745b1930a 0xc4c03748718f96)))))) (q (q (q (q (q (w 0x94c1ad43138b32 0x4422189aa86b7 0x227c30b86810cd2 0x514106835b01be) (w 0x23b40f38253045e 0xca437782b70162 0x92425e8ad305e2 0xfa44648313049a)) (q (w 0xb340c58b6c8023 0x441968aa1059e 0x1e52008c31307d2 0x62e21082ad049a) (w 0x44198858715a5 0xc4c321818b0b32 0x2594551401187d2 0x420c5c92704aa))) (q (q (w 0x2324189818b0b26 0x215454b401187d2 0x206440d8815102e 0x8bc4d28744855b) (w 0x17ee12685fa86b7 0x15e41eec51307b9 0x21b43a282c50a92 0x1c7c29586fd10aa)) (q (w 0x20443f2876b102e 0x17ac5c1881b102a 0x2062162ca750b8a 0x8bc16285139706) (w 0x29d429c828b065a 0xc4c0a28a7b0bf6 0x94c19642c58022 0xb1618982c50c2f)))) (q (q (q (w 0xb1c1ec863f1505 0x15ec42684d1036e 0x1374404886f0946 0x2ba42558a9f10ca) (w 0x188c34b80091042 0x216c37388a30e5a 0xf72377c6e30d3a 0x1d142a48579036e)) (q (w 0x17ac42a886d1012 0x1f9440888150b8a 0xab437e88190ed6 0x8bc5c1881b102e) (w 0xc64377828b065a 0x29ec2fd86e30d3a 0x2ba2156c0110626 0x201a1eec7690886))) (q (q (w 0x110c40584431236 0x258c21484ce8ddf 0x205c3a088550956 0x200440c881b102a) (w 0xcb411786ef0f7e 0x39c0b58167055a 0x1b9c3048145058a 0x17142f586e30d3a)) (q (w 0x20241f742ad8022 0x217c38042c58c1e 0x1b9c451852b1012 0xf5445843ef94ea) (w 0x138c482857b10de 0x210440c870509c2 0x2cec47d83ef106a 0x5a453a86e310b6))))) (q (q (q (q (w 0x29d429c81f5058a 0xb343738609028a 0xab415c82c9059e 0x185c0b641f58022) (w 0x15d41ad42ad8626 0x5145c1881510da 0x144c2e285eb14ea 0x26c41968a75028a)) (q (w 0x2082156c3e9055a 0xb2416680091012 0x108453a82ad0572 0xcb2156c3e903ea) (w 0x2054436857506b6 0x17142f582cf1706 0x514156816b07d2 0x514156816b0a26))) (q (q (w 0xf7c44e8ae6858b 0x1f8c40188070df6 0x17ac22584510886 0xf5c2a442cd8b8a) (w 0x176c46f88c50de2 0x5c035842901aa 0x1114223843f12c6 0x1dac3a086fd10aa)) (q (w 0x200440a88110fca 0x18240a282cd0f7e 0x17ac371869d0dce 0x110c40c406b8b8a) (w 0xb1403582cd9016 0xc64156816b02ce 0xfa427980110b56 0xcca035c59303ea)))) (q (q (q (w 0x25ec40441f5849a 0x22f453b80091042 0xf7403585870626 0x1ac53b88bd0b0e) (w 0x1412035c5990626 0x17ec2918b4907d6 0x288c2db864311ce 0x25945528aa10b26)) (q (w 0x1ac189820d04aa 0x462cb83e90022 0x1f22035c15710bd 0x1f2c3e387c30dd6) (w 0xb161618776855b 0xb3e3af82c30e1d 0x1f743f086eb0fbd 0x28bc3e743138fb2))) (q (q (w 0x271c365896886b7 0x4418981590be2 0xc2c4e8885687af 0xf764a78b19161e) (w 0x1b2c2d184e102b2 0x2e042f882c1057a 0x209c42188351586 0x1bc1eb87790fd2)) (q (w 0xbca1f4c0110626 0x15844ce43eb9222 0x25bc25584710e96 0xfbe41a883b129e) (w 0x1a021f5c1e707d5 0xfae1f581e913da 0x21041f5815907dd 0xfa41eb88431586)))))))) (q (q (q (q (q (q (q (w 0xf5e32180110626 0x16921f4c5990599 0x272426e86c913ae 0x1d9c3f188071562) (w 0x1b2c2cc8a2d0f06 0x110c00885f10c92 0x28b21f5c4510896 0x110c1f585991612)) (q (w 0x164c1eb83e90022 0x110c2cc801887af 0x15dc2a085b287d7 0x20e441b82ff0e66) (w 0x26bc17d885687df 0x104432d8971030e 0x1374426884f10da 0xf4c1ec8a9f07de))) (q (q (w 0x1b5c34e82c1057a 0x126c575894f0d96 0xab40ac85f10dc6 0xfbe00883d70626) (w 0x1b6c100815910ad 0x11dc23985a30b66 0x1b6436586d7057a 0x1fa43bc85f10936)) (q (w 0xbfc4208ac3106a 0xfbc00883131086 0x441f583d7055a 0x1f3a156c59307ae) (w 0x2c5c3af4313879a 0x244c3e743d78b06 0xfbe51685990fa2 0x4c423886dd0f9d)))) (q (q (q (w 0xbc413e818100be 0x514444814d0e72 0x1ce408781128843 0x28b42104113829a) (w 0x108600883ef0226 0x1fda222c56b14bd 0x16c179449b879a 0x1664289c00b140a)) (q (w 0x9f40bf452b8b26 0x14ac29cc2f305e2 0x15d423884448a57 0x17c4436894f0d66) (w 0x158608d852a888b 0x46453c89130ec9 0x27ea2b0c52b0ac2 0x46453c40e381c6))) (q (q (w 0x1584221852b0236 0xe12210c42102b2 0xe4441d87fb00fe 0x1fa43bc880b140a) (w 0x1664420800b104e 0x108441a806f0b26 0x46434043858a72 0x10841c2852b8236)) (q (w 0xaf425c8a92870b 0xf4c426884f0582 0x223434e873f14be 0x1b8c51b86490d66) (w 0x108626e82390be2 0x111603783eb0889 0x11c424688dd0321 0xe0c46787f68323))))) (q (q (q (q (w 0xfac11c819108da 0xab400883ef088a 0x1c820c8c38500de 0x1541d283cd045e) (w 0x123402f846d0f9e 0x1c5c444814d0e72 0x6440ac81450fb2 0xfba1d2c2ad0022)) (q (w 0x123c09744458022 0x15ae3eb80390ac3 0xb4400780610255 0x30c2b580f50596) (w 0x222406d814d0e72 0x1d7c22281450e2e 0xe9415680110fae 0x11842bc886c874b))) (q (q (w 0x213421084b90896 0x1acc34e83d914be 0x8e42f886e30e42 0x59407a442189ba) (w 0x5640c844458186 0x45439c4191874a 0x2d4a1d2c3ef029a 0xfbc1d2875f0222)) (q (w 0x15ae46e8a36874b 0x6441d28421022a 0x16ac0378011070a 0x4442b54583855a) (w 0xe942d584210cd2 0x4415683850322 0xe940ac858300de 0xf020c8c0110322)))) (q (q (q (w 0x13fc03f821d099a 0xe4441d8b5d0ff6 0x8444e143a58706 0x1d2c09f82fd001a) (w 0x11b42468a190843 0x19c431586a5074a 0x1b9c30a896d0c12 0x1f1c00887dd00de)) (q (w 0x10b41ab87fa874b 0xe141d282ac8ad7 0x10821d2c191106a 0x1bc3738609022a) (w 0x108608087c70fba 0xe922c1c07f0ff5 0xe140c880110842 0x6439887fa874b))) (q (q (w 0x11b4235838307fa 0x1b9c338894f08e2 0x1086340801107d6 0xb0c2ac842d01b1) (w 0x23ec2d18297099e 0xf8419e84e106d2 0xc36286750bf2 0x1ec03b8b470bb6)) (q (w 0x238409f807100fe 0x1824343869d073a 0x1b8c575894f0d96 0x1fa43bc85f10dce) (w 0x10841f58101013a 0xab42d583a50d02 0xe1400887dd00de 0x1f740ac8191106a)))))) (q (q (q (q (q (w 0x1d1206cc0110322 0x26bc2f488570406 0xb0415e841112e2 0x2134427880910da) (w 0x1b8c34e86b309ba 0x6462f886cb153e 0x253c1e983d90fee 0xfbc1f589c715d6)) (q (w 0xcf64bb8011052f 0x3620f5c1eb0d75 0xf640c8433d867a 0x646575894f07a6) (w 0x26ec5a5438587d6 0x8fc3a388dd1506 0x2b9c44681150486 0x207c3f387710be2))) (q (q (w 0x114400883ef070a 0xfbc1c2849b15d6 0xcf619e80110236 0x192411f83d91575) (w 0x17c442b8aeb129e 0xe161c283ee874b 0xa5a1f7c1650255 0xa5e19e80110a72)) (q (w 0x10860f4827d05ed 0x19a40c8844314f1 0xcf408c81918ebe 0xe9224dc2970022) (w 0x1d1c46e800d0486 0xa5c0c883eb0222 0x1f6440f87e70ee2 0x4419e83850f86)))) (q (q (q (w 0x5645a941918936 0xa5c0ac83d6852f 0x51458e8296867b 0x1f3a1c2c2870542) (w 0x134c1ab83a582b2 0x11aa1ebc2b70336 0x10bc1f6849b891a 0x22241c283d7019a)) (q (w 0x164c00c8443052e 0x1b8c34e86e70d0e 0x110c40482b909ba 0xcf619e85990032) (w 0xcf41c2c1590fb1 0xf5e0ac875e867b 0xd1c2b0433d867a 0xae422280f90072))) (q (q (w 0x30c00c84431012 0x36c14b88890b32 0xe1400881450e2e 0x4419e800b0a72) (w 0xcf60c880d9055a 0x44a2b0c115052d 0x123c2df411382b2 0x111407c8039068e)) (q (w 0x21b415c85750b32 0x222438b81451012 0x2b41f58385052e 0x158408983d70162) (w 0x6441568011067a 0x45408883d6815b 0x5c05185da8227 0x11d409f8869118a))))) (q (q (q (q (w 0x1d2c50c82fd0932 0x182441387e90ef2 0x2520c8c7c70dce 0xb0c39481650072) (w 0x100c208834d10d6 0x125c0c8811f0d12 0x13c1c787fb0df2 0xf0c1ce846d00aa)) (q (w 0x1fa44a78aeb08e2 0x1a3c01f8829104e 0x16ac4bb83e90be2 0x202a027c0110fba) (w 0x11ac1f683fd0ad6 0x1b9c343894f08e2 0x14e4340801107d6 0x20d406c82ad009e))) (q (q (w 0x36608d804f815a 0xb0405181f71201 0x2d2c43489c3057a 0x4543a582fd001a) (w 0x2384304813f002e 0xfc06c87c70dce 0x1fa43bc80110fba 0x13c08080ad104e)) (q (w 0x61c00b8b1e81b3 0xaf416081f7027e 0x345a589c30c12 0x1d2c17e86e711c2) (w 0x27408c87c70222 0x443ee80d90d02 0x2b441387e90ef2 0x1f740ac804f0202)))) (q (q (q (w 0x17a2027c011015a 0x20c56640ad85f6 0x7a40c082f681b3 0x13841ee41918842) (w 0x25344e485a30582 0x1924371885b0aee 0xb043c642ad8be2 0x5e41748758867b)) (q (w 0x255444c434782ee 0x216c23883c3123a 0xe3e371894f15d6 0x1b6a1f4c58b10cd) (w 0x27242d185b30402 0x11cc2bb82ff0e66 0x17c436b86cb0c92 0x1086437894f073a))) (q (q (w 0x123e12881a50449 0x27441ee86591531 0x1ccc23989c9046a 0x1924221886f129e) (w 0xf7637386870be2 0x14e224cc36909a5 0x2a9c216456192ee 0x16cc26d85508ad7)) (q (w 0x144c29c45518b46 0x191c15686788a27 0x16de331866902e6 0x144a0dcc5770371) (w 0x245c3ed45138b32 0x641fe82ce8bf3 0x1f6c21680e70722 0x9b425584c7058e))))))) (q (q (q (q (q (q (w 0xfb431f85dd133a 0x138c235846d12e2 0x11c423b847306e2 0x25344a7886f0b46) (w 0x1b2c2bb87d50f9a 0x1b9c34387b90be2 0x1f8451686e30d86 0x1172167c7d90fbe)) (q (w 0xf0c200834b068a 0x13c005859910de 0x17740bc82ac8697 0x2e14036883e855b) (w 0x27245a7445d855a 0x1dc43e18839132a 0x21143be83dc898f 0xda4263845d0f92))) (q (q (w 0x253c00c842d066a 0x1b9c343864910de 0x1b2c54f86e30d86 0x16dc45743dd8be2) (w 0xd2c1ee83fd08bb 0x11ac23683ed0706 0xb3c037894f08e2 0x1ff21a5c0110a26)) (q (w 0xda42638357055a 0xfb42168aa7066a 0x1b0c2388a9f08d6 0x21bc32486cb0d0e) (w 0x17c437386e3129e 0x1172156c06f0032 0x11ac23683fd0722 0x1bc1a582ad139a)))) (q (q (q (w 0xab60088513059e 0x144c156801107d5 0x17a45868856855b 0x5ec19d8b190616) (w 0x11ac1b883ed133a 0xaf416085a3153e 0x253436586d708e2 0x15dc2f8894f10de)) (q (w 0x66c24c8b0e8677 0x7440ea8225030e 0x16b42ce838309fa 0xc8c2a8846d0582) (w 0x1a9423883c31392 0x192436586d70d3a 0x25b44a7886f045e 0xbfc39985f10dc6))) (q (q (w 0x20ac3f5877d107a 0xd2e19d87c9106e 0x75419182c10921 0x13fc27c857b05b6) (w 0xfb41c1899d0ac6 0x11c41ce846b08da 0x12ac32486c30d4a 0x1b8c4b6894f10de)) (q (w 0x21143e5883f0be2 0x14ec1a588390f02 0xfe459884448697 0xe4433c8b75016a) (w 0x11ac236872b0572 0x11c43a6898d0646 0x253c437896f0c92 0x1f2417f882d0be2))))) (q (q (q (q (w 0xd2c32185250676 0x15ac00c433b859e 0xfb41c888af07fa 0x1a1c238846b08da) (w 0xd2c19d86e7129e 0x13c28982ad059e 0x4428983eb0022 0xb3e15185be855b)) (q (w 0xcee3ec85f90fbd 0xd2e1ab89170ff1 0x10042ed84031189 0x3541c9800b007e) (w 0x10b400f83350ee2 0x1ff21eec3ed085e 0xda41ee83570696 0x11b44dc83ed085a))) (q (q (w 0x11c41ce8a9f08d6 0x1b2c34386c30d4a 0x25b41c7894f10de 0x110c2f886e70dc6) (w 0x13c15685990032 0x3ea156c5130022 0xab21a5c37706f2 0xec1c042ad8b26)) (q (w 0x11ec36c403b89de 0x19e4457875f0622 0x45c08c811b0d1a 0x1f8423d873886ef) (w 0x2e144b7874886f3 0xde446c89c303ae 0x13aa1c0c621129e 0x4541c0806f01b2)))) (q (q (q (w 0x108202bc10100ae 0x1d7c323866902e6 0x5ce3ad8679115e 0x1a443885770aa1) (w 0x7440fb82291122 0xc8c146822f0376 0x236443488571386 0x18241bc83c3153e)) (q (w 0x21bc32486cb0dae 0x17c43738621129e 0x274088838100de 0xddc080805702e6) (w 0x13c008837707d6 0x110c0dc4057855a 0x1d7c44f831108f6 0x1a342cc8679115e))) (q (q (w 0x4448881170232 0x6e602b8643055a 0x21c21bbc1f71121 0x153c12287ed168e) (w 0x18340c3851d0c5e 0x21c0fb828d0582 0x270c42b88690646 0xe7454f88d9094e)) (q (w 0x1b2c36b860906f2 0x253c43786210c92 0x13cc1a385f10dce 0x4040b9809d0222) (w 0x6e41f586431222 0x13c29d801100ae 0xae415b4057855a 0x11c43cc818102fa)))))) (q (q (q (q (w 0x110c470894f019a 0x40408c811b14f2 0x16fa04ec057055a 0x25f402c4111924a) (w 0x11c40b9c9b90f2e 0x166402b804f129e 0x12c404e801107d6 0xab4027864300ae)) (q (w 0x1ba405e40578b26 0xc0c36c409d84fa 0x70427082c71632 0x1b2c2bb894d0b46) (w 0x126c3f041b98be2 0x179c31d81b9048b 0x10c44af80d70bbe 0x64200844306b6))) (q (q (w 0x1d743ea87cd007e 0x1ee43ef86e30d0a 0x121c1c280e70b32 0xa5c0a2871700be) (w 0x15c44483d70a26 0x6e602b81590022 0x1c5c06180db0139 0xfa419d409d852e)) (q (w 0x4ba156c643091a 0x111401c833b8f1e 0xab43f0894d0572 0x1b8c4b686c30d4a) (w 0x5143eb87df145a 0x1c5c06180db1112 0x15c0dc809d052e 0x15c0ac8011009e)))) (q (q (q (w 0x6e61ad842c813b 0xa5c08985930139 0x1f5a04ec0570022 0xe457042ad82b2) (w 0x20c0268487012e 0x13612b80d900be 0x222414b82ad0a72 0x51404e80110e2e)) (q (w 0x1b3a041c04f00ae 0x11143ed803714b2 0x25342af82b90956 0x9e412282690aee) (w 0x36606180db017a 0xfb41fe81b90031 0x1b8c34286c301b2 0x4451687df0022))) (q (q (w 0x1341eb81590c86 0xa5c1c282ad028a 0x13c04e87171112 0x20e00880570106) (w 0x20c1ff82810179 0x1341eb80db0186 0x1c5c04e8145009e 0x15c15682971112)) (q (w 0x15c14b81130022 0xfcc5a1404d8022 0x20e13e82f080af 0x276005811b1409) (w 0x2f625f84c10a99 0x1c2206cc25b14f9 0x53c38f40db80e6 0x11396e6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1080962878159519856),(6,3579091724402713559069),(7,1026919682631073939),(8,106115154051166),(12,117660630597718),(29,4888595568657767060404891605606545),(38,8486326506314072334430),(39,72544035503384064554704990),(43,19109680895795185690677187267669344262),(44,128657626120396),(46,386605299826214757733571640212996262854666),(53,12987016787982040104977),(54,38689869460746878073782314),(55,11677712430),(65,102816619380883),(78,1089988771125354635),(86,1012665177679282912195445588002),(92,14765605011),(94,16175112400),(101,134700644655253),(104,123615100178949695544115210),(108,72846193216372715340259496),(109,1134986279256711183),(110,968367938397724810),(113,6752197464743073595478),(129,15089733908563463725062),(134,163425615864559321056148537350),(136,9335142493367498858642),(137,10201727009),(142,102265051635847),(144,212523165492200682788326650029407069528578917757329434),(145,1058448728716075162),(146,153824247165813226898073070772647151149090),(163,85768349687833),(164,10470162465),(185,9335142504913713201366),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124806650757288),(195,14905419600110310195234),(196,92918531571846),(197,76473450457222094878335151),(200,71031291808897980798419078),(202,1085497268004839597),(203,139104395788469),(204,194620672491619),(208,1324083581899038726),(209,1324114368224616454),(217,1035927981128999046),(238,163425616307353245215308726278),(239,10994736881380184383498),(245,129207784300683),(246,8117346603139205333137),(247,1053944579064430763),(248,1053937981860438154),(249,8633913992795529773222),(250,869295894897696928),(252,16616688737389691836617105506075492358),(255,309519165997612314212440637474),(275,792729752825872427),(312,13651113095329265180691),(313,1378133375302656018),(314,1378164161628233746),(322,1089971177462849682),(323,1089973376486105234),(324,1089973376620322962),(330,12214198287),(331,105563586043937),(334,126034796609696959604080660),(335,1085473625216540847),(340,12322888959833724805134),(342,125906967076897),(343,102816753836202),(354,34155954829744962843967513),(358,131955757547609),(359,139102986346675),(372,4722789853673566847002),(374,7121267441558950232111),(389,123617277192009961460531234),(393,864753257372328000),(394,1000293334364073782189368819741),(398,114852565067384285721010205),(400,517282369375238866231122870084985850134562),(411,2535581006945450578930107907694606),(413,8412616105508497211540),(414,11806492703663296086033),(416,14794739153262386675778),(420,8929278091646307811466),(421,7416487435122425118868),(424,1103511113872875695),(425,1085494517279621265),(429,1035945574924869696),(430,12027736550504451858438),(441,121509659500722),(443,282280554021248162594078130194),(446,132506990485680),(447,128107669012692),(450,1035933474257379361),(452,1486230763086635018),(453,1486246156249423882),(454,139103993348301),(464,1089954680358535200),(466,105559626465313),(467,14094540954),(468,9298240006267967209642),(470,1026935627563204762),(471,9298244509318241452204),(491,7084207325725359611937),(500,76473487400253688703828142),(503,5792971277609987088524),(506,1522263958689046546),(507,1522279351851835410),(516,139104529899677),(518,931043344366755119139970809908),(519,15089733922307694616582),(556,1026940026482163865),(559,14564376728),(560,174245177209929659887976373078903484858400),(561,119310770569368),(576,247617025508219547944967749660),(578,1139543760994525341),(583,1085468127255675049),(584,307042983687456028022492430370),(586,871585955739576174885965848608),(587,1585320400450560032),(589,139102315061402),(590,1012721393541574235948188934158),(591,576504186167099414),(595,9297861653862831333457),(598,16242262243),(599,15705358563),(600,1139543212648317083),(601,1139540462862491827),(606,8412557571359201657000),(609,4722803380417313587217),(628,931039717589260245355782144072),(632,76171219020333934464827560),(651,163425616528745694349412614150),(654,277331515939561726010775109666),(655,307042076882487431396084695084),(656,13429788193594314162220),(658,132506923581645),(659,1085496717980688557),(661,1080966725309087856),(666,1080994218401956012),(667,247607352773352924822072737816),(688,842273747377537158),(691,16443400372),(696,76171292834334577591214234),(702,129205167038618),(703,13577366650333038387277),(705,131948911910927),(707,106115154485408),(708,138554908754132),(709,139104463233197),(710,134706416484532),(728,2329668603827925542803029412029136331589442111276283396130),(733,12550815901),(737,1711436585595797564),(738,28455207006),(749,14351864145614343323654),(750,1666400589322010674),(751,14499438098204019736582),(752,14647012050793696149510),(753,14315123789751604543522),(754,14942159955973048975366),(755,15089733908562725388294),(756,15089887040847405711394),(757,3481969),(758,4722803383716721328160),(759,3547451),(763,14462634676551925514246),(766,3514649),(767,100065222598737),(768,3514653),(769,3383583),(770,2810143),(772,3514655),(773,576512431497592846),(774,14499591230488700059682),(776,14794739135668052885538),(777,14499591248083033849922),(778,28992077918),(780,3186983),(782,111838108835827811588161620),(783,3186987),(785,1089970077414260850),(786,3383599),(787,3481903),(789,3547439),(792,3186995),(795,3350835),(796,14647165200672710262850),(800,3416379),(801,16242229475),(802,3350845),(808,3547457),(809,2028448957264014187361744988487686),(810,3285329),(811,3318091),(812,3318099),(813,14942313105852063088706),(814,106114751733806),(816,13556752411),(818,3187019),(822,3383631),(823,31133049944370581350858766),(824,3514703),(828,1089951383434608754),(830,3187027),(832,1080944184179867760),(834,3449175),(835,3514711),(836,307039356319737415769300418588),(840,9335137998015148269772),(841,316947712484917913868309037088),(842,2596428235151942711924782415609888),(843,1053941280395296874),(846,3449191),(847,8855139796093801996316),(850,3416427),(851,3481963),(854,277331515939597768003812868140),(855,1085497268072161425),(856,1085497268072095913),(858,4280153591239049674800),(859,15200693613226860347424),(860,139104597450925),(862,1053926985334677642),(863,3383667),(864,3416435),(865,3449203),(868,37783212016548400826400833),(870,35062427860561294573109280),(871,1026919683100868776),(873,96718788228419618752167965),(874,129207381500043),(877,259998541189180248672323338274),(879,132502963200105),(880,4722929496601989464156),(881,28186771550),(882,1053937981860438171),(883,28723642462),(884,14161502355),(888,51680335159311),(892,131951059804241),(895,810742502202146832),(902,38690238436166247341867100),(904,1089992070465749194),(906,115461271560285),(907,105563317608481),(908,28411527860067136100843534),(913,12550594707),(920,12322888959833657655343),(927,11806425149669892284448),(930,1657386792527913008),(936,1085473625417687185),(937,114852675792873178171670585),(939,100065357152390),(944,1012721393541574235948188811274),(948,963869287847886934),(950,80273610948704),(951,916151800327122249307646722098),(953,123616539322239865447612450),(957,827043686533885356516693344326),(959,12953452601),(961,138552827412569),(963,1089988771796639931),(964,13577366650333038239821),(965,139104530170037),(967,125359158263965),(968,14765211723),(969,846853145309238579751365017670),(971,8929278094948869767372),(972,9335043363590107758648),(974,9298240006267967611082),(990,117660227149882),(1028,4722875446258695864376),(1040,1035926881885814886),(1042,9298212923639857995875),(1048,7121285487298574753916),(1059,85772108242972),(1060,13429788191944845393964),(1061,12322934001327489499206),(1063,196819561537571),(1064,125359158403281),(1065,1360113478899417105),(1066,126451421356128),(1067,4722789856972772868128),(1068,871582328814471303772095873056),(1069,3449209),(1070,4612194984015461744688),(1072,12987084341976047943712),(1073,1585320401054597185),(1074,1693417239149863000),(1075,76473450479738993033724076),(1076,4722789854223926706202),(1077,576524530286788664),(1078,522479686094930008),(1079,4722803383716452892704),(1081,3481959),(1082,38689869460746878073749542),(1083,111230510033570062058258480),(1084,1026940026280878283),(1085,106115221364881),(1086,3547423),(1087,1058448728514674830),(1088,2515288693821595256373964144181282),(1089,279805884528897659532103385105),(1090,1292559484488859662),(1091,91282533276818569756532750),(1092,12886081569),(1093,111225898279984445247660080),(1095,1094477525801844870),(1097,121509659500714),(1098,139104596893867),(1100,1139543212648366288),(1101,1139543212648317130),(1102,500916249433730844048614312445708524388418),(1104,55314591967526261657600136),(1105,3514721),(1106,37783175010446620269936672),(1107,8670811983992216232071),(1108,3481935),(1109,1085473625350676640),(1110,2744623),(1112,594245071879327059109264850984),(1113,1139531664957218976),(1114,16980418780),(1115,3247018808625516978190),(1116,963870386218524806),(1117,1612350795918622790),(1118,106114617548960),(1119,139103523545288),(1120,14362787929),(1121,3416445),(1122,14315123807345938333762),(1123,9334921798841869369497),(1124,2072805),(1125,1058448728581857446),(1126,132504104665263),(1128,1572993),(1129,1491073),(1130,132504104575136),(1131,1425454),(1132,1134992872366907451),(1133,4612109392529710120989),(1135,1612350795918393382),(1136,576512431497625622),(1137,1053905541636317280),(1138,100948885029553636389298190),(1140,1035930179346415643),(1141,1966209),(1143,132505715417264),(1144,101717040799896),(1145,95),(1146,842261651407437968),(1147,76171219020309195453202601),(1148,12550750259),(1149,576517933217022008),(1150,102816753819802),(1151,869294795721539736),(1152,2028404384168011861222355525255174),(1153,2170465435547780508135207559380998),(1154,13872528067409711112248),(1155,11142315338119445266446),(1156,933974),(1157,1761394),(1158,828762947891413043),(1159,8633913992245169733770),(1160,129207784136843),(1162,1139543212648317098),(1164,16980344949),(1166,1139544862318485724),(1167,1139536064144818376),(1168,134706416525492),(1169,120960373448851),(1171,132504104657065),(1173,38689574254271261716135983),(1174,11142045110595588571147),(1175,132506722107441),(1177,115462278439051),(1178,138546317779022),(1179,13577871088677286715472),(1180,133605092835482),(1182,15906463915),(1183,8634112159971199967296),(1184,1914056233065988110),(1185,1094477526070542490),(1186,14564376781),(1187,100065222189071),(1188,100067236249615),(1189,86445058993886516537311264),(1190,563013181648863288),(1191,4722803383716721393696),(1192,15975456864322930016288),(1193,7505387856700126030729720984199195),(1195,869294795721678993),(1196,106115221397657),(1197,132502963167313),(1198,58034859384952284955017238),(1199,1540294300318351379),(1200,134702725243050),(1201,10551960980964577091606),(1203,13577312604388730871887),(1205,869295894494970001),(1206,27918336094),(1207,38690238350587407785787421),(1208,15052993570294320398402),(1209,15200693646216236204092),(1210,35062686128492424460894240),(1212,1288072926284955665),(1213,12953321529),(1214,139102986608851),(1215,8412616105508497162380),(1216,792729753094414482),(1217,2271889873848535090615370251567138),(1219,111225787599529900205940815),(1220,12550619187),(1221,1026923531458674856),(1223,114852675792886373922201692),(1224,132504104468625),(1225,96718788498638895130804256),(1226,11806479192865622065184),(1227,1089973926376145066),(1228,12322848430735546228806),(1229,67963555842068352477073370509482319890),(1230,4722888963654916227154),(1231,65288746528717261354746001),(1232,139104396075228),(1233,1630361895557636173),(1235,8670987639222433071242),(1236,2271877479334687806636249575604240),(1238,1026931779137937562),(1240,106115221397649),(1241,100065759207481),(1242,13355924648406880313355),(1243,1855553423006302296),(1244,139104395952333),(1246,9335142504363957059756),(1247,1053911039865626720),(1248,10551960991960700026902),(1249,4722789854223926640666),(1250,72846340947973834312122568),(1251,38689795628729638756933664),(1252,1441220604597805088),(1253,117269494144196338226946082),(1255,96718788228419618550841369),(1256,122105197422654854925770786),(1257,12214083609),(1258,1666400589322141778),(1260,12550750365),(1261,792729752825897095),(1262,129205167055002),(1263,133603213615274),(1264,106114214731921),(1265,106115020071065),(1266,106114483224721),(1267,8117409653533988520083),(1268,100063142223953),(1269,1040428282691272873),(1270,12550750355),(1271,106115288629401),(1272,1765467131706925062),(1273,1103514961828012178),(1274,8855504605810728960144),(1275,114852675792886373519163437),(1278,2089335797133173826439968242941962),(1279,1878064824006098994),(1280,4722789847626051567654),(1281,132504104665261),(1283,1089992620221554834),(1286,9664061455),(1290,7674710322558048206881),(1291,102265051004955),(1293,85768349900827),(1294,871548477895258300936769241117),(1295,12322934001327489499150),(1296,105557411618831),(1297,8412526042313250930856),(1298,842269899086971035),(1299,102816149790890),(1300,139104463192244),(1301,864790096045736000),(1302,864791740279365696),(1304,1139539913509036205),(1305,102816753819818),(1307,4169387534761486311456),(1308,128656954572938),(1309,8929066406522781909138),(1312,100062471053383),(1313,1035927977571737699),(1314,1139544862251368620),(1315,76473561182699992212930731),(1316,76473413397078220452782240),(1317,1058470170803527855),(1318,13557522579),(1319,1139542662825058485),(1320,9003105606939358675099),(1321,792729753027223687),(1322,96768768532615),(1323,139104060473544),(1325,12987016787981905813536),(1328,65289410570967669760229521),(1330,139104597450987),(1331,1085492868750647441),(1332,120960373448861),(1333,13355929156955920621615),(1334,2064513),(1336,100065759404119),(1338,14362542169),(1342,1026919682631098536),(1343,1053945129088696492),(1344,10335526995),(1345,123314123386407213708361757),(1346,1085473625283657905),(1347,131953609941073),(1348,65288783476248604570755208),(1349,139103053463580),(1350,38689094508320405579890717),(1351,1582191371073917348503010435743750),(1352,869294795453210776),(1354,131953610006631),(1355,13208386729564038815782),(1359,206716776783960),(1360,106115154485424),(1363,1135033558256771143),(1364,72846488521905530851418279),(1366,76473487400253688972263598),(1367,79172421288017),(1369,1062978719844114587),(1370,129205167063215),(1371,995384038738034832),(1374,1053945129424298158),(1375,16617053857906804222971016431100248089),(1376,139104395952301),(1377,1135040163111411824),(1379,12213952527),(1380,13872528067961144795192),(1381,120959836577949),(1382,1085463728873414798),(1383,20771215915288153484462613428554760226),(1385,9335142504363957059761),(1386,9298240006267967250602),(1387,14094123083),(1388,68727195009084),(1389,511805451389564909778340492988831167217698),(1390,1134990677303369817),(1391,8117436673482283974801),(1393,1053940729431351434),(1394,1053944579600277547),(1395,436900847076114464),(1396,98967590600800),(1397,436900846807679008),(1398,117659959230487),(1399,55617266144289887205113992),(1400,232756908816962640674497576974),(1401,1630433370859986986),(1402,4612194984015730294826),(1405,6442835983),(1406,106114617442449),(1407,9335137998013805895825),(1408,792729753027199111),(1410,3383424),(1413,117660629778465),(1415,122408351372412926619615298),(1416,139104396075101),(1417,5756032705081943482384),(1418,1630397080600928330),(1420,123315045737123898500644930),(1421,13208332681419566997542),(1425,1914089222441812010),(1426,2535581007852144952641132486262818),(1427,562985691509030944),(1429,14351864159359312551942),(1430,1135039063197065294),(1431,139104060121269),(1433,108202698242201285848326219),(1434,1058457524204880006),(1435,132504104591520),(1439,139102986379445),(1440,1693417239149862968),(1442,67133518563449852033142546417290903586),(1443,14942159963120948363279),(1444,1139543212648169648),(1445,53330676514872),(1446,7627107077052457935994093266698313),(1448,16980476061),(1450,1026919682966642856),(1455,1080963428250927248),(1457,85772108308513),(1459,83569393999950),(1460,871555732151291876750899511328),(1466,1089950282312065105),(1467,869295894763380881),(1470,106114483200145),(1472,76171255940778802958499896),(1474,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561565,get4 s2561565 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561565 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6a0a7c3a50fe1 0x1d4a0dcc81702b2 0x25b44a78b4b1186 0x26fc40c424591e6) (w 0x7d616a81f484b7 0xa5c3e9814b0e81 0xa0612b822a84f3 0x178a14bc52306f9)) (q (w 0x66c0174347857a 0xde62e88ae8805f 0x1bc0eb85d1102d 0x5a457e406f91e6) (w 0x9ec0f086ce8703 0x276a1c7c2f305e2 0x1840f843a58362 0x96c40e43dd80be))) (q (q (w 0xfae0f3817e84b7 0x4aa1f9c22f144d 0xfcc19343f981de 0xff60ac87a887e7) (w 0x295a06cc26101b1 0x100e46483ff8a46 0x4f2210c8f30d25 0x23cc0a0413d91e6)) (q (w 0x10b6479842c8283 0x4fa222c8f30945 0x23cc0a1413f91e6 0x117647984a48287) (w 0x10c2243c8f30941 0x23cc219443191e6 0x10be479842e8867 0xefa1dec8f30779)))) (q (q (q (w 0x23cc1dd43bf91e6 0xf0647983c08777 0x236a24cc8f30c15 0x23cc4a744a191e6) (w 0x1296479894c8947 0x21aa25fc8f312c5 0x23cc36444c191e6 0x13ae4798614898f)) (q (w 0x25b2277c8f30dc5 0x23cc373451391e6 0x153647985c48a73 0x266a2a7c8f30ef5) (w 0x23cc174455191e6 0x15ae479879285d3 0x26622dbc8f311c1 0x23cc43745c591e6))) (q (q (w 0x17e647988748be3 0x25d22fdc8f31339 0x23cc366460b91e6 0x18564798a8c8c1f) (w 0x21b22f6c8f30bd9 0x23cc578461791e6 0x18be47986e08c43 0x21a231dc8f31105)) (q (w 0x23cc575463f91e6 0x198e4798ae68c8f 0x24aa334c8f315e9 0x23cc42e468d91e6) (w 0x1aee47988568d27 0x2802036c8f300d9 0x23cc37846c591e6 0x1b36479895c8d93))))) (q (q (q (q (w 0x2da236cc8f31385 0x23cc42c46dd91e6 0x36479800c8dc3 0x1182371c8f3146d) (w 0x23cc38c446191e6 0xbb647982ec8dcf 0x2e02375c8f31011 0x23cc38646ef91e6)) (q (w 0x1c0647988e48de3 0x23ea386c8f31439 0x23cc4b7470f91e6 0x4647980108e33) (w 0x13234ac8f30d29 0x23cc027404d91e6 0x1c8647989c6809f 0x1aa396c8f31381))) (q (q (w 0x23cc3cc406b91e6 0x604013822c8e67 0x235a3a9c27d0562 0x1a1c218475b8452) (w 0x1d9603f88b68ebf 0x5023b3c0290365 0x114c4b8477780e6 0x1fc3fe444d889a)) (q (w 0x1dee1e687fc88a7 0x4fa3c6c07f077d 0x33c2f34793820e 0x1e6644281408f2b) (w 0x1f36301868f10c1 0x194a3ebc72d079a 0x7e2329c4070152 0x284023801d036e)))) (q (q (q (w 0x50409f821b0432 0xc94149887d0c56 0x4f20dbc651064e 0x27e06780e9013e) (w 0x24c5bb825f0c45 0x3b607680ef018a 0x3fc077c2d30c45 0x4cc428825904be)) (q (w 0x20b407680950126 0x188c16989b0827b 0x7e63a6806104be 0xcac077c2d501dd) (w 0x4f403081f90fcf 0x45433c8027004a 0x1c1c39587df0162 0x1843f340258e9a))) (q (q (w 0x1ff403f8336827b 0xa2417983dd09e6 0x21142c482ab0166 0x106c22c880d091a) (w 0x31454482ed15be 0x1e6c42086230baa 0x94c132825f011a 0x18c077813d045e)) (q (w 0x2ce3a6882d00c2 0x1d3405980ed0255 0x188c062812a8167 0x3b63f3808904be) (w 0x3b403083f916ed 0x1c1c3a680250166 0x54c0ab814d0e56 0x960ac87df028a)))))) (q (q (q (q (q (w 0x26c1bd88790759 0x188c12f803701fa 0x3bc41680c7018a 0x188a059c12b16fa) (w 0x3bc076c0c512d6 0x3d4046832a8257 0x3bc059812b027b 0x534383874d16fa)) (q (w 0x5643ef814502ae 0x4a409e40b3804a 0x3d401c897e8257 0x4ac07680ef105a) (w 0x1c1c3a68b7d01de 0x1f7c0a28157029a 0x96059802502b2 0x9601281530e55))) (q (q (w 0x13aa059c08f0265 0x3be0a180ed90fa 0xc82012c0251035 0x13ac58286510dae) (w 0x26a095c5cd05fe 0x18c09ec12d01e6 0xa260eb82e883f3 0x17a2155c23b10a5)) (q (w 0x46435e42ed83fa 0xdee11588d68643 0x14821d6ca33132d 0x16c04e43dd8d52) (w 0x7ec173405b83e2 0x26cc3d0409d8406 0x14b4291805883f7 0x16e02d81ee87f3)))) (q (q (q (w 0x1f4a0f7c101027d 0x1ada2c4c71702a2 0x221c3cf46b7960a 0x157c36184ee8d7b) (w 0xfce0f483f28fcf 0x222a3f6c5eb0a99 0x201e2a686b70bd6 0x144a404c6870865)) (q (w 0x1fc0a1480d93fe 0x214e4a884ea909b 0xb4c38e81531001 0xcc238ec145065e) (w 0x279438e876904be 0x200212fcb0b028a 0x97e12f86fb02ae 0xce01980df1141))) (q (q (w 0x26a37dc4ed0aa9 0x14e21f2c06307ca 0x924513471d9146 0xac1b1476983c2) (w 0x2166353854c90af 0x143c2e48b0512e5 0x8a43b3822490bb 0x2ee05d82848ecf)) (q (w 0x1ada42fc3df08b9 0x28a22ebc5d70472 0x2182434c3ad040e 0x64c4cb486b879a) (w 0xf7c43b885e90db 0x291415189bc90df 0x16f243ac1e110e3 0x6fc4c1487792c2))))) (q (q (q (q (w 0x13641ba885690f3 0x13b40d486fb0456 0x23f429186e486eb 0x4fa372cb2f1466) (w 0xe5c1c4485781da 0x5c0ea89009107 0x16dc09f82e70086 0x144c32085390c12)) (q (w 0x10f422089708087 0xcbc0e48b5485cf 0x12b426c41c98662 0x11ec2f6443d8b1e) (w 0x94458044418b96 0x1d7e3af85388c83 0xa64480488586ae 0x3a40de801503fa))) (q (q (w 0x5040758327013e 0x27e2bb862e802b 0xc8c11e8241068d 0xf6c46240e9864a) (w 0x52c36940eb87aa 0x90615982f6837b 0x6b429581ad0ac1 0xabe15782b68533)) (q (w 0x1dba159c8eb0021 0x13bc4de82f78d86 0x13ba193c2691196 0x19ba17bcad305ee) (w 0x4041c187fb02aa 0x7a44ee850b00d2 0x190c41a82f710fe 0x634193824f0e0a)))) (q (q (q (w 0x141c17b432784d2 0x240f082250412 0x190c2cc880b064e 0x9a414c85930b2e) (w 0xacc3ee88d104ee 0xabe14c82af05ef 0xc9e16582d10011 0x1bbc295ca4f1379)) (q (w 0x78419387290892 0x166440582af03d2 0x164c17b82b70572 0x5419142998532) (w 0x1042fe86090c92 0x126429c8b050b6e 0x209c3bc87e902a2 0x1d4a00ac7dd11a2))) (q (q (w 0xbcc158822d00a2 0x20620a8c29905de 0xb0c00a42af82b2 0x1ca422482b30fba) (w 0x202c058868101be 0x3342cc82b505e2 0x560a8829903ce 0x12820a8c8d10a25)) (q (w 0x216427f42998296 0xad61d1851c8563 0x1ea217bc4090909 0x165c3d443278b26) (w 0x112612588d68813 0x85a193c3271035 0xd8426c42178472 0x16f428082ee86c3))))))) (q (q (q (q (q (q (w 0x163c2b2856d095e 0x10cc20283f68943 0x80415a43f78862 0x4643748a38880b) (w 0x123456545618016 0x17f601a80fa8acb 0x2262337c16514c1 0x235a340cb490396)) (q (w 0x1c437346d3845a 0x8a40e1887e8dd3 0x37c07141c383d2 0x24604880b281c7) (w 0x1982059c07f0781 0x92c36746618706 0x9dc24782250ddf 0x1f9e25587e68ea7))) (q (q (w 0x1d92349c3cd0d25 0x1c923b2c35702a6 0x1c7a392c81502a6 0x20522c4c7170b12) (w 0x2a04217471791c6 0x1fa627786850946 0x204a42cc8d10a71 0x2abc40c42ad855a)) (q (w 0x7a428346f98df2 0x10862e884208a0f 0x1be03785d10f7d 0x221e0e288fd14f9) (w 0x27ac26c85010879 0x6a635881a909da 0x10f61778893059d 0xde2276ca6d0021)))) (q (q (q (w 0xde645588d50b0e 0x2ab22c3c1070dd1 0x1f7a358c5970b26 0x23443ed87d90fce) (w 0x1f9e24489b88dd3 0x1112445c44310c9 0x15c216488d8886 0x127403c807d076e)) (q (w 0x6b446b449d9506 0x38607085fc9123 0x264a386c5cb0e19 0x175442f45cd8b9a) (w 0xde61bc88d090bf 0x132435c5d510d5 0x2c19048978ba2 0xcf62e9833c8643))) (q (q (w 0x1a5244fc8c914ad 0x234402646958baa 0x21e625b8878809b 0x1bc2372c1930dc9) (w 0x172c38c45c98b92 0xee1a2803a8b97 0x194a378c5d50fad 0x5940fc46538672)) (q (w 0xdd6128837483f3 0x91202bc33900ad 0x7a443a42458bb2 0x174e2e987328bb3) (w 0xc9618c88d10649 0x27a375c5cf0dd5 0x1754390409f8b8e 0xee1f3803a8b8f))))) (q (q (q (q (w 0x21a21f3c8d10d99 0x128452846cd8326 0x108238cc2f10b7e 0x4640c444218886) (w 0x1cce11888788e43 0x5ca3ebc30513ed 0x161c37e4173891a 0x8bc13288d700de)) (q (w 0x5141648aa1119a 0x249c3a0837915d2 0x443df81730b16 0x5ce4938ae880df) (w 0x16643cb42c98a5e 0x14b416484170b0a 0x17042df852307f2 0x13b400888eb0ba2))) (q (q (w 0x13b42cb818a8593 0xde62c9858a8317 0x1ac42c9859900dd 0x204c0c584ed05b2) (w 0x1be15980110ba2 0x164c29186431565 0x1efc13b8abd05e2 0x165c27682c900de)) (q (w 0x442e888130316 0xde40b9406f8566 0xacc00885d109da 0x23244c5401180de) (w 0x5ce0d288d680df 0x62e2f884a70945 0x51e5b181470e3d 0xf20d2c2cf0d9d)))) (q (q (q (w 0xf607d80f902d6 0x1d9a159c1671179 0xf3c2f641e383c6 0x24dc19642c982ae) (w 0x1c7437043798b82 0x129e3e6813e882f 0x1fec38d8b670589 0xc443e542c58fee)) (q (w 0x21e2276c8d90e6e 0x944377452d8db6 0x161e1ab842c8a5f 0x15242a283cd1659) (w 0x11b4503846e8bdb 0x44c4f181488d63 0x52614983148227 0x113c22b82bf157d))) (q (q (w 0x106c42889c4857f 0x6400887a6862b 0xc4e18987dc8033 0x1eba227c07d0281) (w 0x2c6222bc42d1482 0x1b8622288610792 0x2c4a090c36f0241 0x12ac45d436f80e6)) (q (w 0xa9407b46ef86ae 0xbf43e740fd81fa 0x25e437942a58e7a 0x14e430486fd8f4a) (w 0x1c7e0eb86d88e3b 0x1ce237dc2610df5 0xb0c39bc7350022 0xe7c27c47cd8e16)))))) (q (q (q (q (q (w 0x12ac3e14869872e 0x290c3d848758f8a 0x22ae22185f09143 0x1e82457c6710781) (w 0x223c09148cb8b26 0x2356554822a919f 0x5861e781610be1 0x6da3f6c7ed0a91)) (q (w 0x3da038c23700e2 0x22d40d240f78826 0x22d6221842c846f 0x2d5425e82cb056d) (w 0x1c603884ea91b3 0xa1a165c2cb15dd 0xec409842878b26 0x3da032c0650416))) (q (q (w 0xa1c15b40f78832 0xa1e52d873c8417 0x191a1d8c3b509f9 0x16c246dc239100e) (w 0x16c615e82c10b42 0x27a46ec3ed0bb9 0x2c1434784870a7a 0xc2c43d8738890f)) (q (w 0x1d0c34f853d0b66 0x70415c853b0e5e 0x151c14982ec8a7b 0xa345a242ed8b66) (w 0xbb4287851b03fe 0x139458c8b0f0a7a 0x1d0c30b85a30382 0x11cc2bb873b0e5e)))) (q (q (q (w 0x1b5c36586b30f9a 0x173c27786c3160a 0x11442d88736851b 0x2c1435986d7051a) (w 0x173c39d872f0e86 0x1cda146c4730aee 0x1cda176c5ab09da 0x18740cc885d0616)) (q (w 0x2b2427384ef0d86 0x19f458286cb0b4a 0x2c6458788c50d36 0xa34252844308a2) (w 0x1cbc3a1847308ee 0x1d042bb85cf0e76 0x7fc1478b44851b 0x173c2d28ac909ce))) (q (q (w 0xc5a0ffc51b0aee 0x16c414982ed05b2 0x25c432d864503fe 0x1b5c361851b0a32) (w 0x13bc56c809f0d66 0x1cec3978743160a 0x1b2c2bb85c90b9e 0x173c2258451160a)) (q (w 0x26da0ffc28d0e82 0xa340ff8b05090e 0x7fe2bb85cf0e82 0x14fc2a08b250c15) (w 0x7a456a8ab4851b 0xc2e00887b485db 0xba18bc4430e19 0x21ac3fe402f869e))))) (q (q (q (q (w 0x1e6c39f864f1146 0xc2c3ef82c302c6 0xf1429644e788aa 0xa6c0fe841106e2) (w 0x1adc260870f0be2 0x1fac3be88530742 0x1f7c161816311a2 0x139c3fe872b08aa)) (q (w 0x58e40d830b0e56 0xe862388791143d 0x8e42758453036d 0x1e6c41587eb0efa) (w 0xc2c3ef802511a2 0x73c063837e88a7 0x184311803305a2 0xc4014809b0596))) (q (q (w 0x4f2273c16302ca 0x139c04c413d82ca 0x59406180f30cf2 0x4f402f812f02c6) (w 0x20b40fc84590f6a 0x6dc117849f019a 0x20ac3be84eb0fd6 0x1e6c03f813f0202)) (q (w 0xf0c0b181650c12 0x111423887fd0be2 0x234429c88a31036 0x3ce18587df004a) (w 0xac030803b0c45 0xf9404c809b069a 0xee0b2882d0062 0xd3431185310765)))) (q (q (q (w 0x26c02a8039006e 0xec33c805f012e 0x4bc06180c7018a 0x11141e1847101e6) (w 0x210440d882d0be2 0x6dc11788a308a6 0x20ac3be84eb0fd6 0x1ff403f813f0202)) (q (w 0x18243ef80250f36 0x59418588d10a72 0x19431140f382c6 0x14c01c8037069a) (w 0x19e402f80970136 0x31c0628a670076 0xee0b2882d0186 0x10ec01d866f0675))) (q (q (w 0x58c416816501e6 0x127c06684531082 0x13ac3f581b7045e 0x4fc080882b0efa) (w 0x943cd87fd00fe 0x234429c86090fbe 0xc2402e403b8616 0x2a0c4e885f30182)) (q (w 0x40c2f285db12e2 0xef41b4801f078a 0x284118807f0166 0x16643c34053820a) (w 0x11b423784150f6a 0x1e4c3e480530706 0x4fc080803b0e9a 0x1ff403f849f036e)))))))) (q (q (q (q (q (q (q (w 0x13ac30086090ce2 0x20ac3f5877d0a72 0x9440d88d10f36 0xee043830b0fbe) (w 0x20ac3f5877d00e1 0x1f7c01288d10f36 0xee01d87070616 0x110442986010241)) (q (w 0x14e23d85390b96 0x7a4525843d132d 0xe7c440405d8022 0xb4013887e80cb) (w 0x1c61e68440805b 0x227a060c29707fd 0x10a41df40c786fa 0x40e23885d281e7))) (q (q (w 0x3ce2e383cd01e5 0x2422082c7950899 0x17442f881218886 0xc2c3ef413d804a) (w 0x7e60b381f482c7 0x27741798b151079 0x16bc56581170706 0x1f2409084a308e2)) (q (w 0x211418889950e9a 0x1a9c58286490076 0x942e886bb0a9a 0x1ed42cc8484852f) (w 0x2d3441b430b852e 0x17a42cb865b0d8e 0x1df416087b5030e 0x13bc42d882b0fd6)))) (q (q (q (w 0x9435b86bb0526 0xc2c3a68475061a 0xe7414b85ab0d76 0x4f42e880250946) (w 0xc362cb88968617 0xadc0c781930349 0x1c06f81ad0416 0x1ed4395830d034b)) (q (w 0x128c238830b0586 0x1adc15c803b105a 0x48414b80250ba2 0xa444b87668243) (w 0xec43fe40298442 0x134c014822903a2 0xec0e384d7106e 0x154c286854d0d4e))) (q (q (w 0x1dec420855509b6 0xf0c2e884ef0d3a 0xed43fe4029827a 0x20dc2cb87b4838f) (w 0x13f40e384d30417 0xec014822503a2 0x154c286854d0d4e 0x155426d8b49107a)) (q (w 0x13bc34e877b1082 0x8bc09e83c30ba2 0x2145ba40298242 0x82c26287b5112e) (w 0xec014819b0456 0xa6090822f027a 0xec042830d0f69 0x196c22584a2838f))))) (q (q (q (q (w 0xf6c1ea8187161e 0x19244e4833d047a 0x6bc44b420b960a 0x8ac3da81af835a) (w 0x1c1c01d822f038e 0x48401488450416 0x20ac01285d1027a 0x960b1877d0fd6)) (q (w 0x206a014c68307ed 0x16744294025804a 0x254a01dc31911a2 0x12341f6846d0706) (w 0x4f608081218936 0x18e413783f10ac5 0x124435486ab0bb6 0x8040df853f0a42))) (q (q (w 0x1b141b680450036 0x13ac3158a97043a 0x144c360854d10e6 0x58e25582b10736) (w 0x21720dfc30715b1 0xc7c2a441c78aee 0x163c01242218b4a 0x1acc347886e847b)) (q (w 0x26f42ca837484df 0xa5e25686cd05ae 0x7342aa808b11e9 0x4438c82a705ae) (w 0x289c175832d0662 0x1a447580ee8117 0x44576808b0202 0x183c3d4408b8b22)))) (q (q (q (w 0x29143d9857507a2 0x51419682b90022 0xd5c3d740ef8662 0x1bcc07781a9116e) (w 0x16443d3871314e2 0x1e940088331028a 0xe3c4478a530056 0x2ad4034808b05e2)) (q (w 0x23243b48a2703ce 0x161438c402b8022 0x221c0e282eb00de 0xac115408b9192) (w 0xcb43b48a270116 0x22e56386f28057 0x16ac3b488310055 0x1614523402b865a))) (q (q (w 0x934124806f13be 0x2772015c02b04aa 0x10ec25340ef8236 0x1be407d88eb0f52) (w 0x21fc034802302da 0x3bc0c0802d0362 0x27b4150805d0c86 0x7a4080812705de)) (q (w 0x442df8a4513ba 0xca40a282530056 0x954126806f1492 0x44475871c8047) (w 0x404524814504a6 0x8c12a82a305e2 0x65a011c24d00de 0x16fc093816d06a6)))))) (q (q (q (q (q (w 0xcc414b88fd054e 0x7a429585ab1062 0x8c1968011075a 0xac008859b0056) (w 0x8c0f0886c8047 0x2a42011c0110056 0x23fa015c011040a 0x2a42016c1930022)) (q (w 0x63400885c113ea 0x3be21087a880bb 0x3ee3d481570de5 0x11c42de857501de) (w 0x279445982b90412 0x443d3832f0662 0x5b64a4813e824f 0x169c36881a990fa))) (q (q (w 0x1e9c3d485d10886 0x49c0b581450046 0x3ba0e2c0110572 0xbcc10385c108e2) (w 0x5143d381c50202 0x3be00882b9024e 0x1ea444681a90d31 0x11c447582f30202)) (q (w 0x15d42df86b9112a 0x8c00887a701de 0x3be093816b028a 0x440b688eb01d9) (w 0x280c10282f30202 0x5140b580ef065a 0x172076c023024e 0xcb45018259156e)))) (q (q (q (w 0xac179802d0046 0x4407688f101da 0xeb45af832c8057 0x23fa016c011132e) (w 0x176008833116be 0x1c62076c07f0f31 0x166a077c58504f6 0x443d441278ad2)) (q (w 0x235c3b287a482db 0x5b401187a714ea 0x6a600887af0e26 0x1e920e2c87114fd) (w 0x174443041cd8022 0x8ae1da87a90413 0x1a3c11587010f51 0x22dc30386031152))) (q (q (w 0x29c40a28aed0eee 0x1e1403a87130f4e 0x1d60e680230022 0xcbc47f86e500b9) (w 0x8c00886f300ea 0x1ea45b180ec80bb 0x28cc0e882f715da 0xcbc19888ff045e)) (q (w 0x8c0088785039a 0x1b9437d806e80eb 0x994430832d0786 0x1bc430187b30d1e) (w 0x1ea44698aed0e5a 0x73402e8075028a 0x443d38a710f0a 0x1760d4802b0046))))) (q (q (q (q (w 0xdca03ac5030879 0x1d42e085bd0546 0x18a4304813e80eb 0x1d428240ed8436) (w 0x283407640758a46 0xcb411788d70336 0x231c197816b028a 0x40402e80230056)) (q (w 0x6a61b0819681db 0x22e41a583150079 0x21dc2a584d90352 0x29fc17582cf0542) (w 0x1bc077859b00ea 0xcb4464801104c2 0x8c01588c701da 0xd8c26c403d80ba))) (q (q (w 0x744373406f8b36 0x27b459a850a80eb 0x40446b8a0d00ea 0x29fc0938a4480eb) (w 0x1be037858f00ea 0xd0c29a89110e41 0x99c0e5822f00de 0x22fc088891e80df)) (q (w 0x2324008859b06c2 0x16e42344075800e 0x140c03a87190ace 0x99c0e58b5f05d6) (w 0x5140b580ed00de 0xcbc01e8011065a 0x174011802b118e 0x15a444985be80df)))) (q (q (q (w 0x1bc17789970a16 0x8c01e8b5f0022 0x231c197816b065a 0x712037c05d0056) (w 0x1bc53f8a450ad2 0xf601e80230056 0x1be05b856913e5 0x16f40378ab314fd)) (q (w 0xac008803d0b82 0x2834373403d8046 0x16f4514896103a2 0x514196822f11ae) (w 0xac463832f02d6 0xb2037c05d0046 0x12b403785230a02 0xcbc0b5803d0942))) (q (q (w 0x174011802b118e 0x1894137402d8202 0x4437985d50556 0x1ecc17981d111ae) (w 0x8bc00887a90022 0xa8c532805a807b 0xbc401e80d901de 0x5140b5802d05e6)) (q (w 0x174463832d065e 0x8e46480230056 0xae468801111a5 0x864379823b0f65) (w 0xc0413682e4805b 0x1762ca8022807b 0x1c3a037c069027d 0x13941e58549063e))))))) (q (q (q (q (q (q (w 0x1d60158b050d66 0x2de015807f10ad 0x1472076c02b0fd9 0xe6c31740ef8402) (w 0x179c335854f0b8a 0xeec1df804500fa 0x44601585390ce2 0x92093c0110529)) (q (w 0x164c01241a987f6 0x72e13d8024838b 0x920e6c5850049 0x155c2c6422b8ae6) (w 0x9662b680248477 0x16a2130c5570509 0xac2d142678056 0x9ee01585a484df))) (q (q (w 0x92142c5570801 0xac2a342978ade 0xb0e01585428557 0x16ca16bc02b0a89) (w 0xac22e42f78056 0xc1e01585b48603 0x92185c5570b35 0xa0c012427f84fe)) (q (w 0xc3601583228507 0x126218ac02b0a91 0x24e401243238056 0xcee2ab86428653) (w 0x24121a5c5571241 0xac25143538056 0xd8e01584c286c3 0x13021b6c02b1609)))) (q (q (q (w 0xac27443738056 0xdf601584ea86eb 0x144a1c7c02b09dd 0xac29c439f8056) (w 0xece015854c8763 0x16da174c02b05d1 0x155c3cb43b58056 0xefe2ab87108777)) (q (w 0x17e21e5c02b139d 0x155c51d43d18056 0xf6e01585fa87ab 0x162a1f8c02b0c29) (w 0x155c56143f78aae 0xffe2ab8a2887f7 0x18fa200c5571379 0xac34644158056))) (q (q (w 0x10f601586ba8843 0x1b2206c02b0819 0xac54f406d8056 0x1116015849e8883) (w 0x1252229c02b0db1 0xac36e445d8056 0x12162ab899688df 0x92230c02b08c1)) (q (w 0x155c3b744958ae2 0x127e015870e8933 0xfa2027c02b009d 0xac0db43e98aae) (w 0x12864a18024836f 0xd2202dc55700b5 0x155c1d643498aae 0x128e01586b6875b))))) (q (q (q (q (w 0x6f2253c55713e5 0xac02141bd8056 0x12b601588068087 0x2212074c02b01d1) (w 0xac15844c18056 0xfce01583f28563 0x2232261c5570bb1 0xac3f444d38056)) (q (w 0x1366015875e89af 0x62a273c5570dd1 0xac406418b8056 0x13ae01587d689d3) (w 0x1ac2276c55710d9 0xac38e44ef8aae 0x105e01584168a03 0x214a289c78b0049))) (q (q (w 0xac14445198056 0x146e015898e8513 0x17b2296c02b0dc1 0xac1bc45318056) (w 0x14d64ef802486f3 0x9229cc02b0e3d 0xac243453d9196 0xb2601582c8890f)) (q (w 0x9229fc02b11b5 0x155c05d4025919e 0x58601581608177 0x82a029c02b00a5) (w 0xac455420b8056 0x58e01581628a87 0x14aa015c02b0441 0x1ad43d942218aae)))) (q (q (q (w 0x15160c688f68a57 0x2c8a2a3c9b30945 0x2a5a2a4c3b30956 0xf64092454b89ba) (w 0x15360a68748824b 0x10e20f6c1ed13dd 0x1f40a1446588ca 0x155e0a683608a9f)) (q (w 0xd821f9c3f311ad 0x1ea421d856788e2 0x172a2b4c7a9029a 0x15a439a456d82b6) (w 0x15242ca87ae8ad3 0x25841a881d10f62 0x16fc2e0834b0a1a 0x11f432d814886a3))) (q (q (w 0x146c0e384e508fe 0x280c1d741498382 0x1ec40a487b304aa 0x1edc3d187550f56) (w 0x157a0a4c4db0572 0x233417684a911f2 0x1b0c137814903d2 0xe3c15c86cb0dae)) (q (w 0x1edc2bb84a506da 0x15a439a843b06a2 0x10ec2e587a88293 0x171c3d243518e6a) (w 0x1ea43d9843b075f 0x1eb422c89b908fb 0x52c1a887b70ad2 0x11fe0a487a10e6a)))))) (q (q (q (q (q (w 0x1edc23f89b30ba5 0x5243d0814b06a2 0x5262b487350876 0x5743d989910de5) (w 0x15dc2e58617028a 0x29fa0aec7350876 0x14aa23fc5290a66 0xcb453f822f0d22)) (q (w 0x1434153847f0326 0x17042ba834b0546 0x1eb40ae87b70b7e 0x7ec2e9415d8876) (w 0x1e8421d87ad08b2 0x13744f486948327 0x64c4dc87b30472 0x1e840af83510f6e))) (q (q (w 0x16543d787a902ba 0x10ec2b4814911ae 0xd0c23141498e6a 0x220c36d8b3282bb) (w 0x13e40ed81d50af6 0x1ebc45085490c3a 0xe3c361869d0eaa 0xd0433f83b30d4e)) (q (w 0x1e8c3d588c50cca 0x171c3d9415f89e6 0x16540af41938f4a 0xd9c21d8647084a) (w 0x1ec4348819282bf 0x57e21d87ad02be 0x57c1a6841d0b7d 0x11d42e0850d02ba)))) (q (q (q (w 0xd843db847108f2 0x1e7c21d87ad0ada 0x1ea40ad80e70292 0x11ec0df415b8e6a) (w 0x1ecc0a683ae82bf 0x11640af87b70fce 0x1e7c3d4815b0e26 0x1cd421d87ad0292)) (q (w 0x1e9424b849c8293 0x11e43d187550f56 0x104c1dd415b8412 0x1a1c0ad415f80b2) (w 0x1e9c1be83b110fa 0x52621d87350292 0x5340a4836d0d1d 0x10ec2ab41498e6a))) (q (q (w 0x5263d481490e6a 0x2bc06482a105e1 0x104c0a48117025e 0x10ec0fd84a4815f) (w 0x5240578a688193 0x10ec38981530ace 0xeac09840af8f52 0x116422d848b135a)) (q (w 0x2bc0a481170f5a 0xa1406189e6825f 0xd842388a690826 0x30e0a487a90876) (w 0x9bc1f68715090d 0x26442bb85dd0f66 0x8c2dd87b704d2 0x5640ab87a10de6))))) (q (q (q (q (w 0x1ea40a4843b0186 0x1b0c1b686cb015e 0x14da057c12f071e 0x9bc0e083050606) (w 0x1eac2bb84a515b2 0x1eda061c43b0eaa 0x54c0ac80c3091a 0x11c41b683610d96)) (q (w 0x1e7c3d481490876 0x24641b940c3815e 0x4be21d832f0572 0x4bc3db897b0949) (w 0x1ea2097c43b0f42 0x2b419241318326 0x2b61ec812512e2 0x114c171855b0279))) (q (q (w 0x120a092c1d505f6 0x1ec409286110d16 0x1edc05687b3123a 0xb042ba85790aee) (w 0x1eac133826f057a 0x52408f87a30eaa 0x1b0c36586490f3e 0x1a9c1be85ef071e)) (q (w 0x218c1b0839d0766 0x5641b6868f0876 0x1dcc25140ad8f52 0xec2ce897105f6) (w 0x228201dc5790af6 0x1edc26283db1132 0x25c458c8375080e 0x1eac30685e90d42)))) (q (q (q (w 0x1ea421d87a30eaa 0x49629d836d0d96 0x49417d892f0649 0xdcc15e82c108fa) (w 0x2b426d83710076 0x218c1b083c3073a 0x1924347812f02b2 0x1e8c3aa87ab06da)) (q (w 0x2bc3cf87a90876 0x1a3c104403b8186 0x7b4211823a815b 0x242c19785bf05a6) (w 0x1e8439a87130de6 0xff40a6815302ae 0x1c4a057c1450f52 0x5343d4412593a6))) (q (q (w 0xdca09eca8b025f 0x16fc05785751182 0xff43d0832f0572 0x1cd2057c13d028a) (w 0x1a4c19b412f825e 0x1ecc3c287a5052a 0xff43d0826504a6 0x1eb407f84590f4e)) (q (w 0x8bc05787b7028a 0xff43d040af8f52 0x3140adc957027b 0x26403180af0327) (w 0x18e0978145012a 0x2560a2832b0279 0x2144048408f811e 0x4bc0a287ad01fe))))))))) (q (q (q (q (q (q (q (q (w 0x18c04780930326 0x4ba031c12f028a 0x224195408f87de 0x2c41fe87a1011e) (w 0x51407a80270eae 0x30c194408980c6 0x15402880e5025a 0x9c044800b00be)) (q (w 0x4bc0a280ff01ea 0x56c04a402780c6 0x9e0978027018a 0x1e840138b7d13dd) (w 0x4ba013c12f07fa 0x9c01c87ad0f1e 0x3c44ab832a8073 0x1460978145018a))) (q (q (w 0x18404689ef0655 0x1e8402880390266 0x4bc0a2802707fa 0x1462013c12501f6) (w 0x1e7c01387b705fe 0x6340f087668073 0x17ac238837880a3 0x222202fc3b30cc6)) (q (w 0x18404d40638226 0x110c375406184ba 0x15ac302813e8113 0x103c2f3867d00f2) (w 0x35406b8971118a 0x23042a18497078a 0x9c3d187550f56 0xec4451890b0f4e)))) (q (q (q (w 0x134c2038586811b 0x1e9c01388c1011a 0xec445186871216 0x1ea43cf823d0f5e) (w 0xd5c11e87ae811b 0x23648587a7011a 0x196c047c6a306e9 0x11cc42d826f06e2)) (q (w 0xd841c78647073a 0x1e8c3d584c50aee 0x2463d4843b004e 0x24e1b88355099d) (w 0x71c5678293058d 0x196c31e86a306ea 0x129413783710382 0x1d543d584730aee))) (q (q (w 0xe743d4843b0f46 0x1f9c04887b6812b 0x1ea401385c70f66 0x15dc04740918876) (w 0x23e3d187ab161e 0x11c4048859502bd 0x1ea421d802706c2 0x127c1b886888123)) (q (w 0x1eac06481fb06a6 0x216c0a4811f0f46 0xd84323839d071e 0x266013843b0f52) (w 0xec04c81690bfd 0x191c0a487ad08b2 0x266013843b0f52 0x117c01d81650bfd))))) (q (q (q (q (w 0x9c32381490132 0x1e9201dc7a90876 0x12a41c688a10122 0x1a2420884070aba) (w 0xe5408f87a30f56 0xd843db803b0292 0x1b0c013843b0f52 0xf243d24091871e)) (q (w 0x9c21d86470122 0x12ac04a40918f52 0x19fc30e815d01ce 0x216c13783710682) (w 0x1e8c1ca87ab0c8e 0xd84239838f0d86 0x9c21d87a90aee 0x25601d8945084a))) (q (q (w 0x1ec40cc85251529 0x19fc30e84a9012a 0xdc458783410d36 0x11cc42d86c304de) (w 0x10941b0838f0c8e 0x1eac21d89450aee 0xe543d480270f46 0x4c201dc0910076)) (q (w 0x230c1cf4091804e 0x2662878548812b 0x204c41483cd0fe9 0x1eb204dc3c3017a) (w 0x16643d640af8022 0x26c4098543100a 0x26c05782ac8137 0x2be1eb876c8137)))) (q (q (q (w 0x288a058c8090761 0x235a05ec09b0566 0x26c22c40c384aa 0x3e04d800e818b) (w 0x247a064c09b0d9d 0x26c25e40e78136 0x3ee04d8a7c81e3 0x299a06cc09b01b1)) (q (w 0x26c0e441138136 0x4b604d8b54824b 0x14ba097c09b0ea5 0x26c06041318136) (w 0x4ce04d88d48183 0x69209ec09b11b1 0x1514278409b8136 0x7e44f180bc8293))) (q (q (w 0x21cc1d940bd84aa 0xce419a88b482b7 0x1a1c3d185990fc6 0x5f20aec7e50762) (w 0x6b40f581910232 0x57406780d082bf 0x3460898552819f 0x158c1a783ed0871)) (q (w 0x8d42f44113899e 0x8bc51241658462 0x19b4056417d91ae 0x70c0d940ad877a) (w 0x9820c8c8d710fe 0x6340f14193859e 0x8e411a8490831b 0x1eac0db41a58402)))))) (q (q (q (q (q (w 0xdf403f821b02ea 0x6b60ae83b30c4e 0x6ce3d987a50472 0x1384267836b04dd) (w 0x5ec58d8770837f 0x110c104417b82ea 0x3ce07983228383 0x1f720e1c0f105dd)) (q (w 0xedc32341c9855e 0x16643d941e389b2 0x7b6255883a83d7 0x2616a82d30011) (w 0x20643d98597009d 0x57448141f9800e 0x8ee0ae85e083f7 0x1792001c15d0005))) (q (q (w 0x5742f3425d82ba 0xa160ae876084cf 0x1a22149c15d1139 0x5741a042a382ba) (w 0xab60ae88c4854f 0x184a157c15d12e1 0x5742ed42c782ba 0xb560ae85de85a7)) (q (w 0x1202171c15d0aa1 0x574207432982ba 0x7760ae81dc8657 0x1ab2197c15d13f9) (w 0x57456d433582ba 0xce60ae8b0e866f 0x2d1a1a0c15d1631 0x574595434382ba)))) (q (q (q (w 0xd360ae851e8697 0x1182086c15d0219 0x5740db434f82ba 0xd460ae844c836f) (w 0x10a095c15d0255 0x574173404382ba 0x3ae0ae80ea85cf 0xafa1b3c15d151d)) (q (w 0x57429642bf82ba 0xdd60ae85b086e3 0x145a146c15d0519 0x574029437982ba) (w 0x58e0ae816280a7 0x412105c15d0415 0x574088410582ba 0x5760088a2c8223))) (q (q (w 0x8621c6c0111509 0x4fc16fc32505be 0xdf430486510c56 0x41c229432590b2) (w 0xa6c0fe8878872b 0x127c5a584a30792 0x7f60ac854306e6 0xab21d5c1a908d5)) (q (w 0x56c54b43af85a6 0x1a3c3c1886282b7 0x21c06d82a90cda 0x443f0880f079e) (w 0xe7432940db8f6e 0xb042f143d786d2 0x272421e84a3061e 0xa02187c36d0c92))))) (q (q (q (q (w 0x23a409f43ef810a 0x1cf21fec3c106ae 0xff61fe87bb0f26 0xc3417282b91219) (w 0xe1e1c389b4881f 0x160405f826b0539 0xb1c30682f9057a 0x2fe0d0861b05aa)) (q (w 0x152427d84c90819 0xc6c2f481a50d8e 0xecc35382ff05f2 0x29ac18385208343) (w 0x9ec1b984c90816 0x1aa415682bd0b02 0x14e405382d3065e 0x1a9c1b686d70842))) (q (q (w 0xb4c2f1426b8766 0xdce0ac87b8853b 0x1522206c1590fc1 0x19dc1f1416382c6) (w 0x14c21e4411858e 0x22bc1d840538622 0xe64331441386ae 0xec433883c5077a)) (q (w 0xaec147830c8733 0xb542fb42bb84e6 0x108e0088026883b 0x7fe3a781ff0e95) (w 0x2ba2212c54d102d 0x2052226c6ff02ae 0xdcc3df4385870a 0x11662cc802686e7)))) (q (q (q (w 0x2b62206c40d1039 0x88c46b445f85fe 0x11862f482ae8447 0xdf2231c25711ad) (w 0x11e611c8475836e 0x2df44f189e10d2d 0x55c0a987030e4e 0xe2a0abc1b9084a)) (q (w 0x127a212c23b0cce 0x1ec223ec64712b6 0x124158447f8022 0x10a41714481808e) (w 0x1da446b42e381aa 0x7860f088d68853 0xc8a081c10306c1 0x12343a041e383c6))) (q (q (w 0x121e399826e8907 0x191c3f9876307ad 0x10400d81e306c2 0x1a1c21783b50646) (w 0x10626c801b8762 0x1a1c3f8801b0861 0x205200dc3b10982 0xf5e00d87f703c6)) (q (w 0x63600882490319 0x1e409f80490825 0x17141e4858700ae 0x35c43e86851152) (w 0xe3c1d983610c8e 0xf261ab84c106fa 0xb4c0c382fb01d1 0xcf40a080d704ba))))))) (q (q (q (q (q (q (w 0x42c34c865110fa 0xf3c1b182090212 0x1d543d5808b0de6 0x110c2e341878f4a) (w 0x20d441383c88413 0x1a740bd82090886 0x1ef41e44209871e 0x643dd87c10eb2)) (q (w 0x1461258050867b 0x92e3fb85c71069 0xe3c34e817b0791 0x152436f815a86c7) (w 0x872217c1d10336 0x242218c17702ea 0x110c1a7448b9182 0x1ebc3d5834e8923))) (q (q (w 0x34612b80d0893b 0x1e843cf88c1030d 0x2343d241878032 0xf5e22183d6811b) (w 0x272a171c2e305cd 0xb544f8449f9392 0x2ca16ac235003a 0x195c12e838b003e)) (q (w 0x129610e82e1168a 0x3e401880b501c9 0xd0c31a40b581fe 0x12e416b40e584ea) (w 0xb5425240f9896e 0xec4338810b0212 0xdf431584310646 0xe6405b8231046a)))) (q (q (q (w 0xf1423b830081ff 0x1ffc41780fe85ab 0xbdc23b851c81ff 0xbfc2bb89c915b2) (w 0xb7c11a823101fe 0xdf431586510862 0x2c9a07fc36d0dae 0x1d8c3ff834b093e)) (q (w 0xb5e03f807b0fe6 0x272456c82b505ed 0x8c440e82ff0aee 0x10c416f80ff046a) (w 0xdf4315865105ae 0x187207fc36d0dae 0x165c3cf41998332 0x1bcc58882c8856b))) (q (q (w 0xb262cb87a50f52 0x62180cb270f6d 0xaf445243c58b2a 0x165c2ca81871182) (w 0xb243db82b505fe 0x1b0407f41878b2e 0x1ea207fc0b702a2 0x100a0c3c597030e)) (q (w 0x662164c5230d5e 0xa9c221869b0cfe 0x125c239808f0672 0x216c45185c305aa) (w 0x193432786bf1186 0x15dc3d586490c96 0x80404a82f68333 0x26542e681bb1352))))) (q (q (q (q (w 0xbfc2bb81991392 0x13143d587550f6e 0xb2427980ff09e6 0x165c0c38087056a) (w 0x165c3d284c50a76 0x183204ac5970f52 0x1f41ae865f0eaa 0xbe415183990b8a)) (q (w 0x12dc2d08519037a 0x8fc121834d12ce 0x12b432486b30ce2 0xec42a184510896) (w 0xf342e3866306da 0x13cc26285970f66 0x3fe2d582b5012a 0xed4052857904e1))) (q (q (w 0x17a41a582d3055e 0x1dc17d86c10bc6 0xb041e983d900f6 0x11e43718151057a) (w 0x1e920c3c5d70a7e 0x3fe07f81998b2e 0x1eac3aa83750f6d 0x1acc36b80390b3e)) (q (w 0x171c1b684510896 0x3fc04a85970f66 0x24b201cc4090332 0xd2c1a340958346) (w 0x18ac220843103fa 0x35c11a82310d96 0x2dc192836d06fa 0x3fe221807f03c6)))) (q (q (q (w 0x1a3c19582d505cd 0x78c1b683b500fa 0x171c07f41998646 0xe411e40ff8886) (w 0x78e2cb87a08073 0x165c01340398072 0x3da01cc03903fb 0xf3433142718062)) (q (w 0xa9e3dd87bf0f8e 0xdb434784d30f51 0x165c23885950032 0x123422f881c856b) (w 0xad41b9827902b2 0xb9c1b842b588e2 0xb044d442c9850a 0x13ac3d5875505f3))) (q (q (w 0x1edc2bb85cd1392 0xd364be83ba868f 0xd1a1aec7e700b2 0x192407f8543079e) (w 0x1ea4180836d0dae 0xd743d287b10f3e 0x14ec2cb85950032 0xe615a8039098a)) (q (w 0x259a07fcafb08f1 0xf1215ac4b70972 0x1e943d985c70886 0xe601c85970f52) (w 0xcd623982010669 0xdc201cc1fd0071 0xb5424b82af0896 0x8f401c81e283fb)))))) (q (q (q (q (q (w 0x20443b580fe8073 0x5d410b877881ff 0x78e03f847882eb 0xb7c218834b1395) (w 0xb5c1da4217827e 0x18241b686490282 0xa9429c41418762 0xf3c05642af816e)) (q (w 0x166437a87bd00e6 0x1e7c44b81af07de 0xa92039c7bb0f7e 0x8bc12b843d06de) (w 0x19c41fe80690266 0xe0c01c83b10c12 0x166400c85230a0a 0x2b601c833b07d2))) (q (q (w 0x2b416bc48d1341 0xb7e17e8394815b 0x2b416f82d70e69 0x14140e8838300e6) (w 0xcec29183e9122a 0x166419e40738072 0x1efc056c79f0f86 0x6840cf826a85af)) (q (w 0x8d40eb8907092e 0xc943a487430462 0x41c08583990862 0xe405b807f11d2) (w 0x18ac1b686cb0d1e 0x285c15741a186fa 0x68450d426b8ff2 0xf220d0c26b016e)))) (q (q (q (w 0x23a408387430886 0x6bc002890e84d7 0x9ac09f8069112e 0x1a741d8860902f6) (w 0x5ee2cc8019071e 0x225c0d780df081d 0x5ec1528a171296 0xec4304836d0c92)) (q (w 0x6401c837d0bde 0x1b2426a417b8b32 0x1d041ab83f10f26 0x5ec38b88150fe2) (w 0x68446b85990032 0x1a741d886090a76 0xe403982d7071e 0x1642cc834c82f7))) (q (q (w 0x1f9c039817b091a 0x7dc4bc82f882f7 0x41c0de803d05be 0x192439a81a1001a) (w 0x17bc1d8860906da 0x1eac3d287a906fa 0x24642ae400d8eaa 0x34246805907da)) (q (w 0x1b0c16b817b1142 0xe43f38073071e 0x4843a0400d8a76 0xa4a01ec101020e) (w 0x171c359844b08a2 0xf343e0836d054e 0x13cc2d587c70f76 0x1ce01c87c3001a))))) (q (q (q (q (w 0x1072090c2090031 0x7ac090417b8796 0x1c6a0d0c0390ff6 0x11c406982b90136) (w 0x134c3fb801b0dd6 0x166400c81210886 0x1d8c0c3401b912e 0x26e29f83cd0fe6)) (q (w 0x296c24b844b0525 0x34e15a83cd0b8e 0x6c3d781218f4a 0x16ac0d0809b11ae) (w 0x1acc347800d09e6 0x6e01c807306da 0xe0c058813b0825 0x123424d846d07da))) (q (q (w 0xd5c08081070e82 0x1aa41e3884880e7 0xb4c076874505f6 0x35c03c86c9081e) (w 0x1cc1da813f019a 0xd5c4af88df0336 0x13cc2d585990032 0x192440a84dd0ed6)) (q (w 0x18243df836d0d66 0xe3c34e83b10d0e 0x1ea43f8837d0bde 0xe400d800d1032) (w 0x26e1b180188037 0x209c41a8599059a 0x15e415140b18ff6 0x92c2208865023e)))) (q (q (q (w 0x110c08e839d07b2 0x641a484d30a86 0x1400380b10b32 0x1b2c34785ab009e) (w 0x3401c801b06da 0x90c01080be8163 0x22ec1c389a3047e 0x125c1e68a5b01da)) (q (w 0x1e943d588a10a96 0x1a941b6868f0f62 0xe3c34e84dd109e 0x6cc3cf87b30f5e) (w 0x3400d81510162 0x8bc11340b18072 0xee446b831509fe 0x1acc3f880ff076e))) (q (q (w 0x4fc0cd806906da 0xf445d854b10aa 0x205c3df88151032 0x1b0c35280b10e2e) (w 0xe3c0a886090d3a 0xe4006801b0762 0x6e01c80ac801b 0xbda01ec5990031)) (q (w 0x2742f440ad81de 0x272417b832b0582 0x15dc0fe82ff0b9a 0x27640f87711072) (w 0xfbc058c0db0e11 0x2fe44b81af0b32 0x42410b841302f5 0x2dc03f83830216)))))))) (q (q (q (q (q (q (q (w 0x2fc46b89a70282 0x182419d882f0f02 0x274002862b0762 0xdf42f788970026) (w 0xdb4324868f0dae 0xc1c19a82f6813b 0x15dc16a82ff164e 0x14ec2798497013a)) (q (w 0x2761b686d70d1e 0xbdc160847701dd 0x173459389c9060e 0x1d8c3ff893505fe) (w 0x192429d84f3013a 0x3ba04ec36d0dae 0x272417b87550582 0x15dc16a82ff0b9a))) (q (q (w 0x2743d283010f6e 0x1a3c324853b0036 0x13cc006836d0dae 0xb04202401b8072) (w 0x2c9c4e4830705ee 0x20742bb82ff0b9a 0x1b5c00d87bf0ed6 0x13cc006836d0c92)) (q (w 0xdd413d401b8a76 0x1b2c36b844b08a2 0x15dc1b686170d66 0x1f1c3e587c309ba) (w 0x1ffa04ec7c10eb2 0xdb434786b301a6 0x36e27988391086 0x16642a085430031)))) (q (q (q (w 0xdb459386d705ee 0x36c2bb82ff0342 0x3400d8039013a 0x1d54228837481db) (w 0x11cc3d986170f56 0x14643d786b30dae 0x15dc17f836d048a 0xe404e80db01da)) (q (w 0xf206dc01b001a 0x90c20582bd066e 0x2b6428c87a90d96 0xbfc263836d164e) (w 0x20742bb861709ba 0x1efc3b588151032 0x3401c801b01b6 0x145410583e08037))) (q (q (w 0x7f4187809f0cc6 0x18dc31886550672 0x2ac13986330c6a 0x1b0c4e481bf0abe) (w 0x194445186cb0d3a 0xf6c1b6838f0a76 0x2741be85770762 0x1f143e587c310ea)) (q (w 0x1ffa01ec7c10eb2 0x148204ec839017e 0xd2c19286a90462 0xe6c3ff80b700fe) (w 0x235c5c28a6b0562 0x14ec44b8013013a 0x20e441f84ab0f02 0xf43db81510d4a))))) (q (q (q (q (w 0x27601c800d0036 0x11dc15e82c10159 0x2c9c12285190dae 0x2b63ba82ff06da) (w 0x2fe0d7819503e5 0x42c08481790539 0x2fc46b85390842 0x143425c8201015a)) (q (w 0x8bc15e82c105ee 0xdb459385190dae 0xbfc29d88970026 0x1d540df8460817f) (w 0x13ac45087af0f56 0x11dc23982bd0582 0x2b436586d70d3a 0xdb41c782450a32))) (q (q (w 0x15dc05f857705fe 0x6c01e853b013a 0x1e0a04ec039001a 0x171c3ff40ad8b32) (w 0x2b642187b7015a 0x2fe41d87750519 0x20d445884ab037d 0x11cc10080bf038e)) (q (w 0x272412282f708ee 0x2c9c2e681bb0aee 0x1b5c34e80ad05fe 0xdb41c786490d96) (w 0x3401c803d013a 0x101c230403d8036 0x6fc27581bb1346 0x1a9428c8ad91392)))) (q (q (q (w 0x192436586d70d3a 0x54417f8b2707b6 0x20742bb836d071e 0x1efc3b58811102a) (w 0x6c01e8717102e 0x192006c039001a 0xc6c3a283150406 0x6e26e82bd0582)) (q (w 0xf643485110585 0x1f542cc809b0f9d 0xe43d0815d0fb2 0x3600687d3001a) (w 0x11c416e88dd08d5 0x4042bb809f05ee 0x340e2879e80cb 0xd5407483e08137))) (q (q (w 0x178c2c3842d05f6 0x1d541a583ed0cea 0x35c15e82c108d6 0x40c2208471073a) (w 0x110c2a184d309ae 0x7143d7890b0032 0x1b2c34786490202 0x14ec1d8868706da)) (q (w 0x2b624d8740813b 0x3401c809d064d 0xfb42c387fe813b 0x1e0c269847108d6) (w 0x1a3c080890b0032 0x20e41d8868706da 0x3404d809d103a 0xa1c3a5409d8072)))))) (q (q (q (q (q (w 0x6a41d5849b08e2 0x1eca05fc36d0d1e 0x6422181c5093a 0x40404d8107017e) (w 0x2fe04e8039001a 0xe440a80730fe1 0x2b400681a90032 0x26c05f8101020e)) (q (w 0xd3c4858782815b 0x2074421882f1072 0x3401c809d015a 0x2b600681c4813b) (w 0xeba05fca870381 0x115c03c8497080e 0x134c1ce84d30f4a 0x1d543d488c10a86))) (q (q (w 0x242c00c80d50f56 0x4fc00b86870d1e 0xed41b683b10c12 0xe400680ad013a) (w 0x34606888d6813b 0xc3a042c08511ad 0x1dc1a182d313a2 0x1de1b686491392)) (q (w 0xf041cb80490849 0xbda06dc0d70552 0x10b2074c4bb0972 0xa141f6834106d2) (w 0x135c238813b08d6 0x1ea446084d30a86 0x1a3c080810b0eaa 0x3a41d886870c12)))) (q (q (q (w 0x242c00c836d0dae 0x274056809b05fe 0x28c1bb40ad801a 0x105422983b5057a) (w 0x6ec36b80e9015a 0xbfc593836d0a32 0x26e006809d0136 0x3604d800d0a79)) (q (w 0x1bac2d6831f0e89 0x111c03a409b90ca 0x26a03ac45904be 0x1e2409583290816) (w 0xdb436586b300ea 0x1cc0a7409b89ba 0x1042039c45904be 0x104c223843f072e))) (q (q (w 0x97c04d84c10552 0x53c1d8867108b2 0x4d409b8073081a 0x1dac1c2814b02aa) (w 0x4ca039c1591022 0x235c1f6825707f2 0x50c426843300d2 0x2ba04ec6870c12)) (q (w 0x11a407b81150062 0xe0c1df846d0172 0x27406681390826 0x16241d88145004e) (w 0x1efc039888904f2 0x1fc41ab814b0906 0x97c01c838502b2 0x16204ec00d08b2))))) (q (q (q (q (w 0x97c21983ed0182 0x5141f2868708b2 0x11b409480f4815b 0xf0c1c182d1142a) (w 0x4e41548413004e 0xdc13180ad019a 0x2b0404e851315d2 0x16241d88671028a)) (q (w 0x52c241888904f2 0xe140ac87f106ae 0x3422c825f0072 0x15641e3802a806f) (w 0x153c219807900ae 0x1acc22c825f0286 0x1a1c304836d0d96 0x2ba015c0750762))) (q (q (w 0xefc05c846904e2 0x33409c84130706 0x51438b86d50056 0x1dac44482790b12) (w 0x5640a584831022 0xe3c34e88bb09ba 0x116412f838506ae 0xac0e280268057)) (q (w 0x1cc3f880371032 0x340ac80390f7e 0x15a015c00d081a 0x153c2198079088e) (w 0xde1ab81430982 0xe0c27a85090371 0x143401b81390826 0x15dc56c82f70746)))) (q (q (q (w 0x1b5c22c825f0676 0xec4343860906da 0xa201bc1d1070a 0x10cc03c80ab04ce) (w 0x1a1c30481430a9e 0xf8c27b80928053 0x99c335867b0716 0xaa420983970096)) (q (w 0xa409c80d701aa 0x97c1ab809b006e 0x19c40a5815508b2 0xe141c7869d0762) (w 0x10540ac88110ed6 0xac0a782ff08a6 0x340ac87bf00e6 0xdfc0e740298072))) (q (q (w 0xb440d5899f083e 0xb2c515803304c6 0xf0c189803100c2 0x4e401382a9009a) (w 0xec42608671019a 0x22242c487d9028a 0x1f3c12f87d30886 0xa401c827908b2)) (q (w 0x10c40db400d801a 0x33c22740298c56 0xcba015c10b0656 0x11b2019c10b0212) (w 0x81406040378f3a 0xf2201cc91510ce 0x19c4079404b85ce 0xe0c05940578762))))))) (q (q (q (q (w 0x66416a82e280c3 0x1d543db8091150e 0x1a3c3d287ab0f3e 0x1ce1d8867106da) (w 0x2d2020c4430081 0xeec02c89ef0832 0x26e41fb8aff02d6 0xf3c23887b70de6)) (q (w 0x134c29d808f0786 0x122c4608aed0a86 0xec26285950032 0xdb434784970d96) (w 0x16600887a50f52 0x235c04583810e69 0x1642228323097e 0x1e7c3d283b10c12))) (q (q (w 0x1ea202cc23d0022 0x1132020c0190082 0x934129824900c6 0x162031c1450666) (w 0x55c40b40598846 0x2b9433487b680eb 0x23e45087b10f66 0x1e4c2868b510e69)) (q (w 0x443d782950a92 0x23c1d8860903ae 0x108c008805908fe 0x242c0398018811f) (w 0x4446b87a9011e 0x24c2d584908127 0x1ebc3d587a90f66 0x23c008890b0032)))) (q (w 0x11b2047c05911ae 0x24e2468b5115e6 0x23e0088027011d 0x11fc3d284dd130d) (w 0x443d987af02da 0x1edc02c836d0d66 0x9b8022 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,8855306451825036828784),(6,1573050),(7,98967590600851),(8,1581239),(10,1080966727188471920),(12,14362820694),(13,61147003104703472173903098917513797666),(17,139102583791803),(18,71031291772857637833588850),(19,1490977),(20,130869909614858717284794382),(21,1012721393246394805571444498457),(22,91282754637794183448182798),(23,5534662808035803062311),(25,255045873415228716078413963291),(27,9298240006267967455386),(28,9335137998015013798062),(29,14564114547),(30,111234531356220838533414989),(32,963872587052744726),(33,17780452833154253255857309269333590034),(37,67792960517181004277531823269826805792),(38,1035933479693500513),(39,1080990366688133217),(40,8892366574258851537069),(41,309515236545796537423426199578),(43,4169401057656271273998),(44,15503728826),(45,8634040092485383184499),(46,139103724642491),(47,76471679362562207540445216),(48,1504313881274138671),(49,106115221544993),(50,114861604017017499253432347),(53,1585329197751664657),(54,517972787932512298),(55,157239759601690),(56,4612194978516896579613),(57,76171181910646611350577184),(58,15704342561),(59,2535548808111094594869019747147782),(65,102816619380883),(66,79724190687278),(68,508963389251969080),(69,12214992911),(70,102266796130327),(71,8855491103808745226299),(72,16107618392),(73,13356582206393438527530),(74,6126015639875246845908512667688966),(76,4612203994514123972650),(77,1135039063197753530),(79,68727195140188),(88,76170222490771708669861967),(89,1504245711217672239),(91,43433863675930),(93,950359589014364275),(94,1085473624813707417),(95,12987588791864161656864),(96,139104396075184),(97,132504104607790),(98,119311441690777),(99,139104396083376),(100,98968060395688),(101,134700644655253),(104,1085497266796634158),(105,7464798281412341473378472091574304),(108,1085473625149415595),(109,454634856566621551944209795503268194041870),(110,968367938397724810),(112,65289927264466360981422215),(113,824242854582894678),(114,34456304550110019073490959),(115,139102315430088),(117,14315123814493300858897),(120,842273747646120104),(124,202317723639856),(125,98967590625448),(126,7969808679346279465096),(127,508959538813460512),(129,9334489398843762212896),(130,2028481147634191950828891317288966),(134,17530678889124769464139782),(136,309520072581183968002869313554),(137,61484056442545548688442607980019204146),(144,7464798298942171717687063796785184),(145,1058448728716075162),(146,106114953076896),(147,12952395791),(150,98967926169768),(151,72844680538322124993282214),(152,1085466478256726191),(158,3793263735438554786575352534868118),(159,157232310468622),(163,10470228001),(164,76171219020333935068840108),(167,12885540897),(168,3408064),(173,517972787999858726),(174,100611824230464),(175,8670987630975894544551),(176,436897547668365329),(177,20605366676720917908702815054700265506),(178,123616354697173141394153506),(182,1581152),(185,100616656707630),(186,11142914320168420458531),(190,842266599208919086),(191,94018043199622),(192,98416089710726),(193,124806650757288),(196,92918531571846),(197,9297861653862831292448),(198,1058472369222705325),(200,71032878246906565814698030),(201,9335043393282626437235),(203,139104395788469),(209,1324114368224616454),(210,307042075775556668590215520290),(214,6714970662938188570656),(215,100617059360865),(219,1072086299564922611997169942542),(223,13873563895874768879689),(225,842273747176341672),(226,1499250),(227,563013182924087356),(228,131954281152545),(229,102816485367922),(230,139104664068210),(238,17531121683048928624328710),(239,10994736881380184383498),(240,102815948431406),(241,34155844108748123940339744),(246,8855491060922825105507),(247,157240564908046),(248,1053937981860438154),(250,869290946692645017),(252,16107331696),(253,264949393471234821048244518918),(254,123323420671525002857275424),(255,1135039057962623004),(272,9335133493862879035507),(273,792727004046802990),(277,1099002567986659442),(283,1139531664017686696),(285,1787947744971800582),(286,1892466),(288,842273747042099354),(300,15235178610),(301,1135039063197065312),(302,1823976541990764550),(303,14362001441),(304,819754100241612915),(307,1841990940500246534),(311,206715971502168),(313,1378133375302656018),(314,1378164161628233746),(316,12886179873),(317,206715971502136),(319,102816619585650),(320,1085463728604979342),(321,102816350888050),(322,123623216985037856403734538),(324,481917599077490714),(330,12214198287),(331,14161436786),(332,68723839205405),(334,247603725516224686323537100806),(335,1085473625216540847),(341,1657386792527724592),(342,1747451636638908488),(344,58830449360938),(345,869290946961055897),(346,1657386792058101839),(349,792374110366181861467627921426),(351,30226429353115760382459929),(354,594280737699857463585999806496),(355,1769969634775760968),(356,3925320458740363141798828870569641036509986826),(358,131955757547609),(359,139102986346675),(361,1751918947952836614),(371,15052993577442018517068),(372,32438948806682),(374,9298240006267967332527),(379,1711436585663037500),(387,1711436585662906428),(389,126458199982195),(390,1441187618913452064),(395,12987070831177098330141),(398,114852565067384285721010205),(400,128655411044499),(401,2147663886),(405,1842004685469474822),(407,255045873156951779398740230154),(413,15436898419),(416,15053106169082507141192),(420,8634040081488521805939),(421,1751932692922064902),(424,15052993577442018426905),(425,1693416687716180024),(429,1035945574924869696),(432,53332488683552),(435,193132550029904561722414415878),(438,413),(440,1010265462141132823407404638240),(444,17531343075498062728216582),(445,96768164479022),(446,432),(448,106114617417873),(450,126456722931745),(452,1486230763086635018),(454,132504104632497),(455,420),(460,436892599731879950),(463,416),(464,100950988043956329078448142),(466,1040428282691068039),(467,14094540954),(468,9298240006267967209642),(470,842274847359058035),(472,428),(473,424),(474,2147696662),(478,1504246261309063182),(484,2332732150294759442171193404440608),(488,517972787932479526),(490,6899915549564329934963),(491,1035881246447894550),(493,63779392733266),(494,14315231909132372639788),(499,864786790261981206),(501,842269349062525062),(503,1085463728604979335),(505,96722736381093845670412320),(506,1522263958689046546),(507,139104395567219),(508,1139543212782485714),(509,1135039055345377392),(511,139104060080243),(512,9335133493862543491187),(521,463918595677175822),(523,1080947479962943520),(526,25993159608410576154345478),(528,481918149437308975),(529,1581089),(532,106115422855214),(535,72844274655902706757886055),(536,166029410197518),(546,43433863675926),(548,132503030833198),(553,32989308600346),(555,12618608874393092939858),(556,1761313),(558,106394769987741230205427744),(561,132503030603822),(562,8154433776309922652310),(567,12987192454206232166432),(570,30225543783293934528364558),(572,34155844045687832680071182),(574,8892123330394641072160),(575,15705055338),(576,58830448975883),(578,842273197957398643),(579,511803955926912772305098475268947409494050),(581,16107880630),(583,1085468127255675049),(584,307043588298061411508531421216),(586,76171182131333993711485042),(587,1585320400450560032),(588,916151800253308249208303517746),(589,139102315061402),(592,842273747041992818),(593,35737886392352),(595,1103481976277581939),(599,15705358563),(600,1139543212648317083),(601,1139540462862491827),(609,76473413370052224239362163),(617,1585320401323089952),(627,70730646814484620961644594),(628,63779392602162),(630,842273197487636595),(631,963881381267652723),(632,76171219020333934464827560),(640,100065222066202),(643,1062978719843836079),(654,277331515939561726010775109666),(659,1085496717980688557),(664,911200040096166663786538475568),(666,102816485294194),(668,481918149437284378),(670,12885835840),(675,819738699427610656),(676,517973337956999210),(677,13208386732862775025702),(688,15705006227),(690,139101778436253),(702,129205167038618),(703,13577366650333038387277),(705,131948911910927),(733,12550815901),(739,508960090113040416),(741,563003285641101341),(747,508942495779250208),(750,1666400589322010674),(753,14315123789751604543522),(759,3547451),(763,14462634676551925514246),(766,65289410679054060817121415),(772,3514655),(780,3186983),(783,3186987),(784,24181431311148993462222862),(787,3481903),(789,3547439),(792,3186995),(797,34155991763778151360233489),(800,1085463728806281351),(803,53332220182560),(808,3547457),(809,2028471242300489109506482273075206),(812,3318099),(814,106114751733806),(816,6241738779),(817,53332488618016),(824,3514703),(832,1139543212648169641),(835,3514711),(846,3449191),(850,3416427),(851,3481963),(862,91282533294900588231122958),(865,3449203),(873,93469629595694),(881,508942496047685664),(887,108203104115611853010952271),(892,16107307089),(894,1288129558650028058),(907,1053968764360220768),(913,12550594707),(914,126454038577185),(918,1288072927291637782),(920,12322888959833657655343),(930,1657386792527913008),(936,1085473625417687185),(941,96768432914478),(950,80273610948704),(959,12953452601),(961,138552827412569),(966,1504246261309030447),(968,14765211723),(969,1288061931168702478),(1011,16980517069),(1040,1035926881885814886),(1042,9298212923639857995875),(1059,85772108242972),(1061,12322934001327489499206),(1068,3506368),(1071,12987016787981905428497),(1081,3481959),(1083,1139540460647653546),(1086,3547423),(1092,12886081569),(1093,13872474023115677769815),(1096,100616522227758),(1099,126456119214177),(1101,1139543212648317130),(1104,1053968768856645731),(1105,3514721),(1107,8670811983992216232071),(1110,2744623),(1117,1612350795918622790),(1118,106114617548960),(1120,14362787929),(1126,132504104665263),(1131,1425454),(1143,132505715417264),(1150,102816753819802),(1155,11142315338119445266446),(1157,1761394),(1162,1139543212648317098),(1169,120960373448851),(1177,115462278439051),(1178,138546317779022),(1182,15906463915),(1183,8634112159971199967296),(1184,1914056233065988110),(1187,100065222189071),(1188,100067236249615),(1196,106115221397657),(1203,13577312604388730871887),(1212,1288072926284955665),(1216,792729753094414482),(1220,12550619187),(1252,1441220604597805088),(1253,117269494144196338226946082),(1256,122105197422654854925770786),(1258,1666400589322141778),(1260,12550750365),(1264,106114214731921),(1265,106115020071065),(1270,12550750355),(1271,106115288629401),(1281,132504104665261),(1286,9664061455),(1295,12322934001327489499150),(1296,105557411618831),(1298,842269899086971035),(1304,1139539913509036205),(1308,128656954572938),(1314,1139544862251368620),(1318,13557522579),(1321,792729753027223687),(1322,96768768532615),(1325,12987016787981905813536),(1338,14362542169),(1343,1053945129088696492),(1347,131953609941073),(1355,13208386729564038815782),(1363,1135033558256771143),(1381,120959836577949),(1382,1085463728873414798),(1387,14094123083),(1388,68727195009084),(1390,1134990677303369817),(1393,1053940729431351434),(1398,117659959230487),(1416,139104396075101),(1435,132504104591520),(1439,139102986379445),(1440,1693417239149862968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561565 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13a448588c100d5 0xfb417085750de6 0x126c04985bf0702 0x4040838735091a) (w 0xe7c352836d0d1e 0xb9c1b0406b8022 0x1142e0826708e2 0x1524036850d0736)) (q (w 0x158c21588ba80db 0xb9c31d8366813b 0x56c01e81b50096 0x27413685e309be) (w 0x76c0ea82d304ce 0xdb435980d500da 0x1a941c786c30d3a 0x182409f8017073e))) (q (q (w 0xd8201ec3b50762 0x170420e8471020a 0x14341cd80a3008a 0x1eac2a482e909fe) (w 0xe7c35280110eaa 0xec4304813f002e 0x137c14e4045876a 0x157c08980a50536)) (q (w 0x1b0c34e82e50ac6 0x3341be85ef071e 0x56c0cd822c80db 0x9b416d804309be) (w 0x76c0ea806d0146 0xf400c804503a2 0x1ebc10688a10076 0x443aa87ab00b2)))) (q (q (q (w 0x182409f801700d2 0x6201dc3b50762 0x1ac01d890b0922 0x5b423f809b0b56) (w 0x1eac02c87af011e 0x20201dc0110f66 0x17d41a08a5b10be 0x208201ec23b04ce)) (q (w 0x278c159816703ea 0x222021c7250e8e 0x116412f80630572 0x1ca445e8008808b) (w 0x54c0228063028a 0xec0b6814d0086 0xf2004c059011e 0x287c03e884b06d6))) (q (q (w 0xdc1c187a50122 0x1eac3aa87b30f6e 0xdb41d8868f0ce2 0x83402c80110676) (w 0x42408581010012 0xee485848a806f 0xef201bc011006e 0xe0c1ef87a50116)) (q (w 0x12341c0846d0de6 0x40400887b30e6a 0xdc1d88671020e 0x17da01bc0110f52) (w 0x112c15f8451058e 0x13741378b410afe 0x443aa87ab0aee 0x114c051830500e6))))) (q (q (q (q (w 0xea43db81d105d2 0x1b2c359833b031a 0x1ecc3d7801706da 0xed41d88609027e) (w 0x44004803700b2 0x16ac2798120807b 0x1acc3d787b3007a 0x164008836d0d1e)) (q (w 0x2341da40098012 0x1ea401b80110012 0xe8452d40098022 0x235c08087a5052a) (w 0xf605b87a4806f 0xec43478671006e 0x443d988d706da 0x9c00480110f52))) (q (q (w 0xac1a840098022 0x1e94045839902c2 0x182437987550f56 0x2f4389802b8762) (w 0x1bf400881070e6a 0x2400883b10c12 0x2f45768040806f 0x4408387351216)) (q (w 0xa042178acc8083 0xe0439a879300d2 0x443d783b10c12 0xcc2021c25500b2) (w 0x444858aed02d6 0x10c02083b504aa 0xde23f8009006e 0x235c0088295120d)))) (q (q (q (w 0x12c082841c8083 0xe243db844506e2 0xcac39a866b0126 0x404083810b0212) (w 0xdb434787550f56 0x75c3d785490736 0x164008839f0d4a 0x18ac020819f007a)) (q (w 0x75c450837d0562 0x4402c87af11ae 0x3ac17386468083 0xa44183847308ee) (w 0xcc1a583030842 0x241c142823301ae 0x1bcc4a486bd0646 0x1d543d587af11ae))) (q (q (w 0x18241b686d70216 0xce1be862b0762 0x61418282750841 0x6743168635048e) (w 0x1af4483834b04ba 0x1ebc18c813b01ae 0x64084810b0eaa 0x1edc1be862b1216)) (q (w 0x1641cf86a50126 0x75c08081070e6a 0x1cb43d240438022 0x1edc01980870086) (w 0xe7c30486a50126 0x1cd448580190762 0x14ec0088101020e 0x10446b81d700b2)))))) (q (q (q (q (q (w 0xa3c072813e8067 0x14e41da86090146 0x10401983b10512 0x11fc01b88d70eaa) (w 0x1d42019c0090022 0x954015847d0572 0x1cd405e871308aa 0xae0048011020e)) (q (w 0x99c06081fd0f6d 0x8a40e882e90146 0x4fc034801700f2 0xdb41d8868f0c12) (w 0x1e941da87550f56 0xcc00482550022 0x1641eb40178056 0x18428240198032))) (q (q (w 0x194195850d003e 0x1eac3d2844503fa 0xdb436b868f0eaa 0x19c419d80390f6e) (w 0x235c1c786c30762 0x62015c8d7007a 0x5c015890b011a 0xcc00880590012)) (q (w 0x287a004c42302da 0x5e03c813f0092 0x2600480110f3d 0x235a00cc8cd11ad) (w 0x2b5c158402b966e 0xe3c361856307da 0x211c0b0873c8067 0x11ba01bc70b0dda)))) (q (q (q (w 0x62c01b8add08f6 0xe612988d6806f 0x235a020c1e911ad 0x69c46b40438362) (w 0x12e11288d6808b 0x7c202cc25111ad 0x79c46b4061841a 0x19612788d680c7)) (q (w 0x235a035c21f11ad 0x295446b406d9302 0x1e651288d680e7 0xf9a03ec29f11ad) (w 0x229c46b4081841a 0x22624788d6810f 0x16a045c3a511ad 0x48c46b405b841a))) (q (q (w 0x23e1068a7e811b 0x235a00ac01511ad 0x28c446b40918a0e 0x26e26188d68127) (w 0x235a04ec64111ad 0x4c446b40ad825e 0x2d652988d6815f 0x235a012c02511ad)) (q (w 0x6bc46b40b985da 0x33e1f588d6817b 0x235a028c05111ad 0xfbc46b40e582be) (w 0x3ae22c825e81d3 0x3b625d84b50abd 0x20ec3fc80d31065 0xdb4359868f102e))))) (q (q (q (q (w 0x3be0f6883481a7 0x32079c4430205 0x225c3b640098012 0x1cf42e587fe801b) (w 0x2a9c1e840f58fe2 0x20e207bc839107e 0xb6400440b18162 0x1d140be82f28207)) (q (w 0x24428687fb0fee 0xbca082c0090082 0x104c075800903de 0x142c1c1819100d2) (w 0x41e00480410676 0xbcc233819305dd 0x142c05c8107000e 0x2419d81050082))) (q (q (w 0x5341d6805e820f 0x1f6440a8747079a 0x21f40828107106a 0x27641b6837d0d66) (w 0x24020833b0172 0x244858022820b 0xe4424a41078a7a 0x1e40228025011a)) (q (w 0x14d40c1865d0096 0x2405c80410852 0x9608281070a7a 0x1bdc117815d0c75) (w 0x2f4043804b1112 0x1f4c3ec84dd009e 0x1040128011002a 0x16842e340258012)))) (q (q (q (w 0x1ecc3d287a912ce 0xdb432486b307e6 0x14344ec82790012 0xc64020833b0122) (w 0x1ea2043c009004a 0x276413c87b30242 0xc6402084f30b56 0x241b686b30d1e)) (q (w 0x2402082ee817b 0x9405e87ae820b 0x9412c80b8804b 0x960048087020a) (w 0x3c415580650df1 0x541b681050d66 0x14340258009045e 0x24407280b90126))) (q (q (w 0x2401280410676 0x1c12012c025038a 0x1be402f87fb12f2 0xbc419681010072) (w 0x5b40f0809b0442 0x8e004802308b2 0xbbc4f684a71489 0x8e004802309da)) (q (w 0x16ec24682cf0801 0x262401940398012 0x17e3d780090956 0x105c06e80c50bf9) (w 0x170407384710912 0x1574286838307da 0x1b0c25585490562 0x32c3d781d1071e))))))) (q (q (q (q (q (q (w 0x884522817f0aea 0x74401c805f0232 0x34c3d4848b0012 0x24f425940398b56) (w 0x15942dd848d0936 0xe202fc009022e 0x2403181e1004a 0xe402f82788073)) (q (w 0x941be887d0046 0x143443b84848047 0x259c3d240398012 0xdb435984dd0072) (w 0x8c3d487b30f5e 0x11c41c18aca8047 0x20e4287809f09fa 0x9a424c80330956))) (q (q (w 0xecc35381170b76 0xe6004838f0d86 0x1fda043c0990f6d 0x21c048c83900e2) (w 0x7fc0a680878f66 0x74423f816d0072 0x1edc04c87ae8073 0x3bc1fd83da8127)) (q (w 0x45c51c83ed0126 0x243d8808703fe 0x205412d85488127 0xe1437781c88133) (w 0x26404980eb029e 0x74403180390f62 0xe600483b310e6 0x772049c9d90011)))) (q (q (q (w 0x4fc19180a10902 0x8bc0fb822300d2 0x22ec298819b0042 0x1acc25584dd0a96) (w 0x21cc1be887d06da 0x21c04881030766 0x24c0ff814d0f66 0x8c01c847f02da)) (q (w 0x71c3db4021804a 0x1e8418887b6810f 0x21c179811703fe 0x1ecc00487b10072) (w 0x8601280230042 0x22011c2f30011 0x72c004403984ee 0x2460f28008810f))) (q (q (w 0x22020c0410011 0x46400440998236 0x2e608b80088137 0x2205ec2eb0011) (w 0xbbc00440c5821e 0x39e17a80088197 0x77a082c2f10011 0x40c13941078206)) (q (w 0x42e13f80088213 0x22087c1e10011 0xa0c004406380c6 0x45613e80088227) (w 0x2208bc57d0011 0x24cc00441199246 0x4761ea80088237 0x2208fc8fd0011))))) (q (q (q (q (w 0x1c8c00440f181e2 0x48e52680088243 0x43203cc0790011 0x2b2c004410d8206) (w 0x4ae25080088253 0x22097c3ad0011 0x2340044131890a 0x4ce1908008811b)) (q (w 0x22041c0830011 0x54004408f811e 0x4d62b08008802b 0x2209bc2410011) (w 0x2b400441398b76 0x4ee2938008815b 0x220a0c10306f1 0x33c004413d827a))) (q (q (w 0x1460288008819f 0x2202ec05d0011 0x70c00440e581ca 0x40e08182ba8013) (w 0x28c05288a10ac5 0x1d2403887f88287 0xc5c39a414b907e 0x19405a414d8f6e)) (q (w 0x86010803a80cb 0x1cd201dc5c701e9 0x1eac3db87a100a6 0x110c22b40538eaa) (w 0x3d62cc8348816b 0x54e027800700c6 0xed20aac221056d 0x2f40aa80cd819a)))) (q (q (q (w 0x224408781530202 0xc743c14155809e 0x16640ff803b0296 0x1b5c0aa81530172) (w 0x52e0e2801506da 0x54e37785991001 0xecc4398817102a 0x940a587f1038a)) (q (w 0x1ba0a5c021002a 0x404369837d10fa 0x14003889101ea 0x54c40b4155809e) (w 0x21cc0aa88150fe2 0x52c0e280150766 0x9e20a5c0250042 0x53a09cc0110272))) (q (q (w 0x5409c810b0dde 0x3ac1d9887300ea 0x84008814b070a 0x2d43d34015804a) (w 0x22844ea87b68043 0x1d606184f0804b 0x1cc4778465167d 0x661af80c30032)) (q (w 0x25e428680d10ded 0x24fc3ed87cf09f6 0x157205ac04103a2 0x16fc1f685751142) (w 0x1cc47784650872 0xc2c1af838f0d86 0x26c0bf8041032e 0x3f2039c01500c6)))))) (q (q (q (q (q (w 0x5c406e803508b6 0x18c11784630a8e 0x6405a8073006b 0xdf443e8197068a) (w 0x26c0bf83b30d4e 0xc2c08080b900c6 0x1bc04e4019802a 0x14400c80fb00e7)) (q (w 0x5fc1be887d002a 0x6608080630136 0x1ce1be887d00e5 0x64039807500a5) (w 0x26c0bf801500a2 0x10408080b900c6 0xfe200cc1050f52 0x3ec02c80c70b72))) (q (q (w 0x1942784073839a 0x8ac039845d08c6 0x242c3d3802107da 0x1a1c1b6868f0172) (w 0x41404d817f0762 0x144257801900c6 0x663d48041002a 0x2f40318ae3019d)) (q (w 0xca010c0410032 0x25a019c8170e2e 0x5bc23783c3010a 0x11c401a85fd0cc6) (w 0x65c21a843700ce 0x47402f82370fce 0x984150807d031e 0x18c00383491472)))) (q (q (q (w 0x1041b6868f017a 0x15dc4128838806b 0x1b0c2b1893f006a 0x28e41f6838f09d2) (w 0x1c130807d0066 0x74400a80510042 0x2f413480630082 0xa5c51c40218032)) (q (w 0x18c00c80bd0042 0x10ec07040198082 0xdb4347836108de 0x8dc0cb830b08e2) (w 0x1ea402982a100a2 0x4bc06581310302 0x1e4061846300b2 0x40405c80990136))) (q (q (w 0x8600c80150046 0x62402a82970235 0x324025875b008a 0x32c0438113015e) (w 0x5402880190042 0x8622c830a8033 0x1ffa00cc0270031 0x392019c81d0162)) (q (w 0x23409580ad0676 0x112400440358082 0x104044803500f2 0xe4c0918348806b) (w 0x12a022c7e700c6 0xd42cc8045026e 0x5240b982b6808b 0xd2408a813309e2))))) (q (q (q (q (w 0xd408780630b32 0x41201ac023008a 0x112402c804581e2 0x6400a81c5006a) (w 0x2244037837a806b 0x9e4080806d019e 0xdf443e80110172 0x12e00c80350136)) (q (w 0x128c15c80cd056d 0x4b40cb8345016a 0x2e413c810100d6 0x1a9c1be887d0022) (w 0x3c411780350766 0x5402580590892 0x16422480090032 0x2600a80190096))) (q (q (w 0xdc22e80e30279 0x1d0201bc36d0d1e 0x32a028c7d30532 0x240198051006e) (w 0x118c02c80f10b32 0x9e4025822f0892 0x3444880110172 0x5401a80990136)) (q (w 0x2600c81c50032 0xd22006c2b50fe5 0x10403180090b2a 0x414031804115c6) (w 0x560118009047a 0x2400cc5950915 0x10c07485008067 0x404004809b019e)))) (q (q (q (w 0x33a01ac033002a 0x222406284630116 0xd40a2802b04f2 0xae00a80090066) (w 0x40403c84630a01 0x9c0158033002a 0xb2004c0090b2e 0x561d98627141a)) (q (w 0x81c03085030245 0x984005800907fe 0x984082402b820a 0x540b48124805b) (w 0xec3d4403383a2 0xd141b2843914ea 0x4641d384930836 0xcc003814703f2))) (q (q (w 0x54048800f13c2 0x41405d812103a2 0x4d401680090056 0x862003c023005a) (w 0x1ecc11c800f852a 0x243d083b30c4e 0x1e01181d1000e 0x563d0829508f1)) (q (w 0x984060800b00c1 0x8c08283f701b2 0x1c29183fe8017 0x152428683fe8057) (w 0x8541078028805b 0x18cc081855e8067 0x7ec001841d0af6 0x50c00f83570007)))))))) (q (q (q (q (q (q (q (w 0x192410883230f4a 0x1d541c786c306da 0x138c26a87b103b2 0xdf43d5803309a2) (w 0x1ebc1d988731142 0xd40d687a4806b 0x243d787b1005a 0x1c005802b0f42)) (q (w 0xb4c1ee400b8012 0x1524158819f0736 0xae1d98627043a 0x132c2aa83c30221) (w 0x9ea01ac4f309b6 0x1b2c3aa80350efe 0x8743d280a106da 0x1edc2bb8323027e))) (q (q (w 0xecc31383b10c12 0xe3401181d1052a 0x1c00580090f5e 0x12405987a4800f) (w 0xd63d5832f099a 0xd410e8047020d 0x187c31881090abe 0xa405082311396)) (q (w 0x1d542798323027e 0x18241be87a10f56 0xecc31383b10ce2 0xd614a838f0d86) (w 0x15dc1b686491392 0x1c3d787b70f42 0x194a003c00b0012 0xa3c56c82f70746)))) (q (q (q (w 0xf4201bc0ab0282 0x120401b819f003e 0xec43048323027e 0xe3c361855f0dae) (w 0x1b2c1d98873037e 0x1ec414a803786da 0x943db88a10aee 0x1b0c3aa87ab0f5e)) (q (w 0x240038025871e 0x862003c0210016 0x744196822f024e 0xecc3138023023e) (w 0x1d543d587b3002a 0x13f2005c009000e 0x25041d940158f22 0x9944a382188043))) (q (q (w 0x8c08f81d1065a 0xecc313828b006a 0xee3db85770012 0xd4020c11f0659) (w 0x1edc2bb803b045e 0x1ebc00580070516 0x8bc00740358012 0xd448a80c103a2)) (q (w 0xcec00483b30c4e 0x50c197400b8016 0x86c19181d903a6 0x1b0c1d986270042) (w 0x1eac1458295071e 0x1352007c7b10f5e 0x120412e832f003e 0x1824191813f0286))))) (q (q (q (q (w 0x1b0c1d988730762 0x58c26a4021871e 0x274401082130422 0x8bc02087a10462) (w 0x1ec401285ab001e 0x1d543d587af1142 0x2400583b310e6 0x1e01380070516)) (q (w 0x1d72005c16307a1 0xf2007c17702ea 0x1e00480070202 0x11c40fd81a50029) (w 0xe6407984d3057a 0x16543d380d70f52 0x8d43aa83230b56 0x241be87ab0052))) (q (q (w 0x4fc08080a10f4a 0xc8c35286091146 0x1743d0815110b2 0x2414a87b1000e) (w 0x1e9c05f87a8802b 0x8e40db86990b2a 0x1e843d587550f66 0x134a010c00900ba)) (q (w 0x1a643d387a91622 0x1654060822f036e 0x1d5400482950042 0x5402e87a10f56) (w 0x5c0864015800e 0xec4338860900e2 0x860fd821c802f 0xe0c23881290e69)))) (q (q (q (w 0x19cc50f8a5b08f6 0x125c24340258d32 0x16542bb88c11392 0x6b445186510d96) (w 0x13141d8837d06da 0x243d287b70eaa 0x2562014c7a90a76 0x1e8408b814d13de)) (q (w 0x2dc08087a90052 0x2bb43d383b11146 0x243d284450b2a 0x7c3c640198032) (w 0x2841d880170ce2 0x9443e872d027e 0x243d28755150e 0x5e3db87a90f66))) (q (q (w 0x19440d689c902c9 0x280c02d402586fa 0x4d4011811d0b2a 0x1d540fe80250f42) (w 0x228c05b81010f56 0x1ea43db87a50762 0x2414a8019002e 0x24a003c015000e)) (q (w 0x165c003401580be 0x6600d87f6802f 0x1f4200dc599000d 0x1f3c51087d300ae) (w 0xc2418640238fba 0x78c00c4025857a 0x175c371823901f2 0x20d200cc36d0d66)))))) (q (q (q (q (q (w 0x206440582cd0792 0x64014c8270ff6 0xdf4011862b001e 0x2400380110b56) (w 0x6600b801b09e6 0x1fdc3f789351115 0x8e407f80f903c6 0xa41b686cb0d66)) (q (w 0xdf4011862b001e 0x2400380110032 0x36a00cc0170036 0x2041ad80b701aa) (w 0x1f643e78a210fa2 0x78a00dc3b10ce2 0xdb4359823901f2 0x442cc80228053))) (q (q (w 0xc401784ce8047 0x12ac2a584dd01be 0x1fdc1628069141a 0x13c00781e308f2) (w 0x18ac359869d001a 0xdf41b6838f01fe 0x44011859701a6 0x16ac00c8009000e)) (q (w 0xaf42258352801b 0x4c16985e3055a 0x165c077804f0902 0x8c411a80a1092e) (w 0xc8c05b88a30d96 0xec41b684750732 0x1fec3ee88191076 0x3441387790b06)))) (q (q (q (w 0x6400480070022 0x14c426e87f6801b 0x8c11c80ff0052 0xdb431586b3001e) (w 0x1c008859706fa 0x3e00680190012 0x4041a4803f0591 0x2dc34781350c12)) (q (w 0x202c1b683b10732 0x1fec2c18779104e 0x3c40c85991086 0x640048007001a) (w 0x3e01b83da801b 0x8200cc35701b5 0x8d44e586190346 0x97430c80948043))) (q (q (w 0x10c411a89d11396 0x87427b855e8047 0x7c00e81090166 0x864e580210c62) (w 0x74014c1070439 0x272c011861f0002 0x82000c2310142 0xe3c36183b10ce2)) (q (w 0x1fc1be862b0862 0x2a405385dc803b 0xed4191807b00ee 0x13a2010c38f0d86) (w 0x1da011c0a3014a 0x22b410c402f80f6 0x3043e8822f0e62 0x24542cc838303a2))))) (q (q (q (q (w 0x443e780091136 0xab42bc84e68063 0x4c08282d304d2 0x1d740268399092e) (w 0x441d888a30faa 0x120408080a10fa6 0x1f6c49f8445016e 0x2419d87e10062)) (q (w 0x4e00887d90f9e 0x1d7427985990035 0x24fc007401b8022 0x4c2bb801b0fb6) (w 0x28843ae87d50fb2 0x2400680070022 0x1a040224013802e 0x74411786210786))) (q (q (w 0x245425880c10706 0x6e09d80091136 0x20bc40787830791 0xdf431584310b32) (w 0x2403f801b1072 0x1fc00d881d0676 0xffa00dc33b0012 0x12c42918045031e)) (q (w 0x1c09d801b0ffe 0x6e00b833b001a 0x20c44b800501e9 0xf42002c0b70202) (w 0xac19781fb06b2 0x12040128231046a 0x205438b8741036e 0x540028811102e)))) (q (q (q (w 0x18ac03f84310ca2 0x111405b80a106fa 0xa002c0090a76 0x83c1e880f706b2) (w 0x8c411a84810056 0x20bc41f81b70956 0x10c405080051072 0x14ec03f8445016e)) (q (w 0x1b0c1be862b0ca2 0x7ea001c009071e 0x9a400f855f0af6 0x74410780e707a2) (w 0x120411882350056 0x4fc0db81010142 0xec4304837d0646 0x16255838f0d86))) (q (q (w 0x2e10882130015 0xb42ce8033152d 0x23c13480390abe 0x1400584a307ee) (w 0x1d8c3ff87f90956 0x1b0c00187f70fe6 0x6c1be838f0d3a 0x24006853b000e)) (q (w 0x2001c013002e 0x194440f81b71392 0x62000c62b0862 0x147404f40058142) (w 0x17741fa833f080e 0x272c32c86310212 0x6dc118823513a2 0x19444e4862b0862))))))) (q (q (q (q (w 0x2c2cc88028017 0x1b0c1d88671000a 0x18ac03f8431071e 0x111405b80a106fa) (w 0xcbc30f8028800b 0x10c40db82311396 0x1400040158c56 0x14ec03f8445016e)) (q (w 0x6279800906fa 0x157c21384c904dd 0x2c10e81090bba 0x544e580470c62) (w 0xec4304813f036e 0x1b0c1b686cb0c56 0xdf432889c9071e 0xbc002c0210046))) (q (q (w 0x1d8c49a80210046 0x13cc00087f70fe6 0x62d580090a76 0x207c419801d036d) (w 0xdf4315807f0862 0x2e22280b70142 0x10c400284ab001d 0x162bb837d0c56)) (q (w 0x2a5c240819f0281 0x12dc25a882301da 0x15dc4e4800b000a 0x111405b84310142) (w 0xdf4315865100fe 0x2e1c786c30d3a 0x140108023005d 0x1fdc3f98763126a)))) (q (q (w 0xc2d580010016 0x1c00480170026 0x9c000c00d0a76 0x13ba002c5970007) (w 0x2e420983830246 0x1fc075845904f2 0x53c00283850012 0x600180110002)) (q (w 0x411e4003838a 0x104c33080b6800b 0x2414a87a506c2 0x1e9c00287af0f52) (w 0xc000890b1182 0x81c5004e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h27 h31 h55 h59 h60 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561565 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4115 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1089 18),(R Z2114 u97 97),Z3456⟩,⟨Z323,Z1277,(R Z2351 u45 45),Z3704⟩,⟨Z618,Z1506,Z2733,Z3912⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R u60 Z2981 60),Z4015⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1167,(R u98 Z2160 98),Z3521⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2456,Z3794⟩,⟨Z694,(R Z1628 u31 31),Z2779,Z3932⟩,⟨(R Z938 u27 27),(R u34 Z1918 34),(R u60 Z3091 60),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1199,Z2228,Z3591⟩,⟨Z478,(R u60 Z1412 60),(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 (R Z1729 u2 2) 34),Z2875,(R Z3952 u112 112)⟩,⟨(R u18 Z985 18),(R Z1984 u55 55),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4057⟩⟩,⟨⟨Z287,Z1226,(R (R Z2274 u112 112) u124 124),Z3651⟩,⟨Z547,Z1464,(R u60 Z2655 60),Z3882⟩,⟨Z795,Z1782,(R (R Z2935 u59 59) u61 61),Z3991⟩,⟨Z1051,Z2034,Z3321,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3465⟩,⟨Z382,Z1287,(R u109 Z2363 109),Z3745⟩,⟨(R u15 Z630 15),Z1512,(R Z2751 u125 125),Z3917⟩,⟨(R u82 Z901 82),(R Z1874 u45 45),(R Z3012 u124 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1179 u95 95) u119 119),Z2179,Z3542⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),Z2488,Z3810⟩,⟨Z702,Z1649,Z2787,Z3936⟩,⟨Z950,(R u98 Z1937 98),(R u60 (R Z3096 u59 59) 60),(R (R Z4041 u27 27) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1210,(R u60 Z2233 60),Z3614⟩,⟨(R Z509 u66 66),Z1421,Z2598,Z3854⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),(R Z2884 u55 55),Z3956⟩,⟨(R u82 Z1007 82),Z2016,(R u63 Z3266 63),Z4062⟩⟩,⟨⟨Z300,Z1235,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3668⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),Z2670,Z3886⟩,⟨Z817,(R u34 Z1800 34),(R u123 Z2942 123),Z3996⟩,⟨Z1064,(R (R Z2058 u103 103) u112 112),Z3328,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4133 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1132,(R u34 Z2134 34),Z3491⟩,⟨Z399,(R u18 Z1297 18),Z2375,Z3759⟩,⟨(R u109 Z651 109),Z1516,Z2756,Z3922⟩,⟨(R u82 Z909 82),(R u109 Z1898 109),(R u127 (R u123 Z3056 123) 127),Z4026⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1184,(R Z2195 u59 59),Z3553⟩,⟨(R u65 Z443 65),Z1381,(R Z2538 u97 97),Z3823⟩,⟨(R Z721 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2795,Z3942⟩,⟨Z962,(R u98 Z1948 98),(R Z3198 u61 61),(R Z4045 u27 27)⟩⟩,⟨⟨(R u65 Z231 65),Z1215,(R u60 Z2240 60),Z3619⟩,⟨(R u15 Z517 15),Z1428,(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R u15 Z783 15),Z1751,(R Z2908 u119 119),Z3981⟩,⟨Z1023,Z2021,(R u63 (R u60 Z3270 60) 63),Z4068⟩⟩,⟨⟨(R u15 Z308 15),Z1254,Z2329,Z3686⟩,⟨Z605,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2697 u124 124),Z3900⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1811 34),Z2958,Z4005⟩,⟨Z1072,Z2074,Z3341,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4137 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3498⟩,⟨Z404,(R u18 Z1305 18),(R u63 (R u15 Z2392 15) 63),Z3764⟩,⟨(R u109 Z663 109),Z1606,Z2767,Z3926⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R u127 (R u123 Z3063 123) 127),Z4030⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,Z1191,(R Z2218 u111 111),Z3564⟩,⟨(R u65 Z450 65),Z1394,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨(R u15 Z729 15),(R u34 (R u1 Z1668 1) 34),Z2805,Z3946⟩,⟨(R u18 Z973 18),Z1971,Z3220,Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1222,Z2253,Z3637⟩,⟨(R Z536 u27 27),Z1447,(R Z2643 u119 119),Z3874⟩,⟨(R u15 Z787 15),Z1765,Z2920,Z3985⟩,⟨Z1039,Z2028,(R u63 Z3274 63),Z4073⟩⟩,⟨⟨(R u15 Z315 15),Z1264,Z2344,Z3692⟩,⟨Z614,Z1501,(R (R Z2721 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R u60 Z2968 60),Z4009⟩,⟨(R u18 Z1081 18),(R u109 Z2097 109),Z3427,(R Z4109 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1094 18),Z2117,Z3460⟩,⟨Z329,Z1280,(R Z2354 u45 45),Z3706⟩,⟨(R u15 Z619 15),Z1507,Z2736,Z3913⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2990,Z4016⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),(R u98 Z2163 98),Z3524⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2458,Z3799⟩,⟨Z695,(R Z1629 u31 31),Z2781,Z3933⟩,⟨(R Z941 u27 27),(R u34 Z1922 34),(R u60 (R Z3092 u59 59) 60),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4164,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1200,(R u60 Z2229 60),Z3596⟩,⟨Z486,(R u60 Z1413 60),(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1735 98),(R Z2880 u55 55),Z3953⟩,⟨(R u82 Z997 82),Z2011,(R (R Z3228 u94 94) u125 125),Z4059⟩⟩,⟨⟨Z288,Z1227,(R (R Z2275 u112 112) u124 124),Z3654⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u60 Z2656 60),Z3883⟩,⟨Z796,(R (R Z1794 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨Z1053,Z2037,Z3323,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1126 u94 94),(R u34 Z2128 34),Z3467⟩,⟨Z388,Z1288,(R u109 Z2364 109),Z3746⟩,⟨(R u15 Z632 15),Z1513,(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨(R u82 Z902 82),(R Z1877 u45 45),(R Z3013 u124 124),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1180 u95 95) u119 119),Z2185,Z3543⟩,⟨(R u1 Z426 1),(R Z1337 u94 94),Z2499,Z3813⟩,⟨(R Z718 u94 94),(R (R Z1653 u94 94) u95 95),Z2788,Z3937⟩,⟨Z951,(R u98 Z1938 98),Z3177,(R Z4042 u27 27)⟩⟩,⟨⟨(R u1 Z213 1),Z1212,(R u60 Z2235 60),Z3615⟩,⟨(R Z510 u66 66),Z1423,Z2604,Z3858⟩,⟨(R u15 Z780 15),(R u98 Z1742 98),Z2898,Z3957⟩,⟨(R u82 Z1009 82),Z2017,(R u63 Z3267 63),Z4064⟩⟩,⟨⟨(R u15 Z302 15),Z1241,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3670⟩,⟨Z590,Z1490,Z2679,Z3895⟩,⟨Z820,(R u34 Z1801 34),Z2948,(R Z3999 u112 112)⟩,⟨Z1065,(R (R Z2059 u103 103) u112 112),Z3335,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4134 u112 112),Z88,Z88⟩,Z1135,(R u98 Z2145 98),Z3493⟩,⟨Z400,(R u18 Z1299 18),(R Z2381 u112 112),Z3760⟩,⟨Z652,Z1519,Z2757,(R Z3923 u27 27)⟩,⟨(R u82 Z910 82),(R (R Z1901 u97 97) u103 103),(R u127 (R u123 Z3057 123) 127),Z4027⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,Z1185,(R Z2196 u59 59),Z3559⟩,⟨(R u65 Z446 65),(R u123 Z1382 123),(R Z2539 u97 97),Z3826⟩,⟨(R Z723 u94 94),(R (R Z1657 u95 95) u128 128),Z2799,Z3943⟩,⟨Z967,Z1955,(R Z3199 u61 61),(R Z4046 u27 27)⟩⟩,⟨⟨(R u65 Z232 65),Z1216,Z2241,Z3632⟩,⟨(R u15 Z519 15),Z1432,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u15 Z784 15),Z1752,(R (R Z2909 u119 119) u128 128),Z3982⟩,⟨Z1027,Z2025,(R u63 (R u60 Z3271 60) 63),(R Z4070 u112 112)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1256 u27 27),Z2341,Z3688⟩,⟨Z606,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2700,(R Z3901 u27 27)⟩,⟨Z830,Z1824,(R Z2963 u125 125),Z4006⟩,⟨Z1074,Z2080,Z3372,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4138 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3500⟩,⟨Z405,(R u18 Z1306 18),(R u63 Z2399 63),Z3773⟩,⟨(R u109 Z664 109),Z1617,Z2768,(R Z3928 u103 103)⟩,⟨Z917,(R u34 Z1911 34),(R (R u123 Z3068 123) u124 124),Z4031⟩⟩,⟨⟨⟨Z186,Z4158,Z186,Z186⟩,Z1192,Z2223,Z3582⟩,⟨(R u65 Z452 65),Z1406,(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1669 1) 34),Z2859,Z3947⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1223,Z2258,Z3639⟩,⟨Z541,Z1452,Z2647,Z3875⟩,⟨Z790,Z1769,Z2921,Z3986⟩,⟨Z1043,Z2029,Z3317,Z4074⟩⟩,⟨⟨(R u15 Z317 15),Z1268,Z2345,Z3696⟩,⟨Z615,Z1502,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),(R u60 Z2969 60),Z4010⟩,⟨(R u18 Z1083 18),(R u109 Z2102 109),Z3428,(R Z4110 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4117,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3463⟩,⟨Z332,Z1285,(R u109 Z2361 109),Z3719⟩,⟨(R u15 Z620 15),Z1509,(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u18 Z894 18),Z1855,Z2998,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1177 u95 95) u119 119),Z2170,Z3536⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),Z2459,Z3803⟩,⟨Z697,(R Z1630 u31 31),Z2782,Z3934⟩,⟨Z948,(R u98 Z1932 98),(R u60 (R Z3093 u59 59) 60),(R (R Z4038 u27 27) u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4166,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1205,Z2230,Z3604⟩,⟨Z497,(R u60 Z1414 60),Z2594,Z3848⟩,⟨Z777,(R u98 Z1736 98),(R Z2881 u55 55),Z3954⟩,⟨(R u82 Z998 82),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4060⟩⟩,⟨⟨Z293,Z1228,(R u109 Z2309 109),Z3661⟩,⟨(R Z564 u79 79),(R (R Z1470 u31 31) u61 61),(R u60 Z2664 60),Z3884⟩,⟨Z814,(R (R Z1795 u97 97) u103 103),(R u123 Z2940 123),(R Z3994 u103 103)⟩,⟨Z1058,Z2053,Z3325,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R u34 Z2131 34),Z3488⟩,⟨Z391,(R u18 Z1290 18),(R u109 Z2365 109),Z3756⟩,⟨(R Z643 u45 45),Z1514,Z2753,Z3920⟩,⟨(R u82 Z906 82),(R u109 Z1886 109),(R Z3015 u124 124),Z4023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),Z3545⟩,⟨(R u65 Z437 65),Z1369,Z2511,Z3816⟩,⟨Z719,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2793,Z3939⟩,⟨Z960,(R u98 Z1942 98),Z3194,(R Z4043 u27 27)⟩⟩,⟨⟨(R u65 Z226 65),Z1213,Z2236,Z3616⟩,⟨Z512,Z1425,Z2610,Z3860⟩,⟨(R u15 Z781 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3958⟩,⟨(R u82 Z1011 82),Z2019,(R u63 Z3268 63),Z4065⟩⟩,⟨⟨(R u15 Z305 15),Z1242,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3680⟩,⟨Z593,(R (R Z1494 u94 94) u95 95),Z2680,Z3896⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1802 34),(R u123 Z2953 123),(R Z4000 u112 112)⟩,⟨Z1070,Z2064,Z3337,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4135 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1141,(R u98 Z2148 98),Z3495⟩,⟨Z401,(R u18 Z1302 18),(R u63 Z2388 63),Z3762⟩,⟨(R u109 Z653 109),Z1520,Z2761,Z3924⟩,⟨(R u82 Z912 82),Z1905,(R u127 (R u123 Z3061 123) 127),Z4028⟩⟩,⟨⟨⟨Z176,Z4154,Z176,Z176⟩,Z1187,(R u123 Z2199 123),Z3560⟩,⟨(R u65 Z447 65),(R u123 Z1383 123),(R u34 (R u18 Z2551 18) 34),Z3828⟩,⟨(R u15 Z725 15),(R u34 (R u1 Z1663 1) 34),Z2802,(R Z3944 u27 27)⟩,⟨(R u18 Z971 18),Z1959,(R Z3200 u61 61),(R Z4047 u27 27)⟩⟩,⟨⟨(R u65 Z233 65),Z1217,(R u60 Z2242 60),Z3633⟩,⟨(R u15 Z525 15),Z1437,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u15 Z785 15),Z1754,(R (R Z2910 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨Z1032,Z2026,(R u63 Z3272 63),Z4071⟩⟩,⟨⟨Z310,(R Z1259 u27 27),Z2342,Z3689⟩,⟨Z612,(R (R Z1498 u94 94) u125 125),Z2710,Z3902⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2965,Z4007⟩,⟨Z1076,(R Z2086 u45 45),Z3385,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4140 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3503⟩,⟨Z406,Z1311,(R u63 (R u15 Z2401 15) 63),Z3787⟩,⟨(R Z665 u79 79),Z1618,Z2776,Z3929⟩,⟨Z924,(R u34 Z1916 34),(R u60 Z3086 60),Z4033⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4159,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1196,Z2224,Z3586⟩,⟨Z455,(R u60 Z1407 60),(R u98 (R u82 Z2577 82) 98),Z3832⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1720 34),Z2871,(R Z3949 u103 103)⟩,⟨(R u18 Z982 18),(R Z1982 u55 55),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4054⟩⟩,⟨⟨(R Z270 u2 2),Z1224,(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z542,Z1453,(R u60 Z2652 60),Z3880⟩,⟨Z792,Z1770,(R (R Z2933 u59 59) u61 61),Z3987⟩,⟨Z1044,Z2030,Z3318,Z4075⟩⟩,⟨⟨(R u15 Z318 15),Z1273,Z2348,Z3697⟩,⟨Z616,Z1503,(R (R Z2724 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),(R u60 Z2977 60),Z4011⟩,⟨(R u18 Z1087 18),(R u109 Z2103 109),Z3437,(R Z4111 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3464⟩,⟨Z353,Z1286,(R u109 Z2362 109),Z3722⟩,⟨(R u15 Z621 15),Z1510,(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,Z3010,Z4019⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1178 u119 119),Z2174,Z3540⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),Z2460,Z3806⟩,⟨Z701,(R Z1631 u31 31),Z2783,Z3935⟩,⟨Z949,(R u98 Z1936 98),(R u60 (R Z3094 u59 59) 60),(R Z4039 u27 27)⟩⟩,⟨⟨(R u1 Z211 1),Z1208,(R u60 Z2231 60),Z3613⟩,⟨Z498,(R Z1415 u27 27),Z2597,Z3849⟩,⟨(R u15 Z778 15),(R u98 Z1737 98),(R Z2883 u55 55),Z3955⟩,⟨(R u82 Z1000 82),Z2014,(R u63 (R u60 Z3265 60) 63),Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1231,(R u109 Z2311 109),Z3665⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R u60 Z2665 60),Z3885⟩,⟨Z815,Z1799,(R u123 Z2941 123),Z3995⟩,⟨Z1063,Z2056,Z3327,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1130,(R u34 Z2132 34),Z3489⟩,⟨Z395,(R u18 Z1293 18),Z2374,Z3758⟩,⟨Z650,Z1515,Z2755,Z3921⟩,⟨(R u82 Z907 82),(R u109 Z1887 109),(R u127 (R u123 Z3055 123) 127),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,Z1182,(R Z2193 u59 59),Z3546⟩,⟨(R u65 Z441 65),(R u123 Z1371 123),(R Z2537 u97 97),Z3817⟩,⟨(R Z720 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2794,Z3941⟩,⟨Z961,(R u98 Z1943 98),Z3197,(R Z4044 u27 27)⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R u60 Z2239 60),Z3618⟩,⟨(R u15 Z513 15),Z1426,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u15 Z782 15),Z1746,(R (R Z2907 u119 119) u128 128),Z3960⟩,⟨Z1021,Z2020,(R u63 (R u60 Z3269 60) 63),(R Z4067 u103 103)⟩⟩,⟨⟨Z307,Z1245,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3684⟩,⟨Z594,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2692,Z3899⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),(R u123 Z2954 123),Z4003⟩,⟨Z1071,Z2067,Z3339,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4136 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3496⟩,⟨Z403,(R u18 Z1303 18),(R u63 Z2390 63),Z3763⟩,⟨(R u109 Z654 109),Z1521,Z2762,Z3925⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R u127 (R u123 Z3062 123) 127),Z4029⟩⟩,⟨⟨⟨Z184,Z4155,Z184,Z184⟩,Z1190,(R u123 Z2212 123),Z3561⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨(R u15 Z726 15),(R u34 (R u1 Z1666 1) 34),Z2804,Z3945⟩,⟨(R u18 Z972 18),Z1965,(R Z3201 u61 61),(R Z4049 u27 27)⟩⟩,⟨⟨(R u65 Z237 65),Z1218,(R u60 Z2243 60),Z3635⟩,⟨(R u15 Z530 15),(R Z1444 u124 124),(R u123 Z2629 123),Z3873⟩,⟨(R u15 Z786 15),Z1763,Z2912,(R Z3984 u27 27)⟩,⟨Z1038,Z2027,(R u63 Z3273 63),Z4072⟩⟩,⟨⟨(R u15 Z314 15),Z1262,Z2343,Z3690⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),Z2719,Z3903⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R u60 Z2966 60),Z4008⟩,⟨(R u18 Z1077 18),(R Z2089 u45 45),Z3424,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1156,(R u98 Z2158 98),Z3517⟩,⟨(R u1 Z411 1),(R u82 Z1316 82),(R u63 (R u15 Z2402 15) 63),Z3789⟩,⟨Z671,Z1623,Z2778,(R Z3931 u112 112)⟩,⟨Z936,(R u34 Z1917 34),(R u60 Z3087 60),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z194,Z4161,Z194,Z194⟩,Z1197,(R u60 Z2226 60),Z3587⟩,⟨Z469,(R u60 Z1410 60),(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1723 34),Z2872,Z3950⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨Z275,Z1225,(R (R Z2272 u112 112) u124 124),Z3644⟩,⟨Z546,Z1455,Z2654,Z3881⟩,⟨Z793,Z1781,(R (R Z2934 u59 59) u61 61),Z3988⟩,⟨Z1048,Z2031,Z3319,Z4076⟩⟩,⟨⟨(R u15 Z320 15),Z1274,Z2349,Z3703⟩,⟨Z617,Z1504,(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u60 Z2978 60),Z4012⟩,⟨(R u18 Z1088 18),(R u109 Z2109 109),Z3445,(R Z4113 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
