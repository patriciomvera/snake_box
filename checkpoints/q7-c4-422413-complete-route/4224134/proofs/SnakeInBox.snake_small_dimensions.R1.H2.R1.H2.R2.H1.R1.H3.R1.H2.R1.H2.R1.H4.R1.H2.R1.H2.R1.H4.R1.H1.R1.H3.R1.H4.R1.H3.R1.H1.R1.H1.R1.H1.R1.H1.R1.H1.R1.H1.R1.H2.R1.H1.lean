import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1951295 : Store4 := (node (node (node (node (node (lf 155659) (lf 139101174472877) (lf 137455330025650) (lf 138551351017536)) (node (lf 10478164998020038606868) (lf 63228026216531) (lf 3350935) (lf 10478164998020038606868)) (node (lf 7315267629) (lf 53332555767837) (lf 3318163) (lf 7315267629)) (node (lf 4094107701) (lf 13282160193960348811304) (lf 100065759117336) (lf 4094107701))) (node (node (lf 1225023082331250696) (lf 47834058006599) (lf 66528306077753) (lf 131955220676686)) (node (lf 123705863938201) (lf 14899937495) (lf 3490079) (lf 123705863938201)) (node (lf 11879702695) (lf 6510338127) (lf 3178861) (lf 11879702695)) (node (lf 100617327796375) (lf 16846266603) (lf 105563585773596) (lf 100617327796375))) (node (node (lf 84023517546404981246148614) (lf 6241787981) (lf 16846315739) (lf 133055537627226)) (node (lf 30239724216359) (lf 66526426767385) (lf 3359035) (lf 30239724216359)) (node (lf 35737416572945) (lf 12986944728738600517712) (lf 3424633) (lf 35737416572945)) (node (lf 172627352576050) (lf 16175194343) (lf 105565330604086) (lf 172627352576050))) (node (node (lf 3959660571) (lf 53331750412361) (lf 1139548161054703836) (lf 136355146301546)) (node (lf 11879653543) (lf 12765570287405265141786) (lf 3342663) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 63229100089443) (lf 83572547584016) (lf 8855234388183685070992)) (node (lf 68723839311925) (lf 132507057856721) (lf 119859250413626) (lf 68723839311925)))) (node (node (node (lf 92919001391241) (lf 9298023808193998979228) (lf 68727597867123) (lf 1835104)) (node (lf 8117288054694580748428) (lf 5973385299) (lf 3547567) (lf 8117288054694580748428)) (node (lf 1548461) (lf 139103322218715) (lf 3490145) (lf 1548461)) (node (lf 12148170901) (lf 136904835915945) (lf 113259898847256) (lf 12148170901))) (node (node (lf 12080840853) (lf 5436416071) (lf 1693419988130267192) (lf 119861129461846)) (node (lf 123705863905425) (lf 53332287348821) (lf 3260709) (lf 123705863905425)) (node (lf 131403519221927) (lf 778331) (lf 3408241) (lf 131403519221927)) (node (lf 12282282134) (lf 68726792478765) (lf 119857237147676) (lf 12282282134))) (node (node (lf 14362787991) (lf 52232104534087) (lf 16846119099) (lf 128657893703776)) (node (lf 56628003266567) (lf 136903762043033) (lf 3277117) (lf 56628003266567)) (node (lf 132503030849709) (lf 1585320401457315920) (lf 3375485) (lf 132503030849709)) (node (lf 12685107379) (lf 16040943823) (lf 119858981978166) (lf 12685107379))) (node (node (lf 6107127827) (lf 62128917192781) (lf 1139544861982818492) (lf 138554572243056)) (node (lf 15637749897) (lf 1126021967399051418) (lf 3490127) (lf 15637749897)) (node (lf 32439284441139) (lf 1612345298024710182) (lf 1179664) (lf 32439284441139)) (node (lf 106115557187765) (lf 1085498367919587504) (lf 131953878499386) (lf 106115557187765)))) (node (node (node (lf 15944059559947) (lf 175926223011888) (lf 139104933028083) (lf 1982578)) (node (lf 19193348118) (lf 1761367) (lf 3522833) (lf 19193348118)) (node (lf 15906250925) (lf 138553499295962) (lf 3424615) (lf 15906250925)) (node (lf 1098981675319574676) (lf 136355549880488) (lf 126454038577176) (lf 1098981675319574676))) (node (node (lf 1677910023) (lf 50033081294923) (lf 16712106216) (lf 131955757547606)) (node (lf 1008911880453062800) (lf 53332287348761) (lf 3408175) (lf 1008911880453062800)) (node (lf 35737416622125) (lf 15101321435) (lf 3506545) (lf 35737416622125)) (node (lf 66524816023607) (lf 139104396091627) (lf 131951865233436) (lf 66524816023607))) (node (node (lf 119307817394325) (lf 1504253957890457670) (lf 1711436585663037532) (lf 138553498501216)) (node (lf 127005875364007) (lf 136354476007576) (lf 3473729) (lf 127005875364007)) (node (lf 132503030849681) (lf 123710025179345) (lf 3539325) (lf 132503030849681)) (node (lf 1126003273486450842) (lf 16040714415) (lf 131953610063926) (lf 1126003273486450842))) (node (node (lf 85232590957988797898440714) (lf 62128917192721) (lf 1958111) (lf 85232590957988797898440714)) (node (lf 15772115117) (lf 53332555817045) (lf 3408215) (lf 15772115117)) (node (lf 133602945179827) (lf 130857454854310) (lf 123154966773776) (lf 133602945179827)) (node (lf 103916399665309) (lf 64329148424243) (lf 1572928) (lf 103916399665309)))) (node (node (node (lf 113811198713999) (lf 12953551008) (lf 136355885498548) (lf 119860592590926)) (node (lf 19193905174) (lf 12617996333166656897046) (lf 3359007) (lf 19193905174)) (node (lf 1433647) (lf 138553499295900) (lf 3342697) (lf 1433647)) (node (lf 1396146674501828646) (lf 199018853261410) (lf 136349643374616) (lf 1396146674501828646))) (node (node (lf 5838659603) (lf 58829174300683) (lf 16980599019) (lf 123159932829786)) (node (lf 1482921) (lf 66526426865689) (lf 3359031) (lf 1482921)) (node (lf 62125695688721) (lf 14967070927) (lf 3309941) (lf 62125695688721)) (node (lf 66524816023593) (lf 131957302050988) (lf 1425454) (lf 66524816023593))) (node (node (lf 972865490711117960) (lf 1071978771065200782) (lf 139105067245757) (lf 136354877866086)) (node (lf 7046766631) (lf 50033349713947) (lf 3178821) (lf 7046766631)) (node (lf 106114751733905) (lf 123709890961569) (lf 3441023) (lf 106114751733905)) (node (lf 35738222026781) (lf 1657386792527921200) (lf 105565599039546) (lf 35738222026781))) (node (node (lf 14631256219) (lf 123159329751184) (lf 3195139) (lf 14631256219)) (node (lf 15704899756) (lf 68725718605909) (lf 3359067) (lf 15704899756)) (node (lf 133053122248883) (lf 1908841) (lf 133050571571216) (lf 133053122248883)) (node (lf 139100906021021) (lf 1666395090623021106) (lf 126456722931776) (lf 139100906021021))))) (node (node (node (node (lf 141838208024582) (lf 139101174472861) (lf 16376553650) (lf 1687630)) (node (lf 103914654638235) (lf 50033618214931) (lf 3449251) (lf 103914654638235)) (node (lf 4094009357) (lf 68725987057741) (lf 3375457) (lf 4094009357)) (node (lf 7852204085) (lf 13282196226605859799080) (lf 102264782405656) (lf 7852204085))) (node (node (lf 7674638256168252850316) (lf 56630687948871) (lf 66528305946681) (lf 133054732320846)) (node (lf 106113677893777) (lf 14497276054) (lf 3522847) (lf 106113677893777)) (node (lf 11879702671) (lf 794719) (lf 3309933) (lf 11879702671)) (node (lf 100617260679318) (lf 137454927315179) (lf 1277980) (lf 100617260679318))) (node (node (lf 118209782161559) (lf 7315529805) (lf 16846315707) (lf 136354072559706)) (node (lf 56628003282983) (lf 103972048106303450790821912) (lf 3391803) (lf 56628003282983)) (node (lf 62126769446953) (lf 12986944728738600517712) (lf 3449251) (lf 62126769446953)) (node (lf 1414163272303001626) (lf 16175194319) (lf 1490998) (lf 1414163272303001626))) (node (node (lf 6107144219) (lf 62128917192783) (lf 1139548161054703804) (lf 138554169589866)) (node (lf 11342766217) (lf 122610379350171) (lf 3162443) (lf 11342766217)) (node (lf 8855301943827497320592) (lf 1892455) (lf 85771570872336) (lf 8855301943827497320592)) (node (lf 68723839311917) (lf 132507057856689) (lf 123157785346106) (lf 68723839311917)))) (node (node (node (lf 10201727113) (lf 1581121) (lf 68727597867061) (lf 1884262)) (node (lf 8117414157133615939732) (lf 6241853525) (lf 3383707) (lf 8117414157133615939732)) (node (lf 1417357) (lf 123709890977949) (lf 3514795) (lf 1417357)) (node (lf 16443154611) (lf 136905372803241) (lf 117657945423896) (lf 16443154611))) (node (node (lf 12080873621) (lf 5973286983) (lf 1693419988130136120) (lf 123159664394326)) (node (lf 123708011454617) (lf 66526426882133) (lf 3309861) (lf 123708011454617)) (node (lf 11745419407) (lf 6376054863) (lf 3441009) (lf 11745419407)) (node (lf 35737953558581) (lf 68727060930637) (lf 123155772080156) (lf 35737953558581))) (node (node (lf 1253401) (lf 12322848423588720623686) (lf 2072701) (lf 131956428636256)) (node (lf 100617059377319) (lf 136904298930329) (lf 3350935) (lf 100617059377319)) (node (lf 106114751783081) (lf 123710025212121) (lf 3391869) (lf 106114751783081)) (node (lf 138001394393267) (lf 16040943791) (lf 123157516910646) (lf 138001394393267))) (node (node (lf 3959644171) (lf 53331750395921) (lf 3129438) (lf 136355683172466)) (node (lf 1044931881915957384) (lf 137453719216282) (lf 3539279) (lf 1044931881915957384)) (node (lf 63225878470707) (lf 131407277777063) (lf 113259361976336) (lf 63225878470707)) (node (lf 106115557187757) (lf 1085498367919390896) (lf 133053390143546) (lf 106115557187757)))) (node (node (node (lf 24740957921293) (lf 175926222979120) (lf 136905641320629) (lf 2031736)) (node (lf 157236471218198) (lf 48934106587159) (lf 3211543) (lf 157236471218198)) (node (lf 12684992653) (lf 123160135155868) (lf 3457383) (lf 12684992653)) (node (lf 1499191) (lf 1925227) (lf 128653061865496) (lf 1499191))) (node (node (lf 3691192343) (lf 58829174317131) (lf 16712106200) (lf 133055269191766)) (node (lf 1008911880453030032) (lf 66526426882073) (lf 3457327) (lf 1008911880453030032)) (node (lf 35737416622121) (lf 15101321431) (lf 3539313) (lf 35737416622121)) (node (lf 66524279136281) (lf 132507057873069) (lf 133051376877596) (lf 66524279136281))) (node (node (lf 972865490711134356) (lf 130856783577295) (lf 1711436585663037500) (lf 128658296356966)) (node (lf 100067236446375) (lf 1794139) (lf 3506497) (lf 100067236446375)) (node (lf 106114751766673) (lf 123710025179297) (lf 3359103) (lf 106114751766673)) (node (lf 1548349) (lf 1974385) (lf 133053121708086) (lf 1548349))) (node (node (lf 120409073885339) (lf 132506252353743) (lf 16779165918) (lf 120409073885339)) (node (lf 15772115119) (lf 53332555817037) (lf 3424599) (lf 15772115119)) (node (lf 133603213615283) (lf 15571148966) (lf 126453501706256) (lf 133603213615283)) (node (lf 139100906021045) (lf 63228563054643) (lf 113262583201856) (lf 139100906021045)))) (node (node (node (lf 13825605775) (lf 106115489988768) (lf 138554908754100) (lf 123159127523406)) (node (lf 157236471218198) (lf 12617996333166656798742) (lf 3408159) (lf 157236471218198)) (node (lf 20267270191) (lf 1826911) (lf 3359083) (lf 20267270191)) (node (lf 1396146674501828630) (lf 199018853261386) (lf 138548666662936) (lf 1396146674501828630))) (node (node (lf 3691175943) (lf 58829979607051) (lf 16980599003) (lf 126458467762266)) (node (lf 1482925) (lf 66526963769417) (lf 3424567) (lf 1482925)) (node (lf 35737416605713) (lf 14967038159) (lf 3252619) (lf 35737416605713)) (node (lf 66524816023577) (lf 138554371817644) (lf 123156980039726) (lf 66524816023577))) (node (node (lf 1269787) (lf 130856783569038) (lf 139104664527069) (lf 138553901154406)) (node (lf 3825606697) (lf 12765570287955625001034) (lf 3195205) (lf 3825606697)) (node (lf 132504104607913) (lf 1013431976714764496) (lf 3473791) (lf 132504104607913)) (node (lf 68723839311931) (lf 1657386792527724592) (lf 1523770) (lf 68723839311931))) (node (node (lf 1286173) (lf 131955422773392) (lf 3227907) (lf 1286173)) (node (lf 15704998060) (lf 68725718605901) (lf 3391835) (lf 15704998060)) (node (lf 133053390684339) (lf 66528037642343) (lf 136349106503696) (lf 133053390684339)) (node (lf 106115557138589) (lf 138005152948403) (lf 128655746220096) (lf 106115557138589))))) (node (node (node (node (lf 2617434119) (lf 9298023808194401697964) (lf 16779206834) (lf 1753174)) (node (lf 121506840682651) (lf 63227757748243) (lf 3482023) (lf 121506840682651)) (node (lf 7315365933) (lf 68725987057693) (lf 3408225) (lf 7315365933)) (node (lf 7852236853) (lf 136905372803303) (lf 105563317338136) (lf 7852236853))) (node (node (lf 1812127763) (lf 47834057990151) (lf 66527500640313) (lf 136353267253326)) (node (lf 123708011454621) (lf 14899929238) (lf 3178789) (lf 123708011454621)) (node (lf 16040468655) (lf 6376087639) (lf 3285391) (lf 16040468655)) (node (lf 12282380454) (lf 1941613) (lf 113260167282716) (lf 12282380454))) (node (node (lf 12215058583) (lf 6241755149) (lf 16846250203) (lf 138553095848026)) (node (lf 30239724199943) (lf 136904298930391) (lf 3506491) (lf 30239724199943)) (node (lf 62125695639569) (lf 1585320401457348696) (lf 3187075) (lf 62125695639569)) (node (lf 172627352576026) (lf 16175194287) (lf 113261912113206) (lf 172627352576026))) (node (node (lf 50031738724379) (lf 53331750412305) (lf 1139548161054572732) (lf 133057014022256)) (node (lf 15637749927) (lf 137453853442267) (lf 3359055) (lf 15637749927)) (node (lf 8855301943827497287824) (lf 1612345848116297798) (lf 100065222246416) (lf 8855301943827497287824)) (node (lf 68723839311901) (lf 132506789224625) (lf 126456320278586) (lf 68723839311901)))) (node (node (node (lf 11275468937) (lf 35738222010417) (lf 13724918087124272185396) (lf 1917034)) (node (lf 8117414155484147122316) (lf 7852466261) (lf 3457297) (lf 8117414155484147122316)) (node (lf 1941677) (lf 139103053766813) (lf 3539297) (lf 1941677)) (node (lf 12685058197) (lf 131957033582760) (lf 119856968712216) (lf 12685058197))) (node (node (lf 1237015) (lf 5973352521) (lf 1693419987324829752) (lf 126458199326806)) (node (lf 123708011454609) (lf 53332287348809) (lf 3326245) (lf 123708011454609)) (node (lf 1071953480082833550) (lf 778327) (lf 3457393) (lf 1071953480082833550)) (node (lf 35737953558569) (lf 68727060930605) (lf 126454307012636) (lf 35737953558569))) (node (node (lf 88520954929301) (lf 1504253957957607498) (lf 68727329366109) (lf 133055940280416)) (node (lf 127005338443943) (lf 123159866687640) (lf 3375425) (lf 127005338443943)) (node (lf 106114751783057) (lf 123710025212113) (lf 3416479) (lf 106114751783057)) (node (lf 12685107355) (lf 16040911055) (lf 126456051843126) (lf 12685107355))) (node (node (lf 6107127819) (lf 62128917192777) (lf 2056431) (lf 138554706460786)) (node (lf 12550791341) (lf 137453853434010) (lf 3162451) (lf 12550791341)) (node (lf 63225878437907) (lf 15973810407) (lf 117657408552976) (lf 63225878437907)) (node (lf 106115557187741) (lf 1085498367650955440) (lf 136351925076026) (lf 106115557187741)))) (node (node (node (lf 95118293082253) (lf 106115557105825) (lf 139104664576181) (lf 2064508)) (node (lf 157236471218198) (lf 48934106488855) (lf 3244315) (lf 157236471218198)) (node (lf 15906349229) (lf 1135030266232520860) (lf 3178857) (lf 15906349229)) (node (lf 31339772796951) (lf 59930565173323) (lf 131951596797976) (lf 31339772796951))) (node (node (lf 5838675991) (lf 58829979639883) (lf 16712007896) (lf 136353804124246)) (node (lf 160532187676712) (lf 66526963769429) (lf 3506479) (lf 160532187676712)) (node (lf 35737416622097) (lf 15101321423) (lf 3391859) (lf 35737416622097)) (node (lf 66524816023605) (lf 139104127639725) (lf 136349911810076) (lf 66524816023605))) (node (node (lf 972861642219094152) (lf 122059751022734) (lf 1711436585662906428) (lf 131956831289446)) (node (lf 126455515512999) (lf 51133398278171) (lf 3522881) (lf 126455515512999)) (node (lf 132504104607917) (lf 123710025113761) (lf 3383707) (lf 132504104607917)) (node (lf 35738222026805) (lf 62129454063665) (lf 136351656640566) (lf 35738222026805))) (node (node (lf 12483526811) (lf 132505178595473) (lf 3162371) (lf 12483526811)) (node (lf 12483674284) (lf 68725987057755) (lf 3490135) (lf 12483674284)) (node (lf 133603213631667) (lf 130857454854310) (lf 128652524994576) (lf 133603213631667)) (node (lf 103916399599773) (lf 1666395641519816786) (lf 119859653066816) (lf 103916399599773)))) (node (node (node (lf 13825851535) (lf 12953452704) (lf 138555110105268) (lf 126457662455886)) (node (lf 88521223381137) (lf 12617996332616565440534) (lf 3440927) (lf 88521223381137)) (node (lf 166029477404710) (lf 6510338139) (lf 3391851) (lf 166029477404710)) (node (lf 1396146674501730326) (lf 199018786078794) (lf 100066027552796) (lf 1396146674501730326))) (node (node (lf 5838659591) (lf 12175328513094859710474) (lf 16980598971) (lf 128657491050586)) (node (lf 12081004712) (lf 53332287234073) (lf 3506487) (lf 12081004712)) (node (lf 62126769446957) (lf 1008928926708973774) (lf 3375481) (lf 62126769446957)) (node (lf 94298575369917379513745432) (lf 138554573168812) (lf 138550143057966) (lf 94298575369917379513745432))) (node (node (lf 1946378259) (lf 1712209) (lf 139104664527037) (lf 131957099724906)) (node (lf 7046832169) (lf 12765570287955625000986) (lf 3293509) (lf 7046832169)) (node (lf 132503030800529) (lf 1013431976714764448) (lf 3506559) (lf 132503030800529)) (node (lf 68723570860061) (lf 1657386792259289136) (lf 113262180548666) (lf 68723570860061))) (node (node (lf 33537051025421) (lf 50033618231379) (lf 3293443) (lf 33537051025421)) (node (lf 15704998062) (lf 68725718605853) (lf 3490139) (lf 15704998062)) (node (lf 1482805) (lf 66528037642313) (lf 138548129792016) (lf 1482805)) (node (lf 139101174472885) (lf 16779215091) (lf 131954281152576) (lf 139101174472885))))) (node (node (node (node (lf 4764917767) (lf 9298010295745849426076) (lf 2007157) (lf 1785946)) (node (lf 121508719763613) (lf 12470512451469814947858) (lf 3514795) (lf 121508719763613)) (node (lf 1450157) (lf 68725718556701) (lf 3440993) (lf 1450157)) (node (lf 12685058227) (lf 132506789404841) (lf 1245208) (lf 12685058227))) (node (node (lf 1220629) (lf 12027736550504451858438) (lf 1693419988130267224) (lf 138552290541646)) (node (lf 106113677861009) (lf 1777753) (lf 3195173) (lf 106113677861009)) (node (lf 97318524477583) (lf 6376087631) (lf 3375473) (lf 97318524477583)) (node (lf 12282380438) (lf 68727060930667) (lf 117658213859356) (lf 12282380438))) (node (node (lf 14362542231) (lf 1695823) (lf 16846250171) (lf 126458870415456)) (node (lf 56628540203047) (lf 123709622509721) (lf 3522875) (lf 56628540203047)) (node (lf 106114751783085) (lf 1585320401457348688) (lf 3219847) (lf 106114751783085)) (node (lf 172627285393434) (lf 16040943847) (lf 117659958689846) (lf 172627285393434))) (node (node (lf 3959644179) (lf 62127843434513) (lf 1139548160517701820) (lf 136355548954736)) (node (lf 15637815465) (lf 122060556427418) (lf 3457359) (lf 15637815465)) (node (lf 1466419) (lf 1612345848116297766) (lf 102264245534736) (lf 1466419)) (node (lf 95509714816837451367415836) (lf 1085498367919587536) (lf 128655343566906) (lf 95509714816837451367415836)))) (node (node (node (lf 5033385995) (lf 175926223011896) (lf 13724936101522781667380) (lf 1966192)) (node (lf 8117414157133615890572) (lf 7852499029) (lf 3490065) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 139103322218653) (lf 3359079) (lf 12685025453)) (node (lf 16443220149) (lf 136355080093864) (lf 123155503644696) (lf 16443220149))) (node (node (lf 1677910035) (lf 5973286921) (lf 136905641238745) (lf 128657222615126)) (node (lf 1008894837687255184) (lf 66526963769431) (lf 3359023) (lf 1008894837687255184)) (node (lf 1450033) (lf 778319) (lf 3482023) (lf 1450033)) (node (lf 35737953558553) (lf 13429734148749316948012) (lf 128653330300956) (lf 35737953558553))) (node (node (lf 119307817394327) (lf 1504253957957607494) (lf 68727329235005) (lf 136354475212896)) (node (lf 127005875314855) (lf 136354006220952) (lf 3440961) (lf 127005875314855)) (node (lf 132504104607919) (lf 123710025212065) (lf 3441021) (lf 132504104607919)) (node (lf 12550824091) (lf 16040911023) (lf 128655075131446) (lf 12550824091))) (node (node (lf 6107389979) (lf 53331750363153) (lf 2056415) (lf 138555109113976)) (node (lf 15772016813) (lf 1810525) (lf 3359063) (lf 15772016813)) (node (lf 102816619602099) (lf 130857454854310) (lf 119856431841296) (lf 102816619602099)) (node (lf 139101174472891) (lf 1990771) (lf 138550948364346) (lf 139101174472891)))) (node (node (node (lf 11543904397) (lf 12953551024) (lf 139104933028021) (lf 117661569302606)) (node (lf 19193905178) (lf 12617996333166656897094) (lf 3391773) (lf 19193905178)) (node (lf 15906218125) (lf 138553297944732) (lf 3211625) (lf 15906218125)) (node (lf 31339772698647) (lf 1630362445917470794) (lf 133051108442136) (lf 31339772698647))) (node (node (lf 3691175955) (lf 50033081278475) (lf 16980599027) (lf 138552827412566)) (node (lf 1417385) (lf 53332287332377) (lf 3522863) (lf 1417385)) (node (lf 62126769446959) (lf 14967070935) (lf 3424627) (lf 62126769446959)) (node (lf 66524279119897) (lf 139104396091565) (lf 138548935098396) (lf 66524279119897))) (node (node (lf 972865490711134344) (lf 130855844044942) (lf 1711436585126035516) (lf 133056342933606)) (node (lf 1384489) (lf 51133398212635) (lf 3547567) (lf 1384489)) (node (lf 132503030833297) (lf 123709890961617) (lf 3408255) (lf 132503030833297)) (node (lf 35738222026797) (lf 1657386792527921232) (lf 138550679928886) (lf 35738222026797))) (node (node (lf 14631010459) (lf 132506252353681) (lf 3187075) (lf 14631010459)) (node (lf 128655344124076) (lf 53332555816989) (lf 3211609) (lf 128655344124076)) (node (lf 102266796671155) (lf 15973802150) (lf 131951059927056) (lf 102266796671155)) (node (lf 139100906021037) (lf 1666395641519816754) (lf 123158187999296) (lf 139100906021037)))) (node (node (node (lf 1225023082331250700) (lf 178126521466952) (lf 2039929) (lf 128656685744206)) (node (lf 106113677893785) (lf 122610110881943) (lf 3473695) (lf 106113677893785)) (node (lf 20267261990) (lf 6510338135) (lf 3457387) (lf 20267261990)) (node (lf 1396146124410372118) (lf 16040960235) (lf 102265050841116) (lf 1396146124410372118))) (node (node (lf 5838921751) (lf 6241755211) (lf 16846315755) (lf 131956025983066)) (node (lf 1368103) (lf 66526963769369) (lf 3211577) (lf 1368103)) (node (lf 62125695672337) (lf 1843297) (lf 3408249) (lf 62125695672337)) (node (lf 1531963) (lf 16175194347) (lf 102266795671606) (lf 1531963))) (node (node (lf 1946378251) (lf 53331750412365) (lf 139104664395965) (lf 133056611369066)) (node (lf 3825541129) (lf 12765570287955624935450) (lf 3342661) (lf 3825541129)) (node (lf 132504104607889) (lf 1013431976446263456) (lf 3539327) (lf 132504104607889)) (node (lf 35738221977629) (lf 132507192074417) (lf 117660227125306) (lf 35738221977629))) (node (node (lf 51131384569883) (lf 63227757764691) (lf 3326211) (lf 51131384569883)) (node (lf 4094042157) (lf 68725987057749) (lf 3539291) (lf 4094042157)) (node (lf 3825639475) (lf 66528037642281) (lf 85772107743256) (lf 3825639475)) (node (lf 106115557073053) (lf 137455330025650) (lf 136352327729216) (lf 106115557073053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ee2b881390b75 0x1262287c5550a1d 0x19ce26686718aaa 0x19d6323837b0c9d) (w 0x133233bc2bf0b21 0xafc2ca46798aaa 0x135233dc6670c96 0x19dc32344d58912)) (q (w 0x121c26946778cb2 0x150233ec4a10426 0x133e267867f8a86 0x14ae2a085430a55) (w 0x141a340c555095d 0x15062a085078a86 0x109a341c3230691 0x19c4281468586f6))) (q (q (w 0x11aa344c0990d0f 0x14f2245c48b0aa6 0x1554281468b8aaa 0x1a3e2aa85528d1b) (w 0xd24348c46b0a06 0xd94287853c8d27 0x1302287c37b0d0a 0x13060e285030aaa)) (q (w 0x15ce32a82710ae5 0xda4289c4850a25 0x1a3e347853c8d2b 0x19e4257469788d6) (w 0x1a2e34584b8895f 0x149a34cc0e50721 0x1a762a9869b8aaa 0x123a34fc4890945)))) (q (q (q (w 0x1a04293448f8a16 0x1a8e09b82128d43 0x1a9631f82f70b61 0x121c353c55d08d5) (w 0x14bc24f46a98942 0xb40d346ab8966 0x1abe13883488d5b 0x1742358c06f012d)) (q (w 0xf72359c655019e 0x149c1098349084a 0x17da212c4cd0a06 0x10d2050c09f0142) (w 0xec41d146b58592 0x84433980988d6f 0x18040f685ee8d73 0x80c0fc85d88d77))) (q (q (w 0x153428246bb8d76 0x142c28446bd8a96 0x139a360c4d30d7f 0x93c2ad84e78a5e) (w 0x56c10e46c388d6 0x13a628584e88d8b 0xd1a241c4830975 0xc8c04984bb8d0e)) (q (w 0x13e62aa84f88d8f 0x1cc30346c98a06 0x131624384c48d97 0x126c366c54d0985) (w 0x131626284fc8d9f 0x1522365c6cb0bb5 0x120426f44f989f2 0x11aa368c4ad043e))))) (q (q (q (q (w 0x121425945598ab2 0x12e62aa84b88da7 0x10aa345c68b0339 0x59c0e144cf899e) (w 0x1b5e2a184f28dab 0x13ba36cc29b093a 0x1a6c24c44ef8aaa 0x1a6e241849c8933)) (q (w 0x1b6e1ee84890a65 0x11ac259852f0ab5 0x12da36ec11d0967 0x1b8608e86df8912) (w 0x172c2e382af0ba9 0x1b962a6854a8dc7 0x10ca373c4870941 0x39405e46e98592))) (q (q (w 0x121c28483468dd7 0x1bb60a580bc890f 0x16f4377c1470179 0x24e36c80928de3) (w 0x16f6378814b0b79 0x12b2378c4d9043d 0x10ca240c0b50902 0x52c37744ad8822)) (q (w 0x1bce08382168ddf 0x104c37546f583d6 0x74237bc433086a 0x1b0410846f983de) (w 0x1bee0a782168d83 0x140c272c55509c9 0x1bfe2a684fa8dfb 0x39c05e44f189e2)))) (q (q (q (w 0x43c2198435031e 0x2ac10c821d0596 0x1c0e0c381a48e03 0x262382c6ef0252) (w 0xcb430247078db2 0x195c140863a8e13 0x76c0ec85b68e17 0x84433c85528e1b)) (q (w 0xcbc312467988d6 0x19f633e80988e1f 0x18e20c4c1890055 0x262388c5ab00c6) (w 0xfb2355c11d0d56 0xe3c1f4471381ca 0x32c0a5812c8e2b 0x179403085ac8e2f))) (q (q (w 0x1576285855c8e33 0x1aa404c44a18942 0x1216242852c8e37 0x16ac32882fd0c71) (w 0x14f42aa851a8a5b 0x15560ee81c48a37 0x14da38ec1350425 0xeec1f445378a86)) (q (w 0x1c86083821a8e3f 0x1822391c3bb0e29 0x14f421647258646 0x14fe372853e8e4f) (w 0x3e2394c4cd041d 0x11d2395c1d10212 0xc252872d8a8a 0x153429a472f816a)))))) (q (q (q (q (q (w 0x1cc620486148a6b 0x11d623b84750005 0x14a223bc6f501f1 0x41c07d45298dca) (w 0x130c2a684b08e67 0x13340e9820e8963 0x6c42cc44c383a2 0x81c10b41af835e)) (q (w 0x2dc05c815b0e6b 0x1ce6063811e8e6f 0xe8a244c489098d 0xda2263c0f5021a) (w 0x9e41f54369818e 0x17c40d886128e77 0x147e297851e8e7b 0x1cfe233818f08c1))) (q (q (w 0x119c230818f0831 0x14762a6851c88c3 0x7023a0c3a508cd 0x1a8408d47438912) (w 0x13b62a284ec8d43 0x189a271c54509c5 0xe9c22b45458812 0x6ce0d985fe8e8b)) (q (w 0xf6a3a3c44105d9 0x150c2884749874e 0x150e34584288a23 0xf9c1f580e7071d) (w 0x59405b816287cf 0x5961bc843482c7 0xe6a345c0e70869 0x1a841ed439b8a3e)))) (q (q (q (w 0xe8c08683bc8e97 0x1d3e369811a8e9b 0x1d461e1827304a5 0x34a3a9c4470745) (w 0x1d561bb836d01ca 0x115a25bc6db096d 0x1cb426c46db8a92 0xc5a26cc21f0006)) (q (w 0xa82396c1ef03da 0x3540d24757858a 0x1b4636880b48eb3 0x1d6e18d830905c9) (w 0xd123aec31b05c9 0x142c29846c18d82 0x1d7e1e482528a63 0x2543b0c6870689))) (q (q (w 0xcb401a80948ec7 0x1d9e0ba84048ecb 0x153424d47698886 0x1db606883768ed7) (w 0x1a3e235868f0855 0x1a441a2476f8812 0x1dce37f85568ee3 0x13623bac46b05b6)) (q (w 0x7123bbc231046e 0x1843b287798d9e 0x66c34d80988ef7 0x1df60f2820e8d37) (w 0xfa2267c4cf041d 0xe9c1cb477f82b6 0x1d4619a8750872f 0x1e06238838507d9))))) (q (q (q (q (w 0x8623c1c06f0129 0x1dac27d4785813e 0x1bc16f878309f7 0xa0c13e84d88ed7) (w 0x8d403182de84fb 0x1e1e34383488507 0x1e2e1328789812e 0x1b623c6c0610129)) (q (w 0x1b663b280350562 0xb7a3c7c44308e5 0x1b241a2479185ea 0x128404b46c985ba) (w 0x14c428444a188d6 0x14c60ba83fe8a13 0xd123c9c1670801 0x252279c4f30a0e))) (q (q (w 0xbdc3b845078f0e 0x1e5e01f80928f2b 0x8723ccc2610691 0x80c10c479b82b2) (w 0x11ac2ae84f48f3b 0x1e7e2ab846a8abb 0x1dc23d0c3050ee1 0x7b43c247a385ea)) (q (w 0x152c2a685568f4b 0x155e228854b88d6 0x1e1226fc4df043d 0x1a341a047a78406) (w 0x142c27a43418aa6 0x2e00580ea89eb 0x71c075c4890abd 0x13543be455388d6)))) (q (q (q (w 0x7740e1468d8a1a 0x1eae05582188f53 0x3523d6c2a70541 0x2523d7c1a50172) (w 0x1a7423547b1807e 0x1ece1bd83648d3b 0x11423dac3890869 0xdda294c3d70a52)) (q (w 0x71a34cc36d0d32 0x3941c647b780de 0x1eee20384548f73 0xb423dec06f05bd) (w 0x1efe15082a50086 0x107226ec4dd043d 0x1f061fe84050316 0x2621a0c34108d5))) (q (q (w 0x128e26b802d0946 0x1f0e12686fd068d 0x11aa27ec50b09f9 0x1a341a240eb81d6) (w 0x3ae07581c28a17 0x702346c02d0545 0x1dcc16e47c582ce 0x88c125477388d6)) (q (w 0x1f1e1e383a28497 0x1e0a3a3c3370e8d 0xc743c847838652 0x1f2619186b08f23) (w 0x1e8a3c5c32f0f15 0xc8c36c47a3863a 0x141e19185068db3 0xa364c31d0d91))))))) (q (q (q (q (q (q (w 0x11fc001447d88fa 0x11e623c800288ff 0x2d2001c47b0005 0x129c05a447b894a) (w 0x129e25480b4894b 0x87a05ac4ab0169 0x157c235421f89b6 0x11ae2ad846a8953)) (q (w 0x123224bc54d092d 0x135c248448d8a5e 0x11e62a384788923 0x87a252c5470949) (w 0x14ec001421f8a8e 0x129e29284a68007 0x137223ec50108f9 0x132c23f44ab8a02))) (q (q (w 0x132e19687b088ff 0xa9226bc3290ed5 0x139c12844db8666 0x8d412544dd88d6) (w 0xe3e1c783ec8497 0x1b42280c0650f51 0x1dc0e84525845a 0x14ee24584cc8a5f)) (q (w 0x10b22a3c2070431 0x132a2a6c49d0cfe 0xf04239455b80c6 0xf401c847e8abf) (w 0x78c240476b8132 0x1ec624283da8f53 0x84a200c41d0801 0x18c3b247cb8a76)))) (q (q (q (w 0x1f3e0f784668f9b 0xba23e8c03f0cf9 0x101c1fe42e980b6 0x1a9c37380948fa7) (w 0x13e627c82dc8fab 0xd416e84f10531 0x1152278c2810566 0x14ec10747d78a92)) (q (w 0x115c1d283ea8a77 0x19427c84548fb3 0xe5422844f983ba 0xb6e37282db07ea) (w 0x115428083f105b9 0xfc601a87d4872b 0x1ab21fac3a50745 0x11fc28c450182ce))) (q (q (w 0xebc25585228a33 0x145c1c04523820a 0x146c1cb4517894a 0xe5e20483610d0a) (w 0x13e2049c2230125 0xeac36844f985fa 0x4bc1ee43ab875a 0x5821d6c421043a)) (q (w 0x108610e8219021e 0x149c29e83ad0859 0x86a1d6c53d084e 0x1b0a28dc15503d6) (w 0x1a741eb46c38446 0x1f6e1d383d68d3b 0xe523eec05b0995 0xb721cac2fd00ca))))) (q (q (q (q (w 0x7423efc06305fa 0x23a3f0c05b02ce 0x8d43ba408f8052 0xd0613183408eeb) (w 0x103a3f1c3a708a1 0x103e213842d0306 0xd123f2c1b90169 0x1f8a3f3c4550d7a)) (q (w 0x62402a47e98812 0x1fae20383fe80ab 0xa5a3f6c4cd0425 0x108c22a47ef8446) (w 0x1fc601a871a8847 0xef23f9c10701f1 0x6923fac75301e2 0xac02c47f782ea))) (q (q (w 0x1fee18283468ff3 0x1a9a3fec15f0439 0x1af422b4487890e 0x1ffe0af83ea8d7b) (w 0x1dc4400c2a70865 0xa1401c829c9007 0x20161df8472850b 0x842403c10908cd)) (q (w 0xa54127480983b6 0x203620b84309017 0x203e20b81f308c9 0x106a3c0c25d0f01) (w 0xe2c21a4811831e 0xe3405c841a9027 0x205e12e83ec902b 0x15762ae82810fdd)))) (q (q (q (w 0x1f6a3f7c25d07d5 0xedc23147db84c6 0x206e0f582169033 0xe5240ec1750eb1) (w 0x39c1c6439583ba 0x1bc4271823c903f 0x25c02f876a847b 0x208628483da89c7)) (q (w 0xd12411c40908a9 0x50c24045418a82 0xfc04c413d827a 0x209605182188287) (w 0x103625585390819 0x1dfa413c03f0f05 0xe141b64829870e 0xfe60b383f89057))) (q (q (w 0xd2229cc4ab0a71 0xd22416c3d70a12 0x14241ee482f855e 0xa62418c2710d5e) (w 0x102426748338502 0x131626281c4899f 0x6923a6c4450e99 0x105c219483582ce)) (q (w 0x20e601984d6906f 0x85a41dc4890389 0x1af41a2483d825e 0x20fe08381608d7b) (w 0x11ca420c41b0861 0x20843574843887e 0x5ec0d2482184e2 0x1f9e18287e6908b)))))) (q (q (q (q (q (w 0xffa423c29f008d 0xcec15043ff831e 0x142e182850a9093 0x1b060f283050d81) (w 0xd1a425c1bb0ba9 0x77422b484d8a1a 0xdf41bf83aa909f 0xdfe257811a86fb)) (q (w 0x11ea257c2b50da1 0x11f223dc1310266 0x2d2428c06900da 0x1192429c1310266) (w 0xd43834855830e 0x215e1d084728e0f 0x103a37ec6fd0499 0x7ec10c440f8a72))) (q (q (w 0x22c08980168a73 0xca404b40178112 0x2fc08e408980c6 0x10d440a84328117) (w 0x20561d283da8227 0x52605b81490e29 0x47242cc6df0235 0x1a843a444b7896e)) (q (w 0x9e613c83ec8d43 0x5da42dc0b701f5 0x217620283fd0316 0x84242fc18b0809) (w 0xdfc109486183b2 0x12c625881c086ff 0x69a431c85d0c21 0x6a406a80b902f6)))) (q (q (q (w 0x219e21b847290cb 0x1cba434c43908e5 0x1192061c0c90186 0x4e42b3486b8626) (w 0x6660b5819890db 0x131a437c1551035 0x117c4084871877e 0x12c6258811e9023)) (q (w 0xff2439c8590a19 0x2fc41a48758822 0x14fe29f8452906b 0x114a43bc1e30da1) (w 0x4c3974879874e 0xddc1c640118022 0x1cbe13383dc8027 0xd22416c2631059))) (q (q (w 0x169243dc2630dfa 0x16c243ec5dd00c2 0xd1243fc5e900c2 0xfc34d4881860a) (w 0x22163a184a89107 0x10f43e7488783b6 0x22261d282ef0f9f 0x1b22445c10901f5)) (q (w 0x3b405e46c98502 0xa0420484f8911b 0x15062a0842a911f 0x52227cc28109f1) (w 0x9c43104149878a 0xbdc2db489184ca 0xafc2bf489385ea 0xafc2c648958b6a))))) (q (q (q (q (w 0xec41f448978c86 0x226e1e383749133 0x224c2d483050c89 0x15162a28622913b) (w 0x15e244fc4090cbd 0x2f22bcc57d0812 0x13cc4194107820e 0x22860f4821889e7)) (q (w 0x8de11b823104f9 0x183213ec1e90179 0x227429648a38fea 0x22761dc84628a5b) (w 0x229617782a706b9 0x10c2453c1ef0435 0x22ae20d88a98f72 0x36c0c082410a49))) (q (q (w 0x114c22883d701fe 0xb041d5418187b2 0xeae13183468583 0x85a1ecc37b07b1) (w 0x13a4126452583de 0x22b619382350d4e 0x6a2457c25d090d 0xec423148b1853e)) (q (w 0x22d628e83989167 0x1a7245bc23505bd 0xbbc233469d874e 0x95423882569173) (w 0xd8434a846a84ab 0x17b4159858284af 0xabc159858e8d2b 0x1664158864e9177)))) (q (q (q (w 0xafc2c548bd9176 0x22f431a88bf8c56 0x162415886169183 0x231615286049187) (w 0x2f2463c109042d 0x80410b48c98212 0xf2c43448cb828e 0x2336006805890d3)) (q (w 0x692467c43f07f9 0x1c7a0e5c8450396 0x48410b48d18716 0xa9c21a88c091a7) (w 0x235e0b780bc91ab 0x1a1246cc74f08d5 0x1d041ed46978d2e 0xd0429382ef0e83))) (q (q (w 0x17321a0c2630916 0x1aa404448db86f6 0x59c203819091bb 0x2040e18455004e) (w 0x77424b86cd0dca 0x2061318788804f 0x203a24bc43f0f8d 0x27c29c47c7887a)) (q (w 0x203e053879a8a73 0x20a245dc8bb117d 0x10f423948298782 0x1ef619487bc917f) (w 0x20ca43ac43710e9 0xefc44c4833864a 0xa0e19382829133 0x1f7a125c3270495)))))))) (q (q (q (q (q (q (q (w 0xcbc04b47df8652 0x238619486b091bf 0x50a142c32d0509 0xc8c3534143865a) (w 0x20b6190882c91c7 0x1572278c32509e1 0xf04415455d864e 0x234605b88d091cb)) (q (w 0x1c1a3a6c3c90e99 0xcb43b54707865a 0x24e19580928ed7 0xd0226ec32f09b9) (w 0xce43af43418642 0xeae19083aa8ebf 0x1dd2190c32110f5 0x4341dc4775864e))) (q (q (w 0x7bc0f4841c90f7 0x23a61b0836691cf 0x15f2475c1fd042d 0x1692476c62704ca) (w 0x3ea477c56304ca 0x32c05e48f1821a 0x23d61db80fa91e7 0x23de31382230cb5)) (q (w 0x1d1247cc187034d 0x22a247dc5050dca 0x80405e48fd81a2 0x240618c82e491ff) (w 0xdda1b7c39106dd 0x6412c4903879e 0x196c1bd866e8033 0x24160ff80bc84b3)))) (q (q (q (w 0xb3c1af490783f6 0x1f9e20487e69213 0x100a485c44108e5 0x99c30d490d82e2) (w 0x62c0d3490f8ae2 0xf3c3b649118862 0x24560ee88229227 0x19aa48bc1210349)) (q (w 0x18da48cc65706f6 0x184248dc6330812 0x8d41ce47318e62 0x247e08486fa923b) (w 0x248613a8273015d 0xb32491c1eb04f9 0x2ec07c4925853e 0x1f3e1d887ce924f))) (q (q (w 0x69a494c15b042d 0xedc233492b8086 0x24be19882e4925b 0x210240cc4191031) (w 0x2e407080e70fee 0x13c617e84f09263 0x207640e80e10fed 0x184a499c4090c21)) (q (w 0x3441b747318e62 0x24de0a3881a926b 0x85a49cc1e911a5 0x129c264493b8392) (w 0x13260a58216894f 0x11fa49ec33905d9 0x3c446b493f8062 0x54c0ac88d69283))))) (q (q (q (q (w 0x142628487489287 0x10644a2c43d08c5 0x25261598832928f 0x10644a5c3b91289) (w 0x252e079894a929b 0x253e16282cb008d 0x25460ba816f0835 0x254e4a68111128d)) (q (w 0x235a1f3c3a507cd 0x25560d381a9019e 0xdda4abc5270e91 0x13c4234959819e) (w 0x39c07084350352 0x74410b821911ae 0x256e2a58822908f 0x15243f5c7eb08a9))) (q (q (w 0xe2c420495d8916 0x258619b847292bf 0x1f5a205c40b0169 0xcec23947d78916) (w 0x25960b5819a92c7 0x259e21e81f303a1 0x37c11782a90da1 0x1a0c1a382450206)) (q (w 0x7c01082110426 0x19c424684cd0a06 0x32c0d44021893e 0x40e35488e081bf) (w 0x8be19b833b0c31 0x10c2122c4c701f9 0x1bf41a1448d87c6 0x180c1328343846a)))) (q (q (q (w 0xd6412987250c12 0x183430383e5054e 0x10ec17784310866 0x118c234846f0872) (w 0x16a21f2c569091a 0x25c470846980c2 0x57c1f28218891b 0x105c05e43e5842e)) (q (w 0x55449483e50d07 0x1a0c21843e5842e 0x85c0aa83e507be 0x7f447f43df9252) (w 0x10c2341c3df07cb 0xbdc1a146d18822 0x167c2f185e10bba 0x18e21a1c7250bce))) (q (q (w 0x3da37ec61b046a 0x10c422e877f078a 0xf7c44c820103de 0xf7e341838b02b6) (w 0x135a234c06f08d1 0xcc2c544d7846a 0xbdc3034683807e 0x167a44cc5a30c12)) (q (w 0x1b4c08f48ff80c6 0xd42ef4969893e 0xd42e3496b8b06 0x662341c6830b02) (w 0x31c36e496d818e 0x25c60fe821892df 0x1d623a7c74f093d 0x31c32c497386da)))))) (q (q (q (q (q (w 0x9941a149758baa 0xd0e2b3833f0bba 0xeaa4bbc12f0235 0xcbc25049798d12) (w 0x25ee11182508943 0xa924bec03f0339 0x1d3c04c497f805a 0x260e3a784ca9303)) (q (w 0x11541a284071001 0x88c11a86529003 0xe624c2c24f049a 0x6c43e54987874e) (w 0x26260a6821a8f97 0x93a4c5c1530435 0x131416f498d8446 0x1ebe3d78400898b))) (q (q (w 0x1ea24c7c2ff0955 0xbfc26f47a983c2 0x101c3c942ff8606 0xaee15d87988f27) (w 0x2f2181c303131d 0xfbc422479981de 0xad615a84aa931f 0x169a4c8c02d0129)) (q (w 0x108c3b84993860a 0x122c394848b0a92 0x1ca603584748847 0x1c6a4cac2cb0865) (w 0x1842d34997805a 0x20ee41d84a89333 0x1f5229dc3230a75 0x121a0cac0eb032a)))) (q (q (q (w 0x266e2d3830504ca 0x26a3f5c6e50fd5 0x121a04dc1c50d9e 0x1c943158271060a) (w 0x267e01d8474933b 0x3aa4d0c6e7012d 0xc8e19181dd00c2 0xdda4d1c1870df5)) (q (w 0xe9445c40cd819a 0x121435f83db068e 0xa0a268c4d109a6 0x43423344d389f6) (w 0xec04c48b988de 0x1b9c033806b08ea 0x19e4471819508f6 0x6ac29d406b8a76))) (q (q (w 0x65c04c406b80d6 0x19e0338728832b 0x115223ac037133d 0xefc1f5472985ea) (w 0xbd43f5499f8762 0xb0a36ac06f0daa 0x6a210fc21f09ee 0x55c05e408b8116)) (q (w 0xb0e3dd880282af 0x13de454818b1155 0x1b423ddc7e50425 0xe3440647e5903e) (w 0xa9c0b283dc8fd7 0x98c24583410a4e 0x256c452869682cb 0x22960658844903f))))) (q (q (q (q (w 0x130603081dd0981 0x26961c2814f0eb1 0x269e2d984090b6d 0x83a4d4c1350235) (w 0x26ae30085d70362 0x22324d6c7a30be9 0x22360d3816f01be 0x1a4a4d7c1430ba9)) (q (w 0x26ce2e289b184ca 0xd14286869f0285 0x26de1578612936b 0x1a7c4dcc1430b85) (w 0x130a4ddc3450a1a 0x50c441867102ce 0x17d42e484c38362 0x220e23789bb05ea))) (q (q (w 0x143434f81431365 0x50c1bc854c9367 0x17cc2e283ed0362 0xd2412e82651122) (w 0x153644183391366 0x153430084c30bad 0xce431244c388de 0xd2417a82650c86)) (q (w 0x50c3388503068a 0x1d822a6c66f0baa 0x1b2c2e1814305ea 0x6fc2a684c30c2a) (w 0x6b409d80b48987 0x4ee10782110356 0x78424081410041 0xbfc181813b03c6)))) (q (q (q (w 0x19c428184cd068e 0x26dc26140218286 0x19c40a1413b8162 0x9943c34141899a) (w 0x1f4217fc5f30286 0x6b443b43038362 0x19f435c826b0356 0x84a010c03f0042)) (q (w 0x26b40d6c1b10282 0xce40d682fe8987 0x6b609785c30986 0x6b430083030bad) (w 0x19ba0d6c54d025e 0xaa437185ff0042 0x4bc0d682af055a 0x2232010c2910276))) (q (q (w 0x22a09dc099005a 0x1b7c34f8099005a 0xbfe3d18606835b 0x140c1a482650c05) (w 0x4ee19c813b0ce2 0x4d4181c1ad0951 0x17c417f813b0b72 0x235c48b413b8c2a)) (q (w 0x130e0ba861085ff 0x8601089b70275 0x10ac107844f0689 0x19fc26685030857) (w 0x10aa227c49d0ce2 0x12e435f84cd0a7a 0x113c0a1442b897a 0x842b4454d8362))))))) (q (q (q (q (q (q (w 0x7d4085808c8043 0xabc13286248be7 0x83a3b0c345068e 0x1334265834500fe) (w 0x12f425c86e70d7e 0x132c3f0819a8973 0xfc0d8844f0856 0xabc23782090b86)) (q (w 0x12f619c85c48857 0x5cc23783ff03a1 0xffc02d809687ff 0x1a7c37288230ba6) (w 0x7941a2850d0a0a 0xabc0d8859d060a 0xffc26785d28fa3 0x113c0a1859d03ca))) (q (q (w 0x142c2ce87dd055e 0x3b421587d1089e 0x42410443ff855e 0x19a2104c46f03a2) (w 0xde41ea812f07da 0x19fc266842d0426 0x141c24e867104ba 0x5044d54213812a)) (q (w 0x84c02d81d103a6 0xfc25c819b02ce 0xffc2eb85b70362 0x274309846f055e) (w 0xabc3d041418042 0xf5630085ff0b42 0xf401c805f08f9 0x2d434f8099012e)))) (q (q (q (w 0x4cc09881b50a1a 0xc14360850b068a 0x1c205ac2af0b3a 0x2d2001c003092a) (w 0x19f2038c2af0a9a 0x11f4104817d10a6 0x17c02e80c502ce 0x84c4be819b00b6)) (q (w 0x16dc0d8803f0972 0x17615780710bae 0x115a038c3051369 0x6ac42984ab0486) (w 0x140c10883470efa 0x126c33886e5099a 0x1c415682a90286 0x16d42ea830503ca))) (q (q (w 0x5042dc805d0cde 0x176010809d07aa 0x1842038c4c30411 0x5bc0e8818f0a62) (w 0x69a038c46f00e2 0x16c04a802d039e 0x1b944118071016b 0xd1428685050d3e)) (q (w 0x18542d1830503ca 0x262038c613055e 0x2fc01680c592d2 0x1c20a0c1a5034e) (w 0x95c3304071813a 0x1c42f8419b8446 0x1824010805d00e3 0x172413284bc8043))))) (q (q (q (q (w 0x84e0a1805d8aca 0x140c24d86e51001 0x152c16143d58ce2 0xffe37388e28587) (w 0x3cc2dc442b9372 0x113e1c583ec885b 0x1c6a23ec74f0285 0x11bc2024495807e)) (q (w 0x12f620286108973 0x79a267c1730971 0xb43ea41e7894e 0x129e02d81cf034e) (w 0x6a407285f311ad 0x10cc218804f00a2 0x1bac21a405192a2 0x6940f881f5009e))) (q (q (w 0x129c02881d1034e 0x146215802108de 0x168a0f8c22306d1 0x168a0fac2c303ca) (w 0x1f520fac1f5060a 0x7d401042c3807e 0xbaa010c61500a2 0x14b4243405188de)) (q (w 0xda64a8843283eb 0x69c0c7804f0865 0x826237820903a2 0x10ae0d480bf023d) (w 0x1dc2253c4e309bd 0x63c401450b854e 0x182401085f08a63 0xb436f842a8043)))) (q (q (q (w 0x85c07381068857 0x101c0c5845503a6 0x152415384350866 0xb0a2a6c48b0ee2) (w 0x16dc2eb864500c6 0x1fea161c52d0a9a 0x140c01f859d00ba 0x175a02ec48b0e36)) (q (w 0x176169805d092a 0xb0e053809f0586 0x153632182af1369 0x19c428189b70689) (w 0xd1434380888be7 0x17fe371859d0b92 0x190c33ec2af0ee1 0x156c33e85b48d83))) (q (q (w 0x27c29686c10be6 0x15ea2f9c2c30b86 0x19f63b08345055e 0x1df62da88ef105d) (w 0xc1433788ed105d 0x1a4433ec67d0efa 0x27c2f9877d8672 0x14ba161c2c3014e)) (q (w 0x22423783d503a6 0x12542ce85d70b92 0x29c161805d0a5a 0x142c21a45f3813e) (w 0x1f4635489b88a17 0x1f7c14084050cd5 0xd14157866f0b6a 0x126c33886ff0a06)))))) (q (q (q (q (q (w 0x14b42ff854d0286 0x17602e846f0522 0x13cc0f484010b65 0x16d402d82af03a2) (w 0x1534354855b0996 0x1dc2279c46f007e 0x14b414884f30dc6 0x27c16185f30efa)) (q (w 0x98c2bb42c3814e 0x113a279c8910ad6 0xe2c46b444f82b6 0x17ce21a855b90de) (w 0x10c407286f511ad 0xda4027841b0352 0x7421b4c17502de 0x10d4072807704fa))) (q (q (w 0x69c0d286f5009e 0xda42ffc09f08de 0xa9c2f943698586 0x17ce1a3834509e6) (w 0x13c3eec0e50351 0x115420384330862 0x1bd446b884703a6 0x1a7c37280b508de)) (q (w 0x29c2f9850d0a0a 0x13a440540b58672 0x17ce34986a70e36 0x2d418288ef0b4a) (w 0x2d619c80a7013e 0x2d431388ed0be5 0x69a05ac339014e 0xb0c1b480b5132e)))) (q (q (q (w 0x1a7c04b40b58042 0x18c14087df09fe 0xabc2da866b0c86 0xda60ba8691068a) (w 0xda2364c0630d91 0x19121b4c77d0a5a 0x19b42db852d0d92 0xb44aa88f68d93)) (q (w 0x139404c824f0dea 0x23b428685030d3e 0x1b2419c867d0c4e 0x5d41b4866f055e) (w 0x190c03187d486d3 0xd12272c2af0b6a 0x69c01684e50d12 0x2f2272c3690a5a))) (q (q (w 0x1a2433e46c99272 0x1df60d3802d0d13 0x13923b1c0630ec5 0x2d41b4877d0672) (w 0x8416180a7013e 0x2d615786668043 0x13961a3834504e2 0x1822364c0cb0d91)) (q (w 0xce432140218042 0x1d861a28761055e 0x11bc043808503a1 0x25441778802810b) (w 0x15a23efc0210fa2 0x26dc04e87d10276 0x27601083190fbe 0x2c4171820900e1))))) (q (q (q (q (w 0x8404e8085062a 0x25543dc40718fa2 0x10c4027855b0352 0x29c4a883690866) (w 0x1c4161809f0dea 0x1bdc4088432810b 0x6940e8804f0efa 0xb8c37a8085034e)) (q (w 0x29c16183150672 0x842378071013e 0xb3421940218c12 0x21617a87d680e3) (w 0x2760d7884b0b01 0x2c60d781b30b09 0x170a09dc0350131 0x12b40bc41af807e))) (q (q (w 0xc4c23341b3906e 0x13f414982dc8413 0xc56237852e8527 0x181a2adc9970351) (w 0x22643b845818672 0x1df607880bc8def 0x124a3ebc1f70179 0x1982020c04108f2)) (q (w 0x1f5223cc6670762 0xa4e3b886a70526 0xa62249c2f70ec5 0x1dc43ea84f505aa) (w 0x88c12b42d58d4e 0xb8c0e84763818e 0xd1a171c46f08ce 0x119c17787df90e6)))) (q (q (q (w 0x7dc49647e188de 0x1ec424f47fb88de 0x98c26886a28f63 0x205a351c46f026e) (w 0xc04253480186f2 0x1a4c3b8869f04be 0x11bc1fe43018952 0x19ac0cd8658894f)) (q (w 0x9e623882788337 0x196611788dd0b49 0x200e33482f50c7d 0x202e2be82f50add) (w 0x1432408c3370c09 0x18c31f44a38946 0x65408e48178b62 0x135436f869f0e3a))) (q (q (w 0x8ac10f4195826a 0x77c12f84ae843f 0x17d446e85a083bf 0x9940ca884c8457) (w 0x8fc145821e895f 0x1434126824f0692 0x656132819509d6 0x87e08d89a10969)) (q (w 0x25e428681970dc1 0x1ec211fc263068e 0x1fc2338097074a 0x1344108823f05de) (w 0x4dc131846f0d46 0x11bc0d9852e80ff 0x134a0d9c2c9066e 0x18fc32e809705ee))))))))) (q (q (q (q (q (q (q (q (w 0x1fea11fc5b1102e 0x134c044424f8626 0xd1a268c2f70517 0x237431f44d39132) (w 0xec410444d58b62 0x6c403f85b48413 0x19c4212407f8d46 0x17242ce85d50112)) (q (w 0x1fe131813700fe 0xaec1a381df0689 0x140c0988133041e 0x6c4338837f099a) (w 0x18fc333809705ee 0x77e2d885d1102e 0x83e01682a70545 0x93c07c846f0411))) (q (q (w 0xcdc03f81df066e 0x1fe19b822b0b72 0x170c0efc1b10a75 0x1fc0e985f10c26) (w 0x82646e863880ff 0xbbc1a3422b8b56 0x109602182a2849f 0xe943f044eb8592)) (q (w 0x1a8e0ba81a68cbb 0x11c40ae87130351 0x1b8646b81a682bb 0x1f52389c06f0525) (w 0x23742cf471d80de 0xa4a417c5e10f63 0x137a423c59f00c6 0x1b9c3b583010552)))) (q (q (q (w 0x1a9c02f826104be 0x1c4a02fc4a10be6 0x1e32180c56f1016 0x1ab61ea81670d5a) (w 0x1c6a3b5c16701d5 0x212e254842b8856 0x11bc1d1484d8b72 0x33c422487388e2)) (q (w 0x220e37387c890ef 0x20ea446c0611075 0x11ea448c06f03b6 0x12ba033c09700ce) (w 0x65620f804b032a 0xb240ca84250b7d 0x65619d85dd0522 0x8c61a282310569))) (q (q (w 0x12aa15ac2bb0f7a 0xaec15a82f305e2 0x70c0b3892a856b 0x127c369808a8957) (w 0x12be01f86048117 0x1ef6314803f0b91 0x22244cc06909b1 0x23742b149178dce)) (q (w 0x90c291492d8ade 0x2f2121c45108aa 0x11c43fa4523821a 0x55e0ab899e92a3) (w 0x1d4a4b4c52308cd 0x1f4430249a18762 0x26ae42880968fa3 0x1f2c0f0869f10a6))))) (q (q (q (q (w 0x108e17a84230952 0x26b631488dd0b4d 0x1e8a3e8c84d0fa1 0x214c3dd49b3855e) (w 0x168c46e86068f77 0x26d6024805291bb 0x2f23ebc1f30fad 0xc6417549b78316)) (q (w 0x11c4415860a8633 0x26ee01f871c9057 0x10d425680e51089 0x26fe17b8712937b) (w 0x17bc2f089b30bd9 0x270618185b89367 0x69a441c88311c5 0x12a401684890f8a))) (q (q (w 0xcec30147c58e36 0x16e24e2c7d11387 0xe2c35a49c791b2 0x31c11482269393) (w 0x3c08f8251049a 0x7943d4800309c2 0x47a0f2c1bf0522 0x25c0f2853b032e)) (q (w 0x13a436f80370076 0x238c254871b0dce 0x18ec3c0824c832f 0x47c00180c7001e) (w 0x17240df81b300f6 0x27243eb4003866e 0xec32280970006 0x1b9c27486df006e)))) (q (q (q (w 0x238c254871b032e 0x1f4419b85c90c7e 0xddc32a40038b72 0x93201bc471001f) (w 0xda0cbc48705ae 0x31c02040379056 0x47c05f8005006e 0x1b403482910096)) (q (w 0x1c6c37386df012e 0x16e409b88e30952 0x4cc09b812f0006 0x16e43e889c5138e) (w 0xde19b86068007 0x109400141b38fa2 0x26aa001c7d10592 0x1c6c471803b0dce))) (q (q (w 0xe001861283cb 0x137c1d2828d08a1 0x97412f826107d6 0x1b942818347068a) (w 0x89e238849b0ce2 0x47c020c0050081 0x8a604b806d00d2 0x16e41bf81b10b85)) (q (w 0x61421181e686ff 0x11d428a44238852 0x47c06384230702 0x22404b82bb00da) (w 0x1b9c35f86df0a7a 0x238c254848b0076 0x10a21c0c1bf0e36 0x8341c044239002)))))) (q (q (q (q (q (w 0xdfc09b81310266 0x16e43e889c30366 0xaec11843818006 0x12d427486bf04a2) (w 0x21440028007023e 0x89c42980970132 0x4bc17a81e10f52 0x108c0cb40078266)) (q (w 0x1aa4274853d012e 0x61423888e30916 0x1fc03d81e703c3 0x107c0df80070bae) (w 0x8340998131025e 0xdfc1c081370ba2 0xc3e889c30366 0x1a402040078b72))) (q (q (w 0x1a0404b811d00da 0x84435c84cd0ce2 0x1ee259811e8083 0x25c04c8851000a) (w 0x14ec0da885307fe 0x1c0ef804b0082 0x1f4414880030366 0x1b7c11440038b72)) (q (w 0x238c254871b0dce 0x16e414881930096 0xe0d987d10006 0x2364373803b00cd) (w 0x1e0ea88e30e36 0x1ac19b85e10b72 0x172419b85e10b72 0x190c1648425066e)))) (q (q (q (w 0xebc228403b866e 0x204c0ab404183c6 0x179c02085ef106e 0x1dc414682890eea) (w 0x17a4378852105e2 0x97c130856708ea 0x654036825d04c6 0x238404b81970b7e)) (q (w 0x1c6c37384e90a92 0x270c16488e30916 0x16e43e880030076 0x11d423d40418c26) (w 0x25c2df806d0356 0x19e429d86e711c2 0x104025c8e30e36 0x16e43e880030076))) (q (q (w 0x10616482a28077 0x1f4401d84eb0c25 0x6c4003853a8077 0x1e19b85e10b92) (w 0x4dc42981e10bd1 0x6c43e581e5025e 0xad43dd40678b7e 0x19c437f84cd0a06)) (q (w 0x23840eb81d50936 0x12c00389c300ce 0x214a003c5b9000e 0x140c24d86ff056a) (w 0x238404588e10ce2 0x10c2ed81d51386 0xc01d8007006e 0x12aa025c5b90fa2))))) (q (q (q (q (w 0x1bc470849b0d9a 0x1c01b804b0bb6 0xe3e880030076 0x2214003c835023d) (w 0x70201bc4a90dbe 0x5ac0754007800e 0xe00186088077 0x2512025c47106ed)) (q (w 0x1d52033c9470316 0x1aec2d0406b88e2 0x22e209843080ff 0xe0a001c0030be1) (w 0x98406480d90a32 0xa1412b83650472 0xd84111897b131a 0x1b5c235851309ce))) (q (q (w 0x9fc26c40d98ab2 0x8e411982610192 0x26341428257052e 0x139c11182af12f6) (w 0x3262ac86d708d6 0xdb2098c2f70505 0x8ec170413388e2 0x43424b415780da)) (q (w 0x25d40cd8624832b 0x66e0b587b6832f 0x195a0d5c5db0b86 0x167a0d9c5d30e72) (w 0x196447085e70262 0x6ca098c21d013e 0x1b7c3cf86cd0356 0x25dc29241ab8952)))) (q (q (q (w 0x12a436f81ab03ab 0x8720d5c5b90006 0x17cc43e41d792ee 0x27c05384f3012e) (w 0x75c0efc4a90d3e 0x1b7c00183df0c0a 0x7520f0c5b90952 0x23a20f1c4a90dbe)) (q (w 0x172431d8379018e 0x6cc19b86b50c7a 0x144436f81e303c2 0x16e400185590952) (w 0x1b7c0eb41e18356 0x84c34941d78952 0x12a434f8197055e 0x78e24685e0832f))) (q (q (w 0x65c0f2c605066e 0x1a7c0eb809f014e 0x12a436f81d50952 0x25340ad80bc832f) (w 0x7840cb41d583de 0x65e0d585b90006 0x18e43b183370c55 0x19242e5864d0c8e)) (q (w 0x16e40d581970c36 0x6ae0aa80f8832f 0x25b432941e18a4a 0x17720f3c5e70b9e) (w 0x120c0638199123a 0xd843cf851d0ab2 0x83448e85c4841b 0x8363cf851d06c2))))))) (q (q (q (q (q (q (w 0x8342f2819b0b99 0x156424181b303ce 0x12a436f879f0d9a 0x83601f88108337) (w 0x31c0cc819d0bc2 0xcdc06486048333 0x6642e485c50baa 0x18ec10689648193)) (q (w 0x79c06485e50b9a 0x120c36f819b0366 0x25b2064c5590952 0x193432385e30906) (w 0x32606485590b96 0xcf4098812f12dd 0x1a7c3cf86ff05a6 0x12bc0cf41318952))) (q (q (w 0x179c31e816b066e 0xfdc0b585dc8333 0x10c4302840703e2 0xd841b383790d6a) (w 0x120c06381310332 0x4c62ac85370a22 0x172419b80d90c09 0xd844c3839d046a)) (q (w 0x4c42e285cf0bae 0x6cc20f879f0a3a 0x16b206cc4a90dbe 0x22140e981dd0f0a) (w 0x173432b865b02d6 0x1b7c08f41318bca 0x1ee063807a8333 0x5fc0b680c3023d)))) (q (q (q (w 0xe741fb83a90472 0x175c1b084090732 0x16fc2e285cf0baa 0x14742ac853700f6) (w 0x6cc25486df0f3e 0x1b7c09880d90192 0x249c20d40c38952 0x11dc06140c98862)) (q (w 0x30e2dc8003032e 0x7b404f87f30435 0x4c61b0891c81b3 0xe720b6c1eb0179) (w 0x1e7c19b851d0dfa 0x191c3b183610c56 0x186c32485cb0c9a 0x1192061c5b90186))) (q (q (w 0x1ac061417f8832 0x17e02f860480d7 0x18da061c061012d 0xe320cbc56d1336) (w 0x55405e419b8172 0x6ce237885c833b 0x30c2d7406b80d6 0x12ec04440c38bce)) (q (w 0x11dc00141e785ee 0xcdc0fa406b80d6 0x7d604481e283e3 0x15d42be86a10aed) (w 0x84647085ee841b 0x185a109c1ab042d 0xf9c22b4197832e 0x121c2a4825d11da))))) (q (q (q (q (w 0x65a113c4710916 0x1843c541f183e2 0x15d431785af055e 0x8a62f3861f0cc2) (w 0x79c11483370c79 0x187c2ba85af04ca 0x177402f859e8453 0x24aa01bc5b9006e)) (q (w 0x9e202ac04300aa 0xdc02181a901ca 0x2f40e987a7014e 0x75c10b820103fa) (w 0x17e03580030b72 0xc02f815501ed 0xde0e9803680bf 0x3de03580030f4e))) (q (q (w 0xd241a187430a19 0x8c415380548463 0x6a40b380bd01c6 0x3dc19b80431256) (w 0x75c053805f09e6 0x74c2dc806b0f4e 0x15600181fd0402 0x17e05c80bb02c1)) (q (w 0x85c071c12f1381 0x156035800300aa 0x1ff207bc24f08cd 0xc141ea4231814e) (w 0x198c2d780c30452 0x81c08a873a8453 0x15401b892b030e 0x87410b809f08e2)))) (q (q (q (w 0xde001806b0462 0x198c2d781dd0451 0x38c01b42298bce 0x14e405e403780d6) (w 0x864087879b01c7 0x1d22119c0a7043a 0x8e643e887f04c6 0x2fc47c802d0d55)) (q (w 0x4bc11982070e06 0x29c10c821d021e 0x154001806b0b72 0x16e404f81d68467) (w 0x126c36680068477 0x17a2003c49f0da6 0x59c05f84b110da 0x93e4cb81a70352))) (q (q (w 0x1a042f789570bd1 0x59c05f811d0962 0x93c4cb81a70352 0xb44c0424f89e6) (w 0x93c0e98217025e 0xc035823b0452 0x16e402a80370466 0x8e403e85b684a3)) (q (w 0x1b9c293801f012e 0x47425a8681091e 0x83412881a9017e 0x93c0e98217025e) (w 0x8cc279823b0452 0x1ac2dc8055006e 0x10c0cb40378006 0x7a405e80e50352)))))) (q (q (q (q (q (w 0x206c10b80210e3e 0x8c43d28471043a 0xc03581e10356 0x11bc0b24055806e) (w 0x180c3b4860f12a6 0x17c0f78525025e 0x7bc2928219014e 0x15401b800300d6)) (q (w 0x22840b6821880fb 0x5b6053879b02cb 0x169c30b830512f1 0xb402186310c6e) (w 0x87401081f08357 0x1e940b684f308e2 0x3241b481aa83e3 0x3843fb81a9034a))) (q (q (w 0x5b40f5816101ce 0x15403e81f10f4a 0x326001806b006e 0x6a407086f502c1) (w 0x32410c80210356 0x15403e816d03e2 0x1ac23880370f4a 0x20f408d40378006)) (q (w 0x127c00386d303a6 0xde01b8608800f 0x11bc01d895d0c99 0x226c21a89748077) (w 0x4741a482a7055e 0x127c33886d30a06 0x1ae037883a80ab 0x75c2dc407d8f62)))) (q (q (q (w 0x11bc43840c98006 0x18120ebc03702db 0x4e439741df83be 0x3240eb81de83e3) (w 0x140c26941df8006 0x167a106c3370ce2 0x8a624681f583ea 0x29c279809f041a)) (q (w 0x77c19b80030192 0x1d0435240c983ae 0x1214281834705de 0x77e237849f0ce2) (w 0xed40b080e700a9 0xd1c05f82ef08ce 0x19c43698503023a 0x13cc2dc846f093e))) (q (q (w 0x15610a812f014e 0x2f2064c0c90c11 0x146c05e420d82a6 0x29c3cd82339142) (w 0x7b404f821a8473 0x204c16486048477 0x89e4148226849f 0x121c24586db11d9)) (q (w 0x89e2968227074a 0x8e41138337032d 0x7a405e824f03a6 0x874010823b042e) (w 0x89e29284711036 0x16ac31583370411 0x11c410e8021044e 0x14ba104c5250476))))) (q (q (q (q (w 0x2f437481e90316 0x89e3d2846f067a 0x8ee0ad815504f9 0x30400280250021) (w 0x47404b8099003e 0x143436f869f0922 0x5f41828265068e 0x171c30b856d0c56)) (q (w 0x8405e85a70c6e 0x89c19b823b0432 0x554097847107be 0x1e9411c820902b6) (w 0x62c1718312800b 0xec42338463017a 0x56c0aa846f03de 0xdc06487a50412))) (q (q (w 0x2242b740118006 0x121c34f88ef04ca 0x13b4143401f8952 0x90c37880010812) (w 0xb741a28289047a 0x1bfc37285030f22 0x9ac137849b0ce2 0x8bc0f3808900c6)) (q (w 0x189431385a50ad6 0xcf4296822b003e 0xc1413287de8003 0x169c30b856d0c56) (w 0x8400083370c6e 0x14008827d0432 0xf4c1c984710f4a 0x8240ad8155025e)))) (q (q (q (w 0x16e401b80c90472 0x3c40b040018006 0x248c10c8217014e 0x40648003006e) (w 0x4618283aa800b 0x401b81ef12a1 0x1d2a00fc0030192 0x25c40b87e1074a)) (q (w 0x14b43ef402583be 0x1cba060c4f3004a 0x12141ba817d8cea 0x15c431c8089093e) (w 0x30430d864b0b56 0x1e94238833d0d6a 0x50a060c217025e 0x1562e8863100aa))) (q (q (w 0x86402a865d07b5 0x1a0429384f3066e 0x85c09785b90236 0x38406084710fea) (w 0x203c00f821701ce 0x16e40648001000a 0x18aa02ac003006e 0xcdc02a85cb08fa)) (q (w 0x4bc07380e10182 0x14407801f042e 0xc2dc80c90002 0x1643e87d48003) (w 0x4bc00fc6ab0b71 0x61c05f81a7005a 0x43c00080bd0e06 0x6ac219868880ab)))))))) (q (q (q (q (q (q (q (w 0x61c0d3802d009e 0x2324053809f031e 0xf9402a821d03ae 0xc0a060c0030002) (w 0x75c060864b0b76 0x402a821d014e 0x118a02ac5b90006 0x30623783b1136e)) (q (w 0x20fa104c9990bbd 0x86410b80a703ae 0x7a02ac00300aa 0x69c0d2802d017e) (w 0x85c0978941003f 0x401b80551246 0x243c36140558006 0x186c325862b0c8e))) (q (q (w 0x6a4070893a83af 0x1812113c0431256 0x56c10e822b8042 0x1fd40f7822708e2) (w 0x18c211cc47103de 0x140c1ed8349016a 0x26424f8671090a 0x19c1d2860909e6)) (q (w 0x840d5862a816b 0xb40278435016a 0x38400f87f70352 0x85c097815b01ce) (w 0x1e9411382390432 0x402a880f0192 0x60018471006e 0x80c2ed888d0b45)))) (q (q (q (w 0x29c10e403783a6 0x174298820680ab 0x181402ec207030e 0xc04f852d0676) (w 0xfaa05ac0010672 0x14b405a8115115e 0xc238821d013e 0xdc02a80010672)) (q (w 0x1bc04d40558006 0x172c2f18639007e 0x74c30280550137 0x156000833b0672) (w 0x1814071852d00b9 0x419d8339006e 0xc02a815f021e 0xce419d86050136))) (q (q (w 0x1f5201bc1d30002 0x168c01f805580c2 0x17610185c30bb6 0x159a04dc5391209) (w 0x29c24382710602 0x14b426a821d016b 0x26e302805d0136 0x18f432285490e89)) (q (w 0x135441787130916 0x26c08780e30a5a 0xcec302805d03a6 0x1ac31c409b8672) (w 0x74c01b809b0bc6 0xde00083390006 0x1b9c4d782af0ded 0xce419d86050d4e))))) (q (q (q (q (w 0x400183df0f4e 0x67410d406b8c12 0x1c6a04dc539013e 0xcec41787130f7a) (w 0x26c29680c98672 0x182419c833b0c0a 0xdc000800300d6 0x121c138892c80d7)) (q (w 0x44423382ef0137 0x11bc10c80a702c2 0x410b833909aa 0xdc00187a70006) (w 0x862071c60900d6 0x14b405ac4d5016a 0xce419d86050f0a 0x178c4dd86388357))) (q (q (w 0x1ac07181ab0b96 0x18140018339006e 0xea01bc0010676 0x5b401b403b8ed6) (w 0x181402e8002806f 0x172202ec0010676 0x86a035c3390a9a 0x29c41f40e3820e)) (q (w 0x1740b6c219042e 0x38a02ec0370006 0x38e29c809f120a 0x1ef43c641ab8006) (w 0x1f4113c5e10b52 0x6ac19d86a70dce 0x1f60e980010672 0x14b419d80b50c09)))) (q (q (q (w 0x77401d40b58672 0x178c32887110b56 0xce429680b50b96 0xdc02e81ab00fa) (w 0xa4a01bc0030002 0xbbc0e8806b00b6 0x7843e780f10182 0x41ef81ef08de)) (q (w 0xce44d68003006e 0xdc3d280010676 0x5b201dc6090006 0xec001803703de) (w 0xdc49182128077 0x36401b405d8006 0x54c04d406b8006 0xb0c26a821b01f2))) (q (q (w 0xdc491806b0a5a 0xc01d80010672 0xcec03589ad00ba 0x8ca02ec0010672) (w 0xcec01d84710456 0x1ae0008003006e 0xdc29c877d00b9 0x9c40f3405d8006)) (q (w 0x169c314863100fb 0x11c405380210ada 0x1ac05ac1650137 0xce401b805d0076) (w 0x1824000833b0006 0x1b9c4708226806f 0xce419d882f0d4e 0xee00080030f4e)))))) (q (q (q (q (q (w 0x9c437381430ac9 0x9202ec6930d4e 0x1352012c56f04e2 0xa9c4d6833900ba) (w 0x1e9c19c833b086a 0x1b9c15789ae80d7 0xce426a86a700ba 0x7bc012863e80bb)) (q (w 0x18c403e856c804b 0x1ac012805d0b4e 0x1494097815b01ce 0x16e419c833b0076) (w 0xc01b880f0f4e 0x74c0e240258002 0x56c29282170bc6 0x1c44265849b0d9a))) (q (q (w 0x18ac3d385cb0672 0x260c315403b8676 0xec32585bb0676 0x1e9c01285cb0e22) (w 0x203c2dc80010672 0x26b2012c003006e 0x85c04f82070042 0x2e4238815b043a)) (q (w 0x21431f403b816e 0x2142be406b8cd2 0x306138869280fb 0x1ac060807d0add) (w 0x10c421a8407054e 0x1e1410e81d301ce 0x1ae4078339013e 0x8410e80e70a15)))) (q (q (q (w 0x1ac29684710192 0x1f619d83390076 0x18c4064c99d0ad9 0x1f406cc5a70c6e) (w 0xce401d880f00d6 0x209c31f406b8676 0xabc060407d8ba2 0x1f435886430ade)) (q (w 0x181435386e71366 0x1744d6407d8f4a 0xcec01d806b00fa 0xdc40780010672) (w 0x81a012c0250006 0x87410b809f0042 0x1254315403788e2 0x419d80250b96))) (q (q (w 0xee0978302804b 0x123202ec713108d 0xce446e406b8d0e 0x1f600080030f4e) (w 0x8623880210465 0x177c35881dd07a9 0xcec02e85a70c6e 0x7741ea848c8287)) (q (w 0x50c2f085a90c8a 0x235c2ff41438672 0x38c0a1823310de 0x1744d641438672) (w 0x15bc035876082db 0x1ae0b685e10c52 0x50c03580211359 0x94071852d0462))))) (q (q (q (q (w 0xce403e80030676 0x77435640218002 0x16a432281438646 0x50c2ef416d8bc2) (w 0x5b402e85a70c6e 0xcec01280e30a5a 0x419c807d0006 0xce403e80e3016a)) (q (w 0x8400180010676 0x1b04071805c816b 0xcec071852d135a 0x419c807d0006) (w 0x83421040b5816a 0x2d404d821d1142 0xce419d80e30042 0x86000807d0006))) (q (q (w 0x27c10e80e10ab5 0x13c3fb8546816b 0x10d421881a90836 0x2dc05c80e701c2) (w 0x81c127809a81c7 0x38c10b821d006e 0x1aa04dc0b70172 0xdc07081a506d2)) (q (w 0x203c29680b70172 0x26b419d83390136 0xce419d8021016a 0x403e8003004a) (w 0x105c03840018c12 0x163438e85828007 0x163447085828043 0xac401a82d4804b)))) (q (q (q (w 0xee01d8216806f 0x1b44422406b8406 0x26f2038c0cf0712 0xf940f781fd059a) (w 0xc05e407d867e 0x864057815902a6 0xcfc03e8003842e 0x190c24985b480fb)) (q (w 0x16a402a85e08137 0x172010c021006e 0xd42bf858d05ee 0x1e5431440378042) (w 0x230401b805d8b4e 0x250c2974037867e 0x11bc10b8219015e 0xcfc01b81ef016b))) (q (q (w 0x4640008020806f 0x1632010c339067e 0x25ac01a857f137e 0xcfc08c80010042) (w 0xa9c02e833b0672 0x7bc0fe83e5137a 0xce419d806b006e 0xc19f81190002)) (q (w 0xcec08c8001006e 0xe19f833900d6 0x86410b815f015d 0xe00185f08043) (w 0xde09d82630f0d 0x1202ec7c50b05 0x3a01bc035006e 0x21fc36c82230d66))))))) (q (q (q (q (q (q (w 0x3e23880370c42 0x160c13180610f11 0xde2bf85950b12 0x230401b8193001d) (w 0x3e19f81190002 0x185c31882090101 0x46400088c1001e 0xd4002400f867e)) (q (w 0x17941c383ec800b 0xa6c1a4822304ba 0x19c400386d70a06 0xd4002813b093a) (w 0x4460847100ba 0x160ad833f0232 0x117407284a71089 0x7bc23883eb07da))) (q (q (w 0x25a003c15b03fa 0x1a7c002805d8412 0x1c12e83490a1a 0x46400088c1001e) (w 0xf940f781d3067e 0x1e3f88036800b 0x85c0978943003d 0x185c1a08630801f)) (q (w 0x2bc097800f000e 0x140108219042e 0x464000846f1182 0x464000807d067e) (w 0xafc3124005867e 0x79c44b40078b12 0x225433d800704c6 0x78c11a80c2801f)))) (q (q (q (w 0xc841a4850d0d3e 0xd1200fc23f04c6 0x77c28182630d4a 0xcdc32c82290ce2) (w 0x85c05a812f001e 0xcdc08c80010042 0x8ba007c33f000a 0x2112010c5a50f2a)) (q (w 0xfb422e80e507fa 0x98c352815b07d6 0x140c1a2834904ba 0x11bc01082290ce2) (w 0xf940fe81ef08e2 0x860028337001e 0x267c23c82bf0b25 0x98c33d815b07d6))) (q (q (w 0x225c26881e704ba 0xf940108895000e 0x4640008471001e 0x3e19f8005066e) (w 0x56405e841710d5 0x86410b80af02a6 0x3aa010c33708de 0x21cc00f85dd10fa)) (q (w 0x6a40b388a908ba 0x1c4153829f034e 0x7bc0fe83e5137a 0x3c1ef802103a6) (w 0x4640008005066e 0x28c4c54005867e 0xedc0aa873a801f 0x3e1018471001e))))) (q (q (q (q (w 0x238400fc2bf0bd9 0x3da010c897004a 0xcfc007811109e6 0x25ca007c20308de) (w 0x119c23283e30316 0x158201bc47108de 0x1c132857b057e 0xda035c345068e)) (q (w 0xf7c05e806b05de 0xcfc08c800102c2 0x864051850d001e 0x19ea007c203042e) (w 0xbbc21a8467102a 0x13cc1a48347054e 0x14cc007815b01ce 0x28c09781ad0a1a))) (q (q (w 0x42378219042e 0x14101833f0232 0x1772001c0030be2 0x19ba002c5df0676) (w 0x2382007c59b057e 0xb4c0fa850d0d3e 0xd1401bc50d0d3e 0x1c6169833f0a5a)) (q (w 0x115c2a8869f0041 0x8644a82d303ba 0x19ea00fc01f0b05 0xeac1d2825d0ffe) (w 0xdc010806b068e 0x230419d800708e2 0xcfc08c8001003e 0x14b408c8001001e)))) (q (q (q (w 0x166a010c2d3067e 0xcdc44b40378276 0x18da03ec33f1182 0xcfc29683371326) (w 0x143434f81e48103 0x1d9205ac081068a 0x15fa061c58910fa 0x401b83050276)) (q (w 0x16d201bc33f0232 0x1aa401b40e3860a 0x1694182862681ef 0x54e0d6850c8287) (w 0x23b2002c6b10009 0xd1417a86370676 0x2620aac1530692 0x57e14886b112d6))) (q (q (w 0x46400081550d52 0xbd40354155867e 0x2304007833b02a6 0xcfc08c800102aa) (w 0x160af800482a7 0xd241a282f511d9 0x16343f8862882ab 0x19a418285b082bf)) (q (w 0x202c357880282db 0xd241a284f30672 0x6b619d80468357 0x1ae03582f5001d) (w 0x77e2cd82b10c6d 0x202071c0e30cdd 0x1ac0aa41e181ee 0x78e02381a680d7)))))) (q (q (q (q (q (w 0x63c0d389250865 0x50c1a241e5830e 0x442ca41439186 0x2041d540118afe) (w 0x77c00882b10c62 0x2f4084803a8023 0xcfc08c800103ca 0xa4402341e58076)) (q (w 0x464000807d016a 0x841a241e7867e 0x69c34881e71126 0x79e01d81fb030e) (w 0x1f405a80f70689 0xcfc08c80010d22 0x2d40108070816b 0x7940f380bd03fe))) (q (q (w 0x8601d89230076 0x872038c471089d 0x113a05ac1590146 0x11c41a481ab04ba) (w 0x21c028860681ef 0xb40d480e1043a 0x1a7c04b809900b6 0x2d401d80f70a1a)) (q (w 0x7c431f41e58042 0x121402886190ade 0x14424f809880a3 0x6a40438083005a) (w 0x39c072838b043a 0x794153843506f2 0x14601080b50076 0x10cc218829f0fb9)))) (q (q (q (w 0x1b943948210810f 0x79628685050d3e 0xd1c17a81030bdd 0xa9c21a838b09e6) (w 0x21c20381e502aa 0x2d402882d3067a 0x7b401081d3067e 0x20c17540518076)) (q (w 0x84237815b043a 0x1f41a282ef0076 0xcfc08c800100a2 0x1f401080b50356) (w 0xcfc08c800100a2 0x20c215850c8107 0x18644d8856e8107 0x464000807d0106))) (q (q (w 0x8405a8051067e 0x17b4428840a8107 0x26404b88e10062 0x9417a84570202) (w 0x79434f86e50422 0x54c035850d0a0a 0x4028808305a6 0x35c0e9833f0232)) (q (w 0x8405a803b03da 0x77c17a83d4804b 0x14338850301ee 0xcfc08c80010b02) (w 0x57a018c33b048e 0x14619f81190002 0xd44a48379081d 0x166c31b866f07da))))) (q (q (q (q (w 0xbcc405825d04de 0x6ac1a482f505e2 0x19fc36b8503068a 0x14097849d0ce2) (w 0xc4460805102a6 0x9412383390676 0x423881ed016a 0xec0e9833f0232)) (q (w 0x1c40b640058042 0xd141a4826304ba 0xdc04040258286 0x25c02d83188063) (w 0x4012850d0d3e 0x11bc01080050232 0x6a2012c337067e 0x3941c580110946))) (q (q (w 0xcdc01288d51186 0x8400281190002 0x692008c607067e 0x10d407280258392) (w 0x2e41038345054e 0x14449803b016e 0x16da01bc0210022 0x1b9422a80518112)) (q (w 0xdc28685050d3e 0x224c19e8087080e 0x140e9801105a6 0x4601d833f0042) (w 0x163431482b10ee1 0xcfc29681190002 0x10cc2038084806f 0x16da035c2a703be)))) (q (w 0x1c62cd86370f9a 0x14b401b806b0ee1 0x400883390676 0xcfc00281d30232) (w 0x118076 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008928923755683934),(1,76472786162694234191691823),(2,623989184535542631627517313071),(3,9150512885652569923662),(5,8560081976655523020944),(7,9298275989428407902297),(8,623997043660219821429650866223),(9,1080994768090366118),(11,8117288054694580748432),(12,8781650092566125076625),(15,9150422813660022513722),(16,623989184535542637674831265839),(18,103916399681702),(19,1032498818955813392054854328346),(24,708177873025823710629258305583),(29,869298094457208879),(32,136903627317398),(37,15503974566),(40,1288168042363060315),(42,51681006166038),(46,10552501482747171946582),(47,1080963428250927248),(51,76473708765686720051503283),(56,86447494225315227971321947),(61,56631157514287),(62,9150589446846235230297),(63,7084400972808057208860),(68,19193880605),(69,136905507012789),(71,66497856865312223794495628),(73,3800425643785433858070),(77,614084151698642249925274566678),(78,1116992773347090489),(80,725165861937872960),(88,1116998270905163831),(90,106114214764689),(96,508960090515767313),(97,86445796998759657125896270),(98,51680200933398),(100,67707741753469854873731101),(102,130857387286697),(108,76171182081800993336590422),(111,100617059377302),(113,9298275991627162722397),(117,423371354281492506),(131,12081045672),(137,9298280542513844240600),(152,13355960682153648021583),(153,15571149023),(157,157236471717913),(158,1842034374364004401),(160,100617260089391),(164,9150670557827942441133),(171,12765628835850292445195),(174,72846008816487621385699473),(177,1080969475564880016),(178,106115422814368),(182,9298239962829606887517),(190,7464540821924799542774677616590865),(191,76473782579687913336307892),(192,63145794036037720617211347521329856569),(196,12013764757),(202,133606435250349),(203,623986464931942240291557982294),(204,29058523174),(205,131957033582773),(206,1085473625149415592),(214,122609439277207),(215,12214525975),(217,133605629575350),(229,9261355500028149792934),(234,5132063721132004198084110181605548),(235,594280740356715601730623766622),(240,76170554586193386959249455),(241,117660026552472),(263,14429134871),(264,1288168044376326235),(271,51680268115994),(283,27506272503543844001349638),(290,137454926905518),(293,100949254004974105169363023),(298,13960339598),(300,9298276032309361516649),(321,12765628834750780792861),(325,481935743771074589),(352,2535600816102142060207824680845337),(365,567652471836953652352421959925243681923154),(369,76473265958251212253388978),(372,1126021967399051291),(383,6899906539617705623720),(394,8228229744959870615708),(401,563003283695091741),(439,9150666055327893749926),(446,37783396483989687744757812),(455,74962293218733705947119784),(458,7708172398800109287982643586490397),(459,309521584070648513799190675530),(461,233653469536330),(469,1585329197751697487),(470,1020120928945452853645913292880),(492,13577348635934797389872),(495,139104932995265),(504,51682885189657),(506,137454927306861),(508,1666430276136091730),(512,9298285049412207411378),(518,36272091640008665385730100),(519,7626493056676983223126425174900808),(534,15772114990),(560,9335178537559559864540),(564,119857236893723),(565,3473502),(574,47832447189039),(575,224851335921670),(576,224853617901608),(577,3449143),(578,3481969),(579,53332622934096),(580,3547451),(581,3383390),(582,1288149350665142331),(585,3579091738698310721558),(588,3023135),(592,647194),(594,216057524879400),(595,16376553695),(596,3539038),(598,139104933011672),(599,14361747479),(603,4169432579003291918374),(604,16309280946),(606,16778674290),(608,194072191393821),(609,102816619585650),(610,28413151371721600211050522),(611,1126030764498436270),(612,106115489980585),(613,157236001693722),(615,133605629583541),(619,3948017612972643278870),(621,15101255830),(622,5302206534),(623,224306009833544),(625,1842129484066250781),(626,871584749912597876765476184081),(627,3481935),(628,3514703),(631,3383639),(632,309521584070549423607305682969),(633,1080977169931051089),(634,3514711),(635,76171514204273412018692263),(636,309520072913288418322635251741),(637,2842911),(638,3514715),(640,12281339927),(643,436897547735482390),(644,13023964328121953026096),(647,36574286196931022469922886),(648,3449191),(649,3481959),(651,33853797224871843798024232),(655,3481963),(657,15906275496),(658,139101174456496),(660,37783212016548400826384464),(661,3088753),(662,1135030266030686301),(666,3416435),(667,3449203),(669,53330676514872),(671,1697925786780926012),(672,36574286124868480227016760),(673,36574286156372784414244886),(674,9298248997517256466510),(677,3121246),(681,51681006338074),(682,1414199006430732314),(683,563013732344250460),(684,3440734),(686,4243215057748501389391),(687,137455128600798),(697,8855473062466563088465),(700,9298248963432396005392),(734,9298028306845622304814),(824,3383583),(825,2629919),(826,9150621011627119288416),(827,9150621011629736509529),(828,51681409073200),(829,9150666047626010296409),(830,7140032177226189398194071995662423),(831,3449209),(832,3383599),(833,117659959230487),(834,13872496542763753201752),(837,136903694622889),(838,14497275927),(839,544999332895195192),(840,2891870),(841,53332622901328),(842,9150422813659485626426),(843,4464634545523806421080),(844,136355549921511),(845,423369154989801494),(846,4612194984016132948048),(847,3547423),(849,133603213631638),(851,3506270),(855,12987016787982040104977),(859,1139548160853393643),(862,37782916796577930048897084),(863,3514721),(866,132504104542368),(867,436899746758737942),(868,7121285486199264608423),(869,86322065391674),(870,3416379),(871,2580767),(872,139104933011688),(873,3481903),(874,8458542306634247192136072540160059),(875,3449175),(876,436896997308579865),(878,51680268116006),(879,3547439),(880,842273747176325270),(881,9150593984536427307062),(882,3416445),(883,3514655),(885,128105185640615),(886,869293696008708268),(887,106114953126063),(889,12953551021),(890,12953542829),(892,9335178507319298637978),(893,132504104698031),(894,8265123242997524987979),(895,3416411),(896,136904298733721),(897,103916131229862),(898,8818412965877379375279),(899,48384350666777),(900,1753183),(901,8929260079443331440723),(902,1134992872366907451),(903,136353267253343),(906,74962293218737005958398120),(907,8781519474430888452238),(908,1035930179346415643),(909,770070),(912,106115489964192),(913,5111781311226268831380319266767016),(914,1835103),(915,1855549573910167608),(917,9224425981983864504474),(918,995415377369866427),(919,13577312602188029493265),(920,138555110080629),(921,15704998065),(922,76169447916702588443394204),(923,9298244486775166017692),(926,136352327213111),(927,1139548160517701813),(930,14020088508102268911676),(931,133605361377434),(934,1135039063265075407),(935,19260637231),(936,16175079631),(937,130857723322555),(938,130857387344046),(939,136904298971351),(940,1035928531555958952),(941,1139548159779496031),(942,137453719216223),(943,129207314809039),(946,157236001456153),(947,137455262458039),(948,16308986039),(950,130857387352239),(951,4612231017210527285304),(952,53332622934104),(953,423388948615282714),(954,481935743771099215),(955,27506161805062804009533446),(956,157783945601050),(957,391846156889727001),(959,8892402629997260972201),(961,157236270161942),(962,106115489833113),(966,1288081174434127894),(967,133606636503227),(969,137455261884467),(971,3468384250458058186778),(972,129204697292968),(974,139101174235293),(975,3407966),(976,563003286044213277),(977,68725987041368),(978,106115422724249),(981,123708011675801),(982,14899929177),(983,623997346814237134598085951662),(985,13208413754460270772294),(986,136904701575337),(988,131957033582759),(990,981902378725490711),(991,1117015867790123191),(992,138555244347635),(993,3579091739247530074186),(995,1139547609687875765),(996,157236673077307),(998,1288079527045734425),(999,9335137998014611202235),(1001,16779206773),(1002,6308446230),(1003,139100906021032),(1004,940907276419107814904762695740),(1005,111225787599529900205940815),(1009,14020088509751939129436),(1010,9335174031211019157681),(1011,309521584070576449057320304669),(1012,114852565094406983399596124),(1013,9335174029561080225960),(1014,226503757856816),(1015,1085498367919128657),(1016,6308945945),(1017,15704924334),(1019,133603213631654),(1020,7969804175746853445768),(1021,9335137991417541386413),(1022,132504104468625),(1026,137455128633566),(1027,1139548160517701805),(1028,1441220604597854256),(1030,139104932921525),(1033,136905372663977),(1035,1080983767806246939),(1036,626473226892803397595906343085),(1038,8966153550553756868782),(1039,306291019551222706700885046178518775087164),(1040,34156139337734042256015377),(1041,14020088512500852293692),(1042,106115489833105),(1046,4169450606599229603919),(1048,34155991763781452579602449),(1049,12618090910408166268950),(1052,3394610777814538313753),(1054,12953550897),(1056,1135044011537268916),(1057,133606636609758),(1058,1089973376687440038),(1060,14497276111),(1061,12281692207),(1062,12282347614),(1063,14020088505352482938909),(1066,9335178535359059763379),(1067,130857790431454),(1068,29058531375),(1069,15704998057),(1070,137455262449846),(1071,137455397134517),(1072,1441187618846277661),(1073,137451437211762),(1074,8929260061856581927062),(1075,139104530317534),(1076,139103993315503),(1080,1126032413765877934),(1082,16980582643),(1083,8929264565456209346729),(1084,14020088509751939129404),(1085,16108069098),(1087,1080966175620202523),(1088,12987070831177568550941),(1089,6510305339),(1091,563001634830377010),(1092,1139516821147066461),(1093,15705022650),(1095,309521584070562936609103634461),(1096,563001636575256635),(1098,9150287705671201398812),(1100,27506161791550352840015878),(1102,76473782561672416254722220),(1103,8929278042715825545322),(1105,1135039063466139754),(1106,8929061901823508865193),(1107,1139516821147615392),(1108,1121530463741853863),(1109,76171514204273412018700455),(1110,58829979648079),(1112,1004422028345139366),(1113,9335178535360469491900),(1114,229255423025250),(1115,104576031423286146071388186),(1116,1139533316036722861),(1117,1008923974476701785),(1118,1117015863091470423),(1119,139104194642107),(1120,1117015867252736089),(1122,14899396694),(1123,12953452717),(1124,12685050024),(1125,139101174358189),(1126,7969750132551123632272),(1127,16376553707),(1128,76171514199768713148104873),(1129,106115489980583),(1131,842273747646120104),(1133,8486321995566612815926),(1135,19193782298),(1136,19193880635),(1138,16712081639),(1139,1117027410715844795),(1140,13208386729564038815782),(1141,139101174407344),(1144,15906717882),(1145,824257699600760999),(1146,1139543212782600378),(1147,9298194954321929101383),(1149,13023964328121953124412),(1150,9187577558970112794791),(1151,837755298705260571),(1152,9298285036216658911388),(1153,15503581350),(1155,106115557032093),(1156,74961702850856957110386840),(1157,133606636503259),(1158,134156727541941),(1159,8265069165717538734161),(1160,1121523862846480534),(1161,15503646895),(1162,114852565094406981989916701),(1163,28790448157),(1164,9150675058121249792105),(1165,9298249001915302977622),(1167,132504104591533),(1168,8892272009660383592600),(1169,106115557187752),(1171,15704957102),(1172,132504104698025),(1175,137454054768859),(1176,9298280512273448837289),(1177,133049296560245),(1178,74962256325246106606100648),(1179,106115422871725),(1180,869297544567840935),(1182,137453652009114),(1183,1841985993033531402),(1185,7121285486199533084817),(1187,76473708765686720051503284),(1189,76473561182700542774075564),(1191,136904298930327),(1192,1135039063265108155),(1194,1040434330542112918),(1196,130857387352233),(1197,4612231017210527318076),(1199,9298280542513910939817),(1200,137454927175895),(1201,137454927143119),(1203,1139513522210095258),(1204,9335178522162772738216),(1205,963872585039691799),(1208,139101174407328),(1214,1396163716999208998),(1215,14899929111),(1218,827014676889007141744320053327),(1220,869298093920878737),(1222,12322888963682485272655),(1223,837770148085809267),(1224,157240296980506),(1226,136905574064281),(1232,1139543212849717435),(1233,1085473625216540847),(1234,616566985941803192001534238888),(1235,9298248970029465772060),(1236,166030618255377),(1242,7969957310229080383636),(1243,134702188298408),(1244,19194626135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951295,get4 s1951295 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951295 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f400281e10689 0x464000801105a6 0xc43b84037867e 0x1f401b850d0d3e) (w 0x1408c800105a6 0x1f62018c011067e 0xd141a3800f04ba 0x126c33886e50a06)) (q (w 0x5d40a0400f88e2 0x190c32288230c82 0x26c24989a6806f 0x3940d487f7005a) (w 0x115422b83a50efe 0x14b41a285050dca 0x1b9401b8051067e 0x81c23883450a0a))) (q (q (w 0x56c00780b70172 0x14018852d0042 0x401d81d30022 0x225201bc33f0232) (w 0x3c01b807d0112 0x74c08c800102b6 0x14b4008803b0042 0x3e002833f0062)) (q (w 0xd1c00382630cf5 0x3c348833f068a 0x46400080310a5a 0x1e008833f000a) (w 0xcec29688c10ee1 0x1400880070672 0x1619f81190002 0x2112003c1710179)))) (q (q (q (w 0x246c22a400f8e06 0x2642008c6370c6a 0x18401381a70936 0xc00285f08043) (w 0xd417487d48007 0x9e05187fc800b 0x12018c2031049 0x16158877105de)) (q (w 0x90433f828f081d 0x15641bd869704da 0x1ada01bc6930ee2 0x1d6201dc439077e) (w 0x98c34940519286 0x20621f880480d7 0x1a62041c2110c89 0x24444204085879a))) (q (q (w 0x18b448d8696810f 0x26e31a88c10c62 0x35e4d386850b59 0x2f207bc0b910ed) (w 0xe3442041018dea 0x15dc2bc86848207 0x257a08cc57b0ae6 0x23ec1a241418172)) (q (w 0x19b432f85b3060a 0x54e01688c48287 0x22a20aac48b0e4d 0xdec0aa415f8822) (w 0x1d6407082168357 0x25fc38d41df834a 0x1460ac805083c3 0x796067838906e5))))) (q (q (q (q (w 0x1782088c11102c1 0xe8a0f3c59f00c6 0x1b342aa41f1877a 0x63c10b41f58936) (w 0x39c39a420380be 0x22ac4224209816e 0x5ee0bd8758841b 0x15dc108c3a707b1)) (q (w 0x227a109c57d0aea 0x102443c4227874e 0x195432d86570ca6 0x1e343c185a88453) (w 0x8be0b687708457 0x1fa2118c3a70aad 0x18442d1860d060a 0x65a119c6150c1e))) (q (q (w 0x65e24585030cfa 0x1a4c08c827102d9 0x5b6245853d0ee2 0xcfc0b682af01b1) (w 0x9c42d840d9883e 0x1a4c3d0816d8ac6 0x15f406086688473 0x1a5a11cc2390183)) (q (w 0xcd4301423b8812 0x45e08b83bc847b 0x2582000c31b0001 0xcac4c6423f8882) (w 0x55e19481568483 0x502121c38b1349 0x2ec40c414187be 0x4ee195813a849f)))) (q (q (q (w 0x2612128c32d0f2d 0xc742494257864a 0x9be197871a84d7 0x138a13cc31f09c9) (w 0xc9c45b427d865a 0x184c3f3861484ff 0x1a12142c6110b46 0xa1e310861d0a8a)) (q (w 0x2f208cc2710231 0x8e2144c1e91262 0x17c10b428d855e 0xdf4229405f83fa) (w 0x19fc3728307084e 0x15643cf895b036e 0xa4620481dd0ede 0xa4e37f853505b5))) (q (q (w 0x1842c780a10b55 0x1fc42bf40a1806a 0x16b42788590852f 0xa7e38c863b0cb6) (w 0x178a15ac4f90b19 0x69c04b817500c2 0x1c6c353802d0dce 0xacc2cd42bb8b56)) (q (w 0x4340ea85248587 0x75649381ef128e 0xa5c030896b0e35 0x1a9c373805d012e) (w 0x1c6c050809680bb 0x1e32050c6a70dce 0x29402e42cd806a 0xb3e167835c80bb)))))) (q (q (q (q (q (w 0xacc34a82b50afd 0xe5431f42b58812 0xb3e17782ce85a7 0x9660aa876f04b1) (w 0x16ca038c0710c89 0xb562cb86330f9a 0x2102144c10f0511 0x10c2073c0b901ce)) (q (w 0x90e0c3818f0486 0x90216dc30f0b45 0x97448442e984ce 0x18bc159859285ef) (w 0xc0e0a585b88603 0x16e406580251089 0x212c18182170172 0xf642958684804b))) (q (q (w 0x184c15782848607 0x1a12142c6090c0a 0x11c0d143198a7e 0x9e413885088347) (w 0x19bc33386610af6 0x68a13cc64f0c6a 0xc0a0d1c8d70242 0x191c181c3a70812)) (q (w 0x1944326864b0c92 0x18c43f88594863b 0x122c349853d0232 0x53409788c1063a) (w 0x14143728232863b 0x1abc2be42338f0a 0xd240b683050cd2 0x85c0a68233068a)))) (q (q (q (w 0x9c4294416d8f0a 0x15b41d3837b060a 0x18c4317862d0b4e 0x5b4157891b0c6e) (w 0x18243c28217029a 0x16e410b831d0b72 0x27c45e416d9096 0x9e41d380e31042)) (q (w 0x19bc33386610af6 0x5340b6864f0c6a 0x212c2dc8217025e 0x3441e7836e82db) (w 0x16e4012816d0467 0x46431f416d9096 0x304349853d05ea 0x306460848b0ee2))) (q (q (w 0x1934325823b0c8d 0x46646080c10ca2 0x8ee2ef82af0bc5 0x18e42f1888f0b55) (w 0x364328862b0c9a 0x46608c878504f3 0x65c349809f1175 0x5f430d419789e6)) (q (w 0x149c0cb864b0ae2 0x4bc08c874d0916 0x1e140714119842e 0x9c43498487117a) (w 0x193c31a86670af6 0x85c0a680f30232 0x3043a681968233 0x16e408c816c8183))))) (q (q (q (q (w 0x5b41e589351096 0x466012884b0b72 0x5b631882b30b29 0x68a0bec2110c15) (w 0x96448c41a3828e 0xacc2c8421182aa 0xb5432042598c5a 0x85a038c0710812)) (q (w 0x2ac2dc80250346 0xc0a0d1c84b0232 0x17ac2f485e50566 0x179c2c185df0bde) (w 0xc0e030876485ab 0x1a5c1d3891b0b36 0x774114431d87b2 0x89c331431f8cb6))) (q (q (w 0xc7c1ec8697063a 0xb0c31b422781ae 0xc0412c83d9074e 0x21fc3b24227844e) (w 0x1b9c11386310b2a 0x1a9c293853d0a92 0x20f4113c2d50916 0x16d401a80548587)) (q (w 0x18d42cc85ed00ab 0x2ac05281a30586 0x1d342ee41a38232 0x20cc14d85e10446) (w 0x1024342853d09de 0x17a42f2896b0566 0x160c2ef85ef0bd6 0x1d3414342c38bda)))) (q (q (q (w 0x14f4373872f00e2 0x122c35385790a4e 0xa7a038c37b0d2e 0x128430e862d0e9a) (w 0x1c603886570e32 0x1bfc372874d05a5 0x24c24d86210d9a 0x21fc2d880350eca)) (q (w 0x199433486310b2a 0x166a038c0710caa 0x24e2bf8597122a 0x18dc2d381dd0021) (w 0xd6c17780930566 0x149c2a483dd04ba 0x24e153837b0916 0xb0c038825902da))) (q (q (w 0x16620b6c83d00e3 0x5b402ac63500aa 0x212c0d1842d0586 0x46405680ab014a) (w 0x46411985b88233 0x193208cc0251096 0xc0c2f741438286 0x1a5c0a184090b36)) (q (w 0x8bc325414381ae 0x14f4460809b0286 0x152411486a70dce 0x60421441438916) (w 0x10241d383070d2e 0x16ac324867512b6 0x364328864d0c96 0x15241148143014e))))))) (q (q (q (q (q (q (w 0x241c24585270a7a 0x36630981d31246 0x1e8432682910b1d 0x50c166859a8287) (w 0x1a9c29e86e701ae 0x13041a241438916 0x192c33485b1060a 0x230404d82c30286)) (q (w 0x1d340cb81d68137 0x26e04d80a704f2 0x27c05180c10c11 0x36407986130136) (w 0x30638181ca8137 0x26c06883cf08e6 0x464012884b0b72 0x1a5420483188137))) (q (q (w 0x17ac2f485e5074e 0x3662f385df0bde 0x129425f82cd0379 0x246c2bc8183027e) (w 0x84434b80d701b6 0x1a9c373848b0a7a 0xd8414a87b281b7 0xacc2bf85970f1a)) (q (w 0x246c43c8636827f 0x152406d8301027e 0x1b9c2ac85110916 0xb342d8413f8d4e) (w 0x8a409f86310b2a 0x122c35385490dce 0x82c491822701b2 0x164206cc61303a6)))) (q (q (q (w 0x36c32d86570522 0x35e245853d01ae 0xad4250874d0185 0x15fc2cb859b00c2) (w 0xae416040c38566 0x114c2148145036e 0x246c31b856d0b16 0x35c12c837b0186)) (q (w 0x1a9c29e85490dce 0xfc2061c2c30916 0x30c318859510fe 0x10b4161805500e2) (w 0x1560e9820b01b2 0x2b402a89130b71 0x46404d80a50156 0x964258193004a))) (q (q (w 0x212c01286fb0b71 0xf043b685b880ab 0x7b40e9828480e3 0x38c35e409b80aa) (w 0x114a061c64f0cde 0x122c3d08549134e 0x16ac3bd85e281af 0xe9406b862b0b1e)) (q (w 0x9743af88f681af 0x9ac28386d90c8a 0x166c2f7803500c2 0x35c32886370b6e) (w 0xe9408a87230186 0xf1410a81d30e2a 0x1cdc460884b0b72 0x30e01280550136))))) (q (q (q (q (w 0x3062af80d10181 0xe8c12983e10015 0x1c5c0e5801b01f6 0x7ec0ff80bd0196) (w 0x8541e280c30146 0x212c04d85b90182 0x1c8a005c02500aa 0x1cdc38a811510ae)) (q (w 0xf14060800b013e 0x15410a809b0b72 0x6a005c0251096 0x1bec49187170ea2) (w 0xe3a04dc3c5015a 0x24cc22940c39242 0x23dc38340d78a96 0x17b206cc6370b36))) (q (q (w 0x18d42da85990ef6 0x166c15980d881b7 0xe9406d80d70c6e 0x30439b87150186) (w 0xf1404d805503a6 0x29405585b9029e 0x2e42580250016 0x16e410e814b02c9)) (q (w 0x8ca012c84b0016 0xabc34b40558296 0x182430987310c16 0x87402a86050c1e) (w 0x26e005884b0b72 0x3061bd82f70759 0x199433482ef1045 0x24e153809306ba)))) (q (q (q (w 0x208a060c48b0181 0x3043328669059e 0x8640e9848b0a92 0x1792060c09b0016) (w 0x19542c885ad0522 0x154060865b0cae 0x306012884b0b72 0xbbc04986950021)) (q (w 0x9642a582a706ba 0x74c097809b0182 0x942dc80550432 0x241c309800b1096) (w 0x212c2dc814b0432 0x94c14340118016 0x14f41d6872f04ba 0x1a5c24585790a4e))) (q (q (w 0xa9c305860f06f6 0x81c0c68705119a 0x51c0a6814b025e 0x207c30840938432) (w 0x183c2de860b0e62 0x15404d809303f6 0x74c42580250b72 0x184c00580110432)) (q (w 0x872008c00b043a 0x2c00885b9029e 0x24e43fb400b9096 0x5d422185b90802) (w 0x1bbc0b881e28023 0x96425800b0b72 0x243a049c6ef0b71 0xdec1ee827104b6)))))) (q (q (q (q (q (w 0x17a401085b08137 0x26c10940218cd2 0x196c11886528137 0x122c29380210136) (w 0x210c0c8852d080e 0x49c094804d1216 0x24c0b881a5034e 0x442dc814d025e)) (q (w 0x2ac04f884b0016 0x52c1198613004a 0x8610a884b0b72 0x1e842b980a30b59) (w 0x28c2bd40258d26 0x1363b886af01c6 0x85a049c3cb1085 0x63c48640218042))) (q (q (w 0x178c3d0859e8137 0xb342c740c18bde 0xa5c35386e70f42 0x18ac3d085a68187) (w 0xdc32840c38186 0x30606180c0806f 0x30e2f186af0acd 0x1abc2b687f10ac1)) (q (w 0x18aa06bc48b0a06 0x28c06180d70142 0x140c10580370182 0x1201bc8c10916) (w 0x192c3d1863f0882 0x1633486310b2a 0x9632d80250c8d 0x9401b804d0c9d)))) (q (q (q (w 0x140c1f788c1000a 0x212c008805d0916 0x8e415d40058016 0xde06485a6804b) (w 0x82c01b82af0141 0xde055809f014e 0xdc32882af0c6d 0x27c05380250476)) (q (w 0xa3432540258156 0x27c05380250c62 0x38c3a240258156 0x193c33786670cc2) (w 0x2ac2458549004a 0x840e98005013e 0x212c00885b90126 0x212c2dc89130016))) (q (q (w 0x4bc0be860c800b 0x222c10d4021843a 0x26c10c402580aa 0x11ac2428020806f) (w 0xdc2de860f0c26 0x24c0028025043a 0x2c42580110b72 0x110c1e287ae800b)) (q (w 0x522008c78f02ea 0x442dc80fb021a 0x2c00280811096 0x16002884b00e2) (w 0x2e49b814b05fd 0x7a40e488f30349 0x2e49b800b042e 0x1e0a002c1e10009))))) (q (q (q (q (w 0x21fc46f4011805a 0x9605c88a48043 0xde0ee80610385 0x23c2026c02d04dd) (w 0xe7c4a340558742 0x7540f7805100be 0x142928005117e 0xefc4d040518ed2)) (q (w 0x10f412780bd124e 0x1443b381ef1252 0x20b2028c005087a 0x49410b405d86f6) (w 0x1402881ef117e 0x17e22f83fc80a3 0x3ea038c6ed0439 0x14442680051196))) (q (q (w 0x146002884d10d2 0x8ca010c0a50041 0xf3c43388bf004a 0x160028051109a) (w 0x141e0876d1099 0x1efc302400580a2 0x4141ec4051855e 0x137c09e84810cf2)) (q (w 0x1a5c0dc81b5051e 0x9b424585270356 0x206349877104d2 0x20204dc3d104b5) (w 0xcfc00285f100a2 0x146309860f0c16 0x1ada040c2530c05 0x62c42a40a18872)))) (q (q (q (w 0x30e197861c8183 0x1832064c32f0c41 0x35e30786150fc6 0x366172830b00e9) (w 0x1104392831b0e8e 0xcbc30140db8ed2 0x416197862681c7 0x181a06dc0db0e11)) (q (w 0x36e06d81158652 0x46608a875b0e49 0x153c33f87ad084d 0x1d72093c37b0636) (w 0x102409380d705de 0x44a06bc60f0c2a 0x182c06b8613058a 0x1c2406d87250c22))) (q (q (w 0xef206bc1150232 0xe8c08682e50612 0x1c9418d80e30792 0x188a06bc11501ae) (w 0xcbc30f4119865e 0x4a618d8252824f 0x12641eb413d88da 0xb41d3805b0122)) (q (w 0xa94306861505ce 0xc6c1bd813d04ba 0x4f6309843b088a 0xc6c09e835704a5) (w 0x182c307872508da 0xc6c150870901ae 0x924301413d8e12 0xd84153850f072e)))))))) (q (q (q (q (q (q (q (w 0x41438782a10812 0x30c06481270232 0x36c18d8709027a 0x30e06b843b088a) (w 0x1c9418d87570e11 0x1c92061c1150186 0x242061c0c30ea2 0x30c07140918d9e)) (q (w 0x30c1e681288187 0x9cc07140c981c6 0x2122064c0c90e4a 0x3243928085058a) (w 0x21638480e30186 0x1c94042804509b5 0xa843848725058e 0x1702042c7090636))) (q (q (w 0x9fc32240b18162 0x181a061c6630c4e 0xb4306860309ae 0x35e042871a8193) (w 0x13ec042806f05b9 0x1bf441c40db8f06 0x38e2e586490b1e 0x21403281dd0989)) (q (w 0xe6c2354105846a 0x176a08ac085074e 0x10fc22182a50192 0x11ca064c2ef08de) (w 0x13ec13f4119878a 0x1ee042807a824f 0x115208ac2350229 0x1b52094c1c30f26)))) (q (q (q (w 0x4fe24d813d8d9a 0x26220a1c68b0439 0x7640e140a38146 0x86424d85f10d9a) (w 0xa941ac802d0f1a 0x168c22f83330542 0x1bc0b383170626 0x1d5a0a2c0850c0e)) (q (w 0x1f0418881498666 0x13fc24481c682cb 0x11c41d1860d04fe 0x116c208830f0f7e) (w 0x59c037814502ca 0x180c42e840507fa 0x32417781bf0c0e 0x17e403d85c0828b))) (q (q (w 0x21413287c282db 0x214093809682fb 0x6060428772824f 0xa8a0adc15b0339) (w 0x83c347418385a2 0x1cf40c8c0850d36 0x10140b387690b86 0x65e30983fd080e)) (q (w 0xb420cec3590431 0xa840ce83130f4a 0x5f40188568833b 0x1d4c3064031846a) (w 0xccc30483130062 0x10440cb819d08e2 0x5941fe845b08be 0x51430386030bb6))))) (q (q (q (q (w 0x1502018c2ef0192 0x21404a40c9810a 0x2660428098812b 0x25a0a2c0850689) (w 0x21416f4097810a 0x5f604282dc82cb 0xa6a0cbc085068d 0x21414e419d810a)) (q (w 0x6d604282988347 0x9320dbc08505c1 0x2143b841b9810a 0x70e042869a837b) (w 0x1a3a0e3c0850915 0x21425441cb810a 0x75e042855883ab 0x1a9a0f0c0850f3d))) (q (q (w 0x21423541e3810a 0x7b6042855283d3 0x20820ffc0850fa9 0x214349420b810a) (w 0x8460428886841f 0x121a109c0850d39 0x214246421b810a 0x8a60428830844f)) (q (w 0x1b72075c08501d5 0x214448422f810a 0xe04280028463 0x212a10fc085043d) (w 0x2140d54233810a 0x31604280c48357 0x2202115c0850455 0x2140aa4239810a)))) (q (q (q (w 0x8ee042829282ab 0x142002c0850009 0x2140354051810a 0x21648b81e280d7) (w 0x68a0cec4f50339 0xa2c2cf42498446 0x9362f085dd0bce 0xc2c03ac07505d9)) (q (w 0x262127c33105ca 0x248c37d42538e9e 0x8d412b862e84b3 0x2543c188fe84af) (w 0x181419982a084d3 0xadc15e84de84d7 0x6a4016809884db 0x12dc29980bf0d3e))) (q (q (w 0x19cc04b42798e5e 0x65a13fc06110c2 0x25a142c25f05e6 0x1124239428780c2) (w 0xa3634f81d48517 0x46a147c6e503c1 0xc2fb42918272 0x60614081808007)) (q (w 0x1fe037806300fd 0x1812149c3310c0d 0x27405842958666 0x10ec184892e813b) (w 0x6e412b86068163 0xa5e0e387ec84af 0xa661b088b503c1 0x8ae11582690bc1)))))) (q (q (q (q (q (w 0x7a214dc2ef032d 0x2b4453429d890a 0x11c4377812c853f 0x7de0fb88b8856b) (w 0xbe40db81571131 0x89411086ff05f6 0x8d426e81e10eea 0x132417f821682af)) (q (w 0x6c38b42b9926e 0x55e14081568037 0xfaa15dc0350131 0x7a215ec2750786) (w 0x10f423342c18736 0xb3628f81e88587 0x65a167c0ab0001 0x22241ed42d384e2))) (q (q (w 0x2f2169c27105a6 0x105c44e42d58992 0x37428b42dd8176 0xb7e27481e281bb) (w 0x1012160c2350581 0xefc07c42e18886 0xa0411a81b685cf 0x174c2e485c50b9e)) (q (w 0xa3e1478456836f 0xaa615482ad09bd 0x372125c2df0495 0x6740f140dd81fe) (w 0x76c14740ff8446 0x11c41e78050833b 0xab6166839c851f 0x7b2166c0bf045d)))) (q (q (q (w 0xa2410e42f782d6 0x18404842898432 0x66c2184037806e 0x26540234091841a) (w 0xb406b419b858a 0x5bc0ba810285f3 0x11c423781f08207 0x3fc38581b485f7)) (q (w 0x66e0cd843285ff 0x13da0d6c0010359 0x2f44af81a912aa 0x5be17c816f02ea) (w 0x16e2180c2330b71 0xae60e482330572 0x69437a86c90601 0x258c01843038572))) (q (q (w 0x8fe238846f047e 0x11c423783a301f5 0x2f41fe8024860b 0x11bc100845d03fa) (w 0xc260a388c6860f 0x19a2185c7c10c21 0xc460cb862704c6 0x234a189c28d11c1)) (q (w 0xbe40d481a7030e 0xc6618480bc862f 0xc5c038431b862e 0x2d400d40718612) (w 0x13241828307040e 0xc0c19d8471017a 0x11a05ac3170612 0xc1c10381a9013e))))) (q (q (q (q (w 0xc6c26480cb060a 0xc2418b8071016a 0x1f9442240478606 0x11c180407181c2) (w 0x2d6472860e813f 0xa22182c923042d 0x11ca144c21903de 0x236c1144307808e)) (q (w 0x15942ea86e306de 0x4bc0a6814b05ba 0x4b62e5812d056a 0x222a114c3d1060d) (w 0x83215ac2170126 0x3c47e8459031e 0x144898217056a 0xddc048400f8452))) (q (q (w 0x4840d288450316 0x2032048c3d1000a 0xf4400288450026 0x23f420b86ee8027) (w 0x52c00280910026 0x23f420986ee8027 0x51c0098007034a 0x14301800f0296)) (q (w 0x15fc15d85a6800f 0x4e052879c801f 0xc02048c12f045d 0x21d44224007800e) (w 0x22c3dc81a4828f 0x1c0c10c408b82e2 0x836139808082e3 0x12d43738287001d)))) (q (q (q (w 0x1404075400f823a 0x6c05e40eb83fe 0x248400c80ae8037 0x7ec0d38433009e) (w 0x1bec1e289a3031e 0x2324002814f043a 0x50400240198df6 0x6405b80fb0126)) (q (w 0xc041e28603041a 0x1e181809f000e 0x77c40e80e70205 0xbe40d44019842e) (w 0x13dc1b58086809f 0x24e21c88b2810f 0xa3a057c2fd0209 0xcd40d640e7878a))) (q (q (w 0x38e07186388207 0x322082c12d0ba1 0xfc124412d855e 0x1604f80048283) (w 0x35a04fc4710745 0x4e410f41ad806a 0x836146809683bf 0x1c605c80710009)) (q (w 0x141c486d101ed 0x12038c07101ef 0x23ac0a341498292 0x21c1454147800a) (w 0x205c0d386a30662 0x26404b804f005a 0x21e00380050042 0x1405c89030fd5))))))) (q (q (q (q (q (q (w 0x23f411785b8843f 0x2f40b880bf031e 0x8740978219021e 0x3fc3054171800a) (w 0x7943028007054e 0x87407081a9005a 0x140b88143058a 0x16b401b865a82e3)) (q (w 0x169c01b863683cb 0x69a01bc1e501fe 0xdc0b380ff929e 0xb141538007014a) (w 0x128201bc171000a 0x22a41fd82e508d2 0xb40d381a909ee 0x141ac8353006e))) (q (q (w 0xde0038171014a 0x44c1c6808b0411 0x29401b8005086a 0x7d201bc5db02e2) (w 0x17a4010866910fe 0x5c405280070b62 0xde405f83728043 0x16e409c8279001e)) (q (w 0x1438081491226 0x99c01b8171014a 0x3e2ed80070042 0x1840ee8779050d) (w 0x3c2b185670afa 0x3e0b880a5015a 0x860b880ad0ad1 0x33c21882030201)))) (q (q (q (w 0xde002804f01a2 0x1b9c293872f010d 0x29408e84b50d02 0xdc1bc8021017e) (w 0x3c02780d10b72 0x4bc0038171015a 0x3c02780cf060a 0x1400580188043)) (q (w 0x10d2005c021001e 0xc140b780e501fe 0x13c005821503d6 0x2e0028171001e) (w 0x394007c94f0869 0x23ac10b8201017a 0x140058525028e 0x2f40af80cb10ca))) (q (q (w 0x23ac2928201028e 0x66002800b042e 0x1fac05e88cb02f5 0x8600287e500e2) (w 0x22a40708417020d 0x140058019009e 0x22fc1b584348033 0x444233834f06b2)) (q (w 0x10f407080d1015a 0x14027828903de 0x16e201bc0190016 0x18602780bf0122) (w 0x232c068821f0179 0xdc0388061010f 0x2f201bc0190016 0x23ac292820101ee))))) (q (q (q (q (w 0x2c00c8037042e 0xc0443a80248017 0x23ac2928201017a 0x21a00cc005042e) (w 0xc0400c802100e2 0x22c18c40198606 0x244c02780cb000a 0xa9c08940218602)) (q (w 0x18342b483a70416 0x53430486150c1e 0x22ac0c78217025e 0x244c45480190042) (w 0xc0402780050016 0x13dc17c81a68017 0x2c1e588430032 0x140238913009e))) (q (q (w 0x247c2dc400b8602 0x168a00cc00b0466 0x19c428186150472 0x182400583df0132) (w 0xa9c00281a7005a 0x81c4d1818f0866 0x8cc2dc86fb07be 0x6400580050606)) (q (w 0x9c0fd801a8043 0xf1400382470042 0x2c11985b90df6 0x90c05e401b8032) (w 0x864362821d021e 0x1a010c00b000a 0xb340d44007809a 0x4bc0a785b9000e)))) (q (q (q (w 0x6410340078016 0x6c01080a507be 0x1c10b81870016 0x6a010c2b9000a) (w 0x1401081a7001e 0x2f40c7819a801f 0x6c005800f0716 0x840d38007042e)) (q (w 0x13a002c019000a 0x4a4061400781aa 0x126c36686ff0dca 0x9343868469044e) (w 0x5a420684548017 0xafc15b832303ba 0x16342d485c904be 0x1692007c22d0c32))) (q (q (w 0x4f40ee85af024e 0x30c0cb8145001e 0x38c37f86e50a06 0x89c002849b0ce2) (w 0x11a429683ef0be2 0x2e296800b049a 0x3e0ed813f0f91 0x17b200cc1b10385)) (q (w 0x60a00dc5830376 0x860ba80450666 0xdb41fe842f0545 0x84238846f004b) (w 0x14a2010c175008a 0x183c1d3826305ea 0x183430386030c2a 0x21d4203813306f2)))))) (q (q (q (q (q (w 0x3cc19b833b07fa 0xccc010800111ca 0x1fec34c402788de 0x11c423780bd0f82) (w 0x40668027047e 0x182419984710042 0x8623784050666 0x201c23883b70d31)) (q (w 0x9e11f846f0822 0x11c402581a10049 0x256405e402588de 0x11c4012841d004e) (w 0x217423783fd0972 0xe8a010c46f0042 0x3c2fe4025822e 0x9e334863f0bd2))) (q (q (w 0x7c201bc0f310b9 0x11e238846f016e 0x2f423780f110b9 0x11c4263404d808e) (w 0x1942030c46f12a2 0x1b9428184510622 0x11bc1fa849b0ce2 0x1c619d833308e2)) (q (w 0xb4043c0df0f31 0x3cc02680710456 0xcdc296833700c2 0x3bc10240718666) (w 0x1c4012808c8117 0x11c403c823f0052 0xcdc079808b08de 0x96026800500c2)))) (q (q (q (w 0x1840128043010d 0x9623787d3009a 0x161c06380330189 0x3d43b485c30c16) (w 0x11bc1d183b30042 0x16e4199800108e2 0x11bc01b8025804a 0x185400785f0806f)) (q (w 0x142ed86070c12 0x11bc01280f3006e 0x22c2007c333066e 0x11c4468881301c2) (w 0x3ea012c46f0f82 0xde00780b70fee 0x133404188090bb5 0x47425a86810dce))) (q (q (w 0x9e013864a809b 0x11bc01381370099 0xccc2dc8003066e 0x2fc0658769000a) (w 0xe01b800f004a 0x5a012c0790119 0x5e00a80b300f2 0x5e00b81090049)) (q (w 0x1419b823f0666 0xc05e80290ed2 0x2a012c1a90086 0xccc19b833b08de) (w 0x1da40d48043004a 0x684202400b801e 0x2bc2ed402588de 0x185430386030c1a))))) (q (q (q (q (w 0xcdc007833b0b46 0x129c020841c801f 0x5a005c00b004a 0x8fc19b80bd000a) (w 0xa400780030666 0x1672001c7690016 0xb24346400b80c6 0x3e23787c101ae)) (q (w 0x161c2e1803301ad 0x37a001c003001e 0x3e19980010086 0x2f4237810912d1) (w 0x5e001885b047e 0x9631c83130bc5 0x186431f807d00b9 0x6c00f81aa804f))) (q (q (w 0x9c18985e90bb2 0x19dc035401b800a 0x9400d861d0caa 0xed405e800f0c26) (w 0xcdc01d83a3074a 0xccc23784710676 0xc00b80210366 0xa007c00310ea)) (q (w 0x239c10b400390ea 0x170c0c8873d0dde 0x3c3b480030c26 0xff4203840502ce) (w 0xccc000801788de 0xa8c0078769008a 0x5c00082d0801f 0xe0018333001e)))) (q (q (q (w 0xc237885f094d 0x3e29183a28007 0x233a00bc09f06bd 0x1eaa007c00f0826) (w 0x62418a401b83fa 0x7640e2401f80b2 0x3cc01d81628043 0x9fc09385db0c1a)) (q (w 0x18c09785f10c06 0x1fe40c6801e804b 0xa34134401f80b2 0xd2c1a78057005a) (w 0xcc400f830f0526 0x7e187834b069e 0x9e031806f0b3d 0xcd4238802507d9))) (q (q (w 0x9616d834d05de 0x2172014c1810c21 0x11bc0c0861101d6 0x1bc199860505de) (w 0x176c14982db03b2 0x1da44da40378be2 0x1f5c0e881890052 0x11bc004860500ee)) (q (w 0xc3c17783310666 0x7c01b834b069e 0x2614982db00c6 0x182c30784e705d1) (w 0x237c1b68025093e 0x180c006856901d2 0xccc19a84710c0a 0xa4c00482db00c6))))))))) (q (q (q (q (q (q (q (q (w 0x11a40f34009803e 0x1240158052801b 0x6c1a5834f061e 0x261998009000a) (w 0x25200dc2010e41 0x7e0be84ff0d3e 0x24002868305de 0x88411b40258666)) (q (w 0x94437f822502ca 0x165c26582b30936 0x9414086230ba6 0x24002860505de) (w 0x17b2012c3350666 0xd3c4b8402981b6 0xd3c02f82188057 0xa04014403788de))) (q (q (w 0x1cb401380250cd6 0x181417781430432 0x2430380050d06 0xcc4187834f0696) (w 0xac05e80370666 0x168a00dc34f0036 0xa0400f802580c6 0xbbc19986050c22)) (q (w 0xd42c3401f861e 0x181c004801f052a 0x59c0e1401f8662 0x21d42e18035013a) (w 0x9e2c3876905c2 0x16342bf82830b25 0x7fc0f1803509fa 0x341998605047a)))) (q (q (q (w 0xc3c00482ef0662 0xae253801e8053 0xccc01480270c09 0x2600f801b0012) (w 0x11bc015845b002d 0xd34004834b069e 0x75424480208013 0x6e18985da802f)) (q (w 0x171200fc3310c0e 0x78c01f86e711be 0x1bc303402183fe 0xa616f8256804f) (w 0x6da015c3b908c1 0xde016803f034e 0x182c2e182810281 0x13c27a86050c22))) (q (q (w 0x10d411e80e503c6 0xcc430383330f6a 0x7c3e384ad017a 0x13d417f40418012) (w 0x13c0f186050d06 0x1812021c38901ca 0x15742c8404985fe 0x181401a858d0b2e)) (q (w 0x21d40f184f50092 0xccc19882a70596 0x21d4021847106da 0xccc19882a70596) (w 0x1f1c05e8041047a 0x46a020c01f0012 0x1260b68043826e 0x104004846f02fd))))) (q (q (q (q (w 0x18fc04285b0809b 0x17d403f809680a7 0x1340fc80530086 0x7542dc86e70dbe) (w 0x7c079844b03c6 0x1a0c06b404d8662 0x140f782190156 0x136199801f009a)) (q (w 0x149410c80ad02c1 0x6940244053803e 0x183c08f80bf06de 0x14c0ea85b90dbe) (w 0x2e406081f301e6 0x11bc0048471009a 0x7fa024c041003e 0x1240154037806e))) (q (q (w 0xae23780090082 0x181c30182c10c19 0x2423383a5066a 0xda024c33108de) (w 0x78437f81c9004a 0xccc30283350662 0x7c02481f90c0e 0x96015803b0662)) (q (w 0x170c0b3803f0031 0x17c43098769080a 0x2c04b40198c0a 0x181404c803f0f7a) (w 0x11bc19980188017 0x7c0f780250082 0x119420a82d48057 0x24012846f0056)))) (q (q (q (w 0x7c0ac829e806f 0xde01b80f88077 0x16742e8806303bd 0x94a024c5c90aca) (w 0x14024803f107a 0xdc3e780f30b72 0xccc302803b0026 0xac2328415017a)) (q (w 0x2400f802508de 0x10401280190662 0x7dc00f846f0666 0x5a004c009003e) (w 0xabc107401380ca 0x9600285f0802f 0xae0ea813510b1 0x137a01bc43d0df1))) (q (q (w 0x6f410782f104c2 0x78c35f828504da 0x140c14d82e48077 0xbb402d80970ce2) (w 0x12621e81188083 0x136293850305a5 0x14e0a781ef1295 0x16c30280050041)) (q (w 0x10f40f7818b03a2 0x860a580bd00a6 0x78c08286e70995 0x16c010825b0012) (w 0x74409281230242 0x2f4029818b01e6 0x7bc21e814f0296 0x7bc10b80050c0a)))))) (q (q (q (q (q (w 0x7bc379402181da 0x1a0c12985b880a7 0x149409780050042 0xe44069837080af) (w 0x86416788be80b3 0x17602b802103de 0xfc13882ef0d8d 0x18242b4807705ca)) (q (w 0x17417385c30c1e 0x1e9421e860500b6 0xb3c05380ab000a 0x840f780530432) (w 0x1a04026405380ae 0x11f42b2404d8522 0x174402685ca80bb 0x1402e8253007e))) (q (q (w 0x1fca026c12f0b72 0x1340ad818b0126 0x2ac0538053006e 0x8402b85250432) (w 0x1842010c60503de 0xcc2c340378886 0x1361f781788067 0x832029c8750c21)) (q (w 0x361988769001a 0xcc4001828d0015 0x11c007400b801a 0x9dc004847108de) (w 0x1834125860a801b 0xf8430186070746 0xcd4238846f070a 0x9ec007c25d0662)))) (q (q (q (w 0xcd41998605086a 0x55c306404786a2 0x2654004841a80af 0x181c02b861480bb) (w 0x2ec1de83a304d6 0x11c4237861100ba 0x8f41a880090662 0x183202bc04704ee)) (q (w 0x1854006805d822a 0x24198860f0c0e 0x15c0238277047a 0x11e14e83dc801b) (w 0xd4421a800f04d5 0x16e40cc81d4801f 0x13c05f87b901a2 0x13e0078351086a))) (q (q (w 0x17d40ab89510bf5 0x3c11e80090c02 0xccc30283310c22 0x16c26581b680af) (w 0x2f44db818f03a2 0xcc419a846f01ca 0x95a02fc3330c0a 0x12e19983310096)) (q (w 0x78437f80ed00bd 0xe8c02581e30dce 0xf5c09b83a50b72 0x974238846f008e) (w 0xd4421a83790866 0x149c02b804f047a 0x12e0f184e9038e 0x1b9c025813b0b29))))) (q (q (q (q (w 0x3c11e800d03c6 0x1e0a025c3330c0a 0x16142ec85f5006a 0x181201ac1e30dce) (w 0x712027c333035a 0x166c2c681db00de 0x784366804f0b06 0x12c3028009006a)) (q (w 0xd6198800d0666 0x87409780470c1d 0xde41aa825d006a 0xd60078351086a) (w 0x23a00ac01504f5 0xcd405e80150212 0x3c0068355069a 0x2c1a884330826))) (q (q (w 0x84c306400b806a 0x11bc30786150746 0x10d41bc825d08e2 0x2c05b83bd06a2) (w 0x184a005c009001e 0x1a40da87770556 0x75c0ff86d705b2 0x6e40d782250442)) (q (w 0x97430281e309d2 0x2540dc82d90346 0x78c36b86e709d2 0x181400581af03ae) (w 0x180c149825d0666 0xac2dc400d866a 0x15a4306800f81e6 0x8f43088157003e)))) (q (q (q (w 0x7a00ac0090c2a 0xa4a015c00d0ed2 0x18ba00ac02b002a 0x18a42b688ad001e) (w 0x8f400f825d002a 0x3401283330662 0xe8c08682fa801b 0x9dc004847108de)) (q (w 0xccc1988029001a 0x11c434c823d04ba 0x2e00682770016 0x1842006c4410c21) (w 0xff4308400f82e6 0x7e2018610802b 0x1842014c43f0c21 0x1da4308402b886e))) (q (q (w 0x11e1f78864806b 0x1842025c3ef00cd 0xc4308404f832a 0x15e26786108063) (w 0x184200cc0190c21 0x86c30440038006 0xae015886280bf 0xe8402a843d0775)) (q (w 0x113410d4055821a 0x18e1d3829880c3 0x1cac07c80bb0099 0x19e1e3875480cb) (w 0xcf2017c02f127d 0x130c07d40698006 0x1ae05b80cb034a 0x78c37389b90c09))))))) (q (q (q (q (q (q (w 0x1ae000806b0006 0x1ac30380f30035 0x7c402e406b8002 0x204c11e860f0c2a) (w 0x11bc03580090596 0x17630380b708e2 0x17430281ad0b0d 0xdc00c405d8006)) (q (w 0x9840c280dc8033 0x72c0aa853b052e 0x144c0f44017802e 0x3cc033406b91d2) (w 0x107408a80b480e3 0x96c0bb8603003e 0x1834303812b0176 0x18543aa837701f6))) (q (q (w 0x11bc2368029001a 0x9a00fc8630056 0xfc30282a5066e 0x75c241819f005a) (w 0x2fc2ed816b05ee 0x3f2013c3cf06ee 0x9e0c9802700ce 0x10e430382310c29)) (q (w 0x3f41e384c7088a 0x170c00289130be2 0x3d2013c5db004e 0x7c48980fd009e) (w 0x244c180401f804e 0x239403882dc804f 0x162015c1f3087a 0xfe07983c70142)))) (q (q (q (w 0xb04027c2550c05 0x86a02cc3a507c2 0x1cfc1f582ef04ba 0x4ac090860900b2) (w 0x4641b683770012 0xf3c306843d0d32 0x2e4015803f01f2 0x1b2c00f80bb004e)) (q (w 0x19e00f8967037e 0xabc2f8873d002d 0xce430280210c06 0x1a6402483d3066e) (w 0x182430983cf06c6 0x19c03b80178162 0x2ec07c85c312ce 0x9c05c802b007e))) (q (q (w 0x1640254067803e 0xdb41bb86990256 0x3c00b8607079e 0xfc30680f900ce) (w 0x2e405d81f30056 0x5e00f80270b86 0x2dc069839106e5 0xae1e783c101f2)) (q (w 0xdb41bb80ed0dd5 0x9c00f803f8eaa 0xf1c015404b802e 0x592015c0270096) (w 0x42402d82c305de 0x3e439584fd046a 0xf341e781e30c06 0x1c401f860d10f6))))) (q (q (q (q (w 0xac4728053009a 0x7c21e80270c0e 0x98c020402b802e 0xf341e086030c1e) (w 0xfc304843d08e2 0x7c00b802b0162 0xa2c00f4017804e 0x2d412c873c8057)) (q (w 0x120c3ed897d0c1e 0x2fc0e381d70a4e 0x180c30680b906f2 0xdb41bb86050c12) (w 0xce4038803f0eaa 0x7c01583370662 0x5c30a80270b86 0xa9c34686048057))) (q (q (w 0x1024064812d0a86 0x13a020c6130e7a 0xe9c10982c104ba 0x15c1828041016a) (w 0x2e4306860905ea 0xdc00784bc8083 0xa94016819e801f 0xab4302848307e6)) (q (w 0x3c0ab877503ae 0x10412d8603046a 0xde405f812b0242 0x1d541b683770c1a) (w 0x170c00f8071007e 0x181c30482f5004e 0x10600b86150056 0xfa025c3350135)))) (q (q (q (w 0xb1c022400f801e 0xccc01fc2a50542 0x12c30181570c0a 0x1d541bb860d0256) (w 0x181c00b861500e2 0x7c013800f0056 0x2a4011400f8082 0x25448085690066)) (q (w 0x181c12e8267003a 0x84c02d86cb0dce 0x6fc03281e30582 0x18341d386030b86) (w 0xb04303401d8c2a 0x7425e81cf05da 0xe9c069837306f2 0x1fcc30780b70216))) (q (q (w 0xf04301860d01f2 0x11b41e683c7079e 0x5c30a800f08e2 0x12ba007c01f004e) (w 0x31c0cf802d054a 0x5e0eb848308e2 0x183430181150c1d 0x16e407983d1078a)) (q (w 0x11c41768607002e 0x8439e401d88da 0xb0c29e80310852 0x183c43d81c706f6) (w 0x724079804907a2 0x11c41768015080e 0x7430a80530c26 0x11b425e8167039e)))))) (q (q (q (q (q (w 0x3c30580350b86 0x7400b85b8803b 0xd425e85c302ce 0x76236800f0c16) (w 0x16e4007807b0c15 0xefc021860e803f 0x170c05b80068047 0x3e2003c00f003e)) (q (w 0x142f880070046 0x7a4369801f0b86 0xeac30440078b72 0xb9400fc0b105de) (w 0x1afc30a82350c0e 0xd840f18063055a 0xf1430686030c1e 0x7400380f307a2))) (q (q (w 0x11b4238800f0c16 0x119c00f8606800f 0x140c1568615046a 0x182c0e3836100c6) (w 0xf44301846d001e 0xf1443d860f0c1a 0x1c1e580fb0212 0x39c16d8608803b)) (q (w 0x704029846703b2 0x75410884890c2a 0x9423684bd02ce 0x21ec084801d10c6) (w 0x11b41e583c501f6 0x181a00ec0070bb6 0x182405882db0026 0x1854029846700a2)))) (q (q (q (w 0x140b385f10422 0x4e2ed8863097a 0x263c2e1816b002d 0x2dc08480d50026) (w 0x3d4438839f0176 0x176c00e85b901fa 0x182c238846d000e 0x1ec2e14007801e)) (q (w 0x16e4007860b0027 0x20408181a8802f 0x4d4307856904ea 0x47c08d80bf026e) (w 0x16e412381e90da6 0x1c1a00ec0050be2 0xba00fc2230562 0x9bc106803b00da))) (q (q (w 0x7c30283370c0e 0x630480010b0e 0xb42b4815d0dc1 0x1b4c0d180f11352) (w 0x88c30688a309ea 0x55c14081e303d2 0x2c30a86070c0a 0x400483310666)) (q (w 0x7430180050be2 0x182c2dc8245002e 0x1c2398007001e 0x183409886068003) (w 0x15a2004c4470892 0x4dc09a860f057a 0x170c09780050be2 0x11a002c07b0236))))) (q (q (q (q (w 0x181c03d85c30022 0x242ed80fd088a 0x1b4c28f80050c06 0x1540f181e90dce) (w 0x3c30585b90002 0xa401b80fc8003 0x91401a8012800b 0x182c0008007000a)) (q (w 0xfa000c5b9001e 0x8400c40058006 0x3b405e805d0616 0x7b2001c00308de) (w 0x62c00185db00de 0x12f400a860702ce 0xe000846f0672 0xb9406c82ef00bd))) (q (q (w 0xc1898607127a 0xc4c30340098bb6 0x262ed8009001a 0x1b9c06b89b902a5) (w 0x24005c03503c6 0x1c001808104ba 0x6a44dc40038c06 0x35c01682a50c0a)) (q (w 0xce4004c1e30dce 0x4301812b0023 0x18243f780608027 0xb6416b87510476) (w 0xa6403182ad0c1e 0x18341dd809706c2 0xc4c2ed80f301da 0x78437380130c0e)))) (q (q (q (w 0xc003861503c6 0x180c091800f0c16 0xb641fc40138002 0x16c0fc82ad03a2) (w 0x183404b85a306c2 0x14dc079843d0112 0x78c0eb85db0dce 0x182c00186070626)) (q (w 0x440098001001e 0xe00086030256 0xf401c806d08fd 0x35c04b82f30552) (w 0x78c373821b041e 0x97430486070c0a 0x95419a83390676 0x430180030136))) (q (q (w 0x1600286048007 0xb8c25e83a50531 0xbac0e681cf0892 0x1d2008c44905ca) (w 0xfaa009c2e5061a 0x15a4050815111ea 0x97413182650c1e 0x4c19b86050482)) (q (w 0x4003800f0c16 0x4e12786090006 0x115c2f881d30145 0x560e38549033a) (w 0xbac00bc05b012d 0x542d1401985de 0xfac1d28019109e 0x994307856902a2)))))))) (q (q (q (q (w 0x1814120825d04c6 0x78c27486e7066e 0xbb200ac1c70a92 0x185400a8017802e) (w 0x78c37384e90026 0x42ed860b0006 0x93c304800f000e 0x1ac05f80088027)) (q (w 0x18c30783e906f2 0x10ec30687330c2a 0x11bc0068055088a 0x3c30580070026) (w 0xfac0a885688013 0x1814120825d04ca 0x1cc480400d92c2 0x183a009c44905da))) (q (q (w 0x18141208263001a 0x182c1dd8013066e 0x3619f844901e6 0xa8c302827d0551) (w 0x6f4016825f054e 0xc342d180d7032e 0x3b4006801105de 0x13a437380f30c1a)) (q (w 0x400481e30d7e 0x3c3058003000e 0x18241988016800f 0x11240f186e7000e) (w 0x88c26e40078012 0xd84034800a8013 0x8d419f8247055a 0x1834001800f0c16)))) (q (q (w 0x1c303800101e6 0x2c44185da8017 0x12005c0070c0e 0x8d40988009006a) (w 0x147c30380f30c1a 0x1c005860903d2 0x3c30580030002 0x386070036)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h15 h16 h31 h55 h59 h61 h64 h67 h69 h73 h85 h92 h95 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951295 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1541,(R (R Z2961 u105 105) u123 123),Z4078⟩,⟨(R Z694 u16 16),Z2076,Z3328,(R Z694 u16 16)⟩,⟨(R u18 Z1089 18),Z2342,Z3756,(R u18 Z1089 18)⟩,⟨(R u18 Z1299 18),(R Z2670 u50 50),Z3923,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1751,Z3086,Z4110⟩,⟨Z816,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3465,Z816⟩,⟨(R u85 Z1156 85),(R u63 Z2390 63),Z3810,(R u85 Z1156 85)⟩,⟨Z1381,(R u85 Z2735 85),Z3946,Z1381⟩⟩,⟨⟨Z536,(R u34 Z1916 34),(R u127 Z3162 127),Z4130⟩,⟨Z922,Z2243,Z3589,Z922⟩,⟨Z1199,(R Z2456 u64 64),Z3860,Z1199⟩,⟨(R (R (R Z1469 u21 21) u31 31) u61 61),(R u127 Z2837 127),Z4035,(R (R (R Z1469 u21 21) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z621 15),Z2016,(R Z3224 u128 128),Z4160⟩,⟨(R u82 Z997 82),(R Z2302 u61 61),Z3651,(R u82 Z997 82)⟩,⟨Z1231,Z2499,Z3895,Z1231⟩,⟨Z1513,Z2897,Z4055,Z1513⟩⟩⟩,⟨⟨⟨Z184,Z1552,Z2966,(R u97 Z4086 97)⟩,⟨Z719,(R u34 Z2119 34),Z3339,Z719⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2358,Z3762,(R u85 (R u82 Z1107 82) 85)⟩,⟨(R u82 Z1322 82),Z2682,Z3928,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R u34 Z1800 34),(R (R Z3093 u59 59) u64 64),Z4114⟩,⟨Z821,Z2224,Z3493,Z821⟩,⟨Z1162,(R u63 (R u15 Z2398 15) 63),Z3827,Z1162⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2762,Z3951,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1969,(R u127 Z3166 127),Z4136⟩,⟨Z936,Z2259,Z3602,Z936⟩,⟨Z1212,(R (R Z2460 u16 16) u64 64),Z3873,Z1212⟩,⟨(R u85 Z1478 85),(R u127 Z2846 127),Z4040,(R u85 Z1478 85)⟩⟩,⟨⟨(R u15 Z631 15),Z2025,(R Z3229 u128 128),Z4164⟩,⟨(R u82 Z1012 82),(R Z2325 u105 105),Z3686,(R u82 Z1012 82)⟩,⟨Z1236,(R (R Z2620 u55 55) u59 59),(R u97 Z3905 97),Z1236⟩,⟨Z1527,(R Z2907 u128 128),Z4061,Z1527⟩⟩⟩,⟨⟨⟨Z249,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2992,(R u97 Z4098 97)⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z2170,Z3399,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R u82 Z1115 82),(R (R Z2376 u102 102) u106 106),Z3787,(R u82 Z1115 82)⟩,⟨(R Z1337 u92 92),(R (R Z2699 u100 100) u114 114),Z3934,(R Z1337 u92 92)⟩⟩,⟨⟨(R u15 Z517 15),Z1854,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4120⟩,⟨(R Z827 u79 79),Z2230,Z3538,(R Z827 u79 79)⟩,⟨Z1184,(R u127 Z2411 127),Z3831,Z1184⟩,⟨Z1401,Z2781,Z3957,Z1401⟩⟩,⟨⟨Z604,(R (R Z1984 u7 7) u55 55),(R (R Z3198 u61 61) u64 64),Z4140⟩,⟨Z961,(R (R Z2275 u100 100) u106 106),Z3617,Z961⟩,⟨Z1218,Z2466,Z3879,Z1218⟩,⟨(R Z1496 u95 95),(R u127 Z2852 127),Z4046,(R Z1496 u95 95)⟩⟩,⟨⟨Z643,Z2031,(R u127 Z3260 127),Z643⟩,⟨(R u85 Z1058 85),Z2330,Z3718,(R u85 Z1058 85)⟩,⟨Z1265,(R (R Z2643 u99 99) u113 113),Z3909,Z1265⟩,⟨Z1532,Z2922,(R u97 Z4066 97),Z1532⟩⟩⟩,⟨⟨⟨Z336,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3015 u106 106) u114 114),Z4104⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R Z2193 u59 59),Z3460,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31)⟩,⟨Z1129,(R (R Z2381 u102 102) u106 106),Z3800,Z1129⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2722 u21 21) u55 55) u61 61),Z3938,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z525 15),Z1868,(R u127 Z3152 127),Z4124⟩,⟨(R u82 Z907 82),Z2239,Z3572,(R u82 Z907 82)⟩,⟨Z1192,(R u127 Z2422 127),Z3848,Z1192⟩,⟨Z1412,(R (R Z2802 u102 102) u114 114),(R u97 Z4021 97),Z1412⟩⟩,⟨⟨(R Z617 u92 92),(R Z2008 u101 101),Z3210,Z4156⟩,⟨(R u18 Z974 18),Z2294,Z3632,(R u18 Z974 18)⟩,⟨Z1225,Z2474,Z3883,Z1225⟩,⟨Z1503,(R (R Z2881 u55 55) u64 64),Z4050,Z1503⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R Z2059 u100 100) u102 102),Z3319,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2335,Z3733,(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2647,Z3915,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1536,(R (R Z2938 u59 59) u61 61),Z4073,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1542,(R (R (R Z2962 u105 105) u113 113) u123 123),(R u97 Z4080 97)⟩,⟨Z700,Z2077,Z3333,Z700⟩,⟨(R u18 Z1093 18),Z2343,Z3758,(R u18 Z1093 18)⟩,⟨(R u18 Z1303 18),(R Z2673 u50 50),Z3924,(R u18 Z1303 18)⟩⟩,⟨⟨Z403,Z1763,Z3087,Z4111⟩,⟨Z817,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3467,Z817⟩,⟨(R u85 Z1158 85),(R u63 (R u15 Z2392 15) 63),Z3816,(R u85 Z1158 85)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z2747 u101 101) u113 113),(R u97 Z3948 97),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨Z548,(R u34 Z1917 34),(R u127 Z3163 127),Z4131⟩,⟨Z924,Z2247,Z3591,Z924⟩,⟨Z1200,(R Z2457 u16 16),Z3861,Z1200⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z2840 127),(R u97 Z4037 97),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z622 15),Z2019,(R Z3225 u128 128),Z4161⟩,⟨(R u82 Z999 82),Z2306,Z3661,(R u82 Z999 82)⟩,⟨Z1232,Z2594,Z3896,Z1232⟩,⟨Z1515,Z2898,Z4056,Z1515⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1606,Z2978,(R u97 Z4092 97)⟩,⟨Z720,(R u34 Z2128 34),Z3341,Z720⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2359,Z3763,(R u85 (R u82 Z1108 82) 85)⟩,⟨(R u82 Z1323 82),Z2691,Z3929,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R u34 Z1801 34),(R (R Z3094 u59 59) u64 64),Z4115⟩,⟨Z822,Z2226,Z3495,Z822⟩,⟨(R u85 Z1167 85),(R u63 Z2399 63),Z3828,(R u85 Z1167 85)⟩,⟨Z1395,Z2767,Z3952,Z1395⟩⟩,⟨⟨Z565,(R Z1979 u55 55),Z3177,Z4137⟩,⟨Z948,Z2268,Z3613,Z948⟩,⟨Z1213,Z2462,Z3874,Z1213⟩,⟨Z1480,(R u127 Z2847 127),Z4041,Z1480⟩⟩,⟨⟨(R u15 Z632 15),Z2026,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4165⟩,⟨(R Z1021 u92 92),(R (R Z2327 u101 101) u105 105),Z3688,(R Z1021 u92 92)⟩,⟨Z1248,Z2627,Z3906,Z1248⟩,⟨Z1528,(R Z2909 u128 128),Z4062,Z1528⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2995,(R u97 Z4100 97)⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),Z2174,Z3424,(R (R u15 (R Z746 u7 7) 15) u16 16)⟩,⟨(R u82 Z1119 82),(R (R Z2377 u102 102) u106 106),Z3789,(R u82 Z1119 82)⟩,⟨Z1341,Z2700,Z3935,Z1341⟩⟩,⟨⟨(R u15 Z518 15),Z1855,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4121⟩,⟨(R Z828 u79 79),Z2233,Z3540,(R Z828 u79 79)⟩,⟨Z1187,(R u127 Z2414 127),Z3832,Z1187⟩,⟨Z1404,Z2783,Z3958,Z1404⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z2005 u99 99) u101 101),(R (R Z3199 u61 61) u64 64),Z4153⟩,⟨(R (R Z964 u67 67) u81 81),Z2276,Z3618,(R (R Z964 u67 67) u81 81)⟩,⟨Z1222,Z2468,Z3880,Z1222⟩,⟨Z1500,Z2859,Z4047,Z1500⟩⟩,⟨⟨Z654,Z2045,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z654⟩,⟨(R u85 Z1064 85),Z2331,Z3719,(R u85 Z1064 85)⟩,⟨Z1268,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3912,Z1268⟩,⟨Z1533,Z2932,Z4067,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R (R Z1656 u95 95) u128 128),(R (R Z3016 u106 106) u114 114),Z4105⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),(R Z2195 u59 59),Z3462,(R (R u15 (R Z750 u7 7) 15) u31 31)⟩,⟨(R (R (R (R Z1153 u7 7) u21 21) u31 31) u55 55),Z2382,Z3801,(R (R (R (R Z1153 u7 7) u21 21) u31 31) u55 55)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2724 u21 21) u55 55) u61 61),Z3939,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z529 15),Z1872,(R u127 Z3153 127),Z4127⟩,⟨(R u82 Z910 82),Z2240,Z3575,(R u82 Z910 82)⟩,⟨Z1196,(R u127 Z2425 127),Z3854,Z1196⟩,⟨Z1413,(R (R Z2804 u102 102) u114 114),Z4025,Z1413⟩⟩,⟨⟨Z618,(R (R Z2010 u99 99) u101 101),Z3220,Z4157⟩,⟨(R u18 Z981 18),(R Z2297 u61 61),Z3633,(R u18 Z981 18)⟩,⟨Z1226,(R Z2482 u128 128),Z3884,Z1226⟩,⟨Z1504,(R (R Z2883 u55 55) u64 64),(R u97 Z4052 97),Z1504⟩⟩,⟨⟨Z671,(R (R Z2060 u100 100) u102 102),Z3321,Z671⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2337,Z3735,(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2652,Z3916,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1538,Z2945,Z4074,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1548,(R (R (R Z2964 u105 105) u113 113) u123 123),(R u97 Z4082 97)⟩,⟨Z701,Z2080,Z3335,Z701⟩,⟨(R u18 Z1094 18),Z2345,Z3759,(R u18 Z1094 18)⟩,⟨(R u18 Z1306 18),Z2678,Z3925,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1764,Z3091,Z4112⟩,⟨Z819,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3488,Z819⟩,⟨(R u85 Z1159 85),(R u63 Z2394 63),Z3823,(R u85 Z1159 85)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2753,Z3949,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u34 Z1923 34),(R u127 Z3164 127),Z4132⟩,⟨Z934,Z2255,Z3595,Z934⟩,⟨Z1201,(R (R Z2458 u16 16) u64 64),Z3866,Z1201⟩,⟨(R (R (R Z1471 u21 21) u31 31) u61 61),(R u127 Z2841 127),Z4038,(R (R (R Z1471 u21 21) u31 31) u61 61)⟩⟩,⟨⟨Z628,Z2020,(R Z3226 u128 128),Z4162⟩,⟨(R u82 Z1000 82),(R (R Z2323 u101 101) u105 105),Z3680,(R u82 Z1000 82)⟩,⟨Z1233,(R (R Z2615 u55 55) u59 59),Z3901,Z1233⟩,⟨Z1516,Z2904,Z4059,Z1516⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1617,(R Z2989 u50 50),(R u97 Z4094 97)⟩,⟨Z722,(R u34 Z2131 34),Z3395,Z722⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2365,Z3764,(R u85 (R u82 Z1109 82) 85)⟩,⟨(R u82 Z1331 82),(R (R Z2696 u100 100) u114 114),Z3930,(R u82 Z1331 82)⟩⟩,⟨⟨Z512,(R u34 Z1810 34),(R (R Z3096 u59 59) u64 64),Z4118⟩,⟨Z823,Z2228,Z3496,Z823⟩,⟨(R Z1180 u95 95),(R u63 (R u15 Z2401 15) 63),Z3829,(R Z1180 u95 95)⟩,⟨Z1399,Z2768,Z3955,Z1399⟩⟩,⟨⟨Z592,(R (R Z1982 u7 7) u55 55),Z3194,Z4138⟩,⟨Z950,(R (R Z2271 u100 100) u106 106),Z3614,Z950⟩,⟨Z1216,Z2463,Z3875,Z1216⟩,⟨(R u85 Z1481 85),(R u127 Z2849 127),Z4044,(R u85 Z1481 85)⟩⟩,⟨⟨(R u15 Z633 15),Z2028,(R u127 Z3254 127),Z4166⟩,⟨(R u85 Z1051 85),(R (R Z2328 u101 101) u105 105),Z3697,(R u85 Z1051 85)⟩,⟨Z1254,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3907,Z1254⟩,⟨Z1529,(R Z2910 u128 128),Z4063,Z1529⟩⟩⟩,⟨⟨⟨Z287,Z1646,Z2998,(R u97 Z4102 97)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2179,Z3445,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u82 Z1120 82),(R Z2378 u106 106),Z3793,(R u82 Z1120 82)⟩,⟨Z1344,Z2706,Z3936,Z1344⟩⟩,⟨⟨(R u15 Z519 15),Z1866,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4122⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2235,Z3542,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1190,(R u127 Z2416 127),Z3835,Z1190⟩,⟨Z1407,Z2788,Z3959,Z1407⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z2006 u99 99) u101 101),(R (R Z3200 u61 61) u64 64),Z4154⟩,⟨(R (R Z966 u67 67) u81 81),Z2283,Z3619,(R (R Z966 u67 67) u81 81)⟩,⟨Z1223,Z2470,Z3881,Z1223⟩,⟨Z1501,Z2878,Z4048,Z1501⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z2047,Z3317,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2332,Z3722,(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨Z1274,(R (R Z2645 u99 99) u123 123),Z3913,Z1274⟩,⟨Z1534,(R (R Z2933 u59 59) u61 61),Z4069,Z1534⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3017 u106 106) u114 114),Z4108⟩,⟨Z814,(R Z2196 u59 59),Z3463,Z814⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u63 Z2385 63),Z3803,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2726 u21 21) u55 55) u61 61),Z3944,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z530 15),(R Z1875 u33 33),(R u127 Z3154 127),Z4128⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2241,Z3578,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1197,(R Z2430 u79 79),Z3858,Z1197⟩,⟨Z1415,(R (R Z2805 u102 102) u114 114),Z4033,Z1415⟩⟩,⟨⟨(R u15 Z619 15),Z2011,Z3221,Z4158⟩,⟨(R u18 Z983 18),(R Z2299 u61 61),Z3639,(R u18 Z983 18)⟩,⟨Z1227,(R Z2484 u128 128),Z3885,Z1227⟩,⟨Z1510,(R (R Z2884 u55 55) u64 64),Z4053,Z1510⟩⟩,⟨⟨Z679,Z2065,Z3325,Z679⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2339,Z3739,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1288,Z2664,Z3917,Z1288⟩,⟨Z1539,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4075,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1551,Z2965,(R u97 Z4084 97)⟩,⟨Z713,(R Z2088 u33 33),Z3337,Z713⟩,⟨(R u85 (R u82 Z1103 82) 85),Z2348,Z3760,(R u85 (R u82 Z1103 82) 85)⟩,⟨(R u82 Z1319 82),Z2680,(R u97 Z3927 97),(R u82 Z1319 82)⟩⟩,⟨⟨Z459,(R Z1770 u33 33),(R (R Z3092 u59 59) u64 64),Z4113⟩,⟨Z820,Z2223,Z3489,Z820⟩,⟨Z1161,(R u63 Z2396 63),Z3826,Z1161⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2755,Z3950,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1958,(R u127 Z3165 127),Z4135⟩,⟨Z935,Z2256,Z3596,Z935⟩,⟨Z1210,(R (R Z2459 u16 16) u64 64),Z3868,Z1210⟩,⟨(R (R (R Z1473 u21 21) u31 31) u61 61),(R u127 Z2843 127),Z4039,(R (R (R Z1473 u21 21) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z630 15),Z2021,(R Z3227 u128 128),Z4163⟩,⟨(R u82 Z1009 82),(R (R Z2324 u101 101) u105 105),Z3684,(R u82 Z1009 82)⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z3902,Z1235⟩,⟨Z1525,(R Z2906 u128 128),Z4060,Z1525⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2990 u50 50),(R u97 Z4096 97)⟩,⟨Z723,(R u34 Z2134 34),Z3397,Z723⟩,⟨(R u82 Z1113 82),Z2371,Z3784,(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R (R Z2697 u100 100) u114 114),Z3931,(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z513 15),(R u34 Z1814 34),Z3111,Z4119⟩,⟨(R Z825 u79 79),Z2229,Z3536,(R Z825 u79 79)⟩,⟨Z1182,(R u63 (R u15 Z2402 15) 63),Z3830,Z1182⟩,⟨Z1400,(R Z2776 u50 50),Z3956,Z1400⟩⟩,⟨⟨Z598,(R (R Z1983 u7 7) u55 55),Z3196,Z4139⟩,⟨Z952,(R (R Z2273 u100 100) u106 106),Z3616,Z952⟩,⟨Z1217,Z2465,Z3876,Z1217⟩,⟨(R u85 Z1490 85),(R u127 Z2850 127),Z4045,(R u85 Z1490 85)⟩⟩,⟨⟨(R u15 Z634 15),Z2029,(R u127 Z3255 127),Z4167⟩,⟨(R u85 Z1053 85),Z2329,Z3716,(R u85 Z1053 85)⟩,⟨Z1262,(R (R Z2642 u113 113) u123 123),Z3908,Z1262⟩,⟨Z1530,Z2912,Z4064,Z1530⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3004,Z4103⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R Z2191 u59 59),Z3452,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31)⟩,⟨(R u82 Z1121 82),(R (R Z2380 u102 102) u106 106),Z3794,(R u82 Z1121 82)⟩,⟨Z1349,(R (R Z2721 u55 55) u61 61),Z3937,Z1349⟩⟩,⟨⟨(R u15 Z524 15),Z1867,(R u127 Z3151 127),Z4123⟩,⟨(R u82 Z906 82),Z2236,Z3543,(R u82 Z906 82)⟩,⟨Z1191,(R u127 Z2420 127),Z3837,Z1191⟩,⟨Z1410,Z2794,Z3960,Z1410⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z2007 u99 99) u101 101),(R (R Z3201 u61 61) u64 64),Z4155⟩,⟨Z970,Z2285,Z3620,Z970⟩,⟨Z1224,Z2472,Z3882,Z1224⟩,⟨Z1502,(R (R Z2880 u55 55) u64 64),Z4049,Z1502⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z2057,Z3318,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z2333,Z3726,(R u85 (R Z1071 u81 81) 85)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3914,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1535,(R (R Z2934 u59 59) u61 61),Z4070,Z1535⟩⟩⟩,⟨⟨⟨(R (R Z377 u7 7) u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3071,Z4109⟩,⟨Z815,Z2203,Z3464,Z815⟩,⟨(R (R (R (R Z1155 u7 7) u21 21) u31 31) u55 55),(R u63 Z2388 63),Z3806,(R (R (R (R Z1155 u7 7) u21 21) u31 31) u55 55)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u85 Z2730 85),Z3945,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z1910 34),(R u127 Z3161 127),Z4129⟩,⟨Z917,Z2242,Z3582,Z917⟩,⟨Z1198,Z2435,Z3859,Z1198⟩,⟨Z1447,(R u127 Z2834 127),Z4034,Z1447⟩⟩,⟨⟨(R u15 Z620 15),Z2013,Z3222,Z4159⟩,⟨(R u18 Z984 18),(R Z2300 u61 61),Z3641,(R u18 Z984 18)⟩,⟨Z1228,(R Z2486 u128 128),Z3886,Z1228⟩,⟨Z1512,Z2892,Z4054,Z1512⟩⟩,⟨⟨Z681,Z2067,Z3327,Z681⟩,⟨(R u18 Z1087 18),Z2341,Z3741,(R u18 Z1087 18)⟩,⟨(R u18 Z1290 18),Z2665,Z3918,(R u18 Z1290 18)⟩,⟨Z1540,(R (R Z2960 u113 113) u123 123),Z4077,Z1540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
