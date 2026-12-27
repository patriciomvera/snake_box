import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874371) (lf 90119) (lf 90119)) (lf 1089973376486105250) (lf 12617996333166656897094) (lf 3162411)) (node (lf 13892706439) (lf 102816283967642) (lf 121510733389981) (lf 3318163)) (node (lf 120409073885339) (lf 113812943986823) (lf 130307900334283) (lf 10201727000)) (node (lf 96218610196615) (lf 12322848423588720623630) (lf 1693419988130267192) (lf 14362632278))) (node (node (node (lf 10134610055) (lf 133054732320846) (lf 10134610055) (lf 10134610055)) (lf 1499191) (lf 5973401673) (lf 3522875)) (node (lf 15944596496403) (lf 139100905906333) (lf 1585318751787155488) (lf 3506535)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 130307900154029) (lf 16241524850)) (node (lf 15637881001) (lf 5436465225) (lf 1711436585126035516) (lf 12215238710))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 100617260679318) (lf 136903761928345) (lf 3162439)) (node (lf 118207768879239) (lf 811075) (lf 1908965) (lf 3482023)) (node (lf 270365) (lf 120410416455883) (lf 1666395641519685682) (lf 133051108442136)) (node (lf 8633913991695816810658) (lf 102157552558725185994768402) (lf 3227907) (lf 13087719478))) (node (node (node (lf 918828891648401546) (lf 133056611369066) (lf 918828891648401546) (lf 918828891648401546)) (lf 833265998702641304) (lf 120410617757850) (lf 3342675)) (node (lf 6789122479188201341064) (lf 1876173) (lf 1908841) (lf 3187075)) (node (lf 160535408967714) (lf 5436448781) (lf 68727597867061) (lf 128653330300956)) (node (lf 96218677297294) (lf 5973385237) (lf 3522841) (lf 12483076154)))) (node (node (node (node (lf 1597575) (lf 16241279043) (lf 1597575) (lf 1597575)) (lf 7852171315) (lf 12617996332616565440534) (lf 3326251)) (node (lf 720655664502898824) (lf 8389107771) (lf 778331) (lf 3473761)) (node (lf 120409073868939) (lf 118211393151111) (lf 129758144512202) (lf 1425552)) (node (lf 127004935774343) (lf 114912858300559) (lf 16712114361) (lf 1335397))) (node (node (node (lf 13355901063) (lf 14362124374) (lf 13355901063) (lf 13355901063)) (lf 34638307581975) (lf 8120901717) (lf 3408193)) (node (lf 116560313385109) (lf 4228341815) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 10805797007) (lf 15638077641) (lf 7315726417) (lf 10939990040)) (node (lf 1342104577679573002) (lf 114912858316945) (lf 16980484317) (lf 13825851470))) (node (node (node (lf 11476770955) (lf 15704342629) (lf 11476770955) (lf 11476770955)) (lf 8120639543) (lf 51133398278219) (lf 3162443)) (node (lf 14429905047) (lf 1859779) (lf 57731273482311) (lf 3424627)) (node (lf 10805780625) (lf 120410282221707) (lf 134706483585203) (lf 10940022812)) (node (lf 12684992683) (lf 133605361361107) (lf 3318163) (lf 12214640694))) (node (node (node (lf 96216999387275) (lf 138554706460786) (lf 96216999387275) (lf 96216999387275)) (lf 32439015923739) (lf 8389369947) (lf 3473751)) (node (lf 7969822190145161576584) (lf 47834058006599) (lf 13282196222757368004680) (lf 3416479)) (node (lf 1417385) (lf 14832738507) (lf 139104933028083) (lf 1425443)) (node (lf 32439284424723) (lf 16443416787) (lf 3490077) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 12416622771) (lf 118211661586583) (lf 3424567)) (node (lf 936836693155233928) (lf 8389107741) (lf 6376087631) (lf 3162467)) (node (lf 33537319477261) (lf 8486430125394151096454) (lf 129207784521898) (lf 1597584)) (node (lf 127005875298439) (lf 936862535504150670) (lf 1121530463204868280) (lf 15704342563))) (node (node (node (lf 92919001325703) (lf 133055269191766) (lf 92919001325703) (lf 92919001325703)) (lf 11437260579116744491030) (lf 8120901657) (lf 3522881)) (node (lf 47830433718279) (lf 4094107681) (lf 8929260084949279064226) (lf 3539307)) (node (lf 87971266216078) (lf 8560262142083443769480) (lf 202317388120144) (lf 10201096216)) (node (lf 129204361732267) (lf 1728595) (lf 778303) (lf 1876142))) (node (node (node (lf 13624270987) (lf 16643981413) (lf 13624270987) (lf 13624270987)) (lf 8120639513) (lf 12765570287955624935450) (lf 3375437)) (node (lf 48929945346069) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3342709)) (node (lf 319523) (lf 129207314768011) (lf 134156727763122) (lf 10469531676)) (node (lf 15906218125) (lf 1089990970819895490) (lf 3449251) (lf 133053121708086))) (node (node (lf 113809185431687) (lf 11584834533905444192282) (lf 6241820701) (lf 3359067)) (node (lf 50031738707987) (lf 56630687948871) (lf 1117020815994978472) (lf 3539325)) (node (lf 1876141) (lf 15906611405) (lf 139104664576181) (lf 12482723875)) (node (lf 92484965266054652776169490) (lf 14564368533) (lf 3227941) (lf 13826023502)))) (node (node (node (node (lf 2617434119) (lf 13825253454) (lf 2617434119) (lf 2617434119)) (lf 12685090997) (lf 118761685827734) (lf 3391803)) (node (lf 5570224147) (lf 103916399599773) (lf 5973352481) (lf 3359079)) (node (lf 103914386186389) (lf 7047028807) (lf 8389501005) (lf 1179749)) (node (lf 12416524455) (lf 1712209) (lf 68726792364093) (lf 16643981347))) (node (node (node (lf 1138699) (lf 15369715802) (lf 1138699) (lf 1138699)) (lf 100617327796375) (lf 136903762043081) (lf 3227973)) (node (lf 10268893319) (lf 1597507) (lf 860261) (lf 3375473)) (node (lf 10335993998) (lf 50033081278475) (lf 64329148424243) (lf 119856968712216)) (node (lf 129205167055019) (lf 63228026216531) (lf 3162371) (lf 16644423800))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 136901614297257) (lf 120960977617098) (lf 3457359)) (node (lf 101715631349911) (lf 1679561) (lf 127558852821190) (lf 3424633)) (node (lf 1368227) (lf 1679437) (lf 66528306159701) (lf 119857237147676)) (node (lf 11745444006) (lf 6241820755) (lf 3383707) (lf 13087752250))) (node (node (lf 11745222795) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3490139)) (node (lf 12550643867) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 3441023)) (node (lf 56628540137479) (lf 1695823) (lf 2039929) (lf 1597603)) (node (lf 133603213615283) (lf 9003002018649834406036) (lf 3162407) (lf 14631329882))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436636262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482805) (lf 103366625961301253300994070) (lf 3195179)) (node (lf 113811198697607) (lf 1548349) (lf 139103053766813) (lf 3375457)) (node (lf 12550627467) (lf 127008023060679) (lf 130307900334251) (lf 10470162460)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 1693419988130136120) (lf 14630469667))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 31339772796967) (lf 8120901719) (lf 3277117)) (node (lf 29139004497941) (lf 1135011022027194524) (lf 1859683) (lf 3309929)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 1135037413930598604) (lf 16644178040)) (node (lf 15637749897) (lf 663631) (lf 16980549869) (lf 12483674170))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 1515577) (lf 1117012018962432152) (lf 3211591)) (node (lf 118209782161559) (lf 1630403) (lf 1941733) (lf 3506545)) (node (lf 270361) (lf 129206509478091) (lf 1666395090623021106) (lf 136349643374616)) (node (lf 8633859947400709554314) (lf 102158438020455122562727954) (lf 3260675) (lf 113261912113206))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 1116994424494424216) (lf 1810525) (lf 3359063)) (node (lf 7969714099905612644488) (lf 1876181) (lf 8121032807) (lf 3219847)) (node (lf 1384611) (lf 7315628109) (lf 112434528969722038816768052) (lf 133051376877596)) (node (lf 1466419) (lf 7852499029) (lf 3244315) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 16241942642) (lf 1335435) (lf 1335435)) (lf 3825639445) (lf 119311441748167) (lf 3162419)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 778327) (lf 3490145)) (node (lf 981886983818403978) (lf 127007486173319) (lf 129758144512170) (lf 12214992950)) (node (lf 100617059360903) (lf 114912858267791) (lf 136905641107641) (lf 1876131))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 11437260579666835947558) (lf 5973385241) (lf 3440961)) (node (lf 116560313417877) (lf 516157) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 10805764239) (lf 14027399305) (lf 893033) (lf 11678187544)) (node (lf 1342130965958639626) (lf 114912858284177) (lf 16980484285) (lf 14362722390))) (node (node (node (lf 13624254603) (lf 15705350250) (lf 13624254603) (lf 13624254603)) (lf 66524279136281) (lf 50033349713947) (lf 3244363)) (node (lf 118209782145159) (lf 630857) (lf 57731273482279) (lf 3506547)) (node (lf 88521223381137) (lf 129207314800843) (lf 133605898215603) (lf 11678220316)) (node (lf 11611234445) (lf 133605361377491) (lf 3326211) (lf 15369420854))) (node (node (node (lf 113809185431691) (lf 138555109113976) (lf 113809185431691) (lf 113809185431691)) (lf 11584834534455804051498) (lf 6241869853) (lf 3490135)) (node (lf 1269787) (lf 56630151028807) (lf 136904835915977) (lf 3441021)) (node (lf 1482921) (lf 15906480331) (lf 136905641320661) (lf 1425571)) (node (lf 63225878470707) (lf 14295916693) (lf 3522845) (lf 136351925076026)))) (node (node (node (node (lf 1543626759) (lf 16913031292) (lf 1543626759) (lf 1543626759)) (lf 12685058227) (lf 118761685926086) (lf 3473719)) (node (lf 936836693155217544) (lf 11658900734477227950108) (lf 6376054863) (lf 3195235)) (node (lf 85837127663781805736280084) (lf 8486466154191170060422) (lf 1941613) (lf 13825605710)) (node (lf 6715398561535624495238) (lf 114363102478478) (lf 2072701) (lf 15704809578))) (node (node (node (lf 110511187370119) (lf 136353804124246) (lf 110511187370119) (lf 110511187370119)) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 47832447000599) (lf 499745) (lf 8929278099347788546210) (lf 3178861)) (node (lf 10738679958) (lf 1663051) (lf 1990771) (lf 13087473688)) (node (lf 102815948431499) (lf 50033618231379) (lf 25636356158) (lf 15436464230))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3359055)) (node (lf 31338296188951) (lf 1646787) (lf 1612345298024710182) (lf 3252619)) (node (lf 352291) (lf 8043708269824413548682) (lf 133605831098546) (lf 13087506460)) (node (lf 1062952877763674252) (lf 1089990970954113218) (lf 3482023) (lf 136351656640566))) (node (node (lf 11745239183) (lf 103916399648939) (lf 8389369933) (lf 3391835)) (node (lf 10404224881745549475850) (lf 47834057990151) (lf 1925227) (lf 3359103)) (node (lf 1876149) (lf 14832738445) (lf 9150688575524852891828) (lf 12483584058)) (node (lf 92487031319405306755432466) (lf 16443482325) (lf 3260709) (lf 14362001475)))) (node (node (node (node (lf 4764917767) (lf 15369617486) (lf 4764917767) (lf 4764917767)) (lf 16443187381) (lf 118211594469526) (lf 3440955)) (node (lf 3422773267) (lf 139100906021037) (lf 1585318752055656528) (lf 3408231)) (node (lf 121508719763613) (lf 5973352521) (lf 13429788191944845590604) (lf 1876112)) (node (lf 11342766217) (lf 5436465229) (lf 1711436585663037532) (lf 16644333688))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 101167352135846) (lf 119311441666201) (lf 3260741)) (node (lf 12282175639) (lf 581699) (lf 893029) (lf 3408241)) (node (lf 1318945) (lf 58829174300683) (lf 63228563054643) (lf 15369175064)) (node (lf 129204361715851) (lf 50033618214931) (lf 3187075) (lf 16912859260))) (node (node (node (lf 86321394720907) (lf 133056342933606) (lf 86321394720907) (lf 86321394720907)) (lf 136901614297241) (lf 990912328639266970) (lf 3490127)) (node (lf 101715094462601) (lf 1745097) (lf 127558852821158) (lf 3449251)) (node (lf 1400995) (lf 5436448843) (lf 66528306159669) (lf 10469810204)) (node (lf 96218677297294) (lf 7852433491) (lf 3211535) (lf 113262180548666))) (node (node (lf 13892706443) (lf 103366643826858) (lf 139103053766869) (lf 3539291)) (node (lf 14698127515) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 3473791)) (node (lf 1324087979878400006) (lf 44535523139655) (lf 66528306077785) (lf 13825064995)) (node (lf 133603213631667) (lf 1761367) (lf 3211559) (lf 1876035))))) (node (node (node (node (node (lf 1138823) (lf 15704342595) (lf 1138823) (lf 1138823)) (lf 3825639475) (lf 12617996333166656897046) (lf 3244331)) (node (lf 13892968591) (lf 4094124085) (lf 995415378645057692) (lf 3408225)) (node (lf 14698111115) (lf 118210990497927) (lf 130307900137643) (lf 1179683)) (node (lf 100616656707719) (lf 12322848423038629232654) (lf 1693419987324829752) (lf 14631067738))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 34638441930791) (lf 5973401625) (lf 3350935)) (node (lf 10182981059645284720658) (lf 516155) (lf 63229100089443) (lf 3342697)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 1067481769849749676) (lf 16912613500)) (node (lf 1400875) (lf 663629) (lf 16980549853) (lf 1425475))) (node (node (node (lf 9597722763) (lf 15435874405) (lf 9597722763) (lf 9597722763)) (lf 3825655861) (lf 1117012018828214424) (lf 3293511)) (node (lf 12282159239) (lf 1663171) (lf 2007269) (lf 3359091)) (node (lf 10805813401) (lf 113813212455051) (lf 134706483716307) (lf 138548666662936)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 3285391) (lf 117659958689846))) (node (node (node (lf 148435076464646) (lf 138554169589866) (lf 148435076464646) (lf 148435076464646)) (lf 1531963) (lf 6241869909) (lf 3408215)) (node (lf 7969822190145161576596) (lf 1026937276964864194) (lf 7047274569) (lf 3375485)) (node (lf 1417379) (lf 100344827939109294114947084) (lf 112434676543674628493180980) (lf 136349911810076)) (node (lf 32439284441139) (lf 14564368595) (lf 3277083) (lf 126456320278586)))) (node (node (node (node (lf 1597579) (lf 16643981379) (lf 1597579) (lf 1597579)) (lf 7852204085) (lf 119311441748119) (lf 3277107)) (node (lf 936828446616682632) (lf 4094074909) (lf 778319) (lf 3514795)) (node (lf 1286173) (lf 127008023044231) (lf 129758144315562) (lf 12483428410)) (node (lf 127005875364007) (lf 113813078204559) (lf 16712016057) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11437260579666835947542) (lf 8120901705) (lf 3473729)) (node (lf 1237015) (lf 4228325409) (lf 133606435250403) (lf 3457387)) (node (lf 10403111055) (lf 15638143177) (lf 893009) (lf 100065759117336)) (node (lf 102816082665643) (lf 114912791199944) (lf 139104664395965) (lf 14631157850))) (node (node (node (lf 10403045515) (lf 16241279077) (lf 10403045515) (lf 10403045515)) (lf 3825639449) (lf 12765570287955625001034) (lf 3293515)) (node (lf 963870386017198214) (lf 696393) (lf 1612345848116297798) (lf 3277173)) (node (lf 88521156264080) (lf 120410416439435) (lf 134156727894226) (lf 100066027552796)) (node (lf 15906218155) (lf 981902380739748034) (lf 3350935) (lf 126456051843126))) (node (node (lf 9731956871) (lf 11584834534455804051482) (lf 68725718605853) (lf 3539287)) (node (lf 50029725442067) (lf 56630687899719) (lf 136904835915945) (lf 3473789)) (node (lf 1876137) (lf 14832771277) (lf 136905641320629) (lf 12214255651)) (node (lf 63225610002451) (lf 14832836821) (lf 3178789) (lf 138550948364346)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 12148170901) (lf 118761685926038) (lf 3522871)) (node (lf 5570207763) (lf 103916399665309) (lf 6241853521) (lf 3309923)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 8389501035) (lf 14362476630)) (node (lf 8486285992611741450374) (lf 114363102445710) (lf 68727329366109) (lf 16241279011))) (node (node (node (lf 900812294652502150) (lf 138552827412566) (lf 900812294652502150) (lf 900812294652502150)) (lf 101717107957911) (lf 136903762043093) (lf 3178821)) (node (lf 47832446984211) (lf 466977) (lf 1876069) (lf 3244397)) (node (lf 10738679950) (lf 50033081294923) (lf 64329148555347) (lf 113259898847256)) (node (lf 129205167038635) (lf 63227757764691) (lf 2072825) (lf 15704899690))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 136901614297269) (lf 121510733439131) (lf 3408207)) (node (lf 48932092846101) (lf 1679555) (lf 128108608643271) (lf 3375481)) (node (lf 417827) (lf 8634004080183119200394) (lf 2007157) (lf 113260167282716)) (node (lf 96218744414351) (lf 1744981) (lf 3514795) (lf 138550679928886))) (node (node (lf 13892722831) (lf 103916399648923) (lf 6241755165) (lf 3440987)) (node (lf 10404368996933625331722) (lf 56630687883271) (lf 59930565173323) (lf 3383707)) (node (lf 1026919682631073954) (lf 15906480269) (lf 9298262528114529304756) (lf 1597475)) (node (lf 102816619602099) (lf 14832803989) (lf 3309861) (lf 14362894422)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 12685058197) (lf 1777753) (lf 3473723)) (node (lf 5570256915) (lf 139100906021021) (lf 1585318752055656480) (lf 3424615)) (node (lf 121508719730837) (lf 7047159881) (lf 139104127639757) (lf 15436218470)) (node (lf 15637749927) (lf 5436465229) (lf 1711436585663037500) (lf 16912449571))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 101167352135830) (lf 136903762043033) (lf 3293509)) (node (lf 14429659287) (lf 614467) (lf 958565) (lf 3441009)) (node (lf 2214830105) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 126454038577176)) (node (lf 129205167022219) (lf 63227757748243) (lf 3195139) (lf 102266795671606))) (node (node (node (lf 95117487743115) (lf 136354877866086) (lf 95117487743115) (lf 95117487743115)) (lf 136901614280857) (lf 120960977617050) (lf 3162451)) (node (lf 119309428007063) (lf 1876169) (lf 127558852591782) (lf 3473785)) (node (lf 1466531) (lf 6241755211) (lf 68727329415221) (lf 15369207836)) (node (lf 11745443982) (lf 6241853525) (lf 3244303) (lf 117660227125306))) (node (node (lf 113811198697611) (lf 103366643826842) (lf 121510733455517) (lf 3244381)) (node (lf 102814874558603) (lf 118211393167559) (lf 1630362445917274154) (lf 3506559)) (node (lf 1324114368157466630) (lf 44535523139599) (lf 66528305946681) (lf 13825761358)) (node (lf 837769598330101922) (lf 48934106587207) (lf 3309863) (lf 1597541))))) (node (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 4094074931) (lf 12617996333166656798742) (lf 3309867)) (node (lf 114909770817673) (lf 4094124061) (lf 1135028616360984732) (lf 3440993)) (node (lf 14698373275) (lf 127008023109831) (lf 129207851638955) (lf 1335440)) (node (lf 127005875314855) (lf 114912858300615) (lf 16712114409) (lf 1876003))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 31339772698647) (lf 66526426882073) (lf 3375425)) (node (lf 117108525703317) (lf 516151) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 10805797015) (lf 14564335817) (lf 1135037413527748780) (lf 85772107743256)) (node (lf 58827831861259) (lf 663625) (lf 16980549821) (lf 1597614))) (node (node (node (lf 10403029131) (lf 15436914790) (lf 10403029131) (lf 10403029131)) (lf 3825655833) (lf 1794139) (lf 3342663)) (node (lf 14429642887) (lf 1728707) (lf 1892455) (lf 3391859)) (node (lf 10805813393) (lf 129207314784459) (lf 134706483716275) (lf 10469269532)) (node (lf 8633913991695749628042) (lf 133605092925651) (lf 3293443) (lf 119858981978166))) (node (node (node (lf 9731956875) (lf 136355683172466) (lf 9731956875) (lf 9731956875)) (lf 33539064487979) (lf 6241869901) (lf 3424599)) (node (lf 7969822186296669536392) (lf 1630279) (lf 8121032777) (lf 3391869)) (node (lf 1482915) (lf 14027432139) (lf 112434676557187076642734132) (lf 138548935098396)) (node (lf 63225878454323) (lf 14832804051) (lf 3326235) (lf 128655343566906)))) (node (node (node (node (lf 106663500660870) (lf 16644595832) (lf 106663500660870) (lf 106663500660870)) (lf 7852236853) (lf 119311441649815) (lf 3359031)) (node (lf 936836693155233932) (lf 8389107765) (lf 6376087639) (lf 3539297)) (node (lf 33537319477275) (lf 7896134315035445444742) (lf 1062978719843958954) (lf 1179715)) (node (lf 127005338427527) (lf 114363102478534) (lf 136904835801273) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 128657222615126) (lf 84122371432583) (lf 84122371432583)) (lf 11437260579666835849238) (lf 5973286937) (lf 3506497)) (node (lf 47830433718291) (lf 499769) (lf 8634112179769926238370) (lf 3506539)) (node (lf 87971266216078) (lf 15638012041) (lf 860241) (lf 102264782405656)) (node (lf 96218878664843) (lf 114912656949392) (lf 1139544861982818492) (lf 1425509))) (node (node (node (lf 11476787339) (lf 16242221170) (lf 11476787339) (lf 11476787339)) (lf 8120639541) (lf 12765570287955625000986) (lf 3342667)) (node (lf 1253401) (lf 696397) (lf 1612345848116297766) (lf 3309941)) (node (lf 1335331) (lf 129206509461643) (lf 134156727894194) (lf 102265050841116)) (node (lf 15906349229) (lf 1089988771796639938) (lf 3416479) (lf 128655075131446))) (node (node (lf 96216999387271) (lf 11584834534455803985946) (lf 8389369941) (lf 3211609)) (node (lf 50031738724379) (lf 56629748359175) (lf 1049465172316979368) (lf 3506557)) (node (lf 1482925) (lf 15906513101) (lf 139104664576213) (lf 12215148598)) (node (lf 63225878437907) (lf 16443449557) (lf 3195173) (lf 13825065027)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 16443154611) (lf 972895731106496662) (lf 3359035)) (node (lf 3422740499) (lf 139100906021045) (lf 6241853473) (lf 3342691)) (node (lf 86322065875085) (lf 5973286983) (lf 7315742797) (lf 14630912090)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 68727329235005) (lf 16241680498))) (node (node (node (lf 900812294652559497) (lf 14630559834) (lf 900812294652559497) (lf 900812294652559497)) (lf 101717107859607) (lf 119311441764505) (lf 3195205)) (node (lf 47832446984199) (lf 1441185969646010400) (lf 827491) (lf 3285391)) (node (lf 10738647182) (lf 58829979639883) (lf 64329148555315) (lf 117657945423896)) (node (lf 102816082649227) (lf 63228026200147) (lf 2064632) (lf 16241770610))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 101717107875993) (lf 120410684874907) (lf 3440975)) (node (lf 84628054252200188107210772) (lf 1745091) (lf 127008828350631) (lf 3408249)) (node (lf 811043) (lf 8634058123378647646346) (lf 68727597867123) (lf 117658213859356)) (node (lf 96218677297294) (lf 5973385299) (lf 3547567) (lf 12482797626))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 8389369885) (lf 3473755)) (node (lf 10537361547) (lf 98530627489893313900199942) (lf 58830516477995) (lf 3408255)) (node (lf 1368103) (lf 8707854109071898132620) (lf 9298276040562678857908) (lf 1335363)) (node (lf 133602945179827) (lf 16443416725) (lf 3326245) (lf 14630469699)))) (node (node (node (node (lf 11208302727) (lf 128656685744206) (lf 11208302727) (lf 11208302727)) (lf 16443220149) (lf 5973401685) (lf 3506491)) (node (lf 5570453523) (lf 139100905971869) (lf 1585318752055590944) (lf 3457383)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 139104127639725) (lf 15704653930)) (node (lf 12416524425) (lf 5436465225) (lf 1711436585662906428) (lf 16912769148))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 101167352037526) (lf 136903762026649) (lf 3342661)) (node (lf 100615582834823) (lf 680003) (lf 1876195) (lf 3457393)) (node (lf 2214830105) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 128653061865496)) (node (lf 6862972516324592599178) (lf 63228026183699) (lf 3219847) (lf 12214362166))) (node (node (node (lf 95118293049483) (lf 138553901154406) (lf 95118293049483) (lf 95118293049483)) (lf 136901614182553) (lf 120960977551514) (lf 3277139)) (node (lf 119309428072601) (lf 1745101) (lf 127008761233574) (lf 3506553)) (node (lf 1859747) (lf 6241787981) (lf 68727597867093) (lf 126454307012636)) (node (lf 11745411214) (lf 7852466261) (lf 3277077) (lf 119859250413626))) (node (node (lf 11745222791) (lf 103366643761306) (lf 139103053766861) (lf 3342685)) (node (lf 120407060603019) (lf 127007486189767) (lf 1630361895557480490) (lf 3539327)) (node (lf 100617059377319) (lf 12322848423588720623686) (lf 1693419988130267224) (lf 14362001443)) (node (lf 1089971177462849698) (lf 48934106488855) (lf 3326247) (lf 1876163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a436c3cb0825 0x146c298486f8976 0x21ce246837e90e3 0x12ec43848758746) (w 0xb0426648718a62 0x55c26748778576 0xc9c172487982a2 0xe5c1ca834310f7)) (q (w 0x21fe1cc839290fb 0x22061cb831f0725 0xbf420c80c1001d 0x220e1a7834305ca) (w 0x1c22442c6f50d31 0x6ec1c988878752 0x1434184800f009e 0x15bc17e82e50686))) (q (q (w 0x532444c5a3098a 0xe4c09a81230752 0x13c02980490152 0x2236218873c9117) (w 0xe4a445c88b001d 0x224603b888f8752 0x1c02318c5d70c61 0x223442e48938862)) (q (w 0x225636d86d8911b 0x224c39148978c56 0x1b6436d86bc9133 0xe541d588989137) (w 0x220c00782e50042 0x1514284834f0686 0x107444484130832 0x15bc2d185b5098a)))) (q (q (q (w 0x226619384449113 0x14241c785450826 0x22762b785a30b6a 0x143244fc4ad09b1) (w 0xb940078343009e 0x106c21d887d0182 0x10ec17248a18826 0x14241a188831147)) (q (w 0x168c26288a10a8a 0xa9c3d048838ade 0x20c03887089143 0x21f6262887d114b) (w 0x1b64453c6db0d0d 0x15fa455c4a11153 0x31c20c48ad89c6 0x15bc007887d115f))) (q (q (w 0x21f6441889d069e 0x16ca441c021001d 0x1b5444ec5d90de6 0x22ce37a86d49163) (w 0x1a0a45ac8951159 0x1bd437948b78dea 0x22ee2d986831173 0x122415388bd8942)) (q (w 0x1b5245fc8410fa6 0x22b426688c1910a 0x1bd430b48c389c6 0x128413786830c2f) (w 0x231624482a7050e 0x1d7a45fc8c3117d 0x20ec3e687e5118a 0x4ec0a280eb117e))))) (q (q (q (q (w 0xe6405e81370272 0x6fa45fc5b50726 0x13c1bb81cb010a 0xc1c17388bf0716) (w 0x169c2aa888b034a 0x1424251850d0612 0xd0c2d284590b46 0xdde26282fd05ca)) (q (w 0x134c1c5c5d30d3d 0x1ecc46187b8917f 0x16d42aa83770372 0x128c286830705ce) (w 0xbf417283430a12 0x6521bbc5a3098a 0x8f40cc81750362 0x30c44548c58482))) (q (q (w 0xc1c2d38377118a 0x16942d1850d0612 0x131417e82e50686 0xd0c28485450a8e) (w 0x222443e82fd05ca 0x15c42b785a3098a 0x56c0af850a86ef 0x7f40dc87aa90fb)) (q (w 0x2224110817a9113 0x1a4c2df85fb1117 0x14cc46184d10956 0x138c41487f30efe) (w 0x22b436a85d90d32 0x12ac44584ce918b 0x16fc2e486930bfa 0x231417b86430c8a)))) (q (q (q (w 0x176434c800f0022 0x14cc27188ad0daa 0x16fe41487f30efe 0xca41ca8023001d) (w 0x172617f84df09b2 0xde42aa85bf105a 0x142c2da88330ae2 0xc5443e8377069e)) (q (w 0x168c284834305ca 0x1b522dfc4c50ade 0x22c445646939172 0x16fc1e685529117) (w 0xddc284834b0ade 0x16022dfc5a310fa 0x15bc1e648b98daa 0x21f41bb85090696))) (q (q (w 0x5143ab48c58b46 0x9ac121828701d2 0x173c36a86190b02 0x16cc37986f70bb2) (w 0x7ec05f87dd054a 0x138c00780331112 0x154c0f185c9105a 0x10742188737118a)) (q (w 0x209c17284890b7e 0xd3c1a58343034a 0x155426285090a16 0x16d441985710ade) (w 0xce2d1887d06ee 0x1cdc2dfc0bb0479 0x22b42c084310486 0x13c44145cf89c6)))))) (q (q (q (q (q (w 0x16ca441c507072e 0x220c13d87dd054a 0x133c17381770482 0x176434c86f3099a) (w 0x128c43e85cf0daa 0xd2c22c45cf89c6 0x92445885809107 0x173c3e24889854e)) (q (w 0x220c41384891112 0x15142a3882d09c6 0xddc4198033095a 0x169c2d285b50aaa) (w 0x1422019c5a310fa 0xcc1bbc2c50592 0x1e40ca40338b46 0xb9c1cb8023001e))) (q (q (w 0x8f40bb819909a2 0x32427184c70482 0x151e40387930d32 0x16042e7c2430479) (w 0x151c2ec86d50192 0xca4278454789c6 0x137c26c838f030e 0x13142a38859060e)) (q (w 0x151e2da88630aaa 0xca4462c19d09e1 0xc1c26f84d9071e 0x22243e748c78b6a) (w 0x218c27185550a8e 0x20bc46388590b6a 0x151e0198489098a 0xc9c444c0bd0889)))) (q (q (q (w 0x2326209841b071e 0x105439f80c30f9d 0x160420e84310492 0x1c7a465c4e3115a) (w 0xe64466c39300ea 0x1a442dd86b310e2 0x1a6435e84cd0956 0x1b5436c85d90ba2)) (q (w 0xbf417283591196 0x151c2a488c905ce 0x15bc2c985330aaa 0x212440388050f22) (w 0x21642da886309c6 0xcc262882f118e 0x15261e584588a8f 0x20bc2d28547107a))) (q (q (w 0x841ca45478066 0x84028800e8b4b 0x21c61b3887a8d7b 0x106c35e88c7872a) (w 0xd1400746bd8826 0xbf418488c985ca 0x15bc26286bd1197 0xcc41788070f26)) (q (w 0x1c438f48cf8a8e 0xd9c007839511a3 0x234e4038793068a 0x1bcc46ac6f50d71) (w 0x23661d5871e91af 0xd5c1728051072a 0x233c1e588cb11a6 0x1e4c2b784c50a8e))))) (q (q (q (q (w 0x151e019882f100e 0x232e17283a90e3d 0x104c35e838f064e 0x151c2578545060e) (w 0xcc3c98807105e 0xb92019c56f098a 0x1af61d485478756 0x201c262838f0e3e)) (q (w 0x131418f88ca919f 0x15bc46788cd100e 0xbfc18588c89197 0x233645688c990b2) (w 0x1e4c2aa84c50daa 0x230c46448cf900e 0x18d42dd86910956 0x13141d383a505a2))) (q (q (w 0x1e4c3c885330aaa 0xb9c4248807100a 0x174436c88cc9193 0xecc46484a10d0e) (w 0x233c2ec86630802 0x1e4c2b78555098a 0x16d44318423100e 0xb9c46580330916)) (q (w 0xb94180800e8db3 0x3a464c34d0682 0x4dc09a802900aa 0x232441e86d90276) (w 0x1e4c2b784c5071a 0xb921c6c8cb100e 0xe541b386d991b2 0x232640384c511a2)))) (q (q (q (w 0x1441a286d90729 0x23240078807098a 0x1e4c2b788cb071a 0x41422f438d900e) (w 0xe5c44083128db3 0x142402784ad1193 0x232e002834f0a1a 0x1c8c21188c30e39)) (q (w 0x14241c984a30752 0xc0401282e50686 0x155426282e70616 0x232c007856f0b6a) (w 0x23362d1887d07f6 0xcae1c4832b0059 0xe5c1ca83430a8d 0x1b4c35a438980e2))) (q (q (w 0x151e168851b0c72 0x1c8a467c1b903c1 0x3c46683890b6a 0x21f401983fb1196) (w 0x13142b7838d0b46 0x234e0fd827a91a3 0x1c24386870b0372 0x1bcc2d982a5054e)) (q (w 0x138c2bf86d50bb2 0x234438e848b0846 0x23341c485a70aaa 0xcc1fd88cb001e) (w 0x15bc1c685a310fa 0x17242784389898a 0x12b426c84df033a 0x16d426288cd0712))))))) (q (q (q (q (q (q (w 0xfec1c688cb10fa 0x16ca019c5a30066 0x175c37f43898dfa 0xb9c1cb45c98b66) (w 0xe341bb803290fb 0x30420c40338b46 0xa9415387bc871b 0x231e46383968b47)) (q (w 0xd341cb804d08bd 0x13740d0823a9197 0xa943d148cd830e 0x23660c784dc91a3) (w 0x20ea46dc15d001d 0x182a46ec827060e 0x32409c460b8dc2 0x2386124822a91bf))) (q (q (w 0x167210dc21b0aed 0x1062471c5610516 0x1a62472c31f064e 0x7f246ac53111aa) (w 0x185c31348e78422 0x1d541a5876091d3 0x63426d48eb8eb2 0x1b9c374868491db)) (q (w 0x23c605e813691df 0x1eac479c0bd0265 0x23de042813491eb 0x23e63fa8781001d) (w 0x1f043b78079001d 0x176437248fb8f42 0x23fe346868a91fb 0x196a480c6c10cb1)))) (q (q (q (w 0x1744308465b8d1a 0x184637a86708ba3 0x175430f49038d06 0x241637486188bab) (w 0x3a2eac5d50cf1 0x3a3c2c7f90f0a 0x3a483c79f1026 0x3dc3b9c7d90ee6)) (q (w 0x177c35b85f29213 0x18fa052c0a502c2 0x17dc16885df8b9a 0x2436183838e9217) (w 0x1852487c6f90b65 0xd0422f45c98b92 0x10dc451491188fe 0xb943c5800e9147))) (q (q (w 0x244e082800e8f17 0x245616282c708b1 0x23e2307c6f50c1d 0x225c2c14917817a) (w 0x246e30786269233 0x1b6c333491d845e 0x248637a8662923f 0x248e3e0876f001d)) (q (w 0x772492c91f0cad 0x9244194927835e 0x63412049298f8a 0x11fe23f82e49257) (w 0x24b63e284230fa5 0x1b9a497c9210d05 0x1ec09a49318dd2 0x7cc2e2860c9267))))) (q (q (q (q (w 0x1e040ba41f38be6 0x18d416845c59056 0x215c3cf81748f03 0x5842e685f68f3f) (w 0xb44105863f0b9b 0x24d61a6845e8bef 0x153a49bc0790269 0x24ee25f8939898a)) (q (w 0x24f62308411072d 0x24fe13e805304f5 0x4e24a0c04f0501 0x122c3ee4943820e) (w 0x1ec03c87a8928b 0x5640ae8240928f 0x41c08187849293 0x25360dc81d89297))) (q (q (w 0x40c4a7c0790271 0xb0c163841a92a3 0x2556153892292a7 0x21409c49578206) (w 0x256e029800e92b3 0x77a4aec4ad0a15 0x122c24f495f831a 0x258e37a865292c3)) (q (w 0x1ba433949658d06 0x113c4b4c66512cf 0x25b61c5866892d7 0x8741fa811d0155) (w 0x8761618312823b 0x11621fac6db0cad 0x6340f0496f869a 0xa24143876692e3)))) (q (q (q (w 0x1d8c14387e892e7 0x25de0db81e092eb 0x25e63a582910f75 0x25ee16182c909bd) (w 0x3a4bec4e309a1 0x3a4bfc76b0f4e 0x3a4a4c9531292 0x2aa3bec7f10efa)) (q (w 0x13142a64981842a 0x6dc0ee4983897e 0x6524c3c07d130b 0x1a3437e419582b2) (w 0x174e2e986be9313 0x262e3d584230f71 0x26360e481cf0a19 0x263e16d82df075d))) (q (q (w 0x1612353c6f50d4d 0xe524c8c5311136 0x1b6c36449938616 0x265637a86c48d93) (w 0x2f44cbc1450265 0x266e28a85a09333 0x1b124cec081001d 0x31c00746c591fa)) (q (w 0x84410c827c91fb 0x26860d681dc933f 0x17b44d1c6e10b71 0x1b1a4d2c1610006) (w 0x1ba434d49a78dd2 0x1b1e2a184d30d8e 0x16e62dd85b90005 0xe522ddc31f0439)))))) (q (q (q (q (q (w 0x16ec1c949a98052 0x9243a145bb872e 0x9243d049ab848e 0x26be2468820935b) (w 0x208a4d8c48d0f85 0x41c22e49b3891a 0x12242468816936b 0x26e628a859a936f)) (q (w 0x9c24ddc51509f1 0x18824dec5b103d6 0x155c2cf45d78bae 0x27061a58508937f) (w 0x12c24e1c0ad0271 0x1b92258c15f097e 0x20409b46178c2e 0x14c02a8510938b))) (q (q (w 0x27261a58396938f 0x272e02780510a21 0x1c4a4e6c48b1029 0x138c2c249cf80e6) (w 0x274e0dc81dc93a3 0x203a4d9c2491365 0x7ac2a149d58492 0x11fe23d847e93af)) (q (w 0x244c23049d988b2 0x277624687f093b7 0x8b24e6c48d1399 0x11fa48dc2b71236) (w 0x1b0435649df85fa 0x13fc30ec61d13c3 0x7240ee49e3937a 0x279e0f5826c93cb)))) (q (q (q (w 0x1aa24f4c4890f59 0x12343be46a98dd2 0x9bc30e84fa93d7 0x27b6046814c8c3b) (w 0x9aa4f7c0b9001d 0x1d40a649f18bae 0x26c403d899c93e7 0x11823b7c7c10ede)) (q (w 0x19724cec2c5058e 0x1d4384465d8dc2 0x160a4fbc08513eb 0x1b8432449f98aaa) (w 0x204042897e8c93 0x27f6270858493f7 0x1ae24ffc177045d 0x9c09c4a019242))) (q (q (w 0x1062502c0811407 0xf2c2304a0785fa 0x282e36d869c9413 0x4d2506c307072d) (w 0x106a507c1dd00a6 0xb92508c0270056 0x2141c94a1387da 0x22ce4598652942b)) (q (w 0x106a4f1c4a513c5 0x5a41314a178612 0x286e37486649433 0x187250ec4270b05) (w 0x5a4130461d8b62 0x28860dd81e0943f 0xe5a511c9e109f9 0x6640ca4a25810a))))) (q (q (q (q (w 0x904514c23d144f 0x1ccc394800e9457 0x176437285a08e53 0xc4d186348bb3) (w 0x7a44d2463585a2 0x58c00741e983ca 0x268e033813482c7 0xa024d2c1fb0481)) (q (w 0x242c0b04a2d83f6 0x1ea424987aa945f 0x1eac24787ac9463 0x16b410f82a29467) (w 0x12be25f84ae946b 0x4da51bc48d0f51 0x1a343614a3980f6 0x28ee1e584148d87))) (q (q (w 0xe3a51ec8a30719 0x7cc0b04a3f8696 0x11841b4845c83e7 0x29060fd855286d3) (w 0x160a521c4d70961 0x155c522c5b30d26 0x292645d849c948f 0x1134525c9670ded)) (q (w 0x12242348a4d8b66 0xcd419c8634949f 0xca418f84dc94a3 0x116402a835494a7) (w 0xa4415b4a5588ba 0x246648c82b694af 0x16ca52cc10704f9 0x17643384a5b9142)))) (q (q (q (w 0x15542bf45d9889a 0x297626c854d09c2 0x297e203892f0941 0x29861dd83b30c69) (w 0x16ca531c17b09a5 0x19e434686fd0556 0x19da155c44d0bb2 0x13fc22686ad0d82)) (q (w 0x1612532c3370d5b 0x22ae27184311156 0xb1417283c506a5 0x29a6183841a94cf) (w 0x1542535c46908a1 0x1341c94a6d8066 0x240c24e4a6f80aa 0x18943684a71889e))) (q (q (w 0x93c0bd85650bfe 0xecc21188ad0b0a 0x29ce27187af0ed2 0x107439582510b09) (w 0x1eac20d84130186 0x133c173801d14e6 0x1b6c36a869d099a 0x16cc37986f90dea)) (q (w 0x12b446887b309c6 0x29b42a681fb0946 0x1ed41d885330066 0x1eec24485b50f72) (w 0x14742844a738442 0xb9c03a839494eb 0x1c24331840114ef 0x22ac36a83990dea)))))))) (q (q (q (q (q (q (q (w 0x138c12881430b0a 0x29ee0a4813694f3 0x1b0c3454a7d80ea 0x27bc02a88c88d87) (w 0x52453e81350172 0xd0444748c980ea 0x29fe2fa816093df 0x16841ef820f145d)) (q (w 0x153a540c6e50b36 0x22844688a8383f6 0x8342ae82b70f6e 0x4e2542c28f0aaa) (w 0xc241a6891311fa 0x1eac03a83950726 0x2a1e3d3876b0916 0x2a2624f82b30b41))) (q (q (w 0x2a161478a850b39 0x2a2e27283a70a61 0x1eb2546c0f90269 0x242a543c489150e) (w 0x1e9424e816107be 0xe9434187af0ed2 0x1d4546490b874e 0x242c2cd4a8d8276)) (q (w 0x1c2454386e50f76 0x242e1cc83a30f52 0x16d43dc8429145d 0x1ebc3b487a51216) (w 0x1a0c24e83a7074a 0xe8c3d48709150e 0x83415b490b8732 0x2a3e07d8134950f)))) (q (q (q (w 0x1d44bc8a91828e 0x122451b85a10f5a 0xa3c2d04a938f76 0x1c24549849f1216) (w 0x242e37286830f76 0x13c2549c0bd14f9 0x78c2a84a958ad6 0x17262e4822c952f)) (q (w 0x2a660338149025d 0x2a6e250896506fd 0x160c1168555152d 0x2a7654c8708952f) (w 0x274254fc28304fd 0x198c37a89d18daa 0x1332551c4071543 0xa9c1164aa589c6))) (q (q (w 0x199c453849c954f 0x2aa61d18530914f 0x1d2a555c46b1491 0x6f45164aad8282) (w 0x2ac61cf84a0955f 0x1282559c4310939 0x1bcc37a86830746 0x19c3844ab58b66)) (q (w 0x2ae646885b2956f 0x2aee34a84ab0999 0x5ec2e386810bf9 0x2a9255ec4d30006) (w 0x16cc37c86db0d3a 0x16cc4c4866a957f 0x2b0637b85b29313 0x22b2561c4771491))))) (q (q (q (q (w 0x166c37386e90dae 0xa743a54ac588d2 0x2b1e234846b0f76 0x1c22564c4691491) (w 0x1ba437b408d811a 0x2b362d98acb8dce 0xe8c24f4acf8b36 0x18fe31f82d095a3)) (q (w 0x34c09d80e50e55 0x1274203824301cb 0x1b5c34286650b06 0x11a42cd86e70dd2) (w 0xfbc2b783f70f76 0x286c20345838aaa 0x160c2cd80ad0dce 0x15542b787bb08d2))) (q (q (w 0x134c11484068b07 0x1a3437a86a10cc6 0x1672114c68b0d06 0x136a36bc6f50dca) (w 0x5a454a84d90056 0x12b42a6856f0a4e 0x5a42774a1b85be 0x16442da852715a7)) (q (w 0x10d42a88415046a 0x22aa56ac2df0ad6 0xe6421b872b04a2 0x4dc1c984150276) (w 0x1ecc244807b0192 0x1dac56a87b9001e 0x164256ac7a70f62 0x7f4473816b09de)))) (q (q (q (w 0x36e06d808895af 0x13413083af01b2 0x13bc13f859114de 0x149c0b481cf03a2) (w 0x3c56b81f90b6a 0x15342a884150a06 0x98616f856b086a 0x1bd436a89ad0b01)) (q (w 0x144425184cd0d32 0xb9c29384e3039a 0x15541f7856f0826 0x2b663d982df0f62) (w 0x138c26688c10b09 0x106c1738adb8f66 0xe5a56fc24b15bb 0x2b7c207800f00f6))) (q (q (w 0x1dac20e84370e56 0x153425187a10f4e 0x26b456d440f95b2 0x1caa56fc41305ce) (w 0x2b7c2188ae1817a 0x1534251840f082a 0x1e9c13087b915b2 0x1eb456a876b0f62)) (q (w 0x103e46a84cc84c3 0xb7c46ac075075d 0x126c477859a95ab 0x15542b787bb08d2) (w 0x2b66035870891df 0xc4c1c78ad5072d 0x92c2c24ad58f4e 0x9861308ad495bf)))))) (q (q (q (q (q (w 0x264627183a31321 0x1cac28987a10496 0x10dc21a87b90192 0x1ecc20d8413083a) (w 0x2cc0a18a5e95ab 0x2b9609d813295c7 0x2b9e34186e51511 0x11a42d986f30dea)) (q (w 0xe8c45085b50f76 0x126a574c4910a26 0x11a445bc6f3116e 0x16d446887bb0b66) (w 0x1642575c3a30922 0x2b4e12d852715a6 0x1074212872b0b6a 0x7ec16f87b115d6))) (q (q (w 0x15ac2a8856b15d2 0x138c1d1840e95d3 0x19ae346866a95d7 0x2b2e2d98acb0b41) (w 0x2baa576c8d10512 0x160c2a68aef8946 0x2bc6289849105e2 0x4dc33380ad080d)) (q (w 0x2ad437c813b0db6 0x236a579c4910b66 0x262c5784af5837a 0x1b5a57bc7b90f56) (w 0x1b5e2d986f30512 0x2b543d58ae915ed 0x9843d487a70622 0x1bfa130c7b30f5a)))) (q (q (q (w 0x9c62d982710bae 0x244a30bc6170b41 0x118456ac76b0f4e 0xd3c007426184c2) (w 0x2bde209831115d3 0x1dac5788ae90f51 0x15342b587b90f4e 0x262c3d687b30a02)) (q (w 0x1eac280854d0ad6 0x2be41a8800e95f3 0x1dac2a683ef15ee 0x98613085010f4e) (w 0x138c456889b0a61 0x4ec09a489b8f66 0x1856319861495f3 0x2bee059824b0b91))) (q (q (w 0x1ea42a68aef0f71 0x285c17383ef086a 0x144c065841b082a 0x104c014841495df) (w 0x92c0638adc95fb 0x1cac3d98aef0f42 0x128c21a87b9086e 0x107457e83ef0a9a)) (q (w 0xe641c74add95fa 0x160c47787a905ce 0x15ac3dc851315e2 0x2922477c7b30b07) (w 0x2bfe4688aef8286 0x2c062db843f0e56 0x1cac581c25b0b21 0x5a457f84ef160b))))) (q (q (q (q (w 0x2c042db87b10a4e 0x28cc234859305be 0x23bc2a881fb0f5a 0x98456e87ab1466) (w 0x941c748ef8f5a 0x27ec1cb4b018726 0x1bf42d9822905ce 0xe6424d868b0d1a)) (q (w 0x1c22114c0051602 0x228457989fb80da 0x128c11487a905e2 0x1e8423485830a9a) (w 0x2b743d58a3311de 0x8a63d982610f5a 0x1bd43a581411215 0x296c13f86f301f2))) (q (q (w 0x1dac56b8527039e 0x164c16f85130f62 0x2b4c2c1c56b08d2 0x1cac2a685510a06) (w 0x1ec44c584250ad6 0x2b743d5859305be 0x28cc114841d04c2 0x8a63d6826115ba)) (q (w 0x285c1848021072d 0x1e84065841a91df 0x2644575824b05ce 0x10d43d4872b0f72) (w 0x2bf4477841d086e 0xe5c173840e886f 0x2c041cc83af00e2 0x2bc43d4499189c6)))) (q (q (q (w 0xb7c2da87b91322 0x153425184370f56 0x144c3d982610ade 0x2b4e2da898a9323) (w 0x153425184371322 0x1ecc28982610ade 0x8a63d682290f76 0x15ac3dc85551589)) (q (w 0x160221bc56f0f76 0x1a4e4d68a5b0d26 0x7ec3d188d10dad 0x28cc349c4e30d26) (w 0x15bc57e87b90f76 0x154c2aa83ef0ad6 0x144c11485010a9a 0x1682114c2610f66))) (q (q (w 0x1274345868d0dde 0x144c4bc81410daf 0x264624587bb0e96 0x164412d810715ad) (w 0x1dac293816909de 0x262c212872b0f62 0x2bf42a887ab1322 0x11f423d83ed07e6)) (q (w 0xb7c230845908c6 0x226a4c8c22904c2 0x28c4349489b8746 0x15bc57e87b90f76) (w 0x154c2aa83ef0ad6 0x2644280834b0a9a 0x9843d985130452 0x14c4361849a8453))))))) (q (q (q (q (q (q (w 0x16ca349c4e304c3 0x2b1636089918df6 0x1e8a56ec279037d 0x8e40c94af184f6) (w 0x2bce2568a9509b6 0x105457981690a4d 0x1dac3d88a1b05be 0x15342b7855307de)) (q (w 0xc3a579c229095a 0x144426c8ae995d2 0x12b40b481cd152a 0xb7c3d38af30a4e) (w 0x15bc3b587b11436 0x8a611484ad0a9a 0x286e57e83110825 0x18c09d808f0e11))) (q (q (w 0x296c0fd8ab8811f 0x2bce5458a80952b 0x126a583c9f50725 0x1bd434186b915e6) (w 0x1e9445085b30de6 0xe8c3d987af0ed2 0xc4a579cb070f52 0x106a189c38f1602)) (q (w 0x2bb43d14b098192 0x11a42448af303f6 0x1c240cd809295db 0x15b40ba82590476) (w 0x14c409d84e30f72 0x2c1c3d483a3093e 0x1bdc34286bb14b6 0x15542cd86e70dd2)))) (q (q (q (w 0x144c3b58aed0aa2 0x14841b7836b06b2 0x11a424487b306ea 0x8a4172851d0f76) (w 0x1c22576c7b10f4e 0x2bd40df40938126 0x9c0ca4b0b809e 0x2b72586c23b047a)) (q (w 0x11643d64add80a6 0xb941b8836b15da 0x2bb63d887a70452 0x2c3e0c38af503f9) (w 0x13b426c84db0056 0x144410b81750aee 0x2bb4256854d0aa6 0xb941b5851d0a42))) (q (q (w 0x1e9c3d8876b0452 0x2bb62898af28453 0xa94144861704d5 0x7ec28887a3034a) (w 0x8a428981e30a96 0x8f406483cc8c2f 0x2bce22387a70b12 0x2bc6141828915e1)) (q (w 0x10740a184e11609 0x1aec24d849f0a62 0x168437386e90d0a 0x2bcc2a7850315e2) (w 0x2c1c3d483a30c2e 0xdbc3dd846915da 0x144c16f83590a3a 0x2b3230bc4890452))))) (q (q (q (q (w 0x2bc413d85a111a2 0x7340e785110a96 0x16d43dd852708d2 0x8a428987b10c2e) (w 0x14742db46178912 0x1002566c6170d77 0xe8c17885311402 0x90c05680e49403)) (q (w 0x1a242c284050942 0x1afc36086dd0cd2 0xc4c1cc80e58a62 0x1eac4c58a010f52) (w 0xb941e383eb07ca 0x185c3dc84e3159a 0xec428987a70f62 0x185e24487b30452))) (q (q (w 0x3ac08781210e95 0x2342087c13b0506 0x160c527812183f6 0x12241d885b50f76) (w 0xaaa2c1c22907ca 0xaae289848908d2 0x230c56d820d0ac9 0x1a5436782e70956)) (q (w 0x18f40388681072a 0xe9c1d282d10e12 0x1ebc3b487a50732 0x3c15580e50f66) (w 0x138c50087a9069e 0x1dac2c187b91316 0xec428984f30a66 0xf5428283330912)))) (q (q (q (w 0xfa42a783e507d6 0xb941e387ab0a02 0x8a43d887a706d6 0xe0a072c6170f66) (w 0x1a0c32b84a1011e 0x198c33386f50db6 0x23e1d1848b0802 0x11dc07380bf15d9)) (q (w 0xc4080874b0156 0x14c12f800f037e 0x15142b6851102ea 0xdc422f848b0ed6) (w 0x23c212872b083a 0x148418987a905e2 0x14743dd836b06b2 0xf24172836f06ea))) (q (q (w 0xec43d987b10f4e 0x3943d683cb0f56 0x3ec3a540318452 0x122c57684770157) (w 0xdac1ac837108be 0x1eac1b7851d0f76 0x1eb41e482e50796 0x1ec43d3822901ca)) (q (w 0x1cac20e80311606 0x12ac20784e1084a 0xb4431e86810d2a 0xec40478421083e) (w 0x1da429984f30f4a 0x1ea41d182f10f5e 0xdbc1ac83750626 0x1e9c1e482e506d6)))))) (q (q (q (q (q (w 0x1eb41e587ab0f62 0x144c3d9822901ca 0x280418987a88063 0xc43dc898b09c6) (w 0xb94245836b06de 0x1eb41e583c90f56 0x144c3d387b101ca 0xc63d982290762)) (q (w 0x16ca047c1070f45 0x48411e40e591ae 0xaae34086ce84bf 0x103e343891f0809) (w 0x14062c8823311cd 0x15b4172852102e9 0x61c26d450587d2 0x153a2c1c4ed0a3b))) (q (q (w 0x24a30bc56d03ee 0x1ba4342849d0276 0x1224234859b0dce 0x1eb44ad845e8127) (w 0x14440c4819b0126 0xdc41b7837509b6 0xb943dd84ed06d6 0x15541f485690a0a)) (q (w 0x144c3d387b10ed6 0x24e01884ad0452 0xc342058af50a01 0x98427084d909b6) (w 0x243428887a90746 0xb941e6836b06de 0x144c3d387b10ed6 0xc425680930a9e)))) (q (q (q (w 0xaac32243758452 0x83c00d82f90ac6 0x100420283a3074e 0x1b94332849b0b36) (w 0x19cc37a86e90d06 0xccc22685d90ce2 0x149c3d581cd0a22 0xdd416f83d5078e)) (q (w 0x1e94223848908d2 0x144c29987b10f5e 0x12b426382290762 0xaae2c985790062) (w 0x14842888add08bd 0xf24172836b06e2 0x153c3d68375895a 0xc425680930556))) (q (q (w 0x1e9c11485b50f76 0xb42049c76b0f62 0x1bdc52d42ab8c72 0x166c2c186e70dd2) (w 0x12b428985550a0a 0x1eec23484890062 0x1ec43d382290b6a 0x1bcc54a45018ed6)) (q (w 0x1ea41d18ae70dea 0xf341b5836f121a 0x111c018851305ca 0x16d43dd84690912) (w 0x148611487b10f4e 0x44409d81250e95 0xb441d28365093e 0x158c36686b70c76))))) (q (q (q (q (w 0x1a0c372859b041e 0x176433886f50ca2 0x10842888333089a 0x1eac0e681cf03a2) (w 0xf1c1f583e70a4e 0x153c29082df07aa 0x1e9424484690a02 0xec428985330f5e)) (q (w 0x24c2bc8031095a 0x1ec411485b50f76 0x136c0c4800e8127 0x144422f84ed00a6) (w 0x153c1b583710a0a 0x1eb41e4837505ca 0x1e9c3d8876b0126 0x24e01884ad0452))) (q (q (w 0x1e9c3d886bb05c9 0xac57441118126 0x13c428884d909b6 0x64a092c169039a) (w 0x136426d81f70616 0x2c3a1b2c4f102ea 0x12b426c84db0616 0x1a0c24d43d582d6)) (q (w 0x198c58386f50732 0x67426f82e70802 0x1ec43b5836507aa 0x12b428884890f4e) (w 0x136c015830e8a03 0x1486270850589b2 0x1e9c3d483a304c2 0x194618584de8c73)))) (q (q (q (w 0x6261a7800f0312 0x144c31c83650a02 0x262c3d584890762 0xf1c09283e90a9e) (w 0x12b404982290222 0x1dac3d887a70062 0x1a0c09d84a08a03 0x12437a8399023e)) (q (w 0x3c331839300a6 0xb9c18584011616 0x14441ea819d09be 0x12b41b28189095a) (w 0x1b043348400823f 0x14c426f86bf05ce 0x141427084f1033a 0x1d2c08f87a90746))) (q (q (w 0x153c092850108d6 0xfa41f387ab1316 0x1dac08883c707d6 0xec428987a70f62) (w 0x24c01884ad0452 0x231426f41118912 0x2c04290411f89b2 0x14c2aa800f0afe)) (q (w 0xf2c1ba845f0a9e 0xdac288836f06e2 0x1b5425683c905ca 0x122c20086630dea) (w 0x1eb41e587ab1316 0xec43d3876b0222 0x47c17387b90452 0x1ec401884ad0126))))))))) (q (q (q (q (q (q (q (q (w 0x18643748ac08063 0x9f2088c26f0127 0x122452d4125843e 0x32c4d28afe8313) (w 0x1a2c34686fd0312 0xe8c24484690936 0xa2413541899422 0xd962da87ba8453)) (q (w 0xdd63d3876b11f9 0xf561a18887160d 0x22840c483111611 0x1a2c34686fd0b66) (w 0xe8c24484690936 0x10f4395841d0f52 0xf541b287a71436 0x6263d887a705ca))) (q (q (w 0x1e9c3b588ef1225 0x140651b85b287ab 0x2342047c2a9011d 0x244c50880cb134a) (w 0x1dac280808f0f42 0x1a2c34686fd0f4e 0x286c1d1841d0936 0x118c1ea87a9146e)) (q (w 0x1eb41b4834708b2 0x1ec43d382e50312 0xf562c5823c8313 0x1e9c1a188870625) (w 0x294405a84088a03 0x12ac269817914c2 0xb4431e86810d2a 0x21d4210841f0672)))) (q (q (q (w 0x199c34e86590936 0x1bd436d86c10d06 0x122c37986f90df6 0x148652d83a305e2) (w 0x1da43d285010f52 0xb941ac84f30f5e 0x1e843d987b10f4e 0x162e23487ab0916)) (q (w 0x1c24489802f0115 0x109409d80630e56 0x196424d89610706 0x1bec37a86c10d06) (w 0x122c3d3876b0de6 0x1ea417883a30b66 0x118c1b9836d0626 0xda41a3808f08b2))) (q (q (w 0xb94245858b0f5a 0x1ecc3d587b10f4e 0xd940c485330f42 0x298c00a84d28117) (w 0x1a0434a85fd0956 0x108420f82d10c7a 0x1a7432c849b0706 0x1bd436d86c10d06)) (q (w 0x1e9437986f90df6 0xbc424587af0ed2 0x1a0455d408f8746 0xc53085c709ca) (w 0x101c19c83bb0026 0x198c43a83830802 0x1a3437a86a10ca6 0x122c24d868b0d06))))) (q (q (q (q (w 0x97a1b9c3a305e2 0x1094395825b0176 0x1ea404785b306e6 0x1ebc3b487a50a02) (w 0x1ecc1ac84f30a66 0x11a43d5848b0442 0x162e08388d084bf 0x1ec43d382e506d2)) (q (w 0x23c3d5848b0b66 0x118c1b683130f52 0x97c3d6834708b2 0xb941ac84f30a66) (w 0x6243d587b10f4e 0x22e04582210f66 0x23e2b681f70aa1 0x1e82045c08b06c9))) (q (q (w 0x1ebc3b487a50a42 0x1e8c0de800e8313 0x97e3d3876b0552 0xb9c20988890835) (w 0x1b6c34e8365899a 0x23bc12f85b30df2 0xd0c28484a30a1a 0xc43d887a705ca)) (q (w 0x106c061844484bf 0x2a4c38445218826 0x1e840648415088a 0x1ee4271848904be) (w 0x1eb44ad836884bf 0xd0c477850d04be 0x1e9c17280310ed6 0x18f4168425f8f62)))) (q (q (q (w 0x133434082eb0c33 0x15340b084a30bea 0x22b42aa855f0ac2 0x1a2c34686df0d42) (w 0x17d61d184e30936 0x11a43d6834708b1 0x286c20e85f508c6 0x1e9412f87a9146e)) (q (w 0xd643d987af0ed2 0x1ee43d887a705ca 0x128c2a6425f8116 0x22b426686398aaa) (w 0x1bd436d86d50d3a 0x18f627186f30df2 0x15342a982170aed 0xb442ef85fe8cc7))) (q (q (w 0xbb417a822502f6 0x16cc26684cf0abe 0x1bf435088ad0b0a 0x126c345868d0dbe) (w 0x1ea41a183130732 0x1e944c584690bea 0xd643d387af0ed2 0x123c3d987b909c6)) (q (w 0x128c3d382e50f56 0x1ec404585930cc6 0x262c2fa422584be 0xdb418987a91462) (w 0x1eb41a3845908c6 0x1da43d2825f044a 0xb941ac87b30f5e 0x22c3dc87b10f4e)))))) (q (q (q (q (q (w 0x1e9c57a8a6c844b 0x1b0437d8ab909e6 0x128c1b2825f8d3e 0xd0c477850d0a12) (w 0x1ec43d382e50062 0x1acc28d42ed8912 0x1a442aa86e11136 0x1e9425184ab0a9a)) (q (w 0x13cc29987af0ed2 0x1a0c15684a085eb 0x2b6c34c86f50b66 0x1ecc271863d099a) (w 0x106a156c3a30912 0xbd415682e7017a 0x1ea450d841d088a 0x1e9c172835905da))) (q (q (w 0x22c3dc84e30f62 0xbb611287bb0f66 0xab21b2c34713b1 0x14043d482f105ea) (w 0x1ee41ac87b31316 0x1eec1b287ab0f5a 0x1eb417687b10f4e 0xb9411287bb06ca)) (q (w 0x22e04587b10f4e 0x3a112c8b70b65 0x3dc47e813700da 0x50447a874b0e12) (w 0xfec3d3876b0276 0x6f40648ad685db 0x2bf457b800f0a1a 0x1ec43b58435082a)))) (q (q (q (w 0x1a3433c42f58f4e 0x1e8c546874a86cb 0x188424f82290282 0x1bfc37a86330d06) (w 0x1eec23485b30de6 0x48445045018b6a 0xe6428083ae8243 0x111c51987a70626)) (q (w 0x21d419a81888a03 0x7ec28087a905e2 0x14340d282290f46 0x78c01884f30a66) (w 0x1bfc319862108d2 0x16cc37d86c10cb2 0x1eec3d987ab0242 0x6262238a330b6a))) (q (q (w 0xe9426685291501 0x292424f842107fa 0x1a7437986f50d06 0x8a62d986f90db6) (w 0x4d4464806706a5 0x4ec0a187090e56 0x29ac22680eb0452 0x1ba433981890666)) (q (w 0x11a409085b30dee 0x1da43d285b50f76 0xb7c3d387af0ed6 0x1ecc3d584471466) (w 0x1534251803105ea 0x626045856b0aa2 0x1182114c10908c1 0x2bdc007850d00a6))))) (q (q (q (q (w 0x1e8a17ac43515fa 0x694075827904e2 0x14060f1850d08c2 0xbc443a8ac50cb1) (w 0x1404199834b0f52 0x122c2b585510242 0x6243d682f50f56 0x1ecc01887a70ed6)) (q (w 0x14641b941898116 0x2afc3d942f588d2 0x140644587b286e7 0xbc443a88b31159) (w 0x1464130451b9316 0x157e05383f884c3 0x177e18988d5072d 0x2b43848a7d0e55))) (q (q (w 0x19a424e840701a6 0x1a7c37a86c10d06 0x138c56d84cd0d32 0x164c2db46218f66) (w 0xc4a32cc1890c7b 0xbc415646638732 0x50c45542ad8f66 0xe54395839904a2)) (q (w 0x188403a88c905ce 0x1c243d587a70ed6 0x29cc53c46678f66 0x2b1c05381fd0e56) (w 0xfe42d7874b042a 0x1ea4333846308d6 0x19643dd898b055a 0x1dac2a685510946)))) (q (q (q (w 0x22c3d9803109e6 0x29e3d581890f72 0x142c284805706a5 0x1e9417a87a8842b) (w 0xbd627987af0ed2 0x1274535810f0b3d 0x11a434386750dd6 0x126c1998662821f)) (q (w 0x11a43d38687021e 0x262c21b82f5116a 0x15bc1fb83f30f76 0x22c29980a70aaa) (w 0x1eac3d981890f72 0x43e049826c814f 0x1c2415688c90f51 0xfbc2a684a30886))) (q (q (w 0x1dac3d580a7083a 0x6243dc808b0f4e 0xab606488a0814f 0x98217acaa50f65) (w 0x98627185f50746 0x2bdc17a825f0a19 0x286c2098afd05ce 0x29c01887a70ed6)) (q (w 0x153425181890f72 0x22c32c87bb0ade 0x161444b82b684bf 0x1cac14182510286) (w 0x10741f688a30b5e 0x1544271812104be 0x29c32c87bb0ade 0xb7c01887a70f62))))))) (q (q (q (q (q (q (w 0x1ecc0c487b90116 0x2bac2ca88c2814f 0x177a12fc2f104c2 0xd2c231862105ce) (w 0x1e9412f87a91106 0xb7c3d387af0ed2 0x262c2a684a30f66 0x1ee405387ad0f56)) (q (w 0x2a6a12fc1890116 0xbc41d1874b0282 0x16bc19987a90232 0xfe422c845d1106) (w 0xc412f87bb08f6 0x1eb43d5898b0f66 0x4660c4808b014e 0x220c199851b0f51))) (q (q (w 0x4642aa83f308b2 0x1ecc0c487b90116 0x4663d580a70f5a 0x97e43a83f50d39) (w 0x1ea4178826185ea 0x116444184a30666 0x4641f783ed0a9a 0x1ee404587b30f56)) (q (w 0x46605387ad0312 0x106a17ac8831435 0x3c17383f5818e 0x1164199835104c2) (w 0x1dac3d48a1b07da 0x1eb408c81890f72 0x128c3d3808b014e 0x23bc4ed41898a9a)))) (q (q (q (w 0x1dac0c482618696 0x46405387ad0f4e 0xfbc1f982f48313 0x29c3d681190312) (w 0x1eaa045c08b0f4e 0x9843d640a78916 0x29c3d3876b0912 0x113a045c08b146e)) (q (w 0xe5a053c5b31496 0xbc41bf41198a0e 0x98617888748313 0x15fa17ac30b001d) (w 0x14144c583f389c2 0x3a1fbc7b90f4e 0x1bd436a83f715fa 0x1dac3d488750ca6))) (q (q (w 0x47c17383330f4e 0x1dac08f82f50f62 0xbd602b87a70f62 0xbd21fcc3070825) (w 0x15544ae83ef0ad6 0xc425685090a9a 0xc3400742f58116 0x194c37a86d507ee)) (q (w 0x1dac08f82e710ea 0xfbe3d487a70f62 0x136c2828a11001d 0x15543d383ef0b0e) (w 0xb941a1876b0a9a 0xccc3d387b105ea 0x2574256850900ae 0x4ca045c0310116))))) (q (q (q (q (w 0x13409b42f581d6 0x94448c43ef8266 0x8f4013823a87ef 0x110e16484b0886f) (w 0x12ba23dc2c31485 0x57410044af82be 0x64e0ac81928403 0x15ca1e6c2c70799)) (q (w 0x13142ba44b1898a 0x12ce0af84b28a37 0x7fa187c2c3061d 0xb1c1e841ff82ba) (w 0x6fe0ad81be87a3 0x7120e0c15b0381 0x56c0e141c582b6 0xd4e16283528387))) (q (q (w 0xf4a1e7c2c7079d 0x5640cb43d3858e 0xc461618310832f 0x86a0aec15d03f9) (w 0x13142bb41fd898a 0x71e0ad81c68437 0x14921abc2c506ad 0xb141aa45258986)) (q (w 0x15ce162887086ab 0x13c2277c4c109dd 0x130c29344f18982 0x148e26185228a4f) (w 0x15920d5c1530355 0xaec17d4565897a 0xcfe15e833e85f7 0x13a219ec2bd0679)))) (q (q (q (w 0x12f42b344e98972 0x158e25e85628acf 0x5ea0f8c15503e1 0xafc1e1417b82a2) (w 0xf0615f83c08787 0x5f20d4c1530351 0xaec17c417d82a2 0xbde15d82f685f3)) (q (w 0x129a254c1570951 0x55c25544a782ae 0x15d603c8a208957 0xcaa2bbc48914d5) (w 0xa9c470432b8602 0x177e2458a5e8b0f 0x2a6a2fac2bd14a1 0x12245644621891a))) (q (q (w 0x196615f8a608ca7 0x2b8a331c48914e1 0x171c0014667884a 0x172e2e580028b8f) (w 0xa2dec5bd0005 0x170c00145c18b82 0x170e2f681608007 0x5822f6c5ef02c1)) (q (w 0x17cc0b045ef8be2 0x17c631b82d082c3 0x16ca168c63b05a1 0x1a342f445b38dfe) (w 0x178631985e08bd3 0x1a422f5c6330bd5 0x1b8432045f38dc2 0x17e637085f88c67)))))) (q (q (q (q (q (w 0x180a300c6e10c01 0x1b8c2de46038dc6 0x17b637185ec8b7b 0x17022f8c6e30be1) (w 0x1b4c2f745c18da6 0xaae36982aa8bdf 0x582001c6b70005 0x1adc16841618d6e)) (q (w 0x18de340864485a3 0x171a31dc6810c99 0x1a0430c45c78d02 0x179e31285e68c33) (w 0x18222ffc6250bfd 0x18942e546098c4a 0x5660ac800e8b97 0x3a0b3c167001d))) (q (q (w 0x53c007415f82be 0x56e0ad800e829f 0x3a0b2c165001d 0x1e2400746258eee) (w 0x19163c7800e8c83 0x3a326c797001d 0x1e6c00746718e92 0x19e63c9800e8ce7)) (q (w 0x5d2007c707001d 0x2c0ba4007800e 0x5d63bc81748017 0x129a254c2c10951) (w 0xb0425544a78582 0x12a625b84a88957 0x12aa253c4b7094d 0xb2425744ab896e)))) (q (q (q (w 0x12ce25f84b28d03 0x53a0afc2c902bd 0xae4312414f8eea 0x19063fe86408c4b) (w 0x19120bac7ff02e9 0x202c32646459006 0x19c63a986708c9b 0x19e2339c80f0ce5)) (q (w 0x1c440074679900e 0x1a26173838e801f 0x19520c4c3370311 0x3dc4bf468b92ce) (w 0x1a4600f81948d1b 0x236a34cc0230481 0x274234ec00b000e 0xa1c15b469f913a))) (q (q (w 0x1ade0e482a28d67 0xc4a35dc89d0c4d 0x24941c243138682 0x153c1f485528d7f) (w 0x1b4e4b484528d83 0x1b6e4c889e11375 0x6a236ec05106ad 0x1b6c3da46e181e2)) (q (w 0x181c37085b88db7 0xba41b186190f02 0x1134229803d05e6 0xe041bf84f909fe) (w 0xe2448089e106ca 0x1da43d287af1322 0x3e413e46e1866e 0x1b9e173811e8dc7))))) (q (q (q (q (w 0xfe2374c0c502bd 0x39429846f3878e 0x1bd649f81c281cb 0x1bde005800712fd) (w 0x2b2a37cc3b10aa1 0x173a37dc7b50a2a 0xec422e45cf83c6 0x1bfe1f18a2e8dfb)) (q (w 0x17d2383c30d0835 0x1a2c2264749877e 0x1dae173837e8d17 0x17623bac631056d) (w 0x167a2ecc515066e 0x3144bf47778a72 0x11243b584128ef3 0x734293476b8762))) (q (q (w 0x1e3e28485110f13 0x1eca3c9c307023d 0x2cc2024797823e 0x1ff601181588f37) (w 0x25fa438c6190d45 0x1b409b488980a2 0x226e083845e912f 0x154459cafd12fd)) (q (w 0xf1445ac45908ba 0xb9c1788796916f 0x2c044bf47978f62 0x231622b8a6f1187) (w 0x28ba464c0c5026d 0x145429845198a32 0xec4199845891ab 0x247c32d840906fe)))) (q (q (q (w 0x1e3a46bc90f0712 0x9420d478f8696 0xbcc01e865891c3 0x1b8427f88750702) (w 0xe8c3b487af066e 0xe2432d8ac10d52 0x1bde3d886f68dc3 0xbc43d984ad0f2d)) (q (w 0x1e5e04583b10802 0x126a473c3371499 0x23fc200844d06f6 0x2b041c4891f12ce) (w 0x5c17d437b921e 0x23d61c08875002f 0x156c53f48fd8746 0x24661d182249227))) (q (q (w 0x10521bdc3b906f5 0x25761d8895b817a 0x27461d182ed093d 0xec428483330899) (w 0x14c24edc08b095a 0x13e447e88750992 0x2274354865b0d72 0x1ed419b8ac10712)) (q (w 0x108c21685130062 0xdfc321801691fb 0x10b424a85f10702 0x28060a182b6802f) (w 0x10c450dc2ed0e55 0x1ee448c849f1316 0x1b44bf4a218746 0x4dc099804d1463)))))))) (q (q (q (q (q (q (q (w 0x1eac1dc8405015a 0x50c395870905da 0x81c15b42ed8942 0x29fc2ad824f0a82) (w 0x10b424b876b0c32 0x1194176841d1316 0x196c1d18a2108ce 0x18c41c488ff0cd6)) (q (w 0x1ee448786c90b66 0xbb63d787a50ed2 0x1d2c395814b0e11 0x127c250846b0862) (w 0xec4209414b8276 0x23fc0a582ec8ed7 0xbb63dc83a30712 0x1c22510c3d10825))) (q (q (w 0x50c50d4a338292 0x290e18184d89437 0xb9c525c0bd0831 0xe2447f89d0949b) (w 0x1ee44c584310e56 0x85616c821493a3 0x276a1c6c30d0719 0x111c3d384ad042a)) (q (w 0x27464e88918842b 0xcdc4edc89f0f69 0x138c3d980170606 0x196c2e9853109c2) (w 0x108c47e83891322 0x10b42f88643092a 0x119423387a50f5e 0x2f409848fd8a26)))) (q (q (q (w 0x296e256850894a3 0x5c19983370f6a 0x119c3d287af0f66 0x294252fc42308ca) (w 0x18c4ae845301d6 0x14c443783370702 0x174c0a58a5f09c6 0x26444b3865b11fe)) (q (w 0x10742348ac10712 0x1ad4218872b092a 0x1e943d7842d0556 0x1edc47e846508ce) (w 0x27443dc82ed1316 0x161410685648297 0x21be50d84a08d6b 0x52c1d1838911fe))) (q (q (w 0x15bc1e3854c91fb 0x1ad635a857e92bb 0x2946200844910e9 0x1ecc25486e113b5) (w 0x1ebc30c86950f6e 0x1ad427082f10f4a 0xb9c17482d10d9a 0x247c44a865b14a2)) (q (w 0x1e943d7890f0712 0x1eac232846908ce 0xbb44e887b911fa 0x30c20c414b8296) (w 0x7dc2b8854e85db 0x23f62a285208dc3 0x276e1af835d06fd 0xdfc01f80130b95))))) (q (q (q (q (w 0x2641e14a518706 0x294252fc401080e 0xba42008407077a 0x11e433e867f0556) (w 0x298607d81308cff 0x2641e18a510cc1 0xba41e1c401080e 0x18c53042e9873e)) (q (w 0xb42530c0ad0276 0xec432f808b062a 0x1e943d7840114be 0xf24045465f8f6e) (w 0x297e3d887a705ca 0x4d422f80511461 0x14fc1028a7e94c7 0x139c30c8695094e))) (q (q (w 0x1b242ab8a470afe 0x15fa535c90f112a 0x227a536c5310b2a 0x29ac3db865f05ce) (w 0x1da43d287af09e6 0x29ae3d9890f123e 0x6a2538c2b5148d 0x13ec19d8a7f11c6)) (q (w 0x145453884a90db6 0x1da43d78a6b0f6a 0x1a5456089310d52 0xaac30c860509c6) (w 0x11bc53684e109ce 0x22543d287af08e6 0x12844c885d3121e 0x1b6e1d1838911fe)))) (q (q (q (w 0x1e943d781410cfd 0xd444bf467f8ed2 0x1e8426e819108b2 0x10141d88539045a) (w 0x1d2c1c082e714c2 0x118c23a835d13b6 0x29142c284e10cfe 0x16cc30a87ad056a)) (q (w 0x196c4878895123e 0xe8c1c488ff0942 0x90c074872a8a73 0x10142c280ad01a6) (w 0xec4270832f065a 0xb9c3cb8a5d09b2 0x14e43db83c3095a 0x225448f87690f4a))) (q (q (w 0x128409d865b121e 0x1b6c1d1838911fe 0x52c3dc87ab1316 0x298429a840481a7) (w 0xd743a5838109f2 0x291433f847506c6 0x243c48f87ad056a 0x128432d8ac10d52)) (q (w 0x14e61d1838911fe 0x11e6155867d08f1 0x19f63d287af0282 0x128c20283b10a99) (w 0x1d2c1c084f914c2 0x19f423a836306ba 0xba415a8a450aaa 0x34c3da85390f6e)))))) (q (q (q (q (q (w 0x247c3b487a50f66 0x196c56086a9121e 0xe8c1c488ff0942 0x1ee43d5898b0db6) (w 0xf0a069c14b0f5a 0x22b41b984010a6a 0x1e9406984c705e2 0x1eac0a587b90ed2)) (q (w 0x225448f83a31316 0x34e1c4865b121e 0x26b40c88ad508bd 0xccc12189ad047e) (w 0x29140568a610702 0xf8c3a584050a02 0x1284069847107b2 0xe2448f865b11fe))) (q (q (w 0x1eac4c583a3121e 0x118c0a587ad0f72 0x14f404f83c081a7 0x228c459409f8a7e) (w 0x1e9c22c8351068e 0x3fc4bf45398f62 0xfc19f467d88be 0x117233fc38306fe)) (q (w 0x1d2c23183cb01f6 0xe8c43746db88ee 0x1e5e1c488ff01a6 0x28f2383c0cb0e0d) (w 0xd44172897f0606 0x21be3d887a7068e 0x5c199838d0cf9 0xfec3d287af0f66)))) (q (q (q (w 0x1074218872b0852 0x11dc3a5847308c6 0x15041d88538871b 0x16043da8a7f040a) (w 0x27c1c684e3094a 0xe2436488950cb6 0x18643c0865d121e 0x1e943d784730aae)) (q (w 0xfec23187ad0ed2 0x10c43958429085a 0x19fc00082fa871b 0x5c321864b067e) (w 0x10a421685f10556 0x28f433e4001892a 0x11d44ed874b05ce 0x13cc437800106b2))) (q (q (w 0x1e943d787b10f4e 0x22dc218872b07f6 0x118c3d6841d0f66 0x10641868ad48003) (w 0x5c199845f017a 0xfec23187a50f5e 0x10c43958429083a 0x5e3d983890cb6)) (q (w 0x180c53f81e70351 0x190c31b803d0a82 0x23d427e83b10af6 0xd7452a85310702) (w 0x1ed400b835906c6 0x1da43d787a70002 0x125421683fb06f2 0x2b04354890f0d92))))) (q (q (q (q (w 0x26442e983890cb6 0x118c06987b90f2e 0x151a000c14b0f5a 0x138c298801786c6) (w 0x1e943d784f305f7 0xd7427c45398f72 0x244c04f436386c6 0xd8c30c87810cba)) (q (w 0x429c87b5094a 0x264436486a90ba6 0x1ebc1c6890f1582 0x34c1fd87690f4a) (w 0x1254214842d0296 0x22d2000c7b90f2e 0x43db438d8796 0x34c3cb841d071a))) (q (q (w 0x60a587ad08c6 0x297a069c5cd0d49 0x3fc243414b868e 0xd4416c82db1412) (w 0x274229cc3cb0116 0x64412040018002 0xd4422f454792fe 0x12c610b84b08c07)) (q (w 0x149a32ec02112fd 0x144401881cd05b2 0x136a33ec4ad14b6 0x12723cbc4df0646) (w 0xe8c310440f881e 0x22ce199826090df 0x7fa45ac30d0831 0xa0413f89d18426)))) (q (q (q (w 0x15c40fc854e948b 0x297607e827e8ae3 0x3044bf4a61837a 0x29b6178840094d7) (w 0x1eca538c3b10801 0x6d42934a73913e 0x288253cc5110a12 0x244a546c2db0606)) (q (w 0xd5422f49138c32 0x2a561e78a549527 0x1bda54dc1fb0475 0x17343684ab98536) (w 0x258255fc5651577 0x2ac098496191fe 0xe0c24f806308ee 0x235c48088ff015a))) (q (q (w 0x2ae17889910712 0x14f42ca84e90a61 0x2ac22e84a70762 0x51407d85f30d46) (w 0x1cac3a587810c32 0x107c210847708e6 0x23fc250849f084a 0x26441c486c90ba6)) (q (w 0x1e943d783a3121e 0x1eec27980010af2 0x2e44bf40ab8f6e 0xd441c080630262) (w 0x1cac07d845f0666 0x4ec0a081430e96 0x1a8e1d189911202 0x25841c440ab8156))))))) (q (q (w 0x11f417248d78746 0x19c4bf44818902 0x258609a81330042 0x5043a5870901f6) (w 0xdc43c44ac58276 0x235a3c4c5090a22 0x2ae0558463158a 0x17be2f786050355)) (q (w 0x22ba302c0c71169 0xd44533897f060a 0x3ec22e845f068e 0x128423b841d0e96) (w 0xe8c1c488ff093e 0x1a8c3dd83790f62 0x60b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988371408379966),(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(11,307042076882518961542083969090),(24,1094505017351143598),(25,1139545412208287850),(69,1094503916161794222),(70,936844389535285384),(71,1121529911972389045),(73,21140062270),(79,916177787583101432530488442964),(82,30226244777575986504048658),(83,3468402267056396288026),(85,5111766454131707430829525345886270),(105,198468560125986),(109,55918722804413952234209420),(114,486445940669546558),(135,3468267142023601340442),(136,3468267142023601274906),(140,8670992145571644792974),(142,14832607381),(143,9150625517433353994438),(144,133602676686911),(146,1103484725191131290),(165,8966176086145422131374),(167,9262120995),(172,106663836205190),(173,106664104640646),(174,102266796671155),(175,15234842758),(176,220458792681506),(177,106663970422918),(178,106664238858374),(179,106664775729286),(186,107214464712872),(189,161631833481222),(190,161635054706694),(196,826976288808761382545797021775),(201,819750800968704134),(202,1035923583082487942),(203,1035927981128999046),(212,163831125205002),(213,163834346430474),(223,837765199746654346),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(244,247607957310063223078268256262),(248,11289668611578937106450),(249,34458075469069042502090770),(254,1135043461982617785),(255,133053122248883),(256,133053390684339),(266,57494040027610030316928122996459798619),(269,1135043461982617780),(270,1035945575462789254),(274,423388948413939774),(276,986403780672577675),(303,197367639392326),(304,1504258906229694538),(312,3468267141473241481242),(341,14647165200672710262850),(342,118209178165311),(360,14794739153262386675778),(372,3813882065134348640283395988509286263924736034),(374,972895730301067417),(378,10738647067),(379,12027664488512367419398),(380,12027736546106405347334),(381,500916249595990120877827675837286534676546),(386,5111749118437685796642383010062398),(391,963883583378350214),(392,1035941177416278150),(393,569518614656042153484305891522),(405,63174011941252126548869255),(414,12175256455500821782538),(415,12175328519691929477130),(425,981897982156300426),(426,1053955576194228362),(427,1053962173263995018),(433,1630361895557636173),(434,3514715),(436,120410617782426),(441,69519654639768265759965246),(442,118209178165386),(443,15839617219),(445,284754622187009192525403119678),(452,28723363902),(453,3481959),(454,8966108532151884112046),(480,12470404365078758055954),(481,31243321877580584061201579937868077580969868541986),(486,119861130461395),(487,133055269994707),(488,133055538430163),(489,133055538446547),(490,9187582049925356470422),(503,10738647179),(505,1693481561117065304),(506,118211594469511),(507,36574286084318489246695449),(508,1040450275608510671),(519,28413151358217949630693398),(539,101167352135815),(545,16242229475),(572,2515266406971510306941989988876316),(573,133056142303399),(575,9335079443522806939842),(576,8412710713539151020189),(595,194620672491619),(596,194621209362531),(597,194621209395299),(599,128658297348290),(600,1117027414004367539),(601,133056612294850),(628,1621361843598311496),(631,128108541313192),(632,136355079848104),(640,69519654639778161364762686),(642,70126220951341723301773506),(652,309517956739656724067249455138),(653,1135041812513849524),(654,1044962122311065769),(656,74961333870937287085834423),(657,138554371817676),(658,130307833036972),(659,138554371571884),(668,623995230714338377843613221003),(675,8523220018653834690698),(676,1094495670428688586),(687,73752592536779443454320793),(689,13724918087124272185396),(690,13724936101522781667380),(691,13724936103172250435636),(696,1139544311555645621),(697,1026940026280878283),(698,129204361674891),(699,1558314196654440474),(705,1121523315976364201),(707,1396182408629731366),(709,120408201453631),(721,12483739711),(722,936862535235330183),(729,28991799358),(732,14351864145614343323654),(733,8486466158039661658246),(734,14499438098204019736582),(735,101167352135833),(736,14647012050793696149510),(737,213311967100962),(738,963869287847886934),(739,14942159955973048975366),(740,3468267139824309649430),(741,15089733908562725388294),(742,224856839192610),(743,100615380738099),(744,3449143),(745,3481969),(746,2842939),(747,3547451),(748,309517352055422027111600873532),(751,3247018814125625311254),(752,3547417),(755,3350811),(756,3514653),(757,3547421),(758,216060746170402),(759,3911160132179350274058),(760,14499591248083033849922),(761,3187043),(762,2028466290842674116885172300431366),(763,247613398103517356857225396245),(764,3186983),(767,3350823),(768,3186987),(769,1058466873409224843),(770,127008090284167),(772,3350827),(773,3186995),(775,3383607),(776,3383643),(778,3547447),(779,1121529913046130869),(780,14942313105852063088706),(782,267427390867306544109615136794),(784,3246987288378746650656),(786,9262121027),(792,3547457),(793,3187015),(794,2028448957264014187361744988487686),(795,3318087),(796,133604756594787),(797,3318091),(798,2031741),(799,15052993570294320398402),(800,9262121061),(802,126453099315302),(804,3187019),(806,133050169081970),(808,1040455772629418119),(809,562999987106463776),(812,2028466291749516060052333485178886),(813,3514703),(814,95667646226570),(815,465545327549641549699088304010208299548742),(817,3394610785512663023642),(819,3468379743010140119065),(821,3514711),(824,85771169087516),(825,136348703965304),(828,128652122570858),(830,9298253517067185111214),(831,6775141880085588885621298107613254),(832,15705358563),(836,114363102478407),(837,12359741918334014865482),(838,95668048978054),(840,1035923583082487945),(841,36573991003984898638413904),(844,824256598411174023),(846,8412589094907325808808),(847,4464575988282283245624),(851,3383659),(852,3416427),(854,264948790558054204299589271594),(857,11806195462790361382941),(858,931043344219167655751412547668),(859,1135011022027186332),(861,21542715454),(862,8412670175645416308881),(863,12654889816365401161742),(864,133605831123122),(865,3023201),(866,3121523),(867,34760417784597621097512998),(868,3449203),(873,12654889822963007832090),(875,37782916783066031386492960),(876,120960977551499),(877,8966104026350414176349),(878,1053962173263995023),(880,1139544311555612853),(881,103366643826845),(883,9150625517433353994311),(884,124806851911818),(889,8966158070098450620623),(890,70729097265498520043225259),(891,98967724851368),(892,134156727500883),(893,70728580477395094286614588),(894,120960977158227),(895,289708195769706060924267692066),(899,1040449725516931207),(916,83572145831960),(932,19109680905699008494701080303833989126),(949,118761685827667),(951,100065155473462),(953,102263843504186),(954,1950092727538876448),(955,114852565067372739238002739),(956,100616992120970),(958,113258959781966),(960,14315123807345938333762),(962,119856029548634),(964,1135036313882042570),(965,7822338331541016494214),(967,9298217483321558556876),(969,74961924238814036929142984),(971,127008761258150),(973,103366625961301253300871193),(975,1135006073687965820),(1022,106663836246154),(1078,1094495120471548102),(1079,396360202884530208),(1080,13318999627365622546498),(1081,1504246261309063238),(1082,183623744045126),(1083,196819561537603),(1084,196819561537571),(1085,8412692695292954902722),(1086,113813010628679),(1087,113813010628689),(1088,113813011112078),(1089,1058466873409683663),(1090,3383655),(1091,114912858316974),(1092,111612108333190),(1093,4464634540025644253246),(1094,1117019161626460249),(1095,932357836364718222),(1096,932357836364963985),(1097,83572548378713),(1098,3449209),(1099,87970997739655),(1100,1117012018828288152),(1101,120960977551547),(1102,27716730942),(1103,1094503917638443206),(1104,12215238719),(1105,8412692696941886718105),(1106,13892706439),(1107,1544786355409322016),(1108,3088737),(1109,36573806496004065898790937),(1110,1693419988130259032),(1111,118761685827719),(1112,25300811838),(1113,1504313882884890703),(1114,1040450275608019079),(1115,8117553799512282800302),(1116,1855549574715605048),(1117,23690199102),(1118,423386748853665824),(1119,1914086473058533414),(1120,3088743),(1121,936862535503954058),(1122,8080624278169261031579),(1123,68916778559838786648817806),(1124,100616052523143),(1125,990912328437907595),(1126,1040440377856114857),(1127,1058448728514674830),(1128,12483674175),(1129,1094478076094898346),(1130,1657393389530579024),(1132,1044962120431952007),(1133,106664641511558),(1134,8043712770668483002454),(1135,118209782169742),(1136,968389378673074311),(1137,14020088512500382261301),(1138,118211527385238),(1139,32342234076958386819817534),(1140,2629947),(1141,7490080713748104462364),(1142,1044962122311065775),(1143,968389382498762887),(1144,118208238657678),(1145,118208238665881),(1146,6775131975356348764950071230414920),(1147,113811198836890),(1148,117657006293078),(1149,100065155792950),(1150,5030644245775483433262286930231479),(1151,3514721),(1152,3481935),(1153,2892123),(1154,3416379),(1155,138547727220860),(1156,837755852756664378),(1157,15201252119507528024096),(1158,1040449725382910154),(1159,28186492990),(1160,1139531116141191322),(1161,2454461274771351941361429457158178),(1162,14765744323),(1163,689133765377704022),(1164,423388948413931582),(1165,18740564065547416412356630),(1166,11843088949288445984790),(1167,3449175),(1168,3383639),(1169,100064820248630),(1170,2810191),(1171,96218878427275),(1172,1117010367546572857),(1173,1040432131183337622),(1174,1117010367546597430),(1175,2892119),(1176,3416445),(1177,113810192154763),(1178,990912328437547147),(1179,96218006110347),(1180,133606032556210),(1181,16309330098),(1182,66196621656208826298458254),(1183,103366643826827),(1184,842270997189091467),(1185,120409073827982),(1186,117660227199034),(1187,9597706318),(1188,968374535266058374),(1189,102814740168794),(1190,129205167055014),(1191,96217603424395),(1192,102816082477195),(1193,14430003350),(1194,100064820248639),(1195,842273196279382079),(1196,113811198787734),(1197,118761685926041),(1198,1139544311555875029),(1199,127005875363982),(1200,95668250296465),(1201,3383631),(1202,2892111),(1203,3416411),(1204,2842967),(1205,12654889823513367691290),(1206,2941271),(1207,990912328639307915),(1208,1040432130981970062),(1209,138548934582331),(1210,1089973374874959933),(1211,842269348726947979),(1212,138550143320125),(1213,15503745190),(1214,1612355193964904486),(1215,11678072966),(1216,116560246309013),(1217,16309330130),(1218,102816082411659),(1219,113812004266123),(1220,23019110462),(1221,136353804566617),(1222,129206173802669),(1223,14295900304),(1224,28454928446),(1225,1040445877024571527),(1226,3383667),(1227,86321998798998),(1228,118208037339289),(1229,1711436585058926652),(1230,14698438810),(1231,102816753819802),(1232,102816082665614),(1233,87971266175115),(1234,1094477526070509718),(1235,3416435),(1236,936862532081139847),(1237,136349642858551),(1238,100067236061241),(1239,133054732320863),(1240,113261912252470),(1241,1117005963661353015),(1242,120960977617083),(1243,14631419999),(1244,1711436585663029340),(1245,1630371791766306890),(1246,94904920018759747295854618),(1247,14020088512500852293692),(1248,1062978719844098255),(1249,10335928343),(1250,113810192121991),(1251,129207784136843),(1252,1058466322848465038),(1253,129207784038539),(1254,14362984543),(1255,113261442883662),(1256,133053592027315),(1257,129205167054990),(1258,136352528539703),(1259,13651108582383788974135),(1260,76472970792326687528386754),(1261,12322848430735546228806),(1262,13826023519),(1263,626466576804567740071324213442),(1264,3481963),(1265,2332742054721694239882280083734554),(1266,103915594293390),(1267,94904919870141509616984090),(1268,14631157855),(1269,113258959781983),(1270,62870083174197565844455560),(1271,986402131606118542),(1272,15975159623998677336106),(1273,932333644021956751),(1274,13892960399),(1275,1695887),(1276,1693488158186602552),(1277,11678113927),(1278,1693481561116835896),(1279,11437733460926311882774),(1280,1441185969646010393),(1281,91819556847751),(1282,113810661916807),(1283,972895730905194646),(1284,1094495120404332698),(1285,3449191),(1286,1040449725315760270),(1287,96218006012043),(1288,118211594215559),(1289,8412710712439907877058),(1290,114363102478511),(1291,968389382498336903),(1292,1116994424494465176),(1293,14429831201),(1294,13872496542762007986201),(1295,833265998702682264),(1296,8929206035155875692742),(1297,1914089222441615402),(1298,113813011087535),(1299,1035929630799093894),(1300,69519986937908557633470598),(1301,8486326530506415587462),(1302,1094477526070542490),(1303,30226244885683271100694562),(1304,95667243573386),(1305,11678261401),(1306,1103503417425625244),(1307,13825851487),(1308,113810192121995),(1309,1094495120471548054),(1310,68916704736828746720551047),(1311,1058466322915647686),(1312,1094498968359362743),(1313,1044962122311327945),(1314,1089973926376063130),(1315,37783396492988639521259576),(1316,423388948413792288),(1317,118761685827737),(1318,118761685459015),(1319,562999986703908926),(1320,67963555842068352477073370509482319890),(1321,127007620407462),(1322,70730278001252019864174786),(1323,11806479191216153165853),(1324,120409141239986),(1325,1094504467595583690),(1326,846779545692643467),(1327,8966176086145489240238),(1328,1058449279075721355),(1329,8117553776418847146129),(1330,264948790558054204299589312554),(1332,1040449725517127830),(1333,968369587665166474),(1334,103366958029716727928602703),(1335,114363102093451),(1336,12618523257621661278278),(1337,8966176093291911954534),(1338,1139539913509281994),(1339,114363102011463),(1340,9298217483320551882939),(1341,84122707042446),(1342,113809722359953),(1343,222108060123170),(1344,68457777351548898939083333834094690338),(1345,1099011914909311159),(1346,940931152261170195635915628576),(1347,11806443162419402809376),(1348,114860939934226996479623248),(1349,202317388111945),(1350,8929264583050610270409),(1351,120407261945998),(1352,120407060521102),(1353,70730278001249820706291850),(1354,4908922546521090517159659309727938),(1355,62480003950570510207043353807260409878),(1356,693638465322098827),(1357,1094477526137757862),(1358,783711007826690187),(1359,102815746965565),(1360,1544801199554494520),(1361,299612622815301353684894941206),(1362,1612355193965133894),(1363,1396146674501828630),(1364,202317388120143),(1365,3468397761806159052829),(1366,11678220321),(1367,8966176068551893532811),(1368,12986931214640310984736),(1369,12987052815129656950809),(1370,423386748786556960),(1371,11678113931),(1372,9334903784443024359592),(1373,205065629892642),(1374,59485042142221567771490253207658119174),(1375,37481017459632091190165538),(1376,27918057534),(1377,4612109405175033364509),(1378,14698266657),(1379,851283145587925083),(1383,4612208495364099768382),(1384,1585318752055582752),(1385,139102583636057),(1386,120408201453702),(1388,113811131588747),(1391,13872496536165005320217),(1392,118209178165272),(1394,10335993889),(1399,423388948413792281),(1404,10335928353),(1405,36573474423075646063656985),(1406,118761685926023),(1408,114363102478471),(1411,114363102478510),(1414,8486331036855090659496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8c351c8bb093d 0x1eac182846311af 0x2adc1ba4a678156 0x4ec3d58133026a) (w 0x115457e8ad49593 0x299c48c841d1592 0x2ac3d5830508c6 0x19fc32487808157)) (q (w 0x1084178835d060b 0x11561ee83a304c2 0x235a324c5b50001 0x118c241874b0282) (w 0x1eb432480aa91af 0x21c643884e88157 0x128418e846f08e6 0x174c47f8531093e))) (q (q (w 0x1c22533c9910712 0x2b2607d8133028e 0x299a565c9790b41 0x1ebc26383a30a2a) (w 0x1ed400085790f4a 0x165427c4a678f76 0x3ec0a38a62959b 0xccc566853c94c7)) (q (w 0x3ec22e845f0762 0x23fc56884770e96 0x2b041c486c90d52 0x299c3d984a5121e) (w 0x1edc3dd87b50f5a 0x14432e4a678156 0x3ec564845f026a 0x1eb4533813b155a)))) (q (q (q (w 0x2ab6531870894cf 0x90411f82110401 0x2b3606281911593 0x2a22533c64914cd) (w 0xe2449888ff0a2a 0x118c1d187b51582 0x2ac53388d70f76 0x258438440ab8f5a)) (q (w 0x15ce1f2857291af 0x10d621c843505c9 0x126a521c4eb1485 0x1412533c46f083e) (w 0x28ba544c4d90642 0x1e943d78a8b150a 0xdb443d4a858ed2 0xf3c22c43ed87da))) (q (q (w 0x2b5e14482b690f7 0x2b6e298831d10e1 0x9ea53ac34714e9 0x14b42d04add83fe) (w 0x170c30081a895c7 0x243c364853c8353 0x2b9e27084d88c03 0x28cc22780eb11ad)) (q (w 0x1094395838906ca 0x11a43db83b906f6 0x1a8a1bdc0ab0f76 0x1eac46bc3a31436) (w 0x2ac3dd846906f6 0x286c24f40ab8c92 0xa7c15086f686f7 0xa8629484f8853f))))) (q (q (q (q (w 0x11421dbc3b70e91 0x12823a4c49d1206 0x11a448c4ae98286 0x29b61dc8a6c95d7) (w 0x102c04549899312 0x227c25683211512 0xf542a7440b8f4e 0x7ec0da827a87ab)) (q (w 0x13ac0a5867c9513 0x1b0e361849e8297 0xb362b182cd09d1 0x2bb61b8836b08b1) (w 0x2ba21b6c36d05c9 0x2ba612d872b084a 0x2baa578c1fb04f9 0x1b6c48c4aeb883a))) (q (q (w 0x2ac57587ad083a 0x18ec1d1867e8db7 0xe2c26684ab0d2a 0xbc420086691202) (w 0xd641a38a5b0f66 0x22c0188a5f0762 0xd663d6853309e6 0x1ae431dc3a311a9)) (q (w 0xcb41ac87b5113a 0x2ac575841d09c2 0xf0a1acc6db0f56 0x246432d866b08de) (w 0x23561d182f10712 0x107429987690f4a 0xd6420587b315d6 0x1b6c3d583790156)))) (q (q (q (w 0x15b40fc855086b3 0x11cc17488708817 0x18ec46a891914ce 0x227435c86830746) (w 0xba61c4866b0cb6 0x1b6c3d583590f6a 0x1e943d787bb15d6 0x2ac29985790ed2)) (q (w 0xd66324841d0002 0x852324c10704fd 0x18ec29887b50a26 0xe2435c83650746) (w 0x2ac1bc84e1113a 0x11a446b421588d2 0x127a36dc7bb0f56 0x15542cf83a30566))) (q (q (w 0x107c19a861890e3 0xec4200844d0842 0x13cc255854d0d2a 0x18d246bc4a30a66) (w 0xe7c1cd803b002a 0x15dc1c283b30776 0x11a419b88e70312 0xbc41c483650cb6)) (q (w 0x1ed443888d6802b 0xbc426684d1002a 0x1b9433583651416 0xe2448787b30d06) (w 0x1ebc2708215113a 0x11a405587690f4a 0x113c0ae86f8802b 0x9744b080eb01f2)))))) (q (q (q (q (q (w 0x50439587090e96 0x127c57484250276 0x2ac2c883a31232 0x227434183590002) (w 0x146210ac38906ca 0x24645338421051e 0x1da43d287af0746 0x15542cd859f0d06)) (q (w 0x22743728015042a 0x563dd86db08d2 0x85617382f114e5 0x1eb41d18ac5093d) (w 0x18d644e8683002a 0x52c3d9845511a9 0x1e943d7863b0f6a 0x1ae43dd85330ed2))) (q (q (w 0x1eac1c4865b113a 0x431a8463071a 0xd6405580150f5a 0x1084155414b89c2) (w 0x85433f865f0c96 0x14cc3d287af09e6 0xaae14785cc842b 0x125c26384af1509)) (q (w 0x1ed428a82e915b6 0x1ebc3d383a3042a 0x14cc2bc87690f4a 0x227437286b90c4e) (w 0x11bc1c4866b0cb6 0xe343d587bb08e6 0x1eb4000863508c6 0x52c1ac80ab002a)))) (q (q (q (w 0x1d2c0808134802b 0x2ae2055c13b0282 0x16d400a414b8432 0xf342a640018002) (w 0x8560fd8b0c802b 0xe4a174c4ad1485 0xccc344435980ea 0x1d40a3813488ab)) (q (w 0x100422a844c8c6b 0x21ea22ac9210c22 0x192e3c7878905be 0x101422780ad05e9) (w 0xbd609d866b06ca 0x136232fc2b30df5 0x1d409a4689860e 0xe2417a8a488db7))) (q (q (w 0x1eac438c3b905eb 0x107450d865291ab 0x23563db841d11aa 0x298a46bca1b1491) (w 0x1d2c38484410902 0x1e9c0a181410e56 0x23543d68a490f62 0x110620e85b50f76)) (q (w 0x10620dfc1cd037d 0x25fa2d2c3090b4a 0x1ea246ac07100d6 0x159a4b0c001160e) (w 0x290e29e85430412 0x299e09d89f50269 0x299a539c9f50729 0x10943cd4a6781d6))))) (q (q (q (q (w 0xe40f685ca8f37 0xdd432385430f42 0x106417b83b10186 0xb9c18b801d0826) (w 0x1da43d284cd099e 0x22241ca41ed8f56 0x191e183890d0b4a 0xe9c1d2852d1501)) (q (w 0x194c44e8683093e 0x1da43d287af1436 0x194e3d685b50f76 0x1ea45278333160d) (w 0x25fa444c3b90002 0x27d41ca8a858616 0x155412185909573 0x2b6e1a78ab8958b))) (q (q (w 0x1a0c2278a67093d 0x1ea4560889d12ce 0x1a3409a4a678002 0x5041cb874b0616) (w 0x2222574c13b13ea 0x1eac1dc8a670732 0x16d43dd87ad0ca6 0x27043da46538f6e)) (q (w 0xe9454085130a2a 0x2924341849f074e 0x1e943d78443113a 0x222600087a90ed2) (w 0x27061a589f71419 0x191c575c3990d45 0x43d48a1b1112 0x192a444c5b50f76)))) (q (q (q (w 0xd2c4b0464b8696 0x2bd600087a915e7 0x1e8c48589f50155 0x1bec28a889d0512) (w 0x1eec00087a90f6a 0x242e1d587088157 0x2bac57a4af785ca 0xd2c325844315d2)) (q (w 0x16d432988890156 0x2ae22080010f52 0x11fa220c48108bd 0x197420d46539216) (w 0x1a0c308844d0762 0x228c3958143093a 0xe541998343069e 0x1ec43d38307121a))) (q (q (w 0x197620e80010f52 0x1014200801b05f1 0xbe61ba84188037 0x1444444c04f0725) (w 0x1974323490b869e 0x263a32ec0010f52 0x263e1838a2111aa 0x288600089f50f51)) (q (w 0x10c420c8a6b0e55 0xd3c1128a6b883a 0x19741cc8a21141a 0x1ee400087a9060e) (w 0x25fa32ec7ad0156 0x127420e85a58b4a 0x43d4890b1436 0x28861c488ff0886))))))) (q (q (q (q (q (q (w 0x23fc510839906f5 0x16921bdc65d0712 0x27043d445a59216 0x27061bd865d8002) (w 0x230e1a5890b1185 0x138c2988a1b0d85 0x230c1cc85130f66 0xd2c4e084430a12)) (q (w 0x1ea405587b906f6 0x2b6c574437b8002 0xee422a8683093a 0x117a22ac0010f52) (w 0x1b0e1a58883118a 0x1edc22a8af30f59 0x11563d580010f52 0xec420089f710f9))) (q (q (w 0x89243ec34b1106 0x115622a82258732 0x142436185a90c95 0xe6434948c38696) (w 0xd2c28485131186 0x1ecc22188710f5a 0xdec3d5898b08aa 0x1ee43db80010f52)) (q (w 0xcb408f437b8156 0x2ac3d8864708ab 0xdec2598689060e 0x1a4e00087a90f4e) (w 0x1a4c19480ab0f25 0x1ea41bd84b30d12 0x1a4e3d387b10002 0xe541a6802312fd)))) (q (q (q (w 0x1eb23c9c307121a 0x2ae43d4487190e2 0x1ea44b0834d0002 0x1edc3d588710002) (w 0x2ac349898b044a 0x7432182f6844b 0xe942ac84cf0be2 0xdcc28084e3074e)) (q (w 0x1ecc00087a50f5e 0x106a349c90f1416 0x14422683750762 0x21c61c783950666) (w 0xbe2349c6930935 0xe3c1a0834d1146 0x50c39587b10f4e 0xe942ac891285f3))) (q (q (w 0x1e943d78501074e 0x262c24d88c38ed2 0x227434186929227 0x25862f886428d27) (w 0x1ecc00084e303d9 0x107448786c91416 0xfec34984310e56 0x129444e86831226)) (q (w 0xdec3da82250f66 0x2ae3db80ab0f72 0x16120f6c3a5145d 0xccc1c942258a5e) (w 0x22c1d88a4f11aa 0x22a1bdc87105fa 0xbe41e5869385fa 0xe241b2837b0f5a))))) (q (q (q (q (w 0x43d487bb0156 0x126c3848399093a 0xc044bf49139176 0xe4c1ca834f1383) (w 0xbd41d8808b13ea 0x126c1cc80010f52 0x1eb41a58b0693eb 0xe6448987ab13ea)) (q (w 0x1ea405588bb0936 0x1b4416649138002 0x83c29885cd0d4a 0x1a964fb8138859b) (w 0x50c323843d0e55 0x1864367856293eb 0x22ec32f849c9437 0x296a32fc7bb1226))) (q (q (w 0x257401882e50686 0x12b43d887a705d2 0x10f437982e485d3 0x1c2439583a90756) (w 0x1ec43d3814313ea 0x1ee42da865e8de7 0x126c1cc88709227 0x126a438c68306ca)) (q (w 0xd6217cc2f90732 0xd2c33e43598666 0x23bc29c897e93eb 0x14e61e5834b1106) (w 0x23be1d283a7145d 0x47c194832d0b49 0xc1c3d884ad113e 0x28860648a688b4b)))) (q (q (q (w 0xc1c44e88710711 0x2a5a438c0010f52 0x1a1c30a8895135a 0x127254bc7a10d1e) (w 0x2b40648a9705f2 0x21c43d683cb14d2 0x1ea40558913060e 0x1b9c20042f98002)) (q (w 0x153400a83b105b6 0x1ec434189210066 0x15e43d580010f52 0x1b9e25684f3088e) (w 0x1ec416d8a85023d 0x242c55c4871895a 0x12b4373849b0732 0x13e2373c0010f52))) (q (q (w 0x12a435a852906b2 0x1e0416885f30d9a 0xe641d283a70e12 0x1a0c36a86a90936) (w 0xbd444e8ac10766 0x1e943d786e70f6a 0x1ea426385930a66 0x25fa168c7ab0002)) (q (w 0xe4c18582f5869a 0xe643848075072a 0xb443d688bb0936 0x244c00087a905f2) (w 0xdca168c0ab0cbe 0x29c217cc5010c72 0xb9c1c482f90cd6 0xe643848075072a)))))) (q (q (q (q (q (w 0x43d488bb0936 0x4da17cc8d70f56 0xb4417c4359815a 0x286a168c0ab1226) (w 0x166c166820f074a 0xe64379849e859b 0xec452742f98c8e 0x2a1444f84eb0116)) (q (w 0x27d4199834f0f5a 0xb32275c7bb0cfa 0x1bec44e86b90dca 0x1ebc27587b50a2a) (w 0x131c29987690f4a 0xbe43d5841f0842 0x10743dc87bb1176 0x158a166c0010f52))) (q (q (w 0x83c1ef82f99576 0xf7c50d44eb8b36 0xd3c1c94501841e 0x197e46a897f0c73) (w 0x14062d085010b35 0xdea2cdc6930825 0x1c243d887a70d7a 0xe241b2859b078e)) (q (w 0x1ea43d585390f5a 0xb4420e80ab0002 0x293c3d6437b8f76 0xff41c783330696) (w 0x1a5425584cd05ce 0xe9428086190a52 0x13cc3d287af0732 0x197a1fec41f0842)))) (q (q (q (w 0x23541d583950602 0x22c1d88a668a03 0x1c2400087a90a02 0xe4c1d48a5e8117) (w 0x1eb41a588d50a02 0x282c1fe87090116 0x14cc44e890f0dca 0xdec00087a90f66)) (q (w 0x2ac16887bb059a 0x1bec37284ea8117 0x22c3da8515113a 0x14cc3b487af0f76) (w 0x1ee42da82d10156 0x1cac1838a4a8117 0x10742bc898b0862 0xdea166c0010f52))) (q (q (w 0xdee168808b0846 0x1ae429883a51501 0xdec3da8515113a 0x1da43d287af0f76) (w 0xb343d984e3085a 0x223a1bdc08b05a2 0x140446a82e50686 0xf1c38487b10f4e)) (q (w 0xff600087a90b36 0xdcc267801d05ed 0x256c1d8844d09ea 0x14c428b85f10c86) (w 0x1ecc27187a50f5e 0xe241b2889d0d72 0x13ae000890f1416 0xccc1c884110271))))) (q (q (q (q (w 0x113c22688d501d6 0xe64384895b0762 0xff43da842309d6 0xe241b2842d0852) (w 0x15e44c584310e56 0xb3400087a9083a 0x21b44ef838c859b 0x1eb21fec7b10f4e)) (q (w 0x262c1bd83fd059a 0xb4420e808b0af2 0x22e05580010f52 0x2ae1fc85450d11) (w 0xc1c48686dd0729 0xb4602a8134859b 0x7c21bdc8b10b09 0x186436743fd8c1a))) (q (q (w 0x14064fb839689d7 0x21f2294c30b072d 0xe6425086831242 0x1ea404584630d86) (w 0x69c27f45398002 0x11dc556874a8a8b 0x22c23487ad08c6 0xf941e8459b8f76)) (q (w 0x25fc0108a690c1b 0x2434323839500a2 0xf9444c4643860e 0x31c51e8a69116a) (w 0xe5c1a1834f12fe 0x1e9c32185b513ee 0x43d483070f62 0x47a321c7ab0b36)))) (q (q (q (w 0x191c196865f8b6a 0x227434184a10732 0x1e9c32184b309b2 0x1ea4183859b0f62) (w 0x1ee2321c7ab0002 0x1284461867d8b6a 0x1a4e2cd889d0d06 0x29aa321c7b70c86)) (q (w 0x16d41cb87b9069e 0x10741838647131e 0x125421682fa8c8f 0x1ecc44e86b90cfa) (w 0x1e943d784f30c8e 0x22c3d684650b26 0x197a323c0010f52 0x10743d88307151a))) (q (q (w 0x166c1b9867c8cbf 0x290a33ec7b3094a 0x7426784e30ed6 0x186431986cf05ee) (w 0x19f417383170f02 0x166c2c987a50f5e 0x1eac045846508ce 0x269c252841d0002)) (q (w 0x1ecc4878a0b1582 0x191c3da84b30cbe 0x1ea43d387ab0c86 0x1eb43db859b0002) (w 0x115622a84d88c87 0x6e3c086330035 0x1c22323c66b0d95 0x1284200839914ee)))))))) (q (q (q (q (q (q (q (w 0x22741c486830cd6 0x190c1dc80010f52 0x6a32fc7ad0f6e 0x1a0c33584a1074e) (w 0x1e943d7889d0712 0x16d42cd401b8002 0x190c1fd865f1316 0x284406481928c87)) (q (w 0xd04280465f94d2 0x1e9c32f83c505ca 0x67419483070f62 0x12cc34484df0f26) (w 0x190c3d383070cba 0x14e232ec0010f52 0x1eac2cd864315a6 0xe6445e465f8cba))) (q (q (w 0xe541858ad48cfb 0x1a0c25089f70732 0x118c1d8845d113a 0x43d486430116) (w 0x13642ac83f28d2b 0x10041af82e70036 0x1a0c36a866b0942 0x16d43dc889d0712)) (q (w 0x131c2cd808b0d2a 0x1e9c259865d0f56 0x197456987b70cbe 0x1edc349835f8b36) (w 0x19761b782e487e7 0x29d417280bd11c9 0x118c3d887a70d86 0x29aa32fc0010f52)))) (q (q (q (w 0x12941b982e71196 0x22dc395865f0f6a 0x16d43dc898b0862 0x43d487b708c6) (w 0x110c3d9859b0c86 0x22c1f9841d06be 0xba617485a486bf 0x16bc1b7836b1219)) (q (w 0x14842a588cd053e 0x1ec416c82df023e 0x2bda14fc3070b6a 0xa7c1668a21078e) (w 0x1d2c23187b10f4e 0xba404587ad08d6 0x166c00087a906be 0xdce47e811e853f))) (q (q (w 0xb3419383290155 0xa7c2b7837305b2 0xba418385b50f62 0x43d4859b06be) (w 0x225411284a08157 0x8961c4890f11fe 0x16d43dc80ab135a 0x2b8420c40ab8b36)) (q (w 0xc1c055841d0862 0x16d43dc80010f52 0xd3c52d40ab8b36 0x5416d88710062) (w 0x16d427984ad0066 0x12a415086b48063 0x1e0430c85f30d9e 0x225435484a1074e))))) (q (q (q (q (w 0x243c560844911fe 0xc43da801b0712 0x131c05587ab1316 0x43d487a50f5e) (w 0x119c1af85330b26 0x1ee404587ad08ca 0x1ad200dc59b0b6a 0xe9c30c86cf1162)) (q (w 0x1602018c8bb0942 0x93c15b80ab841e 0x227444a86270b9a 0x119c216863f121e) (w 0x138c01884e308ca 0x16d43dc801b0f66 0x1ebc3d6846708ca 0x164c04587690f4a))) (q (q (w 0x6e2cd835f0a66 0x25fa018c37514d1 0x257422282fd07ea 0xd044518031095e) (w 0x16d422c896f1106 0x1ec43d3838d0796 0x166c1af808b08c6 0xc600087a90036)) (q (w 0xd0448888c508b1 0xb9417f8a72853f 0x118c3d887a7053e 0x1ea400d859b0116) (w 0x25bc55c429f8002 0x22c231829f0792 0x43d4801b06be 0xc42cd8ad30cfa)))) (q (q (q (w 0xe541a689c0853f 0x27bc17283ab1102 0x1ec43d383c911aa 0xeac18083948543) (w 0x15bc17288d512fe 0x11644b7854d0682 0x14e425787090542 0x22c23187b10f4e)) (q (w 0x1ea400d859b06be 0xc43d5829f0002 0x6e2cd803115a6 0x1002018c3b90809) (w 0x2e4346429f8772 0x50c3958a7d0c6a 0x6c045846b0e96 0x1eb438480010f52))) (q (q (w 0x1d2c045846314c6 0x6384801b0282 0x102200dc8db04f9 0x21b2045c44d12d2) (w 0x109c3dc42a185fa 0xba632d86ae859b 0x4da180c4770dad 0x69427d435f8176)) (q (w 0xdd6077844e86e7 0x5621c6c4250f55 0x63c25743c7804e 0x1cb21f9c1b903be) (w 0x11dc24e842514fa 0xfd6245862f11fe 0x128c29a854d0fa1 0x100426685550762)))))) (q (q (q (q (q (w 0x1f4c49684e3115a 0x122c1fa87d50b6a 0xc2c18487cd0f8a 0x2214490839505ce) (w 0xfd631588950c4e 0x1e8229cc1df0f41 0x2aac3e3454b80e6 0x40c082874d0b46)) (q (w 0x26142d1456f81ee 0x2ad43e1459b9142 0x117c028834d0b36 0x29222d2c56f08c6) (w 0x248c47d85a50b36 0x1e8447d81dc8b4b 0x248c47d859a8c87 0x1d340a3870a8b37))) (q (q (w 0x4d4524846b0cbf 0x16943e3859b11f6 0x4e22b7c9230ade 0x1f14082834d127a) (w 0x26c4244848b0f8e 0x6ec28645a58ede 0x248c2d2856e8cfb 0x1a3602b86428adf)) (q (w 0xf8410580950149 0xadc089844f01aa 0x1a0c31885eb0c22 0x1f0a04ac2870d1e) (w 0x127c1cc8a6f0746 0x1f1c235856f012a 0x4143a687bd0b46 0x1db407580f70206)))) (q (q (q (w 0x25649185a50f92 0x44c1b083e10bed 0x1cc38540a5822a 0x9443e940d58f42) (w 0x82e05e872c822b 0x1f521b0c1b90501 0x17de3e983e18b6a 0x1f4c49684310415)) (q (w 0x1a4e25685108417 0xccc19b83970f85 0xe5c1d483568d2b 0x14c32143a9872a) (w 0x35429c80271246 0x1b0e06a85388c87 0x6940ee46cd804e 0x175c3d0826f0daf))) (q (q (w 0x1ef414385a301d6 0x190c09b81470e9a 0x17da36ec70b01aa 0x128424f843108ee) (w 0x14b423b85a08bef 0x1ef414385b50faa 0x190c09b81470e9a 0x1b74378870b01aa)) (q (w 0xe8c1fa87c28dcf 0x1b9c3e98251056e 0x52439685f70732 0xa1c2d1813b012a) (w 0x4dc0a3874d0f7a 0x1a3c38580d50c86 0xe5a1fac1070dba 0x1f1450b830908ae))))) (q (q (q (q (w 0x2541fa89b10916 0x35432181370276 0xea44e987a087eb 0xea401585388753) (w 0x11421d4c00501aa 0x6e430887cf0d2a 0x1e842fb81dd0d06 0xea43e1802b0746)) (q (w 0x4ec07580050216 0x1d3423581490e5a 0x1f1c24486c3028e 0x354321813707ea) (w 0x4dc09d80950e16 0x248a04ac0d50c86 0x169449143a981ee 0x254366813887eb))) (q (q (w 0x6f4140453981aa 0x248c29c868c8b4b 0x17de06a83930a72 0x25409a813b0add) (w 0x1c2a321c53901aa 0x14642d0468d8292 0x18c449882b7049a 0x1efc24f868f0d0a)) (q (w 0x1cb409d87c90eda 0x4d429c859b0d1a 0x1f1a2cdc0d5012a 0x2542318469126a) (w 0x10bc215859a8d1f 0x35409a868d0e5a 0xa4432f459b812a 0x248c347859b0d1b)))) (q (q (q (w 0x35404a81350c86 0x17de2fb83990a72 0x15ba1fac53907e9 0x190e2da820b8416) (w 0x4ec09c85f70faa 0x14e406a8095026a 0x82c09c45f787ea 0x25406a81350276)) (q (w 0x11dc32f420b8a72 0x4ec2b783f50b36 0x14e406a8095026a 0xf842fb87c30746) (w 0x190c09c420b8416 0x35404a81350276 0x1a343ea43e18a72 0x25409a820b07c2))) (q (q (w 0x8342cf40d581aa 0xada105c28f056e 0x2242126c285049a 0x41c23043e18686) (w 0x1f2c00589228a73 0x166e080827e8adf 0x15ba2fbc46b0cc5 0x128c573456f800e)) (q (w 0x197e14e827e8c87 0x9fa346c06f03bd 0x1f41cb468f8372 0xa7c1dc896a8d2b) (w 0x1b3604283948d87 0x77a36ec36706ad 0x240c22646e7804e 0x1afc53646f1893a))))))) (q (q (q (q (q (q (w 0x1b4c53646bf85e2 0x40c49146d38772 0x142c1b583528de7 0x2140ee46fb8a22) (w 0x13ae27586b48ed7 0x77a2b7c7cb0add 0x230426846b580ee 0x1db612884e30b0a)) (q (w 0x7e60fc856d0a9d 0xb922b6c18303b1 0x5dc0ed42ff85fe 0x1e4e23f845c8edf) (w 0xe5c1f6804d08b5 0x14fa22dc34d071e 0x85c0ff47c983d6 0x1f3e1e3841883ff))) (q (q (w 0x246a436c02111b5 0xa8a438c5b1048e 0x1b5c4de487d8426 0x223e0bb81de8daf) (w 0x1062448c2390501 0xf9c1b648998c1a 0xc7c1b6c46108be 0x22c60b481c4913f)) (q (w 0x154c2a6821702b9 0x289436e8394916f 0xe542b984188dbb 0x15ce1848a17144a) (w 0xa1c123891d056d 0x14c0ee48bb8b62 0x230e08289ea9183 0x26dc09b8135018e)))) (q (q (q (w 0x1fc4f548c5939a 0xc42462c8c500f2 0x232e20d84150642 0xf2c2a682170aa5) (w 0x23340ae8552919b 0x62c0eb48cd8796 0x10f4123873491af 0x186c2e8822b1366)) (q (w 0xf2c4d786d703d6 0x5dc0158a110832 0x1f6c07585b103be 0x20540638139020e) (w 0x12344db807f0916 0x1b5e0db8a448c37 0x23f624689cf03bd 0x562461c8c3136d))) (q (q (w 0x240e30d88fd13ba 0x4ec0a388bb0ea9 0x2f439a87db0e26 0x4e4056848b102a) (w 0x23f40bb890300f2 0x1234462861b1186 0x23f60dd81dc9177 0x9fc0f1828310e1)) (q (w 0x1cd445d81b70502 0x1e409c80ad017a 0x205430d88c31206 0x231409d848b091a) (w 0x22ee0c581de8c37 0x26c446281291186 0x1fc4a448c38c36 0x32446188df00f2))))) (q (q (q (q (w 0x123440a861b1362 0x63411f461b8916 0x4e420884609187 0x23161a68a25010a) (w 0xc7c462882b06d9 0x341a68a25142a 0x78218fc61b0916 0x28921b6c15b02b2)) (q (w 0xdb2462c2c3058a 0x186c4628085063e 0x186c04281390dce 0x154c4f18830863f) (w 0x6940e2816f02ba 0x12bc0ee882f0f8a 0x20b4199834b08ae 0x62c015818f144a))) (q (q (w 0x3ac245894503be 0x41c08288c506da 0x240e30d8085063e 0xc2450b84571449) (w 0x4141b686e71206 0x186c4628085063e 0x2140638572863f 0x20e441387850ae7)) (q (w 0x186c244831f0916 0x186c04281391182 0x240e02b81dc9183 0x154c41f490b8726) (w 0x184c1c584d3094a 0x2b42d88247045e 0x5dc3e380bd0e72 0x104446e82e7107a)))) (q (q (q (w 0x5740dd88c5095e 0x2894183819702d6 0x2140ef81dd00ae 0x20e42b98785130e) (w 0x209c46080c90c36 0xc7e2458489063e 0x136426f819d0325 0x12be18f87ac8327)) (q (w 0xc2450b83e50831 0x12be24484ae8c27 0x142230dc3710a4d 0x1ea20dfc511037e) (w 0x137a460c48d063e 0x27dc46048dd860e 0x1eaa489c1371183 0xe4a48dc48b063e))) (q (q (w 0x4d244fc397113e 0x31c4bf891d820a 0x12bc18f89131236 0x2b544f449139182) (w 0x221c1724935863e 0x184c4a9831f0f62 0x12bc22b839111ca 0x49c49a8309142e)) (q (w 0x258417b41279226 0x6f43da44578576 0x1e8c498899b0502 0x295c0f181eb0c52) (w 0x282412388710f6e 0x51c1a6874b12f2 0xc7c2d8870912fe 0x31c05689130276)))))) (q (q (q (q (q (w 0x21c605e831f0e56 0x21c423182f508bd 0x49c09c80c7063e 0xc7c3dd42f5895e) (w 0x49c46f83f505ea 0xc7c3d8865285eb 0x117c23084110722 0x3417a8127069a)) (q (w 0xc7c063897f095e 0xfd60f5822a85eb 0x49e09382f50271 0x12fc2608689108d) (w 0xcb4191841885eb 0xde04380368647 0x21e0e681d100b1 0x49e18f8127146d))) (q (q (w 0xd1c22f83710a1d 0xc7e0e7852683a3 0xcb6011802509bd 0x49e48d88c1024d) (w 0x23e2257c207145d 0xf9c22f4653818a 0x332114c229079e 0x194c09c4871800a)) (q (w 0x8ec06288da910f 0xf9c1e748c1847e 0x794145826a9227 0x2044c942a98552) (w 0x3b405081129237 0x142c1b585108143 0xdae1d1871281db 0x228449ac1270001)))) (q (q (q (w 0x25160c781de927b 0xe8c1c0495d865a 0x142c18f827e92c3 0x27c42d9496b81da) (w 0x1c326498f8512 0x1dca4c9c84f0016 0x26b63f1800b000e 0x4da4d7c1070501)) (q (w 0x7624d8c0b900fe 0x2c003815b02b2 0x23fc36549b382ea 0x26f62118662936f) (w 0x7740ec804d0ff9 0x27061dc86628ffb 0x9fa4e6c10304fd 0x27760d689cf8ffa))) (q (q (w 0x277e0c580bf0481 0x7f62a786c103f9 0x278e03c807f02cd 0x256c06fc0df026d) (w 0x27a63cb830e92b7 0x7624f5c21904f5 0x52444b49ef8332 0x27d644a89f893e3)) (q (w 0x19da4dec3b91379 0xa6c56e48bf917e 0x28860e6852493f3 0x77c512c0730e19) (w 0x147e28f850a946f 0x1fc09c4a3d8362 0x6b44f2827e9487 0x1e4039800e9497))))) (q (q (q (q (w 0x298e09c8a5f80fe 0x118c235845f0f59 0x1c2454c8a3094cf 0x28cc0974a3194c6) (w 0x4d2518ca631462 0x2ec05c80d911f6 0x27aa518c2a71462 0x6640eb49eb8422)) (q (w 0x2e44f8870a94c7 0xa9c15287bd0de6 0x11ac3b34a699462 0x235c5344a6b88d2) (w 0x3c081870c94e3 0x29c4539c1370292 0x29a405d8a31054a 0x27ec4bf4a7194be))) (q (q (w 0x2a064f8870894ef 0x15424adc0bb12b5 0x1edc34381fb13ea 0x1eac4c583b9093a) (w 0x90c2d883b112b6 0x1eb4235825b0f72 0x1d2c53481410b16 0x27d651888d101f2)) (q (w 0x23440818a8112fd 0x29a405d8a3114e2 0x11ac0a089bc94e3 0x214c3ae8839109e) (w 0x2ec0c58007134a 0x26b408380f90dee 0xa940ba85c502b6 0x198a4dec05301d6)))) (q (q (q (w 0x27d423581411316 0x1d2c08387ad01d6 0x29c44de81ad01f2 0x29a4129825b04ae) (w 0x26f40d689fb1462 0x94c12d825714e2 0x1c324faca3114d2 0x2ec15289f513e2)) (q (w 0x2ec53949f594d2 0xa9451889f514d2 0x27ee15288d1144a 0x27d44fd81ad12fd) (w 0x95c12d8253137a 0x28c4538805314d2 0x8c06f87ce937b 0x9e40ad82410056))) (q (q (w 0x37e05d895300a6 0x5144ad83cb0215 0x277c4d8807f0402 0x37c468894904a6) (w 0x2ec5388053137a 0x252206fca3114d2 0x1ff4468495b8192 0x3244ad805312a6)) (q (w 0x277e21885f6937b 0x27d63b284310e4d 0x1eb43a589df0e55 0x289446f49df8f72) (w 0x26f646882a5137a 0x62c4fdc07f03bd 0x1d3a4dec9bd11a2 0x1a5c2544a3188d6))))))))) (q (q (q (q (q (q (q (q (w 0x29a619b837e8953 0x25524dec9bd0b45 0x26f406380c9130a 0xac44c495594be) (w 0xa9c04a4a719422 0x25652f89550272 0x904539c27903ad 0x2544a4818b1503)) (q (w 0x297c4aa81390206 0xda41aa4095937a 0xa9c385435588c2 0x2a160638a4292ab) (w 0x6dc083899d02b6 0x255e4a48956952f 0x23ee03f82a711f5 0x10743d68ac70cc5))) (q (q (w 0x4dc1d884190276 0x25240118a110056 0x9ec0758103020e 0x3244de82330502) (w 0x2522555c0951142 0x2ab6064806700da 0x1c224dbc9b70a81 0x9d409c8ab9955a)) (q (w 0x22844de80c90482 0x1941c14ad3812a 0xedc2e0839f0bba 0x258c30884510672) (w 0x11ac1df849d0d06 0x1edc3d4874b0bee 0x1ebc3d287690f5a 0x285c20e82e70b62)))) (q (q (q (w 0xede00884150836 0x113c308868315a1 0x1eb43d4874b08d6 0xedc1d883d10c26) (w 0x40c08380f91292 0x4dc46f813b01d6 0x2aac4de89a50b62 0xede04a88a10192)) (q (w 0x11409981230299 0x106401289490206 0x3241f283eb07ce 0x2522022c3d1155a) (w 0x11420d8025139a 0x269456983b70c92 0x32406f89bd1556 0x2522022c0951142))) (q (q (w 0x9021dbc04f004a 0x40c13c89491422 0x32420d83b711be 0x72c2408122877f) (w 0x1bdc0a6843902e2 0x26da0e5c0df04c6 0x1eec3dc849d0aae 0x48c23184830f6e)) (q (w 0x16c422282d900c2 0x9640a6841d0276 0x84405481cb02d2 0x90456983d103c6) (w 0x106401183e5134a 0x13c55683b71292 0x3244a981330272 0x228402283bf0762))))) (q (q (q (q (w 0x72e06f89bd012a 0xede09d80df13bd 0xf5437b81b50d01 0xf941e883b704aa) (w 0xac0118419026e 0x252412081910332 0x40c08380f904f2 0xefc1d881cb01d6)) (q (w 0x26f445080c9008a 0x1a2c1c24045812a 0x11dc42140958b62 0x9fa0e5ca6b0eb2) (w 0xede0818135009e 0xefe09a886d04f9 0x103a1eac8a70061 0xedc1df43eb8b62))) (q (q (w 0xefe15380d4876f 0x10e645088fb0269 0x15ba222c1b90df5 0xa9c3a64481854e) (w 0x1bcc37381368bbb 0x228447d82a71142 0x6e428844398872 0x1be62aa86f88d17)) (q (w 0x1f5237dc2a70f8d 0x1bc0eb486d854e 0x1b9e01086e6914f 0x3fe1a880ff08bd) (w 0x23ee28580570a11 0x26de0ef804f0389 0xdfe200892506fd 0x2bba2cdc29d0b35)))) (q (q (q (w 0x1142492c127054e 0x40422e49bd866e 0x39628a80e493bf 0x77a555c4ed09b5) (w 0x163411f4ad38306 0x182e30585c295ab 0x22a56dc34b0725 0x109c3974add8772)) (q (w 0xca42784ae18fd6 0x1ca421386728653 0x108c212874295cf 0x2bae218873695d3) (w 0x20ca579c10502b1 0x219257acae915d6 0x109440a4af7866e 0x252447c4aff8e6a))) (q (q (w 0x1b16362859c9607 0x1d02582c4250e7d 0x13c0ec4b07884a 0x2c2e100823a9613) (w 0x77a485c07d1215 0x191c2a14b099612 0x77a323c3b90062 0x40c5814b0d833a)) (q (w 0x2202587c0c911be 0x2612588c2d906ae 0xbc42ef4b1380f2 0x129445f8452962b) (w 0x201a45fc5b1066e 0xee417888bf088a 0x29040c6880b0c8a 0xb1c46287f10de6)))))) (q (q (q (q (q (w 0x5640af88f9054e 0x41c081894b12ae 0x4e44abc17701d6 0x9fc0db88da962f) (w 0xa9c3e24b1984fa 0x8403389169637 0x248a48bc1350266 0xb242594b1d8172)) (q (w 0xf1e16383c68967 0x194a46ac07711a9 0x108c57546538192 0x2c7605d8b1c95d7) (w 0x27c2018c48f0061 0x12440c449f18172 0x29b62488a6c8313 0x221a126c2a50499))) (q (q (w 0x245452a488791be 0x199e245866694ab 0x262250dc4bd1435 0x124453249898922) (w 0xc4e16c831294cb 0x1b4a28cc4bb0a31 0x123c04546d38922 0x116e006845a8117)) (q (w 0xdfa4c7c2a5131d 0x245454a437f8926 0x142c02b8352952b 0x5d434e43538a12) (w 0x1e6e245879a8d3b 0x258214fc48f053d 0x12345684961891a 0x2466246891895a3)))) (q (q (q (w 0x1b0a473c49111cd 0x241f946c3891e 0x1afe24986be87e7 0x2b7258fc0850db9) (w 0x86c2a74add891e 0x84470421b8d82 0x2c860c58ac891c3 0x17da591c027026d)) (q (w 0x18c4e145f78772 0x2c9e231845c964b 0x42a594c4a5099d 0xd2c44f4b2b800a) (w 0xc062d88300965b 0x27f2597c01d02f5 0xbc442f49fd912a 0xc4420c4b31904a))) (q (q (w 0x2c7c588821c8623 0x2cd602b85ba9667 0x13c259bc0530ff9 0x2a8a59cc4db0f2e) (w 0x2c52551c5b105e2 0x138c4354b3b8746 0x3dc09a4b3d90be 0x283e03c8a0e967f)) (q (w 0x5ea5a0c0bb0265 0x34c274417b8bf6 0x13a60c5815881a7 0x11ac3a445fb9182) (w 0x2d0e062836c8e93 0x26a25a2c02911b5 0x3b429349a98106 0x138c4334b478a16))))) (q (q (q (q (w 0x2c3394b4990b6 0x137a5a5c853000e 0xd3c2dd49e993d2 0x23142fd4b4d800a) (w 0x23e43298952969f 0x155c41a4b518012 0xcdc27f4b539062 0x1d262d8874896ab)) (q (w 0xd25abc0450479 0x30c11e4035865e 0x2d660fd81fc865f 0x215a5adc3b90a79) (w 0x2d76429884f0aae 0x19cc48385571325 0x2d765ae80070016 0x2d7e0eb823304f5))) (q (q (w 0x12fc003800b02bd 0x2d8e0fa869c96c3 0x2d960ba800b02b1 0x6a228dc3e90a35) (w 0x58431140438086 0x6a6271858082c3 0x273a294c0830a51 0xb5453c46238372)) (q (w 0x153253cc2c9058a 0xf2c57e4b678796 0x2dae080845e96d3 0x2d8a5b6c2911335) (w 0x2dbe140827f0532 0x8f25b8c029047d 0x2dce0fd8a9b004e 0x9c0c28b630479)))) (q (q (q (w 0x33e067826296eb 0x284a559c5b11565 0x105420d89530642 0x2dde21380309427) (w 0x2de60118021047d 0x9ec140804d13c9 0x2dee0c68b0893cb 0x77a0bdc5ed02f5)) (q (w 0x8ea2f6c18b16f2 0xec45934b7d831a 0x8fc0c38b6296ff 0x1be42cf4b81847a) (w 0xd94372859f889e 0xf0a37cc389113a 0x32446143c385e2 0x2e160f5822c9707))) (q (q (w 0x2d82362c6c50a7d 0x2d824f5c9eb13de 0x1b125c3c25504b2 0x8ea362c28903d6) (w 0x25ec0d08b81168a 0x2d160c384db09be 0x2a0a5c4c29704f9 0x15c5044125824a)) (q (w 0x31c3944b8b80a6 0x2e3e0628728971b 0x5d45c8c00702b5 0x90411e82190332) (w 0x2c003877c9727 0x23440004b959036 0x1d042188a48972f 0x11ac3c24b99824e))))))) (q (q (q (q (q (q (w 0x1c0074b9b8ce2 0x4fc3804b9d8016 0xfd615283f4973f 0x211c00580070c89) (w 0x2e8619984fc908f 0xf2c1b48a1308b9 0x284e152899086d3 0x147a087c2a5021d)) (q (w 0x1624541451f836a 0x840994b5996b2 0x9b402081aa9747 0x56a0d5c2a504d6) (w 0xcdc42c40c18182 0x2e961c1838105e2 0x17ea5d3c1fb0aa1 0xbc41c14ba99626))) (q (q (w 0x28660b78a189757 0x20ba5d6c18103bd 0x128c28984f50a12 0x1ac1c94baf8666) (w 0x2054189878e9763 0xc4e3fa83990746 0x28025d9c46f0c31 0x188c3ee4bb584a2)) (q (w 0x2ede3fa82830512 0x1cc09a80f711f1 0x50438a87571362 0x2ee60a187370276) (w 0x1dd21dbc3b70265 0x2eee09385b31772 0x18fc1d282fb093d 0x18fa5dec429085a)))) (q (q (q (w 0x22f42ac83a7074a 0x23fc44a8bbd115a 0x26441c4890f0ba6 0x1a5c255863d024e) (w 0x2eec12782b50b9a 0x20cc3bf88290fe6 0x83c2e64bbb8f56 0x22542c28581177a)) (q (w 0xe2448785d311fe 0xabc5db81271322 0x20a43f98bbb0566 0x20cc271882f0efe) (w 0x16ac4e74bbb8f56 0x18625dec1b90a16 0x273a5dfc429085a 0x6e42858b47039e))) (q (q (w 0x1f743fa87ab1783 0x1eaa5e2c2a51787 0x1f745e28bbd977a 0x1fd44178bbb054a) (w 0x1cc0ee4bbb8946 0xe4c0d28ba0978b 0x2afa5d0c07703ba 0x16142c08429041e)) (q (w 0x145c5df4abf856e 0x26442e98531117a 0xe8c5d08814977f 0x29fc5df83990a5a) (w 0x1c545dc8abf049e 0x278431888950f56 0x1fcc4c885b3121e 0x2eec252877f1052))))) (q (q (q (q (w 0x49c2c9883309c6 0x3e448b4bc78b6e 0x4ec0a089178eae 0x2ed65da82b70e6e) (w 0x2f2613e81070799 0x2f242d3821f0435 0x2a0c0fd8a410d82 0x2f1c15287dd1636)) (q (w 0x128c5dd84a51062 0x1aee09386ba8437 0x22743728ae30d45 0x263c0f3851895c7) (w 0x142c43a81a5062e 0x1dfc3f98513175e 0x49c50989010946 0x79e10d85b5106a))) (q (q (w 0x14c454584c90609 0x20c4325881503ce 0x24042e988290fe6 0x209c18981271426) (w 0x131c10d85b5105e 0x8140d541e78946 0x12ac34b86090b9a 0xc4c45e81e70a66)) (q (w 0x11a4239846f104e 0x20a42d985d715c6 0x1f7409384c70efe 0x1aec15b87f51782) (w 0x20d43d58bb71772 0x128c417821b0b6a 0x11bc1068a1a83cf 0x266c2ce82b708e6)))) (q (q (q (w 0x11bc31f43138a2a 0xf7c50d44c988e6 0x1a8c5678a49074a 0xc4c14785cd0992) (w 0x189c35c86e51516 0x2e82189c515113a 0xbe2325c8150732 0x2ee418942f9841a)) (q (w 0x1fcc0f384a50f56 0x49c2bc877f1052 0x79e10d85b5106a 0x12944188b591751) (w 0x1f743d58bc1105e 0x16d40f382a51636 0x79e25187f50436 0x2ac210dc1a5168d))) (q (q (w 0x11cc5d94313885a 0x1cdc48b87149563 0x245e09d81430282 0xadc10280930355) (w 0x49c2e687ab1772 0xa24304877f1052 0x129c34b86bb0127 0x164c2518bc303ce)) (q (w 0x14cc5854ba1905e 0x2ece093889c975f 0x22f2328c18f0ca1 0x13241d380e5063a) (w 0x167415b820d0b9a 0x49c3728bb91336 0x1dfc41487f31766 0x22c25dbc7ab0a2a)))))) (q (q (q (q (q (w 0x22c659c81d91612 0x2eee35d8bb71741 0x2d125e1c7dd0512 0x63459c8b0902d2) (w 0x1b9c58488f8968b 0x127a5e3c8c3031a 0x209a325cad10c96 0x192c231846916d6)) (q (w 0x273c0d284fd0666 0x26444f087ab0e2a 0x49c34189170a2a 0xa443ab87f51766) (w 0x2eec5d08bc30506 0x2ce40d08bc696d7 0x20b425188ed031a 0x5f25d0c5b503ce))) (q (q (w 0x161c1168bbb8032 0x79415b86270c1e 0x1a5c2ff85cd050a 0x79c3bf8829094e) (w 0x24a43e28bb91066 0x2dac41a85b51742 0x17341fa84a88bff 0xadc458828502ee)) (q (w 0x243c44e85d10c4e 0x1f1449485ff09e6 0x1dfc4148bb91742 0x49c0f3882d0946) (w 0x1f745b588350b6a 0x2ef441744a98f56 0x2dac41a84a30fea 0x17e45dd45ff8952)))) (q (q (q (w 0x170c458c587045a 0x2afc2c0820f0a6e 0x10a425785869743 0x13f445e817706ba) (w 0x14ac29784db0c96 0x27845d084e109ce 0x1fcc2d989910c2a 0x245c093877f1052)) (q (w 0x1b5434187c50bfe 0x2ed414189cf034a 0x24a44198bb30c4e 0x128c0f3882d168a) (w 0x12a438a85b51056 0x1fd45b588350f56 0x136c5868b388953 0x17fe2148618895f))) (q (q (w 0x2d8c03c81031495 0x6342c6823b1182 0x2c6c2c187ab11da 0x20b425187f51056) (w 0x12a415287dd03ce 0x2c6c5a287aa96d7 0x79c41684a31056 0x2dac25482a50fba)) (q (w 0x12a607c863483cf 0x236a31ac1b713c9 0x2c34584823b004a 0x63426f8b390342) (w 0xf2417249e591da 0x25c42838392961b 0x2d161cc871500ee 0x1f264188b530f91))))) (q (q (q (q (w 0x205438a807715b5 0x7c256dc3990746 0x2d1440a41f18c16 0x6c45c3460b8746) (w 0x220c5868830968b 0x165440a809f07c2 0xc7418b85310cfe 0x198456d8315117a)) (q (w 0x24c413863f0c9e 0x118c234847308de 0x174c4808631134e 0x284c2d98ac115c6) (w 0x20ac41487f30512 0x49c38a81e70fea 0x1eac5dc85b5106a 0x6e45e24093905e))) (q (q (w 0x1c543d580930fba 0x14ac45c4093905e 0x24a43e486c5132a 0x20c441a81e70f8a) (w 0x4d204fc83316a6 0xf86075831580e6 0x78c45845958276 0x15542b0854f0b86)) (q (w 0x158644a85d10b02 0x138c5528b2f099d 0x1f2604985b68d8b 0x2052441c07303bd) (w 0x133c17581770d6a 0x1ad627181e7154a 0x642e185f902f9 0x185415b83f5050a)))) (q (q (q (w 0x7ac2d985c90c62 0x153c01988149163 0x161c31f81e313b6 0x1a8c17381770852) (w 0x173426c84db117a 0xa14270852f09ce 0x240444a82b7157e 0x264448786310c2a)) (q (w 0x164c41987f30b66 0x1f1449488b11062 0x131c3fa809313ca 0x1f2409387ab1772) (w 0x23f2019c8290efe 0x10a400b48b99396 0x2aa456888bd002f 0x77c03b88150746))) (q (q (w 0xe2c26786b502ee 0x22744c886830d72 0x1c540f388290fe6 0x1f245dc81270b26) (w 0x24c41984e30f56 0x14c400b849e95b7 0x174c47f86b50b0a 0x18b43178885112a)) (q (w 0x20a43f986270c56 0x2b6c416401789c6 0x2582019c0330c57 0x10b440a863f06ba) (w 0x1a8c03180770852 0x182c2e681df117a 0xadc3e28285031a 0x1dfc41487f31162)))))))) (q (q (q (q (q (q (q (w 0x131c3d58bb90e2a 0x264448085b30c62 0x24a2305c4ad1062 0x182c316c243178e) (w 0xbda305c8330f56 0x182c31542f78746 0x20bc04981270066 0x24a400b8bb48067)) (q (w 0x60c0bf83a3105a 0xa5c03b85c5102a 0x7640ee82830536 0xcc3ee81b9139e) (w 0x1f242c981271772 0x1eac3fa80931066 0xc3a00bc82f0e2a 0x1e5c26f832d00ee))) (q (q (w 0xa24021403383be 0x2edc4dd84fb051e 0x2ecc4c8862713c2 0x16d409388350a2a) (w 0x5c0f3877f1052 0x2efa049c63d0087 0x742fe863705ee 0x2a9435a86c5099e)) (q (w 0x49c4c88bb90716 0x1c540f388290fe6 0x20b42718221002e 0x20cc3fa87ab13ca) (w 0xd7437f42f78086 0x1684471859d09ce 0x278449885611376 0x14545098ac1121e)))) (q (q (q (w 0x16543ba45618512 0x69427d861d0d62 0x27c2b0807303ba 0x1fcc2c985150512) (w 0x1eac0f3877f1052 0x24a43e288330e2a 0x27e00b804305ee 0x2afc133852b09f5)) (q (w 0x225445882b70b0e 0x2ee4318861513c2 0x49c2d98991121e 0x20b40198177013e) (w 0x1eac0f3877f1052 0x24a43e288330e2a 0x27e00b804305ee 0x29fc31f83a5177d))) (q (q (w 0xa14133c5590b9a 0xadc35a8abf0b02 0x2ee4318838b112a 0x49c2d98991121e) (w 0x1fcc04f84e30126 0x1c543d5877f1052 0xbdc4948833002e 0x11ac351409f8086)) (q (w 0x78c49f88f88ab3 0x18545da85870506 0x1f1441985b30c62 0x1f7402182f71252) (w 0xcc0c78177013e 0xce3d581270e2a 0x2afc2c0855b04cd 0x18c41c588950d6a))))) (q (q (q (q (w 0x1fcc2d98991121e 0x5c38a877f1052 0x20b427182f71252 0x49c02188330066) (w 0xce3d580931772 0x192c45e83630bfd 0x14ac29784e714fe 0x1fcc15b8abf050a)) (q (w 0x1c540f3877f1052 0x12cc29980431066 0x1eac5dc84f30066 0x26444f085b30c62) (w 0xe2447f890f112a 0x18b400b8093024e 0xcc34080430f56 0x273a04fc01709e6))) (q (q (w 0x2afc141852b06e6 0x1fd43bf8829176a 0x10c419871503ce 0x13cc01984b30a66) (w 0x1eac5dc809f0fba 0x26444f085b30c62 0x49c00b890f112a 0x63454d40938126)) (q (w 0x2612133c2431252 0x99c04942f780d2 0x12cc340809f0fba 0x13cc3d580430066) (w 0x1a44934017802e 0x10e4f084fa8067 0x6ec049c07d03b9 0x99e19689e8813f)))) (q (q (q (w 0x268a1b9c08303bd 0xd341e344e781ee 0x16561a58b008ac3 0x23e4329818b1349) (w 0x1f740fd83610206 0x5c3d58b1b054a 0x15d403f88f88bfb 0x6e458d818d12e2)) (q (w 0x5c3d582a50fba 0x182e2218bc08bff 0x1f743fa85fd0bfe 0x17f600b87ab054a) (w 0x20522dfc0df0b7d 0x2b441998399142a 0x1a9c47f89bb093e 0x79c4cd86e50dde))) (q (q (w 0x17f441787ab0b62 0xa943ee89170b26 0x8c4d245b1802e 0x6dc329888711f2) (w 0x1eac58d81fb0502 0x1f7423488270202 0x11dc3ab8017054a 0x221c0ea82408bff)) (q (w 0x78c14081b70ca6 0x17fc36488310a86 0xec419989bb0d56 0x1d5c08089df08be) (w 0x118c2348477104e 0xa943ee81e70b62 0x20bc00b87ab1636 0x2c5a0f3c5930bfa)))))) (q (q (q (q (q (w 0x9040c585b183aa 0xa022fec1b70ca6 0x1f743fa85fd0ffa 0x5c3d58b1b054a) (w 0x23e403f88868bfb 0x1eac0db82790bff 0xa943ee8b1b0bfa 0x1e42fd461d802e)) (q (w 0x18ae0bf89ef03c2 0x17ec316c0df1431 0x2d8c14d827f0206 0x1eac2fe861d0c56) (w 0x1fd441585b51636 0x17f600b82a50fba 0x17fa30ecb1b002d 0x1d5c07c827f036e))) (q (q (w 0x5c15287dd0522 0x17f441a81e70506 0x2aaa00bc7ab0c3a 0x10c50941e78306) (w 0x3ac4ac45fd8a2a 0x18761cc8a148bff 0x1b92315c0eb0271 0x14542ce86379766)) (q (w 0x192e47f8ad08c7b 0x1aae2a986c10799 0x167e49889670b3d 0x170a1bac46b06e9) (w 0x18c0ee46b18bf2 0x1b060c781da8d6b 0x16ca362c2a51765 0xa944f345b3824e)))) (q (q (q (w 0x1dfe093810e8eeb 0x1aec15b47c581d6 0x156615285588d77 0x8f23e4c4ab099d) (w 0x14c44f41fd83fa 0x10ca419c5111396 0x236a219c5f10cde 0x230c11d8b090dce)) (q (w 0x12942a145f1831a 0x14760d0851c8cdf 0x16042c283df0ac9 0x221e19983908acb) (w 0x129456086a909fd 0x84c10c823a9163 0x245e52f81dc91c7 0xada493c17f1615))) (q (q (w 0x9243a649298492 0x21ac2348840930b 0x272e0db8a5c9347 0x1ade13e86b70501) (w 0x277e15d82bf0811 0x18c0bb81df0001 0x27be0ee800093cf 0x1c5a4a2c0831289)) (q (w 0x5841494a5d88d2 0xa4e0a4872482c3 0x1c8a555c08303c1 0x1c9256dc49d0846) (w 0x2b6e56d870308ee 0x1cb2571c4ed09b9 0x77a08ac9ab022a 0x2c5c84b0182fe))))) (q (q (q (q (w 0x260c4274b0b82ea 0x1bd637a827a961b 0x2c6e39182490e15 0x8ea597c3510a19) (w 0x29b43d94b5382b2 0x29b63d687a90f6e 0x18fa52eca5d0e49 0xada238c47508e2)) (q (w 0x12e42bf428d851a 0xb0c26c4475897a 0xd6c22844d98592 0x119c56086a312ce) (w 0x15fe0da850a86b7 0x3a407083f11301 0x2c5b18b8881d3 0x260615584c887e3))) (q (q (w 0x10dc11f801f01d1 0x236c5a940e9817e 0x2d4e0f5810e886f 0x3e408180e912fd) (w 0x2de455b897e81d3 0x228405d80e9025e 0x16f42ed40e981be 0x17042f180f28b7b)) (q (w 0x176e0a087028b83 0x178e340819102bd 0xf0e4b189210785 0x228612484230b09) (w 0x4ba5b5c2f109a5 0x207a5c8c0b900da 0x26143b24ba18a2a 0x15bc1248b4a930b)))) (q (q (q (w 0x2c0038670976b 0x2a6607b8a98976f 0x150a5dcc1410ea9 0x1a425dec1eb0772) (w 0x11a441e46918336 0x12943634bbf90ca 0x73c28546c785e2 0x2f0e0f182309783)) (q (w 0x2f1e3f281a90fd5 0x8fa20bc41d082d 0x10c44114bc98176 0x10c43f54bcb8e6a) (w 0x2e7638d8b9c979b 0x296a5cfcb9f0e05 0x21aa52dc693039a 0x1cba5e7c7450862))) (q (q (w 0x11dc4124bcd979a 0x109441a4bd18eaa 0xe8c5e54bd38e8a 0x1cf25eac49d093e) (w 0x4fc3aa4bd7884a 0xf8c275413f8e6a 0x106c01588ca89d7 0x115420c4bd9847e)) (q (w 0x24325edc30705ea 0xca41fc8a8d0ac2 0xbd43448455023e 0xbd659c84c7060e) (w 0x1062194c4c717b5 0x1c0ac4455860e 0x1d522b0c00b02ea 0x231a546c81708d6))))))) (q (q (q (w 0x28c43ef48c7858a 0xe941d384ea9463 0x22f4524888b0daa 0xe5a275c4e3113a) (w 0x145456748c7918e 0x2f6e0ad8510959f 0x21ea5dbc75d176d 0x21ee16f83470f12)) (q (w 0x2f76162834d086d 0x24ca582cb05105d 0x10943ee493381ee 0x19c48e4bdf8e5e) (w 0x10dc0c888c0923b 0xb4603382d097c3 0x4da5f1c0c5112d 0x4fa5f2caad0192))) (q (w 0xda209fca491232 0xda61e581051306 0x1dcc27182a506f5 0xd21bdc6450ce6) (w 0x358346 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712446),(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(10,9003105606939157643476),(11,1753174),(13,7158183480143924772998),(24,12618090910408166268950),(25,96218878451851),(26,128103306305670),(27,7711639835105849180297),(33,1914089222441812010),(34,14429921343),(67,8744666513181148037259),(69,27808651550416138681237526),(70,936844389535285384),(71,1121529911972389045),(73,113811198918795),(74,227808473316528056540720521230),(79,129206509232267),(80,703177750965524787600633831443),(82,25942769225122153660684405521167855158816384720922),(83,3468402267056396288026),(85,13872496536163193389109),(96,7932973744041330139274),(103,1116994424494424089),(105,36271648864116496652468258),(106,1490998),(109,55918722804413952234209420),(111,12416393279),(114,4612167960768430080062),(116,842268798568570943),(118,129207784546474),(127,1058466873409249419),(135,423371354281492506),(136,3468267142023601274906),(138,136351656902713),(140,8670992145571644792974),(142,14832607381),(143,9150625517433353994438),(144,133602676686911),(146,73450582312183786861117594),(147,95),(159,62265435778903226459029566),(165,9334903784443359903912),(167,9262120995),(172,106663836205190),(173,106664104640646),(174,102266796671155),(175,15234842758),(176,37480390031619712922959900),(177,106663970422918),(178,106664238858374),(179,106664775729286),(186,107214464712872),(189,3689592037711708176390),(190,161635054706694),(196,100949254004974105169363023),(201,8523413684433464967302),(202,1035923583082487942),(203,1035927981128999046),(212,1693419988130259000),(213,11585897409256698110002),(223,8670987639222433071242),(224,1053944579064430763),(225,1053937981860438154),(226,1053944578930204810),(227,1053944579064422538),(229,138553096110173),(232,8670987648569556943002),(243,1121523315976298665),(244,247607957310063223078268256262),(246,30226244908201269237547042),(248,30225285555901250278801426),(249,34458075469069042502090770),(252,1121529913046163637),(254,76171477315281164491440278),(255,134706416238771),(256,133053390684339),(261,114859759342597480827494432),(266,73450729886136926427529384),(269,1135036313881641003),(270,1035945575462789254),(274,4464535452585357148192),(276,73148092724470733335642251),(294,1441184319908610073),(303,197367639392326),(304,1504258906229694538),(307,8523413693231168536719),(312,3468267141473241481242),(326,11806195461140892614685),(329,138549270880380),(335,12618090910408166268998),(336,8966104026902922125513),(340,11585118260682304167978),(341,1842040973782655010),(342,118209178165311),(358,1116988371072901145),(360,111611168825483),(372,2974031),(374,972895730301067417),(378,614091408021048995196026814615),(379,102816082436235),(380,36272091640017462015500322),(381,500916249595990120877827675837286534676546),(383,69823878752919380542677186),(384,37782916756028488824389661),(386,3724368744495445259213762556098501381221564482),(391,963883583378350214),(392,69521204589668203077222534),(393,12987052815128784871456),(394,96218006110353),(399,138554371571901),(401,128107534688406),(404,9150625516333104226454),(405,63174011941252126548869255),(406,127008760782983),(407,968375087236792473),(414,12175256455500821782538),(415,12175328519691929477130),(425,8707921672962785788108),(426,8634062630277010899082),(427,1053962173263995018),(428,10738581527),(429,3468397755758845100058),(431,100616052613262),(432,1058448728716075162),(433,1630361895557636173),(434,3514715),(436,1094495120403906699),(437,13825605713),(438,873794544507895942),(441,113811198886023),(442,12765570287405265018909),(443,15839617219),(445,614087779582986823369629564984),(447,26599578134329822517215302),(452,28723363902),(453,3481959),(454,117659421843481),(468,819741454247182390),(475,873801694353555610),(479,1491007),(480,12470404365078758055954),(481,4605259069371606841755806892291028983633952802),(483,116009685147786),(486,119861130461395),(487,133055269994707),(488,133055538430163),(489,133055538446547),(490,284754622187009192525402734614),(496,96218006036507),(501,27808540869951695685419030),(502,1026942225639678146),(503,10738647179),(504,626466575550026989830371754123),(505,8375664078813198925959),(506,11437499272096421175334),(507,36574286084318489246695449),(508,1040450275608510671),(510,14757656497436332810258),(517,1121529911972421813),(519,28413151358217949630693398),(523,968389381894357081),(537,2434136767347830231678982132613144),(538,9187505488733838868674),(539,873799495061684358),(540,102816552321087),(544,68916852301775236653883546),(545,16242229475),(546,71032730812578761746538634),(554,1040450275608486038),(555,247614002861602096447494873094),(557,68916852369334729495330955),(568,15052993575241854238749),(570,206716307021912),(572,2515266406971510306941989988876316),(573,133056142303399),(575,9335079443522806939842),(576,819754099772031039),(595,194620672491619),(596,113812004118673),(597,194621209395299),(599,9150625516330419536014),(600,1117027414004367539),(601,16242262243),(612,15053106169082238533698),(620,15571148995),(627,87971467501707),(628,873798944769237130),(629,20605488388509700368824287919824420896),(631,128108541313192),(632,136355079848104),(640,13893189830),(642,70126220951341723301773506),(652,37782953631507185939152930),(653,1135041812513841332),(654,1040455771153162409),(655,1139539913509134509),(656,74961333870937287085834423),(657,138554371817676),(658,130307833036972),(659,138554371571884),(660,1040445326933483655),(668,120410617757883),(674,13355924648406880313355),(675,8523220018653834690698),(676,1094495670428688586),(677,100065290084406),(684,3468397757407911215133),(687,73752592536779443454320793),(688,1026919682631073959),(689,13724918087124272185396),(690,931043344219167655751412285492),(691,13724936103172250435636),(694,127005338452137),(695,819754099772031030),(696,1139544311555645621),(697,1026938926433427591),(698,129204361674891),(699,1558314196654440474),(703,1062978719843836077),(705,1121523315976364201),(707,1396182408629731366),(709,120408201453631),(714,1058466322915647623),(717,1139531114798727325),(719,8458366497383650343857979038072858),(721,12483739711),(722,1058448728715903115),(728,56523739197617067829280831),(729,3539006),(732,14351864145614343323654),(733,8486466158039661658246),(734,9998432544218889142278),(735,100617260572735),(736,163425615864559321056148537350),(737,213311967100962),(738,963869287847886934),(739,14942159955973048975366),(740,3468267139824309649430),(741,15089733908562725388294),(742,224856839192610),(743,100615380738099),(744,3449143),(745,3481969),(746,2842939),(747,3547451),(748,309517352055422027111600873532),(749,10470162465),(750,100066027626524),(751,3247018814125625311254),(752,3547417),(753,1053967119656738954),(755,3350811),(756,3514653),(757,3547421),(758,101167352111239),(759,3911160132179350274058),(760,1040438178900009135),(761,3187043),(762,2028466290842674116885172300431366),(763,34759975017706602023329818),(764,3186983),(765,873799495061987466),(766,4612167957469895024682),(767,113811198754843),(768,4280162592940142247998),(769,1058466873409224843),(770,127008090284167),(772,3350827),(773,76171255918325682719383727),(774,133055538471123),(775,3383607),(776,3383643),(777,968391031765778567),(778,3547447),(779,1121529913046130869),(780,14942313105852063088706),(781,138554371711148),(782,113813010899025),(784,3246987288378746650656),(785,1058452577677959343),(786,9262121027),(789,10067492891),(790,136351858401343),(792,3547457),(793,3187015),(794,842270998598623371),(795,3121214),(796,1058460275534053515),(797,1657393389530579023),(798,563013732276879420),(799,15052993570294320398402),(800,9262121061),(801,127006881423459),(802,126453099315302),(803,284755831186615783449415794710),(804,120409141239978),(805,235851418820640),(806,133050169081970),(808,1040455772629491847),(809,100615448510550),(812,2028466291749516060052333485178886),(813,3514703),(814,8744783628215627874498),(815,1139513521471725722),(817,3394610785512663023642),(819,391857152744415257),(821,3514711),(823,13651108587333000773682),(824,85771169087516),(825,136348703965304),(828,128652122570858),(830,1062978718233125003),(831,6775141880085588885621298107613254),(832,15705358563),(836,1044962122311327951),(837,1058470170803527855),(838,96218408689799),(839,1058449279075868826),(840,126455515504777),(841,1094503917571096746),(842,932356186829086859),(844,824256598411174023),(846,1026919683100868776),(847,4464575988282283245624),(849,423388947876921376),(850,13892796566),(851,3383659),(852,3416427),(853,1094498968896454834),(854,264948790558054204299589271594),(856,162184676409378),(857,11806195462790361382941),(858,11745443855),(859,9298001285247925452954),(861,34088887451680),(862,8412670175645416308881),(863,284757342233196325944452268046),(864,1040427732599685255),(865,34760011924706101771681818),(866,3383355),(867,284758551601733291994249576486),(868,3449203),(870,114363102445743),(873,284757342233196325944452268058),(875,8929066404873044705419),(876,120960977551499),(877,113810192154769),(878,70730204160225930346872970),(880,1139544311555612853),(881,103366643826845),(883,11745288327),(884,124806851911818),(888,28413151371729298268962848),(889,842273196279382070),(890,8633923006042299809964),(891,98967724851368),(892,4929066278123741773621262914387994),(893,119858981978175),(894,120960977158227),(895,289708195769706060924267692066),(899,1040449725516931207),(916,83572145831960),(932,27506309356490795795062810),(949,13892968618),(950,4464575984982540206105),(951,96218677100583),(953,102263843504186),(954,11585073225236054728730),(955,114852565067372739238002739),(956,100616992120970),(958,113258959781966),(959,32989308665882),(960,14315123807345938333762),(962,119856029548634),(964,1135036313882042570),(965,7822338331541016494214),(967,9298217483321558556876),(969,76472970792326687394119834),(971,127008761258150),(973,1540278906819895321),(975,1135006073687965820),(994,85216178167858),(996,108211921663782136115421222),(999,7969961822627082592394),(1022,106664373338267),(1049,581900735574761486513669161099),(1059,1035926881885814886),(1078,138550679928895),(1079,396360202884530208),(1080,963870386017198219),(1081,1504246261309063238),(1082,183623744045126),(1083,196819561537603),(1084,196819561537571),(1085,76171255918323485374070989),(1086,1135011021960085660),(1087,113813010628689),(1088,113813011112078),(1089,11745411217),(1090,3383655),(1091,936862535235256395),(1092,936862535503929483),(1093,4464634540025644253246),(1094,1117019161626460249),(1095,11745214503),(1096,6899906535768877908119),(1097,83572548378713),(1098,3449209),(1099,87970997739655),(1100,8929206034605851328662),(1101,120960977551547),(1102,27716730942),(1103,68916852324294334302339214),(1104,1693419987324821559),(1105,8412692696941886718105),(1106,13892706439),(1107,788223404419457159),(1108,3088737),(1109,36573806496004065898790937),(1110,1693419988130259032),(1111,118761685827719),(1112,34760565381074806249078826),(1113,1504313882884890703),(1114,1040450275608019079),(1115,1094498968359354550),(1116,129207784300683),(1117,100617059156103),(1118,423386748853665824),(1119,19109822912278910582534009236425588762),(1120,873799495061913738),(1121,1040432681274695830),(1122,13893132463),(1123,8412692695292820635790),(1124,100616052523143),(1125,8486470663288824971398),(1126,8966135553749580988598),(1127,1058448728514674830),(1128,12483674175),(1129,1094478076094898346),(1130,13892722831),(1131,824254950485901447),(1132,1044962120431952007),(1133,106664641511558),(1134,1040455773166624934),(1135,118209782169742),(1136,118211594018951),(1137,103916131229862),(1138,118211527385238),(1139,3948017612972844769342),(1140,2629947),(1141,7490080713748104462364),(1142,1044962122311065775),(1143,3689727161645259980834),(1144,118208238657678),(1145,118208238665881),(1146,6775131975356348764950071230414920),(1147,113811198836890),(1148,117657006293078),(1149,129758144512139),(1150,129204361478283),(1151,3514721),(1152,3481935),(1153,111612175433867),(1154,3416379),(1155,138547727220860),(1156,837755852756664378),(1157,114363102257291),(1158,1040449725382910154),(1159,28186492990),(1160,1139531116141191322),(1161,133055739773139),(1162,14765744323),(1163,1433770),(1164,50583441104958),(1165,127007553347719),(1166,120407261847691),(1167,3449175),(1168,3383639),(1169,100064820248630),(1170,50583440908313),(1171,73146875104243433854066857),(1172,11806461176817912307744),(1173,1040432131183337622),(1174,1117010367546597430),(1175,2892119),(1176,3416445),(1177,113810192179339),(1178,1425470),(1179,96218006110347),(1180,133606032556210),(1181,16309330098),(1182,1491118),(1183,103366643826827),(1184,842270997189091467),(1185,120409073827982),(1186,127007485976711),(1187,9597706318),(1188,968374535266058374),(1189,102814740168794),(1190,129205167055014),(1191,96217603424395),(1192,102816082477195),(1193,14430003350),(1194,12214992959),(1195,56523739179596072250032191),(1196,113811198787734),(1197,118209782038662),(1198,127008761045127),(1199,127005875363982),(1200,183623744045070),(1201,3383631),(1202,2892111),(1203,3416411),(1204,2842967),(1205,9298217483319410770074),(1206,2941271),(1207,990912328639307915),(1208,1040432130981970062),(1209,138548934582331),(1210,1089973374874959933),(1211,842269348726947979),(1212,138550143320125),(1213,15503745190),(1214,1612355193964904486),(1215,11678072966),(1216,37782621630646255813632034),(1218,1116992773615460380),(1219,113812004266123),(1220,34760417753075723381891134),(1221,136353804566617),(1222,129206173802669),(1223,563001634427650090),(1224,28454928446),(1225,1089970077414260850),(1226,3383667),(1227,86321998798998),(1228,118208037339289),(1229,1711436585058926652),(1230,14698438810),(1231,102816753819802),(1232,102816082665614),(1233,1135043460169924701),(1234,1094477526070509718),(1235,3416435),(1236,936862533691826311),(1237,136349642858551),(1238,837768498281513018),(1239,120409074057386),(1240,96218006102151),(1241,1026919682832433320),(1242,120960977617083),(1243,8633913992245572624550),(1244,1711436585663029340),(1245,1630371791766306890),(1246,104576031423286146071388186),(1247,14020088512500852293692),(1248,34760011924706101771370522),(1249,10335928343),(1250,113810192121991),(1251,129207784136843),(1252,1058466322848465038),(1253,846779546028187787),(1254,103366643761291),(1255,873801694353678506),(1256,133053592027315),(1257,129205167054990),(1258,136352528539703),(1259,13651108582383788974135),(1260,76472970792326687528386754),(1261,12322848430735546228806),(1262,873801694353678509),(1263,1540282755446235158),(1264,3481963),(1265,106664776032399),(1266,9150625516331694743727),(1267,51681207574543),(1268,8523413693231168536710),(1269,8375664084311025746090),(1270,62870083174197565844455560),(1271,93468018589758),(1272,10268844167),(1273,932333644021956751),(1274,1116978479696125980),(1275,1695887),(1276,76473487157030168680571050),(1277,11745411207),(1278,1896143544348508216),(1279,11437733460926311882774),(1280,1441185969646010393),(1281,91819556847751),(1282,113810661916807),(1283,972895730905194646),(1284,1094495120404332698),(1285,3449191),(1286,1040449725315760270),(1287,11745362059),(1288,118211594215559),(1289,28454928443),(1290,114363102478511),(1291,968389382498336903),(1292,136351858401432),(1293,297140974714950986839901093940),(1294,13872496542762007986201),(1295,833265998702682264),(1296,130307833036971),(1297,1914089222441615402),(1298,102266326605882),(1299,1035929630799093894),(1300,69519986937908557633470598),(1301,8486326530506415587462),(1302,1094477526070542490),(1303,30226244885683271100694562),(1304,981886983817895994),(1305,11678261401),(1306,1103503417425625244),(1307,102266326794298),(1308,113810192121995),(1309,1094495120471548054),(1310,1139539913509036205),(1311,1058466322915647686),(1312,1094498968359362743),(1313,96217603424391),(1314,1089973926376063130),(1315,37783396492988639521259576),(1316,423388948413792288),(1317,842269349196808334),(1318,118761685459015),(1319,562999986703908926),(1320,67963555842068352477073370509482319890),(1321,127007620407462),(1322,8634067138824709456076),(1323,11806479191216153165853),(1324,120409141239986),(1325,1094503917571096749),(1326,138553096011869),(1327,1433743),(1328,1058449279075721355),(1329,833262149740863630),(1330,32342381650910976496230442),(1331,909822792575983645),(1332,100949253964441708053258310),(1333,138548934844507),(1334,846824135369770964982606528599),(1335,114363102093451),(1336,8929206034602898145415),(1337,6899888524119080394894),(1338,1139539913509396685),(1339,11678113930),(1340,138554237280443),(1341,84122707042446),(1342,113809722359953),(1343,222108060123170),(1344,56524034363536096271450254),(1345,1099011914909311159),(1346,118209245298823),(1347,11806443162419402809376),(1348,8966176069101918019757),(1349,202317388111945),(1350,981897978934173774),(1351,120407261945998),(1352,120407060521102),(1353,70730278001249820706291850),(1354,599233709292125307270466224332),(1355,986406528444915883),(1356,707149264204210315),(1357,1094477526137757862),(1358,783711007826690187),(1359,102815746965565),(1360,1544801199554494520),(1361,299612622593935916802236678166),(1362,1612355193965133894),(1363,1396146674501828630),(1364,202317388120143),(1365,932341341542989959),(1366,118209782096015),(1367,8966176068551893532811),(1368,14942425704639981224002),(1369,12987052814028199165977),(1370,423386748786556960),(1371,11678113931),(1372,118209782333583),(1373,205065629892642),(1374,59485042142221567771490253207658119174),(1375,511837851484241252484368988634089773088800),(1376,27918057534),(1377,4612109405175033364509),(1378,1121523865060548665),(1379,851283145587925083),(1380,1089973376687325334),(1381,114857250806115026670026844),(1382,1089998115900416135),(1383,4612208494814343954494),(1384,193520221151264),(1385,127005338443918),(1386,1121524412602171542),(1387,11806479191216354689056),(1388,113811131588747),(1389,871585959133831136439943487520),(1390,34760011924705551143452694),(1391,13872496536165005320217),(1392,9150422813659485626426),(1393,1121523314097201318),(1394,10335993889),(1395,9150269683578593550423),(1396,136349643120727),(1397,117657945710681),(1398,130306826453197),(1399,423388948413792281),(1400,1094478076094898330),(1401,986394982230483078),(1402,136353804386393),(1403,9298212923638247186507),(1404,10335928353),(1405,36573474423075646063656985),(1406,118761685926023),(1407,963883580156223566),(1408,100617059377294),(1409,824241204443005014),(1410,1053959970750283865),(1411,1089954680358510679),(1412,11745411211),(1413,1026919682631098536),(1414,15369650290),(1415,7932942225440269975638),(1416,8634058125027780444298),(1417,12550791307),(1418,31133086873890827477975062),(1419,56523739179593322934091839),(1420,7158183480145334190214),(1421,136351656837177),(1422,84122774093878),(1423,8634058125027579388042),(1424,8929061901823173116039),(1425,91819959500935),(1426,10334953487),(1427,120410617364573),(1428,13208386729564038815782),(1429,981886983818403975),(1430,71032804604059206437519502),(1431,1062978719373934731),(1432,9298194954321929101383),(1433,4746653365566915461932287771361414),(1434,69521130766643865874161798),(1435,106664373215371),(1436,1117019716348870822),(1437,3800425643785433907222),(1438,1135043460975263849),(1439,87971467477131),(1440,100616052621465),(1441,7158160955548516860042),(1442,75264303263144142135746731),(1443,1135036313881641130),(1444,1117025763930816617),(1445,1116991675178483832),(1446,8671005660219421343883),(1447,932346290217803914),(1448,107214665760854),(1449,4243174508307478405146),(1450,13355924648408021327914),(1451,968374537145204799),(1452,9298253512116429856951),(1453,13651113095330339184727),(1454,76171477310752275358351477),(1455,56826413437437686706421902),(1456,124806650757288),(1457,8412557571359201657000),(1458,8412526040113757872262),(1459,1099011914909573335),(1460,1094495120471548039),(1461,13208332681419566997542),(1462,1711436585058926621),(1463,68915671624569631903293594),(1464,896317493198766215),(1465,1094477526137757831),(1466,68915671629080378624761991),(1467,103367622207080622914215958),(1468,101167351849095),(1469,127005875363979),(1470,1040432681274720431),(1471,120406858768467),(1472,69823878640316744065187990),(1473,1040449723772100783),(1474,93695994050526330485137430),(1475,1121521114201645228),(1476,1139513522210095258),(1477,1094495120404078731),(1478,968357492902936600),(1479,824242304827080728),(1480,720660613043462279),(1481,564557786411420262863350186122),(1482,927840490828922958),(1483,12483674206),(1484,73145620441881706022551584),(1485,981870489935855709),(1486,98967590600848),(1487,85772108693537),(1488,1053955570891857998),(1489,87971266158727),(1490,6774904233074746505169469876854798),(1491,1099011913835569335),(1492,873801144396603567),(1493,100949106390486919353589774),(1494,96218609991815),(1495,6863017558368784269427),(1496,936862535503716491),(1497,3383358),(1498,9150404814659709632569),(1499,810742502202245148),(1500,113260167282721),(1501,161635054706711),(1502,111829881506892948957519927),(1503,1135035763588415581),(1504,1058470169930997930),(1505,11437787504121773080598),(1506,11745443985),(1507,113648177664765879021682744),(1508,101167352037529),(1509,1117005967486820430),(1510,1116994972370542650),(1511,1135043455740772441),(1512,1135020366264770638),(1513,1135024764043100249),(1514,106394622638973019742765088),(1515,1035911484024758359),(1516,69521167673662056447795350),(1517,8670987639222969647238),(1518,8080606261020429049990),(1519,963872585039945786),(1520,1040438178900009098),(1521,100616052547719),(1522,118209782218897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e320d1c0c916ad 0x2ec5c74983817a 0x9b6152826c96af 0x9aa137c2a504dd) (w 0x345a8426b854a 0x2c3e1fd8b0e96a3 0x29a25c6c4931755 0x12241ba4a698922)) (q (w 0x139e0a384e686eb 0xc4a092c1f50249 0x12e40694313891a 0x12360e48b9281a7) (w 0x9c2220c99d0881 0x123c5d24271854a 0x7a60aa81e8971f 0xf52088c2a50221))) (q (q (w 0x122c56d43d58912 0xf0e24983c28913 0x26f2245c2a51709 0x123c32344918922) (w 0x124e0288228891f 0x2a4a323c0c502b5 0xd541e783e705be 0x41c5388b0e879f)) (q (w 0x22621f3c0c90252 0x1c0a44cc8e1004a 0x2c2a470c71708d6 0x270432641cd839a) (w 0x3ac4a58b9b11f2 0x2de44a449bd8206 0x3240998137009a 0x29c60f1826c9383)))) (q (q (q (w 0x1f72549c4a5091d 0x3bc3b34adb95c2 0x1f7c236874e95c3 0x2e4e573837a970b) (w 0xc45d2c2f11075 0x277c3f94bab880e 0x2f9e0e78b4693bf 0x1f725f4c46907a9)) (q (w 0x29e44e747dd8846 0xc1fe4a798372 0x6344bd85f087fb 0x2d3603e8b4c97d7) (w 0x115a41ac4231069 0x2c3a00ec4cf003a 0x8fc2fd818b00f2 0xfec5a880c9008a))) (q (q (w 0xb0c16b852088af 0x2fb603481d68a43 0x249a5f7c1b103b9 0xfbc085416b82d6) (w 0x67417a410b8266 0xbd634488dd0652 0x2d2a194c9b703b1 0x1faa1f7c5c50846)) (q (w 0x11ac42046898fba 0x26de02289c0924f 0x148616982c70a41 0x23f2579caf30269) (w 0x56c5a34bf180d2 0x2fce1288728968f 0xa045fac23903ad 0x1e4081813917ef))))) (q (q (q (q (w 0x3e44de4bf9836e 0x40c0a18728937b 0x2fee09d8a5f026a 0x26925fec1430e5d) (w 0x2e4a514c1fb1452 0x94434f4b9397e6 0x4da5ffc83b0e72 0x40c54e4c0194be)) (q (w 0x300254ec0bb12fe 0x1462600c13b0176 0x2c0a28cc791100a 0x1cc53d4c038186) (w 0x301605d870d14f7 0x101408186fd0f59 0x2dde056877916ee 0x2ddc09c858b1379))) (q (q (w 0x1d42318b0f0f56 0x248447f87a91566 0x22ac36a86df0746 0x50c12887090b0a) (w 0x1ecc27187b70e56 0x2a74395458b953a 0x117a2c5c58b0862 0x15c54186ab0b5a)) (q (w 0x2abc13e82810d02 0x7ec0d1897f0206 0xfc22c5c5b70b16 0xdb22d6c27f0536) (w 0xe8c3be89bd918a 0x2fcc32288ab14be 0x3a54ecbf90e52 0x2a7405d895114f6)))) (q (q (q (w 0x2ace6008bfa953b 0x1db22c5c58b153a 0x1f6c36682e7111e 0x22ac03983990746) (w 0x1f9439782510e1a 0x162c4688c05054a 0x30145e6488f854a 0x30045fe4a9d854a)) (q (w 0x162c4688a9d111e 0x6cc1f8458b854a 0x197c0a643f18b5a 0x4e40998067009e) (w 0xbf448882e48b5b 0x62c580008cbf 0x223e14e80f9076d 0x19c254ec0c311f1))) (q (q (w 0x118c2074b7781f2 0x103e230845f0762 0x6fa31cc06b0c71 0x2d043944bf38696) (w 0x3016329894897f7 0x207254eca9d0e51 0xc417384eb0d9a 0xe6423a89df080e)) (q (w 0x22f455a86d50cd6 0x1012366c89d0712 0x19ac2318bff0dfa 0x164c1c48a490d9a) (w 0x2b405d8af5002e 0x16dc03c813911be 0x2922366c0010b16 0x2b4237ecab5151a)))))) (q (q (q (q (q (w 0x242c37e4a8d88d6 0x1bfa37ec8bd0732 0x21e434f888b049e 0x243c50584e310ee) (w 0x11d644e86d508ea 0x2afa2b2cabb0ac9 0x2b2411f85330486 0x25f45528177096e)) (q (w 0x173237fc4e310f2 0x282c37f4877849a 0x227448786270daa 0x22340a4871c8dff) (w 0x4dc20c82e70dfe 0x107421180170192 0x40c07b81050dfa 0xe9c23a46fd809a))) (q (q (w 0xe9645e8a49074a 0x162c2db85930df9 0x1ca223ac6cd0002 0x59c06746cd9806) (w 0x1484366843702c6 0x2a7458140cf87f6 0x19141d284230862 0x24da1d2c4750b16)) (q (w 0x50c5fd44758276 0xe94000813b08ea 0x5040a1872688eb 0x162e60080f70a43) (w 0x45598c011725 0x41d284750b16 0x1b3406780168d9b 0x41d284750b16)))) (q (q (q (w 0x2fe4067c7b90003 0x162e039872288eb 0x11d600084750ce5 0xe9c1eb8205145d) (w 0xadc524835b021e 0x11ac077855906ea 0xd9444e8627050e 0x1c8a087c2a50712)) (q (w 0x2104087876509ce 0x1fac428880d0f32 0x227a1ebc00108ea 0x203c429807d069a) (w 0x33e1eb8001019e 0x14413088df002d 0x2b44231845f0666 0x196c1eb80cf1046))) (q (q (w 0x217444e83890d06 0x423a87eb054a 0xf5e03c88de819f 0x33e00080cf0ce5) (w 0x3dc3b244758206 0x20343cc8841021e 0x11d408287eb10a2 0x772067c001019e)) (q (w 0x19ca23ac053009a 0x19ca067c001019e 0x139c33946cd8206 0x33c0a087650e46) (w 0x5145a040018002 0xb6c1f28310819f 0x15c444431187a2 0x19be1dc866e8dfb))))) (q (q (q (q (w 0xa0428882c511b5 0xc4446546ff8372 0x6c02b82288623 0x8a200dc99d0c92) (w 0x4ac5a1487986a2 0xc8419280e68257 0xc9648a8bda81cf 0x222602a804d0b75)) (q (w 0x222e1fd81051809 0x2dda446c1430e01 0x19c244ec1030282 0x13c46f4a9d8282) (w 0x9b2559c01b0c92 0x18bc30f82b70b9e 0x187e04088ba8b9f 0xf4630983d1142d))) (q (q (w 0x26f2309c8e904d5 0x6dc14048e9810a 0x232e06488ca937b 0x23f255dc07d15b1) (w 0x42411448fd80f2 0xd261a484588453 0x3a55fc1771611 0xb0c2094ad9801a)) (q (w 0x1444a44b93858e 0x324445813908be 0x1f3c0af88dc9293 0xd2452a48dd860e) (w 0x7ec08189408693 0x23143d34941961e 0x2f6e1a6822894ab 0xeda28cc5150a31)))) (q (q (q (w 0x31c44b4bf9820e 0x2fee05e8a7a912f 0x27125a3c165168d 0x58c59c4bff8172) (w 0x57c5a34c0182b2 0x180e0828602968f 0x41448e89370e11 0xc2618488ae9807)) (q (w 0x22da457c00915b1 0x6fa56cc2c9058e 0x26c43844c05918a 0xdbc2844c0793e2) (w 0x27be09389ee9813 0x302e397813d0e9d 0x219441284911085 0x2b865708842981b))) (q (q (w 0x303e01280210831 0x1d6256bc2a515ad 0x1cfa608c739027a 0x51c3864c138286) (w 0x176609385d8982b 0x190a60bcb0902bd 0x29a427c863b05ce 0x1bb44b186a70ba6)) (q (w 0x266c28a83a30dca 0x96c19744f9866e 0x174e1d18816865f 0x1d62321c3371375) (w 0x24645dc46ed8282 0x2c0a60cc1271492 0x25061fd80c91282 0x22d2560c1271581))))))) (q (q (q (q (q (q (w 0x63c34648b58dce 0x2c0e27387288d1b 0x13ea46cc30d11b1 0x306e412881f1742) (w 0x137a571c18315c5 0x9ea186c30d031e 0x272e4e588db02b6 0x2a125cbc127172d)) (q (w 0x259c5604c1d81f2 0x30860db815a983f 0x128c0df4c238502 0xadc14189ce984b) (w 0x23ce479873a939f 0x234a053c127014d 0x2a22613caf100a6 0x49c2004a898536))) (q (q (w 0x128609384a08803 0x114224ec1270939 0x49c2274451824e 0x1136093844c889f) (w 0x126a24fc127093d 0x49c203449b824e 0x10260938408880f 0x114a202c1270809)) (q (w 0x49c2014453824e 0xe0609383808807 0xe121c1c1270705 0x49c5244385824e) (w 0x291e0938a469493 0x1722455c1271155 0x49c57d45c9824e 0x243e093890e95f7)))) (q (q (q (w 0x26421c4c1270711 0x49c33f4991824e 0x23d609388f48cff 0x9c2528c12714a1) (w 0x49c4ed4271824e 0xc16093830493b7 0x22f2356c1270d59 0x49c4c748bd824e)) (q (w 0x39609380e4931f 0x2bba300c1270c01 0x49c3514aef824e 0x1be609386f88d47) (w 0x17f2509c1271425 0x49c2cf45fd824e 0x156609385588b3f 0x279a458c1271161))) (q (q (w 0x49c1ad49e7824e 0x446093811086b7 0x2d4a5eac12717a9 0x49c2754b53824e) (w 0x1a7e093869e89d7 0x2eaa567c127159d 0x49c1bd4bab824e 0x2b0e0938ac286f7)) (q (w 0x277a09fc127027d 0x49c00049df824e 0xe9609383a48003 0x89255ac1271569) (w 0x49c2074225824e 0x43e093810e881f 0x114a093c1270de1 0x77c49a46f181d6))))) (q (q (q (q (w 0x30ae33584069853 0x20ba5b8c02b16e1 0x11325c7c337171e 0x8444c4c2d8666) (w 0x30be0ed89348043 0x10ae215842f0c7d 0x24d2618cad70fd1 0x17c2619c2430be2)) (q (w 0xada2f8c7d11016 0x119c24f4c339866 0x85c28d4c358736 0x85e2da823d082a) (w 0x266a28dc5cd0855 0xc8c2774c3788c6 0x13be0808b6e8647 0x127a61cc0730e41))) (q (q (w 0x40c2d64c3b92ca 0x85e10b85908b5b 0x1c8454c89f10c99 0x50c3a081410ec6) (w 0x30f6273864c9533 0x1d8c3908a990172 0x2a660a181410e82 0x108c1c488ff0935)) (q (w 0x30fe05c864c8937 0x1f422d2c1030b49 0x1b9c3264c418492 0x94e12989929887) (w 0x12c62d785b50961 0xe0a622c1470e41 0x25961d184a112ca 0xc861938321147d)))) (q (q (q (w 0x4ca51fc3a30941 0x17ea4f9c13913e6 0x311e06f80bb12a2 0xf9a34cc6991455) (w 0xec45d34a2b96e6 0x30de1418c369893 0x101a625c4e9047d 0x8240f84c4d925e)) (q (w 0x7c615285430a7a 0x137a627c02509b9 0x63c58b4c51831a 0x2c5e0c58b1698a7) (w 0x8fa50ec5571439 0x29a515c0c71456 0xee42294c558772 0x2c003836c98af))) (q (q (w 0x1403e8b34800f 0x8a259ac1c1038a 0x18aa0e1c1c300ae 0x18ae35f86d300c6) (w 0x702282c4d90a09 0x40c1f841c18386 0xfc61dc844e8387 0x2b2235fc3b90811)) (q (w 0x1b2448746d3818a 0x316e128873498b3 0x172262ecc590a85 0x11b42cf4c5f83d6) (w 0x318633583888b3f 0x1722631c6150b65 0x18c46194c65848e 0xe065c7838098cf)))))) (q (q (q (q (q (w 0x2e3e4f884e711f1 0x24d2511ca231321 0x2e3c39b4c698dce 0x1c540a087570286) (w 0x1cde4f089908e2b 0x2b425c7c38b1321 0xd0417f4c6b88d2 0xbfe35e8393072a)) (q (w 0x8bc103809703e5 0x18c430a82b70456 0x6e44e741f38b66 0x2aae0c78aaa840f) (w 0xe22636c52d093d 0xcdc5114c6f8cb6 0x31c631b85a09447 0x31ce20f84210c7d))) (q (q (w 0x18fa0c4cc6f0311 0xc21cec3a1073a 0xe8621284a1125e 0xe2263ac4770d45) (w 0x31c2615c2f11856 0x19642004c718512 0x18ae19b862a8cb3 0x6dc531804d0501)) (q (w 0xf1c3408a4098ef 0x6dc0dc8a9b031a 0x13fe39b84fe98f3 0x9c239bc2490fd5) (w 0xc9c1d74c7b83d6 0x16741f18562864f 0x2ecc372828918e2 0x31f614285c2875f)))) (q (q (q (w 0x31fe1a781bb0a21 0x24d2419c34b1065 0xe8c3ed4c818ffa 0x32161a588809907) (w 0x321e14e80f904fd 0x2732371c29d0dc5 0x297c4bf49cd837a 0x1e14212848e9913)) (q (w 0x25ec32284a5133a 0x236c11c80ad03c6 0x78413c81fb0c9a 0x233c33c865316ae) (w 0x3226644823912fe 0x207c40e866f1029 0x1c02645c8171042 0x2dfc2024c8d884a))) (q (q (w 0x2dfe487891f1492 0x1afa2f6c5ed1269 0x6d428646bf85e2 0x32260628c88991f) (w 0x1eb207ec0fd16dd 0x1eac3da87b31526 0xe343954a938f6e 0x2dbe03d8976871b)) (q (w 0x2dbc05681e31525 0x7ec06482391912 0x2dbc05d80c9071a 0x74a549c2391912) (w 0x6cc02583450a46 0x17c02e814c8097 0xd44f6813480bb 0x12a01ac103000a))))) (q (q (q (q (w 0x16426081c30532 0x1ec081813500ba 0x1641c380350366 0x130434e81b300ba) (w 0x2a4c26f84db0b06 0x8e40fa807b026a 0x12cc64481030176 0x50c1d0403583f6)) (q (w 0x1edc3d587ad0746 0x32405687a90e56 0xd60fd80350176 0x12e0db807903ad) (w 0xd66448239006a 0xe340a18ac707a9 0x1eb402cc72b0f56 0xd42ba89cd0f6e))) (q (q (w 0x32411c80ad03f6 0x2cea01acc890176 0x1cac3d487b3084a 0x4ec00b81e113d2) (w 0x9cc249813517b6 0xd443c801b0966 0x7ec06480bb0206 0x32240028239015a)) (q (w 0x17603e8934806b 0x127202fc1b90a15 0xe8c57f41d3989a 0x6644cf8b0a83c3) (w 0xe1e63c8934868b 0x77a4f6c92b1269 0x2a4e0c689e9065a 0x3ac07c85f70e95)))) (q (q (q (w 0x1a92563c2a50f46 0x1eb25b7c27d046a 0x50c5b78107158e 0x114395838d0f56) (w 0x2dbe15287a301be 0x1eac5638a330719 0x1d2c4e281411456 0x3e43d6877912fe)) (q (w 0xa943d181070206 0x21fc1d049c58f52 0x6c39580570f5a 0x31405d87790f56) (w 0x27dc09c88df015a 0x27141db827f0276 0xa943d187a716de 0x27ca00dc7a90f6e))) (q (q (w 0x1a9202cc059015a 0x16b446d43a18176 0xab40d188df1132 0x1e9c22383a100b2) (w 0xa943d1829d0f6e 0x16b404088da80b3 0x20615681a311be 0x2045ed877913e5)) (q (w 0xe8415287a30f4e 0x1e8c14e80590f5a 0xe345634059854a 0x1eb40d180df0f56) (w 0x1640838275138a 0x6c14e874b0282 0x1edc3d482a50f46 0xec42d385508037)))))))) (q (q (q (q (q (q (q (w 0xe3402b8a6707d6 0x4e405680bb0ef2 0x68c0a08a2d0f56 0x2bc40fd86e30e96) (w 0x1ea44fb82a50f46 0x46446940598036 0xac0c286810296 0x27dc4d2823d0322)) (q (w 0x40c355877912fe 0x7ec0d18059020e 0x1ea415287a30036 0xe3419987488037) (w 0x68c01580df072e 0x4ec0fd89a516e6 0x12940f84059826e 0x284289857f0f6a))) (q (q (w 0x95437b89790b42 0x6643958a1d0f72 0x8f4120824301be 0x1e8415287a30ed2) (w 0x1d2c3dd846d0f5e 0x144c56540818772 0x150c25287b50a16 0x1b9404081e304f2)) (q (w 0x18442f588950d92 0xee4227867b0cea 0x1eec23683d10f56 0x1ecc3db81370276) (w 0x3e43a580590886 0x40c3bc897f13ee 0x1e8407581070f5a 0xda02cc2a50f46)))) (q (q (q (w 0xe5c06f832b0342 0x2f840c884dd005a 0x16409b891b0616 0x40c3bc897f13ee) (w 0x1e9c3d082a50f46 0x1eb41c68be8806f 0xa943d1853317b6 0x3243d580ad0f76)) (q (w 0x27dc09a813b0ef2 0xe342ef40598f42 0x1bf41cb839905ce 0x1edc51680570276) (w 0x27dc3d5813500b2 0x1e8c05680c90ef2 0xe8435287a1054a 0x1e843d4801b006e))) (q (q (w 0x2c5c467401b854e 0x2d340dd8970806f 0x21446280c91686 0x2dec48185ba80b3) (w 0x2144628b43018a 0x1444440818192 0x466152870c8143 0x256459b84e903bd)) (q (w 0x6c46280850102 0x1fc3be4081877e 0x9e413a8b5e83e3 0x4e43be818b0482) (w 0x1f6c3f88c4b03e2 0x2041df801b054a 0x2043ed801b12a2 0x25dc3ed41f1854a))))) (q (q (q (q (w 0x3143be8947054a 0x20400d83bf03e2 0x1df408181b71122 0x2043ed81f1018a) (w 0x6e152801b077e 0x2064d9817f0651 0x7c61cb83670729 0x8fa13ac0770729)) (q (w 0xa44d2430b806a 0x62c49a43298056 0xcae06281fb0482 0x169c50c81df0de9) (w 0x7ec2a78b590b12 0xcae00d832a86cf 0x18d40b243a18002 0x289c1d0825516ca))) (q (q (w 0x206c3f8832b03f6 0x6c11b89ed0332 0x320414043a183f6 0xf463f881fb0036) (w 0xe8411e801b070e 0x24fc3be438783f6 0xfae3f886468743 0x2e541f58c771269)) (q (w 0xe8410c83d10392 0x6c1c389a51536 0x19b21c3c32b03f6 0x2e9c1d8840318ce) (w 0xa0c57485b70b4e 0x16245c38a828743 0x28341d0801687a3 0x2b400683670d02)))) (q (q (q (w 0xd9e54d83d1184e 0x2d8427884db0439 0xd9a1d0c2570186 0xb9c1e883a115f2) (w 0x13c02b83971102 0x2a6c13b81c9037a 0x30ba1b3cc2711c6 0x7ec1b38281009a)) (q (w 0x3459b893486cf 0x1a042088a408743 0x2d921e8c3970b76 0x135c2a78125098a) (w 0x15c1cb83d1030e 0x28b455781c9009e 0x309c0fd83670742 0xd9e5b08938824b))) (q (q (w 0x7ec51681c9068a 0x2d621e8c2190332 0xfae0fd854f0b4e 0x135c5b08635144d) (w 0x154026839707d6 0x8f40cc821907a2 0x7ec61381250482 0x56210cc15f024b)) (q (w 0x90410c8a41058e 0x290210cc12503f6 0x100e0ad815f058e 0xf1c54d44e991a6) (w 0x13a40af8a4107d6 0xcac1c381250432 0xf4457841258036 0x8660fd823d0482)))))) (q (q (q (q (q (w 0x24d2195c01b1269 0x5bc4fc4387836e 0xfae21188ac87a3 0xf4651083d10a49) (w 0x1272292c61f1269 0x108c25045518846 0xc2e185823a8aff 0xb6e16d83c50f25)) (q (w 0x1fc2c4c0c50271 0xc2a2d6c1070b4f 0x24d20c2c18504b2 0x309c274461f93ba) (w 0x73626181cc89d3 0x2dda1b3c3671615 0x15a42a646358206 0x52e0a58b968a9b))) (q (q (w 0x6a2b4cb930f9d 0x25bc1a44095812a 0x1b8e08388788693 0xb6a359c2a50d65) (w 0x2c5400d42db85c6 0x1e4e551801a8deb 0x6a3d1ca7510f5 0xb0c32f47a99676)) (q (w 0x1e0ba80068cbf 0x31c20bac1530bdd 0xf4429145ef854a 0x148e45f801a87a3) (w 0x2aca3d7c0851665 0xa942e747cf8206 0x43e0a0810e8b9f 0x270243cc5790001)))) (q (q (q (w 0x34419487b9456 0x124e08484929067 0x25aa1d2c5790749 0x11a427c487f8372) (w 0x222621e8b6889f3 0x2eb244cc02503bd 0x2e452140838106 0x22fe056840e915b)) (q (w 0x24d2469c0fb132d 0xa5c5b049038ed6 0x4244de491b8536 0xe1e1c382809273) (w 0xe4a49fcc0f03bd 0x9ba32ec8810cba 0x14ec5aa426f81d6 0x2e94413453b88a6))) (q (q (w 0x258c1c0c3810706 0x220656883a30d06 0x10945e984690e71 0x251e1fd84a1093e) (w 0xd4a4b5cbb30d05 0x25ac5ea496f8a4e 0x1cbc12887ea92d7 0x265e637887492ef)) (q (w 0x114a4d9c29d1395 0x68459c49c1983e 0x272e57b8842938b 0x22aa39bc7370f79) (w 0x2ad441148ab84a2 0x2d54174838493db 0x27ce234882485d3 0x25cc3a782910fd9))))) (q (q (q (q (w 0x27ce4f9881692e7 0x2f8a4fcc2f10801 0x244c2304a21828e 0x734288491388be) (w 0x78c49541cd8a12 0x14cc25184430a86 0x236c0af8552944f 0x15241e58afd06a2)) (q (w 0x290e32d82609457 0x21cc1ae82bd0609 0x28fc49789f8860b 0x24be0a28a8e86bb) (w 0x9b4135804102e9 0x29618d80a494cf 0x266a18dcb731451 0x17543ba46378c6e))) (q (q (w 0x28a660f84908bab 0x29d617884a51549 0x1372194c329061d 0x2a8e0c38a9b0342) (w 0x1332559c3790655 0xa1c088401d803a 0x4ba565c0ef158f 0x1c8a57bc13b0b16)) (q (w 0x2bf63b28af9828e 0x2a9428b83170c7d 0x6a4252853107be 0x17e40be869f09c6) (w 0xa1400c85cd0b86 0x16cc30a83f50916 0x1ae44878a0b112a 0x19200cc2a71766)))) (q (q (q (w 0x26ac50040658b7a 0x504393417d8e86 0x17e621188bc8b7b 0x73e43e81cf0a1d) (w 0x1a523a1c8db06c1 0x2e8c5474695869e 0x6c2924b1581f6 0x1634185452586f2)) (q (w 0x21345ad8828962f 0x20a625e84b7106e 0x82404bc09707f9 0x2cde21184009667) (w 0x8fc12081a116c5 0x286611f8a190982 0x285a1b9c3731269 0x7ec3554a178196))) (q (q (w 0xfde57583f69677 0x2aca02ec01b00b9 0xd3c33e409f813e 0x2ace0758c548cfb) (w 0xadc141861f12e5 0x1d3c5d4874a8c3f 0x2bae3a982a50bba 0x312c5b180330e05)) (q (w 0x1d7401a893502fe 0x2d0e575830b0ea6 0x18d45a18aeb070d 0xc2c5a1823d004e) (w 0x2d0c11e80270ce2 0x14b42f743878616 0x11d421b4b438d46 0x1d4c11f89350316))))))) (q (q (q (q (q (q (w 0xe843384b4d95d6 0x2d365a680c515d6 0x4ec0a18b410b79 0x1c0c034893496b3) (w 0x2d7e57589ef16b7 0x185c3b184a50bf9 0x2d963b0875f0d02 0x2df461981e30c25)) (q (w 0xcc0dd800b16ca 0x1d9c3a9875d1602 0x2d645ad85b512e6 0x2bac1c3874f169a) (w 0x2bac5af8935034a 0x17b433840338e06 0x442019caeb0066 0x694373813901d6))) (q (q (w 0x1c0c338807303ba 0x1d9c1448aeb126a 0x27c433843878b6a 0x50c2ed85bd0bdb) (w 0x2d3618e80d28c27 0x11bc1d3828f03d9 0x50c52488bd0d76 0x107421e8727048e)) (q (w 0x1d9c3a887470eb6 0xcc3a68aeb0b6a 0x2bac634841883db 0xac6144b598ce2) (w 0x303c5758b5916b7 0x23aa0f6c67103da 0x164452784e101ca 0x16f21f4c3e90666)))) (q (q (q (w 0x30a2475c14313e2 0x1c0c49a818f00de 0x1022527c67115d6 0x17b43934b5998c2) (w 0x1d341d182f10cce 0x1c0c0f687570066 0xe641f486bc8bdb 0x1c0c0388395072e)) (q (w 0x293c3af85ed0eaa 0x16d43b387530eba 0xfa61d8867115d6 0xfa42f6c02516b5) (w 0x176a1f4caeb0ce2 0x2bac2f6466791d6 0x1c446345ed8ce2 0x1d741d187030eaa))) (q (q (w 0x1c9c4f88702918f 0x128434189210f36 0x10741f285ed118e 0xec40f6875707d2) (w 0x19c433380330e9a 0x118c4da81ca8067 0xcc1c3874f0b6a 0x19c43338aeb0d46)) (q (w 0x1c45ad83948067 0xe641d187030eaa 0xce57586710066 0x1b943a78a9f1335) (w 0x1d9c28a8bb30bde 0xd340f6c1cb0b6a 0x1bf403587610726 0xe64381863914de))))) (q (q (q (q (w 0x1ae0198aeb0b6a 0xd3c1a681ed0ec1 0x2bac2da805500ae 0x1b6c2ed40558066) (w 0x117c0e541ed8276 0x16d40f686a308c6 0xcc57580550742 0xb442ed405580d6)) (q (w 0x19c478406b8276 0x4ec0a185db0b7a 0x118c36c81ca83db 0xe1e01982d18b6a) (w 0x25cc3a78a710df1 0x1d6409a80eb0c6a 0x4ec2ed891d00ce 0xe1c2d986a30bae))) (q (q (w 0x1457585b50ece 0x1543aa83a30066 0x15c02889ee870f 0xf960198aeb072b) (w 0x118c0e583a108bd 0x2bac2da803307ca 0x4d455987588743 0x7b4033891d0eae)) (q (w 0xe84351813b0bb6 0xe8c1f283870ec6 0x2bac01980550eaa 0x4dc02380da8067) (w 0x176c2de8067026a 0x11e019813b0286 0x24d43a782f70e05 0x90c2da876715ae)))) (q (q (q (w 0x2ec438140558066 0x2b4424f87550732 0x11c02a862f11fe 0x36e589874a808f) (w 0x11c0f6c2a50e9e 0x6b403f88d6808f 0x95412c8bb702ca 0xa942ee874f0e96)) (q (w 0x1d521c3c0330ea6 0x23fc568849f0c3a 0x2edc0a1861f0c5e 0x96c12a82590e4e) (w 0xcc12185b50ea6 0x26821d0c047070e 0x1fc33843e594be 0xcc5db819903be))) (q (q (w 0x24941ad851a87d3 0x41c39386670eb2 0x267c12e80eb0c6a 0x1d341f283e90406) (w 0x1d443a3875b0742 0x24d402383870066 0x1682101c047070e 0x18bc49888ff18da)) (q (w 0x90c3b382b70c52 0x25cc02383870066 0x11c30985b50406 0x199c48e8670808f) (w 0x16d40e5813b0bb6 0x25cc35d4203808e 0x80c01982431136 0x118c2da81cb070e)))))) (q (q (q (q (q (w 0xb440234203808e 0x1d438140478406 0xccc03189610eaa 0xd4116874c80eb) (w 0x78c03a8139015a 0x15dc3ac81070d6e 0x189c30789630c22 0xcc12185b50ece)) (q (w 0x24d203ac0470666 0x1d430f805507d2 0xcc12185b50ea6 0x1d6460f857680ab) (w 0x1d9c02a899f020e 0x11c19980330b6a 0x1d606d838680ab 0x11c333806b0ce1))) (q (q (w 0xfa403f8a4a81b7 0x36c02a80eb133e 0x19c449a803300ea 0x36450f420380ea) (w 0x4d409c82a3006a 0x80c02b805104fe 0x267c2da86b7008e 0x1d406d805501d6)) (q (w 0x90c35d40558066 0xa942da89730066 0x1d630980550e9e 0xa9403a806b0d75) (w 0x11c02a89730e9e 0xce2da80330486 0x1aec09d8a0f1269 0x21e2023c033130a)))) (q (q (q (w 0x1d94023805596f6 0x24d40f680050066 0x119c3ac404783da 0x118c31f80170a92) (w 0x1d8c2148423085a 0x6445e86a30b9a 0x1d3c3b08057050a 0x1a417b8bf113de)) (q (w 0x26141d182b30e06 0x1d1c3ad874d0bba 0x11c01987650ea2 0x1543b240198e96) (w 0x643a580050066 0x11e4c389348033 0x15600c805d0ea9 0xe2c614817712f9))) (q (q (w 0xcc3b2875f1322 0x1d541cb82e70036 0x2b453e405d8032 0x148448f85db080e) (w 0x1d5c211890f117a 0xe64173805d141a 0xcc3b28393072e 0x15400c87550036)) (q (w 0x15400d839480ab 0x1bc38140198032 0x15600c86711176 0x176196818f095d) (w 0x65a034c9c509b5 0x7e00f819b10f2 0x1a7a035c6a90c85 0x6430940758846))))) (q (q (q (q (w 0x1d2c5fd870281b3 0x1d9421189f5002e 0x31433840db8066 0x62c540813883db) (w 0x7b4338820380fe 0x1d3c00c85dd0e96 0x1543a54019854a 0x1d9406c822480ab)) (q (w 0x1544c2801901b6 0x2fc59040198066 0x1565f3850a8067 0x19e07b80670261) (w 0x19a06cc0f70ce5 0x26fc3dc4067828e 0x4c623685d881b7 0x27a401482031599))) (q (q (w 0x305a12ec18d18a2 0x13e2168c18d018a 0xb444d287e712e6 0x164c00d82a50966) (w 0x25343f442d1831a 0xa940c682d1095a 0x238c35b42d1877e 0x3143bc84e90206)) (q (w 0xbde46881fb134a 0x69410f8c490d59 0x309c0818a2d0d6e 0x25fc00d833703f6) (w 0x12b43da82f70322 0x1d2c46887b708da 0xefc2c984a305a2 0x7ec0d18b3a85a3)))) (q (q (q (w 0x2a4a17bc8d10f6e 0x2e0a196c01b06f2 0x22644f4435b808a 0xbdc0c68c5106b6) (w 0xde422383bf05a2 0xd6c12e42d18036 0x28621c3c01b06f2 0x136c4f480290b1a)) (q (w 0x234400d837909be 0x37c1688533070e 0xee42ec87b4872b 0x25e43a5846d0f56) (w 0x16944bf43a18b26 0x64411983a107cb 0x14cc1c388d1072a 0x2d8a1cac01b05a2))) (q (q (w 0x16944e681bd1782 0x1ec40c3819112fe 0x137c5b889e887d3 0xe82257c01b06f2) (w 0x6c1ca84af07d2 0xb44299838711a2 0x64455c8b0e872b 0xe5402280c9047e)) (q (w 0xb44299838711a2 0x1064306841a872b 0x114064823f08f6 0x26341b28c2c8743) (w 0x25fc2a189cd0d96 0x8f45c0819103c6 0x8cc1f243e9847e 0x2e1a1f2c8d10322))))))))) (q (q (q (q (q (q (q (q (w 0xccc3dc8513191e 0x1b942268a1d0b42 0x1b2c4ca83650daa 0xf9412081e30a86) (w 0xfa412180df0e56 0x11b44bc84bf0946 0x1eac1dc84b30e96 0x14cc1ca88d10742)) (q (w 0xf9616884470b26 0x78c01a82cd091d 0x2ec3bc872b0b4a 0xe843d583e5015a) (w 0x12cc251844711a2 0xb361688533072a 0x28743f58b4503b1 0xee451389950daa))) (q (q (w 0x90c15280170e5e 0x12cc2ba86e901be 0x1fc0af43a18a66 0x15d446083a1119e) (w 0x12cc166818d06b6 0xb4429983950592 0x51c4aa42cd877e 0xb342d182d18872)) (q (w 0xe862598386872b 0x15d4467807f11b5 0x2c4c32343e586c2 0xf941d089a5145a) (w 0xfa60c6897b01f2 0x21ca20dc9fb02bd 0x17042f382f3073a 0x196c1b2849101e6)))) (q (q (q (w 0x2d541d983bb0d5e 0x1e44b881a514ca 0xcb4251841b0072 0x63400d87e7066e) (w 0xa943eb87e10ee2 0xcb201cc35b002e 0x2b340af42f3895a 0xe42ba82f3070e)) (q (w 0x4340c6835b07d2 0x2c419c85c08073 0xf540938663015e 0x6cc07e40b18772) (w 0x3245c08be102d2 0xe3405840fd808a 0x86409987b70276 0x1e94086801b054a))) (q (q (w 0x3e4067872b0ed2 0x1c22093c7ab11a2 0x3f4093877909ce 0xe43d387b111a2) (w 0x1dca01cc395059a 0x3f609a893700fe 0xe2166c07f1191 0x2884386403988d2)) (q (w 0xbce15280f70ee6 0xbcc15285890ee5 0xcb62d182a5144a 0x2ec5fe8bdf03a5) (w 0x11a460a812f015a 0xf5c03c801705e2 0x1f942d182f3065a 0x4be01c801b054a))))) (q (q (q (q (w 0x253c14080350001 0x74e07c8005036e 0x2202058c4250161 0x4e4031845708d2) (w 0x110c22281330276 0x4bc0e980f90432 0x6c1bc84470072 0xcdc2348adc85e7)) (q (w 0x2cec17886790c9a 0x3143748653088a 0x6c1bc82f3015a 0xe409781d308ae) (w 0x2c432642f3888e 0x189459d84690286 0x1ba45ab8653029e 0x6c1528447018a))) (q (q (w 0xd6e2d88280865b 0x216a168c2d1025d 0x11a40a180b10432 0x20b400d82a5065a) (w 0x1cf401c878d1002 0x115c0e982f3019e 0x43409780f905a2 0x2c9404540b18072)) (q (w 0xa44098408b812a 0x1ac32a40958036 0x129409c8063070a 0x1ae00d833705e2) (w 0x436120818b12ad 0x252097c2f115b9 0x2cec33c864d0772 0x111c3748653088a)))) (q (q (q (w 0x31422b801b06f2 0x6dc0818bf6812b 0x2540f6413180f2 0x113204ac0b10262) (w 0xee419b86cb06ca 0x23e432686790cde 0x1232098c1e30c8a 0xa0435b827d02e6)) (q (w 0x86422184450262 0x115c00d8379088e 0x1114098810c83a7 0x74c4ab815f134a) (w 0xe400d8379088e 0x2542c984570162 0x29cc086413188da 0x4c40e9c07f0316))) (q (q (w 0x4c403f8139012a 0x1ac3b04131812a 0x8642218763088a 0x1d5c4a88379088e) (w 0x7b600d875f08ae 0x150c01e855d012d 0xe145aa84090a7a 0x24044f0891f0d92)) (q (w 0x129422986770cea 0x1d8c3b083b9066e 0x62c03f89a5006e 0x7b407586350022) (w 0x1d1c3a8875705e2 0x2544a881310ebe 0xa9c00d82a508ae 0x2561df80b10072)))))) (q (q (q (q (q (w 0x6c4cd864b0ddd 0x25cc22382a5170a 0x4ec0588593012a 0x9545f885fa812f) (w 0x26b439788ab0fd6 0x1cc5f781491602 0x1f9400d83a30232 0x4ec3ec85a30072)) (q (w 0xa9404a80970fce 0x25940318136812f 0x1a0c4908407015a 0x2c45c28c0b093a) (w 0x1f9400b82f1088e 0xa945ef801b0072 0x2542d18097136e 0x44c06884088233))) (q (q (w 0x19ec33a85eb123e 0x3461dc86c3089e 0x4642d180bb0215 0x111c0588095012e) (w 0x25407488d0812b 0xee45ec87aa812f 0x2c600d83790762 0x25a074c0630705)) (q (w 0x1ed204bc0951466 0x1eac15186c7139a 0x6544bf831102d2 0x2de40f181f502ee) (w 0x4e4058823d047e 0x24f400d8379088e 0x2c629988d10f66 0x1684085c5130a1d)))) (q (q (q (w 0x19943da8931037a 0x22c2048333066e 0x1de43d582f10772 0x24f400d80ad055a) (w 0x164c4bc88d10f66 0x110c04a874b08da 0x2732089c0390a66 0x1ed453b804f039e)) (q (w 0xee4045806b0666 0x1a6402287ab05e2 0x110c08981390162 0x1ecc49e801b0a66) (w 0x11b42c988d10072 0x191a035c0950e96 0x28b410c8681037a 0x1e9c49e87b705ee))) (q (q (w 0x111c035808b91a2 0x2daa035c0950072 0x167c0bb87ab0d36 0x4844d284a30346) (w 0x6c22387b705ee 0x25e43a580390f66 0x1ac081877901d6 0x25449e859311a2)) (q (w 0x6c17880d08163 0x1eac022887a81a3 0x40c4bf80b101a2 0x1cac09e806b01d6) (w 0x1d2c4bc846d012e 0xe43d9893d0b26 0x237a035c09511a2 0x1eac06483110042))))) (q (q (q (q (w 0x14cc49e801b06f2 0xd406d40218116 0x1ed453085a50506 0x4bc33283371262) (w 0x24f405687790812 0xee400d87b305e2 0x1ac07c808b0042 0x111c01c809511a2)) (q (w 0xfec234812708d2 0x234403580f90042 0x111c01c8095127a 0x1ae36883ae8073) (w 0x13ec4c785cd0a6e 0x284c4f085150552 0xa2431e85b30bae 0x17340354095854a))) (q (q (w 0xbd400b406b854a 0x14d443984011046 0x14cc335865b09ee 0xe0c0098406812f) (w 0x27419e83c10b8e 0x25c2a189bb0892 0xc6418e84e510ba 0x214440687990c7e)) (q (w 0x27841c4866b0cb6 0xf8c56089a71426 0x17bc15282890c7a 0x193c3f581a70a2a) (w 0x129406940978cc2 0x14bc04b82cb06c6 0x17342f78a1313c2 0x29fc3f5851500d6)))) (q (q (q (w 0x208a04bc8510f32 0x25c072839d0ed6 0x14cc0f587750966 0x17340358935034a) (w 0x21444068799012a 0x18f41f185b30bae 0x14542f782a50512 0x2bda04ac7eb10c6)) (q (w 0x8b43bf80ad01d6 0x9140f287b915ae 0x16cc30a8631012a 0x2563f58289054a) (w 0x1ee439181a51789 0x1be0378722812f 0x29e204ec8971879 0x2c6202ac1b900aa))) (q (q (w 0xa9c3e885891016 0x3464a8864c8163 0x34e12884270f25 0x1f443238c390271) (w 0x202c3db82a71272 0x20fc15287e90502 0x90206dc8690072 0x1f440db817f0c8e)) (q (w 0x2e2458582a70f6e 0x9f414081c901b6 0xa943f4880b109e 0x2c6403f80b081b7) (w 0xa943f4880b0f6e 0xa943f482730163 0x34c3a0411381b6 0x2b405d811990ce))))))) (q (q (q (q (q (q (w 0x162453180d10616 0xf941d0885b1872 0x1f4422b817f1062 0xa6c4c982a70f6e) (w 0x202c089827f0426 0x44e06d82a50fd2 0x2ec01a811910b5 0x30e40688971015a)) (q (w 0x1f4422b85ad1062 0x2c415387b704e6 0x20fc06d82a50fd2 0x2c608988690072) (w 0x1f443268c3911ad 0x9e415381030f6e 0x34605882a50fd2 0x1f4432680c50219))) (q (q (w 0x1fa415381030f6e 0x2c606880b1054a 0xeda068c83317e5 0x18fa06dc101028e) (w 0x292445e8465073e 0xe2447f8c350856 0xbc421184068227 0x1aec2f480a48233)) (q (w 0x11dc1c48ac318ea 0x139c4e68974814b 0x1cc09b8c430506 0x9c46741278f6e) (w 0x49e0938720825f 0x892098c1dd0f6d 0x31144ba41a78862 0x1a3c0948130839f)))) (q (q (q (w 0xa0c3db81cf0372 0xabc2b24127824e 0x24da094c84d0f2a 0x26c4326813181ee) (w 0x4ba0e7c7b7028a 0x2fb4390412f80fe 0x6dc36b82810472 0x1aea0f6c1030f6e)) (q (w 0x7b432641f5848e 0x7b437387b683db 0x1f4405f874083db 0x17c2109c24904a2) (w 0x2c435d82430492 0x1fa443482890f6e 0x1e5463e86ba84e7 0x31d2154c0b1109a))) (q (q (w 0x96c11e42ad8746 0x94e12b82528597 0x2ad41d183ff0705 0xb46108892a84af) (w 0x20c2179c0bb1185 0x73c0a38b07013a 0xe5c02b86dc813b 0x16ec02b8b10839f)) (q (w 0x27445e421d843a 0x2c4351846b0ec6 0x16d4433409d9532 0x27604e872085ef) (w 0xb9c5848c3f0831 0x13d426784cd02ee 0x293443a43198f6e 0x216c5a48aa90632))))) (q (q (q (q (w 0x2ecc35c890f1416 0x20c420e89911202 0x219c21887410846 0xc6654c80b1117a) (w 0x18cc4f382a903e5 0x21343ca88f512c2 0x10b421189911202 0x9240588a99117a)) (q (w 0x117c23a864c83e7 0x27943e881f30666 0x202c18c84c7116a 0x1a8c231841d0f6e) (w 0x27441f88610966 0x16d443384231062 0x7ce54c80b1117a 0x11e453f824f0519))) (q (q (w 0x2d2429885170c32 0x20c40f9882105ea 0x16d44338423085a 0x189c42688090f2a) (w 0x1a8c1ee8bb30d72 0x27454c80b1117a 0x7ce2c988610966 0xaac31e820d0d75)) (q (w 0xc74264824f8b9a 0x21840f9886901ca 0x22f442688090f2a 0x7ce54c80b10d46) (w 0x188c53f828b0fd1 0x1e54295859d0506 0xa2e3db880b109a 0x15ec2cb8a871435)))) (q (q (q (w 0x2ecc37286270516 0x11cc0f988bd07ba 0x2c435188091562 0xa2e434884d1532) (w 0x6ac5f5860b0fd1 0x90c12282050fa2 0x241454c880b0d76 0x1edc27980b11582)) (q (w 0x14c42cc81ab8b9a 0x2ac426486070516 0x1ae442688090f2a 0x2a6405886a31766) (w 0x2372102c86903e6 0x1334410885b128a 0x1a5c32784ab0cfe 0x6aa145c7b71016))) (q (q (w 0x14c42cc828b0c12 0x108418b831d1062 0x11cc3b180ff040a 0x21343ca886918ea) (w 0x2ecc35c890f1416 0x22f420e89911202 0x2a6405886a308c6 0x27441f81f309e6)) (q (w 0x3fe21682f6813b 0x49c35d8c331881 0x16d443382fb10b6 0x2a64405884d1012) (w 0x2c45d986b90c4e 0xf7407f859309e6 0x2a6405888bd0d46 0x30c204ec1f3013a)))))) (q (q (q (q (q (w 0x1edc058880b040e 0x2dc443c40ff9532 0x108c0618830824f 0x125454c80b11732) (w 0x2fac09341ab813a 0x7ce14d89dc824f 0x7cc12981a70e81 0x202c20c81270486)) (q (w 0x219c54c87b70162 0x108c112412783da 0x7ce0588a99034f 0x2fac11f818b10f1) (w 0x49c20e8224840b 0x81412181f31062 0x2a643db80b103da 0x634564412790ce))) (q (q (w 0x8920f6cb2110f2 0x2a643db81ed0356 0x84c43c41ab8162 0x6ac1218beb040a) (w 0x49e43387b7024e 0x14bc055852f0251 0x49c3e88249056e 0x189c48788951532)) (q (w 0x164c04e80b11766 0x9d439040ab90ce 0xe643db83a31042 0x2ae2da80aa824f) (w 0x4a60c5818d10f1 0x9143f4827300d5 0x63407f80550fa2 0x134427e885b10c2)))) (q (q (q (w 0xccc0bb847b034a 0x1dc1c981df03ba 0x49c410872105ce 0x21a41d1852d0a5e) (w 0x1edc42687950156 0x189c4878a0b1532 0x2c44c889e11766 0x29a204ec09d0732)) (q (w 0x30dc13f40ab98de 0x13ec19981a508be 0x18f2058c5151376 0x1b9c39440ff8aae) (w 0x318c1174127826e 0x129c04d85428357 0x1e042f385f301e6 0x113419a833918e6))) (q (q (w 0x108420f849711ce 0x4da04dc3b90282 0x1cac09880731306 0x4ec44685bd01e7) (w 0x19e438806683db 0x4ec3958073024d 0x7b444685bd00ce 0x19c5f18b0280cf)) (q (w 0x19e09d888d0b7a 0x49e16482c50d15 0x9aa0f6c5530139 0x136440141e983d2) (w 0x816082893683e7 0x81e43881490e45 0x81c05e81150b91 0xa040f18a2d0fa6))))) (q (q (q (q (w 0xa9c4a880ad126e 0x75a103ca2d0fa6 0x280c0eb406f80de 0xa0410388db00fe) (w 0x62c03741d7901e 0x19cc13f81d713a2 0x1e45fa895080df 0xa040eb806f0dae)) (q (w 0x75e039813880df 0x1dda103c493079d 0x2ecc3bf80a70dca 0x84e6308400814f) (w 0x299a129c0390fd9 0x1722139c1eb048a 0xf2c04e4275815a 0x80629982008517))) (q (q (w 0x2720fbc1f70139 0x12b404e428d8a9e 0xbde29984b28553 0xf4a18cc3c90139) (w 0x7ec04e432d8a66 0xcd62b5809c83f7 0x110a19cca090139 0x290404e433d8a66)) (q (w 0x486090809c8707 0x2721c3caaf0139 0x23c04e4395934a 0xe762998a94811f) (w 0x2721cfc5331599 0x85404e4015802a 0xa86150809c842b 0x2b221d7c8cd0139)))) (q (q (q (w 0x7e404e43b38a66 0xede29986d683f3 0x2721ddcb690139 0x2dcc04e43c196ce) (w 0xf2e2998b5c8793 0x2721e9ca830139 0x2e9c04e43d59536 0x101e205809c87d3)) (q (w 0x272205c8b70139 0x28ec04e442b9716 0x110e2b8809c8873 0x272224c6170139) (w 0x1aac04e44798dc2 0x1236349809c88f7 0x29b20fec1fd0139 0x296c04e44a78a66))) (q (q (w 0xbd629982f4895b 0x272257c5330f45 0x14cc0b5436986d2 0x124e299849282d7) (w 0xc421f3c53307cd 0x14cc3e743118a66 0x8a629982288967 0x272266c53317b5)) (q (w 0x2a2404e44e5984e 0x13de4a0809c89eb 0x1b8a27ccad90139 0x14cc36944fb8a66) (w 0x142e516809c89fb 0xf3a0e0c5330381 0x14cc10b43cf8a66 0x144e2a6809c842f)))))))) (q (q (q (q (q (q (q (w 0x7fa258c5330961 0x2bc404e41ff8a66 0xf4629983d08a2f 0x322a092c1250139) (w 0xd9c04e451b8a66 0x100e201809c86cf 0x27210cc2190139 0x14cc52244e989d2)) (q (w 0x14c6299860c8a5f 0x27229ac8890139 0x14cc48945379276 0x1536551809c8a93) (w 0x2722a7ca2b0139 0xca404e431b8636 0xe8629983a08653 0x2c822a9c5331051))) (q (q (w 0x14cc12e456b8a66 0xce299803284bb 0x81a04ecb3b0139 0xe443642078a66) (w 0x31c10145338df6 0x9e422183668407 0x274c3fe8681035a 0x4ec1538a488ae3)) (q (w 0x4dc20e820301aa 0xac2b4807f018e 0x15c40e54203800a 0x15a450885310406) (w 0x140c7802b0302 0x2a140838c1d0012 0x60603f81df00fe 0x14ea101c4a516a9)))) (q (q (q (w 0x11b4514453b866e 0xec44e0446d8072 0x3ac27b81ed0902 0x19e44a5877d066e) (w 0x57c08388e9088a 0x5940b1816711b6 0x1aea27bc1030302 0x1bcc2408247027a)) (q (w 0x18d418880c91306 0x13dc0b1810711d2 0x40c0b381650506 0x16d459c44f78302) (w 0x57c07c82a309ee 0x5940ac816302ce 0x236c13d81030302 0x13de08181811842))) (q (q (w 0x15a60568c651305 0x17241b289e10a75 0x260c12383891322 0x9e44a981ed015a) (w 0x1df40758917034a 0x23a422286791296 0x13dc163815f020e 0x40c4ad86f3054e)) (q (w 0x27fc26f44f78302 0x2b44c18645048e 0x13fc1618953094a 0xcdc29781a502b6) (w 0x17440af822109ee 0x604474877d121e 0x2a5c297453b854e 0x13dc0c0853b0f0a))))) (q (q (q (q (w 0x15a44a9453b8442 0x56a2b4c1e311b6 0x15a414081ed058e 0x57c15384f70a76) (w 0x49c3a1453b8302 0x13dc0c0853b0cf2 0x14ee20e859089ef 0x13dc2b4c95b1245)) (q (w 0x253a0c0cb130302 0x253c0ac44f781ee 0x6aa2b8ca8512a6 0xa9c23a894f015a) (w 0x8c22bdcb0902ee 0x1cbc0f58c63157e 0x2b418682470e52 0x60406485a3017a))) (q (q (w 0x15ec62f87728b13 0x168c056830d0b12 0x10a2bdc1810192 0x2102021c991094a) (w 0xe43d645898846 0x1f7a2cbc7bb126a 0x2ca2129c2a504a6 0x50c033459989c6)) (q (w 0x168e55a87da8b3f 0xc22d8cab50f85 0x60c441403198c2 0x170653d87a08b7b) (w 0x248a2e3c1410e99 0x4ec08bc1171722 0x3822ecc5c700b6 0x16c09d85d9163a)))) (q (q (q (w 0x152c09d80890b8e 0x38406e85c081c3 0x2c7408b80e281bb 0x171c02d80dd0276) (w 0x16e2a5813b0112 0x171c09d83a90269 0x1c2c2a5805b005e 0x16c0a1872c80b7)) (q (w 0x22610483fc80b7 0xa2408881a513dd 0x156154805481bb 0x9aa070c4690d45) (w 0x5043b24097812e 0x45e0a0874e81c7 0x1a8c2fc89270ec9 0x6be0d780928413))) (q (q (w 0x8b61168bbb0455 0x27e21d4c1410ebd 0x24841d183c307b6 0xed41f1860087fb) (w 0x1dfc1078566876b 0x7be0f780f10a82 0xac40d2876f0455 0x243c2e8877518f6)) (q (w 0x83e0f58ac1120a 0xdac29985db0d45 0x130428245418396 0x784524450585ba) (w 0x16c2d8454b8d46 0x21041258a468acf 0x92e05980311086 0x315436489670135)))))) (q (q (q (q (q (w 0x2464070890f1582 0x7ca04dc4690746 0xbda0f9c2d309e2 0x9e44b844f18372) (w 0xe644a345b19256 0x171e08183b68b83 0x17660b389d51245 0x27a22eec8cf05ed)) (q (w 0x12fc28245e782be 0x17a603f86c08a0b 0x152a1bac5d506e9 0xee43cd454b8396) (w 0xa7c08387ac8bab 0x18c05689210272 0x28fc4b285df0d06 0xa7e19581430746))) (q (q (w 0x1ee426e842705ce 0x1eac12c81870342 0x24d406f872b127a 0x70c3bc85468bbf) (w 0x24f43d885df16c6 0x1a1c4fe84dc8a8f 0x50c14f8a3f05ce 0xa7e12884270656)) (q (w 0x70c0c3830b0f72 0x2e0405d87790e56 0x24f43d887ab0a8e 0x15d44f585fa8a8f) (w 0x16d44f282f70372 0x179a2efc18d12f6 0x6e446785e913ee 0x2ce402e81628bcf)))) (q (q (q (w 0x171c4bd85e705ee 0x58e2a385b50bbe 0x60c0c781f302b1 0x171c26385b502c6) (w 0x1df20b1c5470bbe 0x252c62b8679066e 0x151e60f81f381d6 0x13c655584f10ca1)) (q (w 0x13c62788b1311d1 0x177e62985470271 0x176429982830d75 0xf1c09a83550276) (w 0x7740c785df04ee 0x14ce0ef8b1313a6 0x17a41b681270a8d 0x5a13bc10304ee))) (q (q (w 0x1cea299c4f10a66 0xf2c5a5800707ee 0x14cc151814515a6 0xa0c13b81350276) (w 0x9de1df801709e2 0x233c4e685e902b1 0x248a1e5c1b9024e 0x176405681770356)) (q (w 0xf2c1df80170bbe 0x1a0c24441ab831e 0x4ec0a281491766 0x2544081893710e2) (w 0x77c1df80170356 0x9241f78a468357 0x2b4c2b7879f1696 0x297c27882770356))))) (q (q (q (q (w 0x177a0d5c163077e 0x248a13bc18f12a2 0xf2e0bb827d1786 0xa542a081490a95) (w 0x151c48785d10796 0xd5409d8017077e 0x2c4c2a383c7026a 0x77c0c78277015a)) (q (w 0x5c17b81e7000e 0x274c2788505077e 0x6ae52f81630356 0x6ac0c685dd04b9) (w 0x1caa0d5c4f114be 0x160c05d87b9053e 0x14bc5b18139030e 0xbdc0e089af040e))) (q (q (w 0xcac1bc87ab0f62 0x58c0d58597020e 0x1374012815e84ef 0x1bdc0c3851d0342) (w 0x1de45c08139133e 0x9dc27d893d0f62 0x58c0d58597020e 0x58e0828772804b)) (q (w 0x206c1a981891095 0x20e426182e1097e 0x10e28a80428313 0x1cec2cf842506b9) (w 0x211c00d87ff188e 0xf4c1dc84c111da 0x115c2e284bf098a 0x5cc0b882a50fc6)))) (q (q (q (w 0x2c20d0c83902da 0x1a143cf86a71262 0x109424e85b50d06 0x118c39d88530286) (w 0x16b41ce8c4710f2 0xb8c17081a1020e 0x171400d83790ffe 0x17c42584a508ae)) (q (w 0x1f8c26283d30986 0x13044768847054a 0x5cc0b68171097e 0x5cc0b684810dee) (w 0x18dc42541a182e2 0x24d20d5c93500be 0x57429b42778342 0x107449f415d82e6))) (q (q (w 0x32c11f82430d3e 0x131400a80010252 0x23b442381a105c6 0x5c40ae84bf0982) (w 0xa7e429817302da 0x206c09d8a390bf5 0x27e427580ad0486 0x17141f7840500ea)) (q (w 0x243c48f829f0782 0x23b442385b510a6 0x2c340ae83b104ee 0x13140b684bf02e6) (w 0x1fec26084b502e2 0xa7e2c981a10ffe 0x4a403a8243175d 0x23b442385b510a6))))))) (q (q (q (q (w 0x5c40b684bf02e6 0xcae14f81a10982 0xc520d3c249034d 0x5043ae8b9d01f6) (w 0x5c40b9816d0276 0x32e065856a873b 0x12fc47683cb8002 0x68435d43f78982)) (q (w 0x120647786a2880b 0xa0c14285af08c6 0x131411284050852 0x1fec3c384c3096a) (w 0x5cc5da88530342 0x10160b8822102da 0x5b42cf8bfb1739 0x1012244c17102e6))) (q (q (w 0x16d41fb44058b6a 0x20ac24484050f96 0x214a14fc29f0fc6 0xfde0d081a70b6a) (w 0x26c40398b3f06d9 0x5042cf875d173a 0xcac3e583f70276 0x5c40b9816d0ffe)) (q (w 0xa7e0d08935053e 0x3ac3ae89990b3d 0x11a4053810f1686 0x6843fd8787096a) (w 0x1f8c14f879f0512 0xcae0b9816d02e2 0xfde09d814311e5 0x8f439d82470f95)))) (q (q (q (w 0x1644206843d0402 0x2b5c231824308ba 0x130426283f71686 0x5c40b6879f0342) (w 0x1f8c362862702e6 0x8f2100c29f0b6e 0x280406e8243025a 0x1f2c0f1832f0e76)) (q (w 0x8040758b530efe 0x1e7c14481a10b6e 0x5c40b9816d053e 0x20e43f186c50c4e) (w 0x2a2c26440dd8656 0x1e1c25a8515049e 0x206a100c1a10ff6 0x212c3c781cd1166))) (q (q (w 0x2d0c23488390402 0x196c3f182e1097e 0x5b414f879f0712 0x8060d0817302e2) (w 0x20e423483e1014d 0xa240d08073125e 0x1cec09d829f0f3e 0x2e740a0875d0286)) (q (w 0x1ae406e85c50402 0x5b442387e30d8a 0x68449a817302e2 0x37610d898e814f) (w 0x5b414f879f0fc6 0x7ac25f817302e2 0x12fc13b88ed0f96 0x86e05387e30982))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354878382214),(1,14794586003383372562438),(3,8412526041763293757582),(5,1026919682631073931),(7,9664807046),(10,9003029041347177382002),(11,1753174),(12,1277980),(13,639039),(14,59485062437019639940397353020015870024),(15,126455045496953),(16,8486484154293007597631),(18,1040449174217523315),(24,4243161012903638188054),(25,6863013050369298194547),(26,1121499123834839191),(27,71031291808897980530016319),(28,8389353535),(33,4612203991215320317994),(34,14429921343),(35,113812003971134),(37,102816082608267),(42,9298217486068189880434),(44,1058459724167897239),(45,12214255649),(46,1117019716348928135),(47,1062978719843836079),(50,2435123350013602775046),(51,10200817688),(52,1117019716349010086),(53,309521281802277600145097261090),(55,9150427329908933083256),(58,544992185599639608),(64,70730573000523566361731244),(65,113811198910599),(67,8744666513181148037259),(68,2373205349243847972272472651284486),(69,8486484154293007827007),(70,936844389535285384),(71,1121511768218574962),(73,113811198918795),(74,9150639005135713271863),(75,11585672236971910979634),(77,20771520163813724973627959077425889338),(78,8338910223695779127410),(79,15772278923),(80,1035945575932190859),(82,2535548808413879569189579090272282),(83,126459206647923),(85,3948013103325702045758),(88,940943845724080294949532033122),(96,7932973744041330139274),(101,7932937721842857205875),(103,100615851294873),(104,71032804635591001771557038),(105,4464575984432314523670),(106,1490998),(108,1116979029653635192),(109,8080547705979137138833),(110,76170997623344363670560818),(111,12416393279),(112,562999986569592864),(113,136349911810081),(114,563008784273375294),(115,7416487435122425118868),(116,1504280895992488006),(118,129207784546474),(121,7932820613957350989848),(126,837765748697022522),(127,4612231017211399487548),(133,1058470170803388525),(134,56524034377051842955886655),(135,3689758678595844456477),(136,32989308600346),(137,1010189298560023912120798412825),(138,136351656902713),(139,102265050841121),(140,12618117938602933084182),(142,14832607381),(143,9150625517433353994438),(144,98417968562239),(146,102816619053134),(147,129205704024239),(148,100617059360889),(149,7158160955549188022410),(151,1058448728514551943),(152,96218006134923),(159,7600761203479263510590),(165,1139514621990125736),(167,9262120995),(172,106663836205190),(173,106664104640646),(174,125906565120114),(175,15234842758),(176,37480390031619712922959900),(177,986390583378493498),(178,106664238858374),(179,106664775729286),(181,6863017558368448749683),(186,477436539572674570),(189,3689592037711708176390),(190,96723215838844012133318711),(192,14429937839),(194,1121499123834757255),(196,69219046881151811542712382),(201,8523413684433464967302),(202,1035923583082487942),(203,1035927981128999046),(208,1876031),(209,118209782366271),(211,544983387828838432),(212,1693419988130259000),(213,584376917884642990445325434940),(215,113811198943371),(223,8670987639222433071242),(224,70730241085226080816947315),(225,9335079424828693086347),(226,1053944578930204810),(227,1053944579064422538),(229,138553096110173),(230,1058470170803470504),(231,70730204160225930347110542),(232,8670987648569556943002),(233,56524034363530048621830207),(235,96217603424401),(240,963883580156223569),(243,1121523315976298665),(244,6368924223503971487847260660776966),(246,124258908258418),(247,61816606602597340968607646540515205139),(248,113813212414094),(249,7018293141068443015225189143044183),(250,279256165937053721),(251,100617462112370),(252,1121520564580032626),(253,102816619585650),(254,76171477238696330990370930),(255,134702389682291),(256,13577835064826392141856),(257,109412029908202684592807978),(258,120408268603531),(259,579422134970316177485704847475),(260,74961444299132522191110176),(261,114859759342597480827494432),(263,433321934859509808119773667354),(265,396364601467912254),(266,69520134538887693346340978),(267,616564265231618840321659682931),(268,842273745968218226),(269,129207985717363),(270,4746653365566915461945483857084550),(274,544983937584660512),(276,8080637785668265795699),(278,93702598165050352866877490),(293,5111781304270406811949900633661465),(294,1441184319908610073),(295,123617277223554400372670496),(297,138553096355903),(299,100948516027108819120349198),(302,69823804974949733793914995),(303,197367639392326),(304,1504258906229694538),(307,8523413693231168536719),(309,1414163272303001642),(310,1414163272303001626),(311,1414215499172503594),(312,32438948806682),(313,777461105199692869803893530679),(314,680077632351952946),(325,120410953375858),(326,134155586650226),(329,138549270880380),(335,16980418746),(336,8080646800015688802418),(340,129208120270962),(341,1842040973782655010),(342,562993388291620893),(357,1121496924475826326),(358,100617059303559),(360,8523229028602338467990),(365,9335038907827223019674),(372,264948790447315183715521740814),(374,972895730301067417),(377,1040432681274695833),(378,9150625516333104226419),(379,15705333875),(380,36272091640017462015500322),(381,500916249595990120877827675837286534676546),(383,571997215002192502084613578894),(384,37782916756028488824389661),(386,55497419007054343473973257905663180870),(388,118761685901447),(389,1121499123901980838),(390,1040455773166362759),(391,963883583378350214),(392,69521278376644494559854707),(393,1585333594590093344),(394,96218006110353),(396,120410819158130),(397,69520134538887693346193522),(399,138554371571901),(400,1058466323519627465),(401,1049465171444301974),(402,71032730821593108833190022),(403,119311039037584),(404,64685132308770368613965938),(406,119861130453107),(410,136905641074802),(412,986406529451376754),(414,15436898419),(415,12175328519691929477130),(418,68915671633577930871070874),(420,1053963273782313099),(425,8707921672962785788108),(426,8634062630277010899082),(427,1053962173263995018),(428,10738581527),(429,463043378348817685419123589183),(430,3800425643785635618848),(431,100616052613262),(432,1058448728716075162),(433,1630361895557636173),(434,3514715),(435,6641629601838587510898),(436,986406525961592946),(437,13825605713),(438,873794544507895942),(441,113810594652222),(442,284753715123569972545816076314),(443,15839617219),(445,74961887156126321212063800),(447,26599578134329822517215302),(448,827014676889565655717609332750),(449,1017928977057505394),(450,1504245711217672206),(451,8670811988389457387634),(452,3506238),(453,3481959),(454,117659422359641),(458,842273746773524594),(462,125908779655201),(463,1040433780785995891),(464,8634116658627051675711),(466,1035928528602734624),(468,126454307012641),(471,8338914727845095194738),(473,837770147146154099),(474,4243192540849809039422),(475,6899902034917157068915),(477,986407080079450226),(479,1491007),(480,1099002568590942322),(481,562165413741641321675455296180960576946210),(483,116009685147786),(484,842274297670066290),(485,74961887286757101973921907),(486,119861130461395),(487,70730241085243671794761843),(488,8744810645413869043827),(489,1099002566443196530),(490,842274297670320242),(491,968374536943911051),(498,8670843515787281744026),(499,64986662710820437348278387),(500,1098993770350174322),(501,1693419988130259031),(502,1026942225639678146),(503,9150548929847785488473),(504,12765664863547799822362),(505,8375664078813198925959),(506,11437499272096421175334),(508,1040450275608510671),(510,68623768606601371301830718562608103458),(512,1540279456911474758),(513,6899906536316687401074),(515,1121511768487010418),(516,1540278906820018198),(517,1017928976990388338),(519,66196141802109452939427862),(523,968389381894357081),(525,124806315163786),(533,986406527370879090),(537,2434136767347830231678982132613144),(538,9187505488733838868674),(539,873799495061684358),(540,986407080079573106),(544,8412701696994047139994),(545,1139534963089514610),(546,71032730812578761746538634),(548,1121520564311597170),(550,1558296054712647754),(551,1558296054712647706),(552,1558296054712582170),(553,1558295504352788506),(554,1040450275608486038),(555,968376736504209471),(557,68916852369334729495330955),(566,4612167953620597448730),(568,15052993575241854238749),(570,11745321099),(572,1139534962821079154),(573,1017933376915914866),(575,9335079443522806939842),(576,247615816250277467497804611616),(581,11437499272096421175318),(582,1058472919582457970),(583,34760233285634986286137366),(584,12765628834750780792858),(585,8080637777418975797363),(589,544986138285834302),(590,193520221224992),(591,193520221159456),(592,193519952724000),(595,846820508149536202534379257943),(596,113812004118673),(597,194621209395299),(598,1058472919582482546),(599,8670987648570161209459),(600,76473265944736565080514675),(601,66195625441946407068024947),(612,15053106169082238533698),(614,8080637788417044865139),(620,15571148995),(626,846779546564911218),(627,10537279627),(628,846779546564870258),(629,2515318406800500533300446072651808),(631,68916852234211894783967389),(634,9335110950026084720754),(635,96217804750987),(636,107214867447922),(637,8670956120622178066547),(638,837770147146031219),(639,481939041164967978),(640,13893189830),(645,842273747041992818),(649,1139547610090717298),(651,846779546565034098),(652,8633639236378512916532),(653,7505070978810781986970028349177906),(655,1139539913509134509),(656,10470228001),(657,2332742054721546701964535277076506),(658,13893034119),(659,138554371571884),(660,1040445326933483655),(663,842273197286178931),(664,119861331779699),(666,9187464955233519591538),(667,15369388146),(668,120410617757883),(669,1121530463204606041),(674,13355924648406880313355),(676,986405979695562867),(678,8523287577596651708530),(679,71032509456158976296632434),(680,1585333595462623264),(681,1666451723256750181),(684,409871550515511325),(687,73752592536779443454320793),(688,1026919682631073959),(689,13724918087124272185396),(690,7626493056676983223133020365422626),(691,927841584702537782),(692,118206762106934),(693,6863013050369096867955),(694,127005338452137),(696,968370138360529046),(697,1026938926433427591),(698,129204361674891),(699,1558314196654440474),(701,69823804979436288843079735),(703,1585333595127021600),(705,1121523315976364201),(707,1396182408629731366),(708,1117012560395837527),(709,136351187067000),(714,1058466322915647623),(715,16913219758),(716,13208413755560050876454),(717,1139531114798727325),(719,1245217),(721,7600896276281699024928),(722,129205167079563),(723,100617059254407),(726,986391135013691527),(728,69822365989283351690920078),(729,3539006),(732,14351864145614343323654),(733,8486466158039661658246),(734,127005338443921),(735,100617260572735),(736,106394770267000144921288736),(737,213311967100962),(738,963869287847886934),(739,842273197621600371),(740,279253966913945622),(741,15089733908562725388294),(742,224856839192610),(743,129361814882669232803545114),(744,3449143),(745,119860592590929),(746,12618090910408098897945),(747,3547451),(749,10470162465),(752,3547417),(753,1053967119656738954),(755,71032915261994654166728842),(756,127005338452103),(762,2028466290842674116885172300431366),(763,34759975017706602023329818),(764,544983389036855328),(765,873799495061987466),(766,563008783870550058),(767,113811198754843),(769,129207382007947),(770,127008090284167),(778,3547447),(780,14942313105852063088706),(781,138554371711148),(784,3246987288378746650656),(786,9262121027),(789,371416772350995155627658633295),(790,136351858401343),(792,3547457),(794,102814740168732),(795,563008783467921468),(797,1657393389530579023),(798,563013732276879420),(799,15052993570294320398402),(800,9262121061),(802,126453099315302),(804,120409141239978),(808,1040455772629491847),(809,100615448510550),(812,465522895143708307142464802077541291606022),(813,3514703),(814,71637267482341324170477710),(815,626466576730762747728709083290),(821,3514711),(823,111829881547431942942285874),(824,85771169087516),(825,136348703965304),(828,128652122570858),(830,1062978718568669323),(831,827043686533867342118183862342),(832,15705358563),(836,1117010367815032890),(838,127005338247303),(839,1058449279075868826),(840,126455515504777),(842,1058459725174530187),(846,1026919683100868776),(847,544992185666748472),(849,50582904094752),(850,13892796566),(852,3416427),(856,162184676409378),(857,1441184320109936669),(858,11745443855),(859,9298001285247925452954),(861,34088887451680),(862,8412670175645416308881),(863,103367400792108542871592982),(866,3383355),(867,284758551601733291994249576486),(868,3449203),(870,1116995522328051832),(878,70730204160225930346872970),(883,11745288327),(884,124806851911818),(886,119857237147681),(888,1558330689328922698),(890,31133086873890826404233238),(891,98967724851368),(895,71032730672950128652927110),(899,1040449725516931207),(906,14362001441),(916,83572145831960),(923,1116994974383554617),(929,71031550081329411241623686),(932,27506309356490795795062810),(949,13892968618),(950,4464575984982540206105),(951,96218677100583),(953,102263843504186),(954,11585073225236054728730),(956,100616992120970),(958,113258959781966),(959,32989308665882),(962,119856029548634),(964,1135036313882042570),(965,7822338331541016494214),(967,9298217483321558556876),(969,36573806468986316895223830),(971,127008761258150),(973,1540278906819895321),(975,1135006073687965820),(980,3800425643784360165398),(983,579425459663930110099156189318),(994,85216178167858),(996,108211921663782136115421222),(1006,963872582959571002),(1022,106664373338267),(1050,1135024762164027481),(1059,1035926881885814886),(1079,396360202884530208),(1081,1504246261309063238),(1082,183623744045126),(1083,123624471422195407838773273),(1084,126456119214201),(1086,1135011021960085660),(1087,9298217483319410811034),(1090,3383655),(1091,936862535235256395),(1093,986406528176316550),(1094,10201727009),(1095,1139517370903298205),(1096,6899906535768877908119),(1097,83572548378713),(1098,3449209),(1099,118208238592135),(1101,120960977551547),(1102,102814740168737),(1103,68916852324294334302339214),(1104,1693419987324821559),(1105,8412692696941886718105),(1106,13892706439),(1107,788223404419457159),(1108,3088737),(1110,96217603448967),(1111,1597584),(1112,4243233078743140909098),(1116,129207784300683),(1117,100617059156103),(1118,48383880839200),(1119,66196141802144087623262240),(1120,873799495061913738),(1121,1040432681274695830),(1122,13893132463),(1125,8486470663288825241734),(1127,1058448728514674830),(1128,12483674175),(1129,120407060586646),(1130,13892722831),(1132,1044962121572802695),(1133,106664641511558),(1135,118209782169742),(1136,119857237590109),(1138,118211527385238),(1139,3948017612972844769342),(1140,113811198656646),(1142,1044962122311065775),(1143,3689727161645259980834),(1147,113811198836890),(1148,117657006293078),(1149,129758144512139),(1150,15772016779),(1151,3514721),(1152,3481935),(1153,13892927550),(1154,3416379),(1155,138547727220860),(1156,837755852756664378),(1157,114363102257291),(1158,1040449725382910154),(1159,3440702),(1160,1139531116141191322),(1162,14765744323),(1164,50583441104958),(1165,1139535512979595432),(1166,120407261847691),(1167,3449175),(1169,100064820248630),(1171,1117012562409136157),(1172,11806461176817912307744),(1173,1040432131183337622),(1174,1117010367546597430),(1176,3416445),(1177,113810192179339),(1178,1425470),(1179,96218006110347),(1185,120409073827982),(1186,127007485976711),(1187,106394770266968804477763616),(1188,990912328974655622),(1189,102814740168794),(1191,96217603424395),(1192,102816082477195),(1195,56523739179596072250032191),(1196,113811198787734),(1197,118209782038662),(1198,127008761045127),(1199,127005875363982),(1200,183623744045070),(1202,396360202615783438),(1203,3416411),(1204,2842967),(1205,9150512885652234158112),(1206,2941271),(1207,76170997623369657875005612),(1208,1040432130981970062),(1209,138550948626493),(1211,1116994972370288697),(1213,15503745190),(1215,11678072966),(1216,37782621630646255813632034),(1217,118207634554904),(1220,34760417753075723381891134),(1221,136353804566617),(1223,68723436568618),(1224,3473470),(1227,43435675926590),(1228,118208037339289),(1230,14698438810),(1231,102816753819802),(1233,1135043460169924701),(1236,936862533691826311),(1237,136349642858551),(1239,120409074057386),(1240,96218006102151),(1241,9334926302440825528454),(1243,118209782218815),(1244,1711436585663029340),(1245,1630371791766306890),(1246,842270998598467723),(1249,10335928343),(1251,129207784136843),(1252,1058466322848465038),(1253,9298212975317508284491),(1255,792340264944765192415224463392),(1257,129205167054990),(1259,13651108582383788974135),(1260,76472970792326687528386754),(1261,1504253408134668358),(1263,188030850195478),(1264,3481963),(1265,106664776032399),(1266,9150625516331694743727),(1268,8523413693231168536710),(1270,9150512868059779678240),(1271,11409670206),(1272,10268844167),(1273,1135026966689980494),(1274,1116978479696125980),(1275,1695887),(1282,113810661916807),(1283,972895730905194646),(1285,3449191),(1286,1040449725315760270),(1288,118211594215559),(1290,114363102478511),(1291,968389382498607239),(1294,113643639274792352479641625),(1297,3984978655114472964138),(1298,102266326605882),(1303,30226244885683271100694562),(1304,981886983817895994),(1306,1103503417425625244),(1307,102266326794298),(1310,1139539913509036205),(1311,193519952715808),(1313,1932100870829891658),(1316,50583440965664),(1320,8296332496021207130562548075782162),(1321,127007620407462),(1322,1695939),(1323,11806479191216153165853),(1324,120409141239986),(1326,138553096011869),(1327,1433743),(1331,94904587999884968685109298),(1333,138548934844507),(1338,108203325485547936780312655),(1341,96217536315537),(1343,222108060123170),(1349,202317388111945),(1350,1585317101915340829),(1351,120407261945998),(1352,120407060521102),(1358,85771169087521),(1360,1544801199554494520),(1362,1612355193965133894),(1363,1396146674501828630),(1364,202317388120143),(1365,1040445325121503367),(1366,118209782096015),(1368,14942425704639981224002),(1370,48383813730336),(1371,11678113931),(1372,118209782333583),(1373,13892706443),(1374,59485042142221567771490253207658119174),(1376,3407934),(1378,1121523865060548665),(1379,32438411829274),(1381,50031738830877),(1383,563013732277125182),(1384,193520221151264),(1386,1121524412602171542),(1387,1441220604195176480),(1389,9150548933144977547322),(1391,13872496536165005320217),(1392,9298140883638609731611),(1393,1121523314097250473),(1394,10335993889),(1395,9150269683578593550423),(1396,136349643120727),(1398,130306826453197),(1399,50583440965657),(1401,8080547694432452984966),(1402,136353804386393),(1404,136350247657592),(1405,4464503913093844582425),(1406,136350247354396),(1407,963883580156223566),(1408,100617059377294),(1410,1053959970750283865),(1412,11745411211),(1413,1026919682631098536),(1417,12550791307),(1418,120407261945991),(1419,1121524412870746278),(1420,7158183480145334190214),(1421,136351656837177),(1423,8634058125027579388042),(1425,91819959500935),(1427,120410617364573),(1429,981886983818403975),(1430,71032804604059206437519502),(1431,1062978719373934731),(1432,9298194954321929101383),(1433,2373205349243847972272472986828806),(1434,70730646913613845308473515),(1435,1540297598853333062),(1436,1117019716348870822),(1438,1135043460975263849),(1440,100616052621465),(1441,563000535117422624),(1443,1135036311733878918),(1446,4427691511732232421410),(1447,932346290217803914),(1448,13087727702),(1449,517946946456313882),(1450,13355924648408021327914),(1451,100615448510488),(1452,391858252256100374),(1456,124806650757288),(1457,8412557571359201657000),(1461,13208332681419566997542),(1462,1711436585058926621),(1464,109413756493959),(1466,68915671629080378624761991),(1468,101167351849095),(1470,1040432681274720431),(1471,66194370617440249982484502),(1473,1040449723772100783),(1475,1121521114201645228),(1478,12322888959833724805134),(1479,2940990),(1483,1523886),(1485,981870489935855709),(1486,98967590600848),(1487,85772108693537),(1488,1053955570891857998),(1493,846820508149126327687409426454),(1497,3383358),(1500,113260167282721),(1502,111829881506892948957519927),(1503,1135035763588415581),(1507,113648177664765879021682744),(1508,101167352037529),(1509,1117005967486820430),(1510,1116994972370542650),(1511,1135043455740772441),(1512,1135020366264770638),(1513,1135024764043100249),(1515,1035911484024758359),(1518,8080606261020429049990),(1519,963872585039945786),(1520,1040438178900009098),(1521,100616052547719),(1522,118209782218897),(1525,127005942538415),(1527,129204361732238),(1532,986394983640031392),(1533,118209245290641),(1534,102264782405665),(1535,113810192146567),(1536,9150625516331694375046),(1537,14698152075),(1538,71032730763036967359168650),(1539,10738671751),(1540,1058470171273437386),(1542,856730678146176996341057290266),(1544,981870490875019297),(1545,128653061865505),(1548,927827291320025150),(1549,109417084888092659004588074),(1552,873801143792525446),(1553,7158178971597904494726),(1554,8670879544034477555811),(1556,11141234750),(1557,3800425643785434152982),(1561,96722588838731324974399520),(1562,1585317101915709472),(1565,184174372323360),(1571,7158178974346683555903),(1573,7158165463547801419914),(1575,1044962118284206215),(1576,1040455772025577647),(1578,4243165518152533000218),(1579,12765664862997775466522),(1580,3039294),(1581,927825094242844729),(1582,517967838720802866),(1583,4243030392569445408790),(1589,1585335794418704416),(1591,2744382),(1593,15052993573043837698114),(1594,562993938047434781),(1597,517946396431958042),(1599,1058470171138973835),(1601,113262180573242),(1602,1058466322848489614),(1603,139100771664029),(1606,83572548116567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23bc121853b0941 0x5dc0f5822b073a 0x12fc47684db0f96 0x1e1c26084b5098a) (w 0xe2447f80a70ff6 0x157423780ff10a6 0x20e42d986150c7a 0x86c425863708d2)) (q (w 0x1e7c0d087e30512 0x5cc0b8816d053e 0x2a3a053c1a1126a 0x211c100813b14be) (w 0x5742e2893511da 0x1ae441c875d0782 0x18dc5d9846908ee 0x68426084c5097e))) (q (q (w 0x5b414f879f0512 0x29c3f1817102e6 0x14dc0f180dc81ff 0x12fc05380ff1096) (w 0x5cc0b6829f0f3e 0x604053c7e302e2 0xe9206ec1a1126a 0x206c49a88ed0a4a)) (q (w 0x5040d38ab50f96 0x16d43ae885307de 0x131425f85af053a 0x29c0d084c30982) (w 0x5cc0b880dd0b8a 0x31cc45e40ff82da 0x1aec10688ef0b9a 0x6843fd8787096a)))) (q (q (q (w 0x11cc23780dd0b8a 0x5cc0b8816d0f3e 0x18f41ce846301fe 0x130c25f805f1096) (w 0x11a441c80a70342 0x5b423180ff0f3e 0x68449a817302e2 0x184054812282bb)) (q (w 0x36c44d814500ae 0x5c40b98bf90c92 0x4043ff82e305c2 0x20e43ae815d0506) (w 0x3fc3cf846908ee 0x5cc0b880a708c6 0x82c477406182da 0x1a8c31386e5083e))) (q (q (w 0x1e1c25a8bb31492 0x3742e281a10ff6 0x1840b6817302e2 0x5cc2da83ee8153) (w 0x36e06e817102da 0x68405488571492 0x139c3c540a980c2 0x5043ae8b9d162a)) (q (w 0xb8416e80a90276 0x5cc0b687ff05c6 0x62404d40a982e2 0x246406d879f002a) (w 0x131425f881b0746 0x6843fd84b505c6 0x3742e280a704ca 0x1840b6817302e2))))) (q (q (q (q (w 0x6aa00ac0a91072 0x121407f879f0522 0xb8c17084bf0eba 0x5c40b9816d0986) (w 0x2a403080a70342 0x184254871a80c3 0xcb200ac0a7002a 0x1861bc8125099a)) (q (w 0x26e1bc801b06e5 0x20d443540a7804e 0x36e52e849e8153 0x11e1bc801b008d) (w 0x6c06ec8e91269 0x63459a40ff86f2 0x2143b581df035e 0x2141b6805900c2))) (q (q (w 0x24d406480c5058e 0x240a02cc3790036 0x15c030c3790036 0x57606380fe8247) (w 0x5b61bc801b13dd 0x57402b815d00f6 0x1ec05380cc80f7 0xd041e6405980b2)) (q (w 0xd3c06e407b85be 0x16405c83790036 0x1ec0918356814f 0x1ee0538059017a) (w 0x2e403d834d01b9 0x14041bc801b00b2 0x10445ac801680b3 0xde400d805905ce)))) (q (q (q (w 0x4c202cc3b1015a 0x155c054407b828a 0xb92053c5810b0a 0x5445140cd802a) (w 0x57600a847e81bb 0x2a08fc015023d 0x5421a400b802a 0x5ce00a83ec82e3)) (q (w 0x116a0c4c0150ae5 0x5444f41a1802a 0x80600a869c8357 0x2d8a105c01513b1) (w 0x545ba420d802a 0x8ae00a8b0a8437 0x197a132c0150881 0x540034277802a))) (q (q (w 0xa7600a84ee800f 0x1af20e1c0150385 0x54040429f802a 0xb7600a85608103) (w 0x1972170c0150689 0x5417f42e3802a 0xbfe00a8b2c85cb 0x285200ac01501a1)) (q (w 0xf8c17c40d18666 0xbe631e86370d76 0x5bc12a821b0615 0xfe402c84548657) (w 0x69435a8384865f 0xaec1c484ff0cb6 0xcba1a0c2c1057a 0xb044eb434582e2)))))) (q (q (q (q (q (w 0x17fc229434f857e 0xd3a1abc2bf057a 0xaec59b434f98b2 0xe763f98373857e) (w 0xa821d2cc850415 0xa2c1a5820b0642 0x201447e86248543 0x6240ee81a509fe)) (q (w 0x1e9416082bd010a 0xd5a0eec3790036 0xe245ac8365015a 0xde400d82bf0576) (w 0x7743f987f70643 0x2b45ac43c18f4a 0x6c15f82bb12b2 0x1e940ee87f306f2))) (q (q (w 0x89c09d86b2879b 0x18c405684d3026e 0x243c2d98b591416 0x3ec08387510fae) (w 0xaec04283c1079a 0x1e9440082bf0582 0x7743f983790036 0x89e152834e83bb)) (q (w 0xd3e15e82bb132d 0x30ea0eec1dd0fde 0x1d4443a83a30282 0xaf415d84630906) (w 0x77615381dc8783 0x147c2b682dd1671 0x1540dc85b50886 0x5044e740558552)))) (q (q (q (w 0x1d442da880d0492 0x13fc31881a50b36 0xae415e82a70b66 0x18921e6c7a50582) (w 0x2aac19783070342 0xaf415d88750fde 0xe7414581dd0f4a 0x6842da880c8343)) (q (w 0x13fc32d866b034a 0xf343eb82a50712 0x68640282c1057a 0xaa43288c7f0c49) (w 0x24c312439d8f4a 0xa9c1c440939556 0x114c08487f6879b 0xd8455580eb0c4a))) (q (q (w 0xf8615f82bd0372 0x201427f81a50125 0xa9c16082bd07c2 0x1e941e6836503ba) (w 0xf860f18c5c8127 0xa9c15f82c10126 0x24c11387d68127 0xa9c1a088048127)) (q (w 0x274c04987ef0f4a 0xe1411380630fae 0xaf415d80930fde 0x24e1e6865b0f4a) (w 0x1fba113c1dd073a 0xaf415d822710ea 0x9d2113c3cd0cb6 0x1f5c13483570492))))) (q (q (q (q (w 0x1fbc3a88aab1366 0x16d4406887508d6 0x6843fb8453089a 0x6944f089bb1022) (w 0x89c40284ff1322 0xf3432d83650126 0xae415e82bb03ba 0xa9c3d282bf0582)) (q (w 0x203405682ca8127 0x109421189df0e62 0xe8c32b837f123e 0xafc15e82bb10ea) (w 0x6863f980930f7e 0x24c3df81fb024a 0x1f5c152834e83bb 0xb742568804844f))) (q (q (w 0x8fc5ee89bb030e 0xb2c12d881103ee 0x203439885250b6a 0x2b42008373084a) (w 0x243c5ac89e1123e 0xb0415e82bb1322 0x7de04987bf057e 0x109411f825b0e61)) (q (w 0x134c200880d02ee 0xe2c48f80ad154a 0x20044c8890f16b2 0xa9411387ef03ee) (w 0xb0415d81dd0fae 0x1fcc04987bf057e 0x18941a881cc83bb 0x23c38382a90b06)))) (q (q (q (w 0x23e04987bf0516 0x24c3df828b1195 0x1cc40a1886e839b 0xaec1dd8535083a) (w 0x7720fbc1dd057a 0x7360fb8379039a 0x20144dd85b51021 0x77416081cd011e)) (q (w 0xaf443a86550d52 0x222c22e408f8576 0x20144dd88110782 0x200438386550d52) (w 0x282c047880d154a 0xaec15e88750cae 0xa2c04987bf0582 0xd4424641cd83ba))) (q (q (w 0x1c1c0e686250856 0x23c4068aa51002 0xaec43a86571416 0x24c3df82c1057a) (w 0xce2047c1dd0516 0x285c312834d1116 0x774145808f0fde 0xda2047c0930f7e)) (q (w 0x2ec46941cd8192 0x21d401c8c6e83bb 0xaec09285b51022 0x1efc04787f7057a) (w 0x1bc410c41f78126 0x2d6456080ad12ce 0x1efc15f82bd0576 0x23c3fb80390126))))))) (q (q (q (q (q (q (w 0x2004154880484d3 0xe2c4f08aa51376 0x7f407584530cee 0xb0415e82bb0432) (w 0x24c3df81fb057e 0x1fdc40881f7101a 0x9a43f980c9011e 0x7f604987bf1022)) (q (w 0x68404980c90f7d 0x68604987bf03f6 0x68404981250f7d 0x246c27285e28343) (w 0x7ec11e81990552 0xa6c2724269872a 0x9a423c862505ba 0x8f40cc81fd0322))) (q (q (w 0x1efc0d0839503f6 0x97c55241a18126 0xaf415d81a11002 0x4940fb880d0582) (w 0x2e5a0d0c0930f7e 0x23c3fb81a10642 0x173a0fbc7ef0fe6 0x4ec1b28751050e)) (q (w 0x4dc1ab84f701d6 0x6843eb80c907ae 0x7dc3f7808f0fee 0x1f43d280930f7e) (w 0x1efc29287a50c4a 0x89a03ec7ef0126 0x106203ec07d0342 0x1894508802b0a62)))) (q (q (q (w 0x3ec07c80f70766 0x24c3df80c900fa 0x4cc0a3870e811f 0x24c3df80c9011e) (w 0x1c3c2738624811f 0x68604987bf0a4a 0x7de15f82bb0425 0xb2a0fec08f0fe6)) (q (w 0x203439880bb07c2 0xb040fe8423084a 0x1fcc04987bf057e 0x1cc20fec07d011e) (w 0x1f5c15c8425188e 0x24c3df87a5054a 0x84c1d1837e8427 0x1fcc0d087ef03fa))) (q (q (w 0xafc15e82bb011e 0x1fcc109886e811f 0x6c3eb87a508ae 0x1efc15e82bb054a) (w 0x5040fb81a18126 0xafc1608c5c83ef 0xb2c03ec1e300fa 0x109440687310176)) (q (w 0x5040d081f70846 0x1f20fbc0930f7e 0x23c3a881410342 0x7f649587a480fb) (w 0xb0415d8b8f09a5 0x84c0fe88008427 0x32403e824102ee 0x5040d081f70fe6))))) (q (q (q (q (w 0x24c3df808f0ea2 0xcbc0b9890c80fb 0xcac0c2822a811f 0x5ce56a84da8127) (w 0x1e3c1a58c090b29 0x9fc18f850e830b 0x6860de835103a2 0x2f92036c06d0271)) (q (w 0x297452441d1828e 0xacc24041f7991a 0x5860b0846b00fa 0x7f62288399110d) (w 0x1ef407e82cd02c5 0x84e46882a7054a 0x14c4b887930fc9 0x2b6c05680c50ee6))) (q (q (w 0x5c1af813712ee 0x1ef407e87eb136e 0x289415288d1054e 0x98a07ec2a511a2) (w 0x904108c0df0422 0x94c2da80fc844f 0xfc03240fd8426 0x1ea443783bd0026)) (q (w 0x6c178835d12ca 0x1f9407e813b0ee2 0x15c2032c07d054a 0x8fc2b48311020a) (w 0xde406480450ad6 0xa9c15287bd0036 0xa94344421391a2 0x58c0eb870c8483)))) (q (q (q (w 0x1ef4468856b03af 0x2f7a12fc2a7054a 0x5c032825f0176 0xa9c15287bd0426) (w 0x98e2da825284bf 0x5c032824104be 0x26e419f40658426 0x172c167846f0c9e)) (q (w 0x4c1fe83c31262 0x1a0c342803f0132 0xd7451f886f0dea 0x6c17883a312ca) (w 0x96c5e4403f80fa 0x5c5ef803e8427 0x111c15287ed0ee2 0x84c01fc5b504a6))) (q (q (w 0x1f9403282a70f7a 0x90607e813b054a 0x9040648045047d 0x90615382a50f7a) (w 0x1942b481cd04c5 0x97e15382a50f7a 0x16d412981630271 0x1f642fd80790316)) (q (w 0x234415382a50f7a 0x9a405d803e84d3 0x1943f280fd0276 0x1ef4468818b04be) (w 0xfa134c2a7054a 0x62c12f826901be 0x3f409d88d10482 0xa9c3de80650fca)))))) (q (q (q (q (q (w 0x4a4468403f854a 0xfc3f582a70f7a 0x31443c4065854a 0x4a4113823e8253) (w 0x1ef401f87eb00ca 0xc3a01fc2a7054a 0x5cc2c68b710192 0xde44768c510f2e)) (q (w 0xa943de818d0036 0x22fa032c8d1054e 0x4e400b8bdf00ae 0x1e408281cd12e2) (w 0x3f409d80650836 0xfc468818d0426 0x98c15382a50f7a 0x94c09581d680cb))) (q (q (w 0xe7c1d085b50aea 0x63407e87d900ca 0xa9c15287bd007e 0x844495406591a2) (w 0x3f43ec812b1182 0xa943de803f031a 0x2c2403288d1054e 0xa943de803f031a)) (q (w 0x28da01fc8d1054e 0x1ef4468803f02fe 0x103a01fc2a7054a 0x165c00c813d071a) (w 0x1cac3d581c3052a 0x2b40d9836700ae 0x142c5be85bf030e 0x145c0fd83d50432)))) (q (q (q (w 0xfc1638be10206 0x14544c5830080cb 0x1eec3a580350276 0x2fac3da8943026a) (w 0x13ec02882830d6e 0x12cc0b7829b0532 0x194012832d0452 0xb1c5f080050206)) (q (w 0x94450e4051807e 0x1bac39587b9112a 0x250c5b680bb006a 0x124c3da84630e96) (w 0x1eec27d8349053a 0x2f840d981c30b2e 0xfc012816900a2 0x165a01ac7ab0f4e))) (q (q (w 0x1de40d981c3135e 0x940b48035047a 0x15d42f34035807e 0xfc01a818d0742) (w 0x22440d982dc806b 0x25fc2748103043e 0xf2411e8b7d030e 0xd41f481fb07aa)) (q (w 0x237a01ac03f00a2 0x8fc09083e71572 0x3244db81a30302 0xcc201ac03f006a) (w 0x53421d88e501ce 0x47408d887d02ba 0x25242598169033a 0x8c556897f032a))))) (q (q (q (q (w 0xf9c34888df0042 0x6045a8823f0636 0xfec06489b70346 0x4e2010c035007e) (w 0x8e01f8103156e 0x1afc3d681c1135d 0x129426986a10cd6 0x2b411c85a50f6a)) (q (w 0x140ca81690046 0x843d582f1007e 0x5dc00d80350f66 0x1464a1803e8047) (w 0xee4363851f0f69 0x78c02885970f5a 0x25fc11e8b790436 0x6c0bb80230ef2))) (q (q (w 0x1ecc01087ab007e 0x1caa011c035067a 0x1ee405680bb01a6 0xfc011830b047e) (w 0xd43d980210f56 0x117c08d8a348047 0x13c02b83d3026a 0xe1c045850b0d02)) (q (w 0x25fc27481690206 0xd401f83c9042a 0x15e036870880a3 0xde408382071285) (w 0x142032c03f0036 0xee43fc40238046 0x19e44ab83550d8e 0x49c0bb81e303f6)))) (q (q (q (w 0x2416387f51006 0x2544625823f047a 0x8401a801b06f2 0x1afa010c03f0046) (w 0x12943fc84d312da 0x19e41c1835505e2 0xf1c32986450bf6 0x314056801b06f2)) (q (w 0x8c1b0868102ee 0xd40108239007e 0x8e4011803f137a 0x148c40340518042) (w 0x11141c182f10772 0xf1c32986450bf6 0x40c083894b0dd2 0xde40bb805101d6))) (q (q (w 0xfc01180350036 0x1912028c021018a 0x1b343298b5701a6 0x31405680350206) (w 0x14401f830b0042 0x129424787f880db 0x2b9c163880706aa 0x236c32986450dfe)) (q (w 0x2b4011801b06f2 0xc2c01080bb018a 0xd401f83d5067a 0x1b4028823b03c6) (w 0x8c01f80510096 0x1afc4b481f28043 0x1ba44a588cf013a 0x2b40628237025a)))))))) (q (q (q (q (q (q (q (w 0x84022801b06f2 0x8e01f81070206 0x4c01e80af0111 0x2d54204866f0a7a) (w 0x278448f86c9070a 0x129433b86751202 0x19e40f983b9066e 0xa944a5814f0e52)) (q (w 0xfc08182a706f2 0xd603e801b05e2 0xe1429e803d1665 0xcdc2528b550cde) (w 0x6c17882a7054a 0x2c1201ec07d0772 0x12e01080df008a 0x24044f086c90079))) (q (q (w 0x315c0a886770cea 0x6c17883370a46 0x4f42fb403d8772 0x1cfc3b0804b00a3) (w 0x4407c80eb007a 0x131c19e8445006a 0xde401f81070206 0xf601080df0036)) (q (w 0x113c19b846b0ec1 0x1afc332896708a6 0x3e407583b9007a 0x40c263833d088a) (w 0x6c1bc803f020e 0x134c051817a807b 0x19a42f0838b01ae 0x131c1538bab0cda)))) (q (q (q (w 0x12e252801b05e2 0x8406f84250e71 0x2af2036c03f020e 0x1884341833b110a) (w 0x44153801b0942 0x1f441e84a50f06 0x6c1bc85d28113 0x1b402580af0112)) (q (w 0x1d6439c8c11107a 0x4401e8783106e 0xde419e8445006a 0x40c01080df0486) (w 0x131c01f80f9020e 0x432008c01b05e2 0xfc011801103f6 0x1ee4213876c8023))) (q (q (w 0x5dc34084f5170e 0x131c0228395013a 0x37c395801b05e2 0x8e01f85970042) (w 0x8406f80510e55 0x37c022838c806b 0x8c01a803d8042 0x443bc87ad0e96)) (q (w 0x3e4083810301d6 0xf40284011807e 0x37c39587ad0e96 0x3e408380eb0042) (w 0x4f43a44023807e 0x1cf441d875f066e 0x1fc01b85b110b2 0x8406f801b018a))))) (q (q (q (q (w 0xfc07c810701d6 0x57c12e8644806b 0x84022801b06f2 0x2f5a01bc03f0206) (w 0x31403f80350b62 0x37c01f8023006e 0x1eca011c0110042 0x1ba41ca810d0322)) (q (w 0x8c0fd809d02be 0x40c01080450022 0x74a008c03f020e 0x443d588f90ca6) (w 0x84022803f0206 0x23e2011c5a70023 0x1eac011803f12a2 0x308a01ac021008a))) (q (q (w 0x4401f8035046a 0x1143d580230fea 0x8c20140358042 0xba201bc03f036e) (w 0xfa025c01b066e 0x1460088021133e 0x191412c80d30ce5 0x8ac09c80ad16ae)) (q (w 0xdc52f802500a2 0xfc01181ad036e 0xd40088021008a 0xca4529808c806f) (w 0x267c005819f0a9a 0x11400d8379004a 0x1240d980210022 0x29d2024c037007e)))) (q (q (q (w 0x161410c86d5110a 0x6c06984e3015a 0x440108243007e 0x1ecc028c035084e) (w 0x8406f872b0092 0xdc01f81bd0f6a 0x96412a800a8093 0xfc0d980490f72)) (q (w 0x4e2005c0370042 0xdc008800b0ef2 0xde455084a68017 0xd401082430036) (w 0x259400d40498f66 0x44099806d8276 0x6c01a87b305e2 0x12c10387ac8113))) (q (q (w 0x1141bc87b5094a 0x86403181a50042 0xdc005804f0ef2 0xd41788011007e) (w 0x9643dc404b8036 0x6d404486f7084e 0xd401f87b30096 0x18c01080df0e56)) (q (w 0xdc005804f0ef2 0x6d417b81728097 0x8402280250c5a 0x2c02787790432) (w 0x2e008803f006e 0xfc005899f0095 0x1b2005c0110042 0x1244a1813300c6)))))) (q (q (q (q (q (w 0x1bdc12c87b9084e 0xbc406f872b0a16 0x267c00d80350f66 0x440058281046a) (w 0x236a01bc021007e 0xa6c2cb81a100ae 0xa0413f8235006e 0x142c19e87a70042)) (q (w 0xde008803f0016 0x81c3d6803d0c55 0x11401f801b06f2 0x1ed401a80110042) (w 0x4401f850b0272 0xd601b87b30016 0x9fa01bc281007d 0x2c5c627403d8536))) (q (q (w 0xf42cb849311b6 0xd4012862d0272 0x1143d38037046a 0x84008800b0a16) (w 0xf940324035807e 0x1144d7899d046a 0xfc005850b0042 0x83201ec0350022)) (q (w 0x14414d880f04b2 0x97401c8645120e 0x57c3c28127100e 0x8d44a888db0e52) (w 0x6c1bc828104fe 0x142c01080df008a 0x8c008803f0016 0xd6a005c03d006a)))) (q (q (q (w 0x2c11b82330046 0x6e008803f0042 0x4401f814b04f9 0x8400582330332) (w 0x72417040238036 0xdc011859714b2 0x4400582330036 0x2e1df803f0042)) (q (w 0x46226849510e5 0x5440ab8b6b0f19 0x865eb882c8037 0x8e00585f91045) (w 0x16ca01ac00b1569 0x109425040378016 0xf600581f48073 0x8ba01fc1470629))) (q (q (w 0x2c15b40458016 0x12e00582308093 0x295a027c00b1491 0x2c2e440518016) (w 0x1960058afa80af 0x243a036c00b1765 0x2c56040898016 0x23600583888117)) (q (w 0x239a04ec00b1321 0x1f400140a38016 0x2be03e85ca8007 0x1862069c07d05f5) (w 0x1f431f40d780fa 0x39e03e85b881bf 0x262207ec07d14a1 0x2c49a41038016))))) (q (q (q (q (w 0x46e00588bc821b 0x2bba072c00b01c9 0x2c351411d8016 0x4a603e8ab08243) (w 0x22c2095c07d0991 0x1f4238412d8016 0x1f400584ea8267 0x52e005869e827b)) (q (w 0x4fa0a6c00b159d 0x2c112413f8016 0x43e03e810e82bb 0x31520b7c00b1831) (w 0x2c61941738016 0x5fe005849a82f7 0x10ca0c3c00b1855 0x2c31e419180fa))) (q (q (w 0x66603e8c72832b 0x31d20cec00b1445 0x2c5bf419f8016 0x68e00589ec8343) (w 0x1aea0d9c00b12d5 0x1f447741b58016 0x7060058b42837b 0x44e03e800b0225)) (q (w 0x27ba0bec00b02f9 0x2c05241c38016 0x2c61440a580fa 0x73600582ac8393) (w 0x26020e9c00b049d 0x1f40f441d780fa 0x1f603e8a2e83d3 0x2aa0f9c00b04e9)))) (q (q (q (w 0x2c12b40ab8016 0x7ee00585f883eb 0x69a103c00b0411 0x2c49441a78016) (w 0x1d600580748413 0x2d62021c00b0085 0x2c62f420d8016 0xc600580308423)) (q (w 0x168a107c00b041d 0x2c07042138016 0x856005863681c3 0x159a10cc00b0459) (w 0x2c125421b8016 0x89600583b4843f 0x7da113c00b05f1 0x2c0b041f78016))) (q (q (w 0x58651e887e8017 0x2aec1a6800d0355 0x8a64b8810c8357 0x6ac116c4750219) (w 0x5a60b481968357 0xdc3188b1b0091 0x57c0d583248093 0x6e4086422f8356)) (q (w 0x8ce4e9810c8463 0x6d20c5c18b0219 0x6dc08642358506 0x3f44ed8198846f) (w 0x43207ec0b507fe 0xcec2a242399176 0x9ac020826c8477 0x39e07385c28083))))))) (q (q (q (q (q (q (w 0x8f62ca834b045d 0x8fe03980850e25 0x23a2120cb2311d1 0x92e086893317fe) (w 0x56a127c1b90325 0x185401b425389f2 0x270c0758c7a84af 0x6940bb82570096)) (q (w 0xb0c26f425783d6 0x94c0ad815f04ae 0x25ea129c7731246 0x8840ad825303aa) (w 0x94c0df81c684a7 0x6fe0ad82c502be 0x1f040e3cc510219 0x56c161815f037e))) (q (q (w 0x56c16181c6837f 0x57c08f41c782be 0x95e1c887f084a7 0xb4c16185b504a5) (w 0xb4c08f425382b6 0x404243411f8586 0xb5416b899d122a 0x4060ad81bf04a6)) (q (w 0x3940ce839904ad 0x19e416282c30a2a 0x136426f84e103aa 0x57c0d2824f0326) (w 0x71c0df815b0586 0x94c48381010f0a 0x64e28a819c8203 0x4340ad88c50fe1)))) (q (q (q (w 0x57c4ad840a833b 0x5a40ef41c7858e 0x4c32c4169838a 0x203c08c84230626) (w 0xec14488130a26 0x7b40f1827104d6 0x19ac47f85d7186a 0x23e4178808d006e)) (q (w 0x53c0d28773038e 0x674163815f0c82 0x56c3c281010c8a 0x23419b8a428233) (w 0x60433c88f9038b 0x19140ce8119024e 0x4340ad87850202 0x1b3c07081ee8233))) (q (q (w 0x4406b837d0bea 0x30d42118421083e 0x40c1dc86bf0026 0x53c4ad88f905e2) (w 0xd94335865b0c82 0x4604486c9011a 0x266405781130e51 0x1afc02588f902f2)) (q (w 0x3c407786711386 0x31ec0f580eb0076 0x6e43b980111246 0x27842e88203100e) (w 0x27404486830cd6 0x69408c806d011a 0x19140ce8641029e 0x4343c280630202))))) (q (q (q (q (w 0x18c09a401182b6 0x31ec27c40138276 0x4c07580f91212 0x440ad81a51246) (w 0xee15981108027 0xec225849910e5 0x196c1dc84030ee6 0xbc40c3808d041a)) (q (w 0x694009895b11f2 0x1e140808645033a 0xd640088a9d0022 0x46008813b00c6) (w 0x19c2009c2910149 0x267407580fb158e 0xb1c29c8773034a 0x56c008803b858a))) (q (q (w 0xee01d815a8023 0xcdc046865b12c1 0x49c33c8011033a 0xec3c2810d02b6) (w 0x2440cd8196814b 0x23e40a381df12b6 0xe8c5c6871114be 0xde416a82d3075a)) (q (w 0x196c56586710c8a 0x6940528773011a 0x1e140088101033a 0x460ad810d0076) (w 0x186a01dc1bb165d 0x41403c80870b52 0x21e301803b06a2 0x14fa052c41d0235)))) (q (q (q (w 0xb4446140af8996 0x3be141820881af 0x2aa2078c2470089 0x432080c4b90976) (w 0x2514086410592be 0x49e0bb804a8233 0x29fa0a7c3030199 0x4ec09b41298252)) (q (w 0x1fe03f810c82b7 0x4da0adc0c702b6 0x31e063819780fe 0x4320cdc02b0391) (w 0x19c4c1819d94f6 0x56e0ad8143001e 0x56c09d81310219 0x56e4b98b528263))) (q (q (w 0x176c0dcc0bd0339 0x297c08641bb8a42 0x4c609881ba838f 0x21aa0ddc0730219) (w 0xac41084095812a 0x2c2408641d596a6 0x80e02c841283df 0x432108c8b90219)) (q (w 0x604086424f876e 0x18543b780448303 0x4dc01b8247015a 0x4345fd807301e6) (w 0x225c27389230022 0x260a039c1d1028e 0x19e2078c0ad01e2 0x5043b089f109ce)))))) (q (q (q (q (q (w 0x4da079cc130e3e 0x2a9a129c08500b2 0x6b408642578c2a 0x861788020835b) (w 0x4320bdc28902f5 0xa2401e425f95c6 0x1f1c08187cc84c7 0x1a3c08642698f86)) (q (w 0x9b60c6810c84d7 0x43202ec05d0219 0x60c086405580aa 0x35e06b810c8307) (w 0xc60188bab102d 0x9a404480b3123e 0x9c6157827284d3 0x2102139c92d0435))) (q (q (w 0x17340cc4275834e 0xb1400885108333 0x6dc084806e8517 0xd440e41098ce6) (w 0x218c19b8260836f 0xa4621185891046 0x2b5a14ac3a70235 0x2414036862704e2)) (q (w 0x1a2410942998116 0xa760d3885c8537 0x68a152c289044d 0x71443142a7834e) (w 0x716411884110ba 0xbca051c0a31045 0x154441142ad84b6 0x1ac410c42af95a2)))) (q (q (q (w 0x2f2c06183b28433 0x107419786888187 0x1fac39b815c8563 0x432158c2b1056f) (w 0x11cc24f42b993ca 0xcc39a42bb8736 0xce1218251086e 0x208c21180c3002d)) (q (w 0x5742ba80328187 0xce411818d0186 0x30e10482850431 0xeca0c6c5290219) (w 0x69c13942bd8822 0xb0603b82e4857f 0x2a165c2490129 0x8245e384290ab6))) (q (q (w 0x2e3de8737056e 0x1ae4214842d01a5 0xc4c21480d2859b 0x4041d1803515a2) (w 0x1fac00587de81a7 0x1b5431387e10ee2 0x924061400b80da 0x21143c687cd03d6)) (q (w 0x2242e8806d0c4e 0xb3e1e5810c8187 0x107405482ed179d 0xbc05f802c8153) (w 0x944412874500e2 0x21e40548585006a 0x105a016cb3d10d6 0x57405380ad0762))))) (q (q (q (q (w 0x7ac12480570a86 0x5dc173802d0faa 0x2cf42cc8aa50e4a 0x217c4358865094a) (w 0x1b24505806d0daa 0x6940e1402d8112 0x7b41a488da805f 0x1074231854e80e3)) (q (w 0x8f2053ca3f15a2 0x15442bf84630732 0x12f425d859c8153 0x37450380cc817f) (w 0xd41668120847b 0x1dc612425180da 0xe3c1c982e7154a 0x5fe0fe817e859b))) (q (q (w 0x1fb20fec8ed0219 0x2b12168c7df01c2 0x3940ca8ad709c2 0x2c0400341958512) (w 0x16d43f6400797de 0xb4e3ef8c8301c2 0x137a16bc78908bd 0x9640b542bd857a)) (q (w 0x212414c886482d7 0x1e442fe879c84b3 0x53a0a9c15302ae 0x53e20a8419078a) (w 0x28344868077064d 0x236c0f64077865e 0xb2408f415780b2 0xa562168294823f)))) (q (q (q (w 0xa7c1d583190415 0x2a43418885059a 0x8f2054c1ab0696 0x33417e80dd0406) (w 0x24006828a819b 0x94c04283a481bb 0x9040ef42038696 0x3442bb41df810a)) (q (w 0x1f7c16887ed0732 0x26c42e089a881a3 0x21447e813706da 0x1dac02981de810b) (w 0x23f4474405391ee 0x4845fd836a8417 0x40418241b38366 0x107c1d18ad105e2))) (q (q (w 0x2f34109423d8842 0x94e64182d08483 0x72145c9b10ce5 0x138c2338465052a) (w 0x206440b8823094a 0x760448a0b103a 0x29e053823d002d 0x196c2798559124e)) (q (w 0xe8c3f5806d0d72 0xa5604688ff15a2 0x2b42145c8fd0515 0xa7e04688ff0396) (w 0x14243c7836f1429 0x1faa00ac34b002a 0x210a166c72f15be 0x1602168c7450baa))))))))) (q (q (q (q (q (q (q (q (w 0x7ac2ab83f5015e 0x341628c04815f 0x2cac47b400d8592 0x26c45a342dd8416) (w 0x57c6004205840a 0xb86014813682bf 0x4320d8c1b10219 0x76c086418f831e)) (q (w 0x7660ec810c83b7 0x43203cc0790219 0xfcc08642e58aea 0xbb6485810c85d3) (w 0x4320c4c1890219 0xdb408642f3963e 0xbee3fe810c85f3 0x43217ec4450219))) (q (q (w 0x17ec0864301919e 0xc165a7810c8607 0x432187c6e70219 0x2c4c086431393c6) (w 0xc7e3d7810c8637 0x432190cb830219 0x253c0864325926e 0xca658c810c864f)) (q (w 0x432195c9510219 0xc3408641e783ce 0xcb6346810c861b 0x432197c8d90219) (w 0x1b740864315862a 0x5860b0810c8663 0x43219cc8f70219 0x17c086433b9256)))) (q (q (q (w 0xcfe2d6810c80bf 0x432040c0810219 0x20c0864341915a 0xd2633e810c8107) (w 0x4321a6c95d0219 0x106c086425d84ba 0xd463a1810c869f 0x432097c12f0219)) (q (w 0x1bc08641cf839e 0xd5e2c5810c80df 0x4321accc210219 0x15c4086407b80f6) (w 0x83e107810c86b7 0x4321aec6510219 0x16f408643618af6 0x6be0d7810c86cf))) (q (q (w 0x4321b4c6950219 0x17a4086436d91fa 0xdce2e3810c86df 0x4321bec4f70219) (w 0xfc086437f914e 0xab6156810c807f 0x432043c0870219 0x5a4086403b8076)) (q (w 0x426084810c82d3 0x43211fc23f0219 0x6cc08642038406 0x1e003810c8367) (w 0x4320b5c16b0219 0x77c086428b8516 0x82e105810c83bf 0x43203bc0770219))))) (q (q (q (q (w 0x14c0864085810a 0xce019810c80a7 0x432065c0cb0219 0xb0408640d181a2) (w 0xb7616e810c8583 0x1c52086c2050219 0x2e6c22842058262 0x61c05c8ae88707)) (q (w 0xb2406e418785f2 0x4dc056818681bb 0x81409d8b8d00c6 0x2e7c603800e830f) (w 0x109410f42c98276 0x4fe57a813e843f 0xe1648e89f1168d 0xe1e2518bbd0551))) (q (q (w 0xe2603a820504a1 0x16a4117802b0135 0xcf41a585090a02 0xe364fb81c88717) (w 0xdc30a858702ee 0x2e110800b03d6 0x1dd203ac0750fc9 0x2b457280eb0566)) (q (w 0x92401b80570bae 0x81403a82b383d6 0xe2c2c982490016 0xfd40bb81c88017) (w 0x92a1c7c0370c2a 0xe3c4d5824b828a 0x2104087876513ee 0x2c3f5879910a2)))) (q (q (q (w 0xe243ed400b8716 0x9243f087e51906 0x12f412887128713 0xe3c0dd836b0352) (w 0x164c27982210186 0xacc36286d50492 0x2c2c984f30712 0x6a61ab838e8017)) (q (w 0x2144279825184e2 0x2c3f580370bae 0xace0dc870c8017 0x52c00b8357979a) (w 0x1cdc3f587e500ea 0x2a400b40758442 0x22a424e40a98542 0x6e45188bcd059a))) (q (q (w 0x7c04842a180e6 0x28c41cc81c9028e 0x1b7c47f849d0afe 0xa8400b87dd1142) (w 0x34005870d0152 0x27dc3f287eb09c6 0x2ff4603820a803f 0x3fa00fc01f0276)) (q (w 0x69c20e80170612 0x2461b6824902ba 0x6d436a82850ac9 0x167a054c24900da) (w 0x24409d820b180e 0x82c18781368123 0x189c4fb86b315fa 0x52410142a180da)))))) (q (q (q (q (q (w 0xa1c08780491082 0xa844d5824b0eca 0x80e42887990442 0x50c10589f100cd) (w 0x7c00682030e46 0xac17c400d8122 0x260c20c81c70392 0x57400b841d0862)) (q (w 0xdb406e8249034e 0x23432d8186803f 0x61e603837a8123 0x19a101c1c705f1) (w 0x4ec0a18423030e 0xdb400f8249040a 0x2bd405c80d8803f 0x6ec0398315026e))) (q (q (w 0xa543b2872315fa 0x37442e88230346 0x24400f800b001a 0x7c411885d0746) (w 0x2e006836d01ba 0x5a006c1a500c1 0x5241c24091834e 0x70402489a3030f)) (q (w 0x21ac144880f0442 0xa5409d828a852b 0x1b4144862702fa 0x2c00f87eb10d6) (w 0x7e0c480fe8017 0x27dc52a80fb05fd 0x5b40d2826e8517 0x16d4005416d85fe)))) (q (q (q (w 0x2cc0ce872e84df 0x1c340bb8045015a 0xa5601b86150392 0x14fa150c271071d) (w 0x1c32166c4bd096e 0x1c3214ac2950376 0xa543a7801700e6 0x146036862700a2)) (q (w 0x1c3416ec14905b9 0x1d3a00ac24b002a 0x94c0e6810d028a 0x91c39780150fb6) (w 0x9bc3ec87ed00a2 0x1e241174015867a 0x1c920c2c34b030a 0xa64138838f0376))) (q (q (w 0x2242eb86c9059a 0x7ac13784f3006e 0xccc0854015802a 0xbfe1d884588217) (w 0x301c3868909007d 0x45e09d8bfd022e 0x241a107c0eb041d 0xdee09d8309980e)) (q (w 0x263c0d281c70385 0x7ac0a1806706f6 0xe260e38134870b 0x9bc1b68385022d) (w 0x29c01a4015802a 0x13cc42f8825014f 0x196c03686b90d06 0x1dca1c2c447011a))))) (q (q (q (q (w 0x27244b9816d0336 0x175c1b689f70516 0x29c3ed416d806e 0x1ae434184f30fca) (w 0x111c046865b00da 0x1c740c3873c814f 0x14ac34b84ab099e 0x282c279806b0b9a)) (q (w 0x1b9414480bf0112 0x3ac009418780da 0x55411181868027 0x2b5c05f824514ce) (w 0xe14053828904c6 0x9bc2bc84f302da 0x189c110801509f2 0xdc2eb806d0dca))) (q (q (w 0x92c16e40a78016 0x14438682470e5e 0x5b6053826f0fda 0x214125814703ed) (w 0x7c08780170032 0xdb43ce88551086 0x16ea042c06d0d06 0x281407881570a0e)) (q (w 0x5dc08880eb0d4a 0xa2403081c9034a 0x9bc4fb816d010a 0x8841b6801509f2) (w 0x21605380370c2a 0x3c60a28c07168d 0x3c45e9807314b9 0x209456880350396)))) (q (q (q (w 0x20ea0a3c06d0d06 0x1a5c25584cf01c2 0x1ac2e6852d0a56 0xa2405f80891416) (w 0x554111806d0dca 0x2b5c05f824514ce 0x21416981470512 0x189c37285d7014e)) (q (w 0x15e4279806d006e 0x5400584f904de 0x2a3a005c22106da 0x43444685210376) (w 0xdec2cf40858276 0x640788066814f 0xdb4078c1410286 0x5411084f904de))) (q (q (w 0x2cc12b400b8016 0xb443a2866d048e 0x1d9c5708374802b 0xee400a824b12e6) (w 0x563f681eb1086 0x44a059c19d0e19 0xb34036862710ee 0x4360f580890d92)) (q (w 0x44e0a28c070c89 0x2dc07a80030bc9 0x15c3bf8041016a 0xf2001c0370bae) (w 0x63407f403d92e6 0xbe205ac1ab0696 0xc1c1b489f70312 0x1b242a982a0816f))))))) (q (q (q (q (q (q (w 0x13cc01b80890bae 0x2c15880b513ee 0x47c05b40b58442 0xa6a05ac00b016a) (w 0x72205bc2410566 0x21c0af818f00fe 0x3d603d815e810f 0x3d408a88930351)) (q (w 0x88408d841d0c0a 0x51e039836b00e6 0x5561b588e10241 0x6ec0dc8115071d) (w 0x2dc043814702aa 0x21e00580b50442 0x31e0a280c701e9 0x175c27981fb04a1))) (q (q (w 0x22436482cd006e 0x3d605a80b703d6 0x68a0a3c0b506d6 0xe3c07a84950492) (w 0x51c34181bb055e 0x5c05a80b70d8a 0x2d408f8086816b 0x54410c40878016)) (q (w 0x18540da83f5050a 0x22436482cd006e 0xb3413880b583d6 0xdc04485d70d92) (w 0xb9410140f583d6 0x161c0338177180e 0x1854102813b00ca 0xc52032c1eb006e)))) (q (q (q (w 0x19439181bb041e 0x37404381170276 0x51403d830880cb 0x1ec6038672810f) (w 0x3ec1324145828a 0x174108815e828f 0x88400584f90552 0x55e2da806580ca)) (q (w 0x84c3ed82bb0331 0x1a0c3b887e10fda 0xd345a3416d80da 0x55c00580dd030f) (w 0x6260ab852711f6 0xb5c4e3830d037d 0x6241a380ed095e 0x2d1a0c4c1570016))) (q (q (w 0x66606e84ed065e 0x150c07583b108c1 0x22436481eb18f6 0x1cbc12380508337) (w 0x141c060819b0fda 0x128c06e8157034a 0x135420940c18262 0x90c2aa83b10b22)) (q (w 0x7ac245853f0a86 0x1b2401b86150946 0xc4c0e141a98112 0x6240cc8b610182) (w 0x3740328171029e 0x55c293800b0076 0xd2c0c68b468183 0x2c01d80dd02ae))))) (q (q (q (q (w 0x694283819a829f 0x91414a41998946 0x2d1a0b6c15702da 0x2140b6819906de) (w 0x3740ab803b029e 0xee00b81890016 0x3060ab85270182 0x634117808f0075)) (q (w 0x2c060834701ba 0x7340a3874e811f 0x55c0cc87ed0fb6 0x1434047803b0262) (w 0x3041a382d90312 0x7ac1b781628077 0x2c04486c90a86 0xdc428183b108be))) (q (q (w 0x624251803b15da 0x2d1a01dc0c1068e 0x2c06e815706ba 0x23c2838060811f) (w 0x135c0e4408f8692 0x142428089f70183 0x55c293800b011e 0xd141628076811f)) (q (w 0x6a4056841480ef 0x128c2a183b102e2 0x51e04486c903d6 0x5c1dc82991085) (w 0x13cc2518543028e 0x1b2416681570016 0x25bc03281eb0112 0x94c0ab852706ee)))) (q (q (q (w 0x51e04781570076 0x1c5c37684e701e1 0xddc0058353070e 0xec04486c9040a) (w 0x51c08b81570a4e 0x304284408f811e 0xb544fb82e30a02 0x2c047834305be)) (q (w 0x94c26380f48183 0x3c60ab800b09e6 0xa2438b87c5007d 0xc520a3c8430dda) (w 0x4ec39280a7045a 0x263c0d280ec814f 0x1b240a38387014e 0x45c0f582050112))) (q (q (w 0x2c04780c101e2 0x18201dc03b02ae 0x1c32047c03b0362 0x7343a780fb007e) (w 0x19fa060c7ed0fb6 0x37e32780df062e 0x30426384f301e9 0x3c40058157011e)) (q (w 0x374042408f811e 0x70a042c08f02ae 0xe1c08540c191aa 0x11a41dc85a1089a) (w 0x1b941b286c90512 0x23404480a7028e 0x45c0f5820500da 0xec0ab800b0362)))))) (q (q (q (q (q (w 0x61a01dc085011e 0x13e42da82a90422 0xec110800b00ca 0x157454581288017) (w 0x16d403a403b8382 0x6940dd81c280cb 0x1943f680430e1a 0x19600587e50fce)) (q (w 0x3ec5a982870031 0x2b4352807581d6 0x18540e481770096 0x2164fb81eb006e) (w 0x12c0b4817703dd 0x3ac35280ad0052 0x1840d281cf18f6 0x185411089f7010a))) (q (q (w 0x2160f5800b006e 0x218c40f80d310b1 0x23e03686b90d06 0x5a03ac07508b9) (w 0x1d2053c1b3055e 0x22436485430762 0x30c42e407583d6 0x1d423180a68187)) (q (w 0x88404780c3094a 0x2142c9806d0d06 0x1d62da800b00ca 0x5e404c828501cd) (w 0xfd424581b502a2 0x7ac16680370c2a 0x2aa04cc0890d92 0x91c420819105d6)))) (q (q (q (w 0xe8c11d80990afa 0x1b4341801d147e 0x14fc2a183db059a 0xd8c0f580890d92) (w 0x30c252808b0d52 0x69c0e2401d8442 0x1b434180a7003a 0x21403a85b5011e)) (q (w 0x76032800b0b26 0x1d607580fb02b5 0x1a940e480ad024d 0x252045c9f7010b) (w 0xb2c01680c3015e 0x185403686d50442 0x2c04486c9006e 0x1a0c5938ad0805b))) (q (q (w 0x12942a183b100da 0x23e0f580890d92 0x23c41285150075 0xb3435c84a50a7e) (w 0x1b404486c903d6 0x9145a6863a8077 0x2d40db881d10be 0x1b435c81530076)) (q (w 0x22c016857904b2 0x7ac03a80370c2a 0xb6032800b003a 0x69463d80eb0109) (w 0xdc30a89f700c2 0x1d1201dc06503d6 0x210c14f810d010e 0x3ac01f4085904a))))) (q (q (q (q (w 0x70452e8b530396 0xec0a980850512 0x194005801d005a 0x3ac05681d4803b) (w 0x71c1e78137005b 0xee098813b1806 0x4ec09b802d0269 0x6ec1b58380805b)) (q (w 0x196c28d802d00c6 0x4c404486c9011a 0x45c029803b03d6 0x76005801d0276) (w 0xdc30a80750115 0x189c10480968077 0x7ac01b85d700da 0x5c17a80b680cb))) (q (q (w 0xbdc1108737052a 0x1d62da801d0016 0x26ac14381450ec9 0x131c05a824900ca) (w 0x19600e80750b6a 0xb608b81c70059 0x344129406580ca 0x27c418a80eb02c6)) (q (w 0x91c386872f0292 0x1fb4046836500a2 0x6e4392405180ca 0xd6c0ec40758e8a) (w 0x263c5a981a501d6 0x91c0f580750512 0xbdc2638361016a 0xee0f5803a810b)))) (q (q (q (w 0xec00a802f131d 0x1d9a00ac1eb13ee 0x21c21085cd0266 0x20943a28a3f15a2) (w 0x7d4025402f8d06 0x70c0bb8063047e 0xbc4c781a503b2 0x18540368153002a)) (q (w 0xb34046865b006e 0x2c04486c903d6 0x5c05a8247048a 0x19400e84c7010a) (w 0x5601680510016 0x7615b83570d11 0x158a016c2210b6a 0xee0a6804f07be))) (q (q (w 0xe9c08d831d01c9 0xaac368803b03ae 0x742bc8227051e 0x5411087e10ee2) (w 0x2c3f3802d0fda 0xc1c0f88076803b 0x45c00e402d93ee 0x1c1427180a8803b)) (q (w 0x4f201dc71d0e32 0x1cc3af89f50eb6 0x924359803b0372 0x1c8a01dc06d0c4e) (w 0x43c3b2805180e6 0xec42887991082 0x8843408017075e 0x2c00a801d0b26)))))))) (q (q (q (q (q (q (w 0x1240a4817c8077 0x69c57c8765050e 0x1b4313822100a6 0xbfc1064065803a) (w 0x98423180fd0666 0xa4405383a305e2 0x21743cc81a31046 0xec03281a710a2)) (q (w 0x23432d806d0d06 0xfac1d4403b8016 0x11ec1468a8f0aaa 0x54124805703c6) (w 0x4c403686d50d02 0x4dc056800b040a 0x71202bc13b038e 0x14c02b80e3151e))) (q (q (w 0x81409d800b038e 0x10c40ae403b8076 0x24406380730e02 0x189c12486b30032) (w 0x6e40be405780da 0x1443b282870092 0x14603686270442 0x46457c80d90269)) (q (w 0x51457a406593ee 0x722032c0650346 0x6ec196814915e6 0x43c024817d04ea) (w 0x5c0328765050e 0x15c428879900a2 0x74110806d0c4e 0x54110803b09f2)))) (q (q (q (w 0x135c0bf816e8093 0x1bb423d846b0846 0x3dc0f1801901c6 0x63c57981590096) (w 0x2b407581c902ee 0x13e40e38137026a 0x4ec00a82210076 0xdc30a82050262)) (q (w 0x16d4024808d06ca 0x157a01dc5b70033 0xcd423e843f0632 0xbbc26840498582) (w 0x1464295885902f2 0xa94237817503d2 0x175c0a981c100d6 0x2fc0448a0b006e))) (q (q (w 0x2b5c12286e50512 0x1f2025c06d0c4e 0xf74233824d085e 0x2f4090811b0e8a) (w 0xbb419388430732 0x88400f83af045a 0x1e74340801d002a 0x2c036862710aa)) (q (w 0xf640de401f8032 0x474126879b0072 0x5c149874517a6 0x74029801f00a3) (w 0x19ac03686830c4e 0x6442a879d011a 0xa7c0398724803f 0x1a0400a8221075e))))) (q (q (q (q (w 0x6400f88250016 0x27c41d8807080af 0x3f4392820d1396 0x5c5e98b3104c2) (w 0xe8c568846300ae 0x215400f8825006a 0x54409885f0f3a 0x196c03686830d02)) (q (w 0x7e0058019011a 0x1a5c42c82230f91 0x173415280410a56 0x175c0a9804b00d6) (w 0x2fc0448a0b006e 0x2b5c12286e50512 0x5400f806d0c4e 0x15e40058019003a))) (q (q (w 0xb4028401f8076 0x7c01d801d00a6 0x1a0c31388550f3a 0x64046866b00da) (w 0x1d4039803c805b 0x3f41228044807b 0xf400b8425005e 0x1c940dd81c902ee)) (q (w 0x209401a83a315a2 0x1a0c30a865b005a 0x21540368037011a 0x2e82016c0190f3a) (w 0x1c7c08d804901be 0x201c5df87610e7e 0x11bc23484730a5a 0x1ac2e682a508ee)))) (q (q (q (w 0x196c2bc81530382 0x1b437280bf011a 0x98c0da82450512 0xec0058019002a) (w 0x740168289003e 0xb60438766803f 0xad403581e50005 0x54c28a821508d2)) (q (w 0x1b9414480bf0282 0x19c016820500da 0x7c07981430282 0x2c00c803b0af2) (w 0x44a001c01d002a 0x1494000400b80f6 0x27dc11c80fe802b 0x1f1c23481c08033))) (q (q (w 0x7600187bd0faa 0x35200cc37d0031 0xb600a801f8006 0xbe4fb8105003d) (w 0x16d40c2402d805a 0xdc2da801c806f 0x1a00ec33d005a 0x7404f830504aa)) (q (w 0x1c32003c02d13ee 0x1fb402181a50182 0x44200ec7e70fca 0x640758973001a) (w 0x364fb80c911be 0x29544fb81ab05f1 0x16ec091831e8033 0x16d44fb801d001a)))))) (q (q (q (q (w 0xb42928019000e 0x6bc0404007803e 0x295404f8b46801b 0x3fa00ec5250b6a) (w 0x14944fb88df045a 0xdc006831e806f 0x6400e86810892 0xb4003801f0a4a)) (q (w 0x360d881d8800f 0xc92003c02f000d 0x4c409d81df0142 0x70c10e8330803b) (w 0x7600e8006805b 0x7413681c70391 0x1e001800700b6 0x10c438581b90e59))) (q (q (w 0x763e982730436 0xeca017c0070006 0xde16780c904da 0xdac0a589f118b5) (w 0x8c211881d0002 0x1c41187f10066 0x8e0178037002e 0x2bd405d819d0e45)) (q (w 0x8c1d1803503f6 0x8e0178037002e 0x974000818b09f9 0xdc011800705ee) (w 0x252406d4023805e 0x90c0da897303a2 0x1a0c20e8463042e 0x324036811b0242)))) (q (q (q (w 0x8c2da816b0646 0xbe00f80c90196 0xcec06b800d0401 0x8c0b5802f04da) (w 0x1d52006c01f0192 0x6ec0e888df0026 0xdac3bd8819104a 0x16d4003800d0746)) (q (w 0x2f42006c01f0046 0x4e57f89f303ba 0x1d1405d819d0e49 0x1d7c0058bd6805f) (w 0xbc070819f047a 0x46c09080390026 0x196c03686b90d06 0x2a445e8400b811a))) (q (w 0x20940e081bb13e6 0x1c1d18c8306d6 0x2f4c0bd8bde8067 0x2c13682ad12f6) (w 0x1b431380330236 0x16d40068017000e 0x3600f802309e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354878382214),(1,1523767),(3,1695930),(5,5111736737223424453919201867464736),(6,129205099454496),(7,9664807046),(8,11476746374),(9,76170222770027320488697934),(10,136354878578871),(11,1753174),(12,14698537094),(13,1612415116274950179),(14,136353267761206),(15,1523894),(16,69521130518900802700566599),(17,136351925035040),(18,1040449174217523315),(22,579425459663930110096941596806),(23,138550747037720),(24,846820508149536170096974290966),(25,138550948012064),(26,5906227232),(28,1585314902959194137),(31,10537353361),(35,13893066891),(39,6174736416),(42,129208119943282),(44,14161666199),(45,12214255649),(46,136354945843335),(47,129758144512187),(48,1695914),(51,10200817688),(52,1117019716349010086),(54,413),(55,1116995523334848632),(60,1171595),(63,1171591),(65,13892919431),(68,420),(70,428),(73,9187320822454533054599),(77,13892894855),(78,424),(81,74961001415156162498355282),(82,14563278880),(88,940943845724080294949532033122),(89,102264850268218),(101,968376186748067955),(102,7933054828629255012505),(103,100615851294873),(110,1925315),(116,1504280895992488006),(118,129207784546474),(119,1441255792728006688),(121,15704342561),(127,13892665478),(128,24696889423),(129,4243215057748501389391),(130,15503646862),(132,1117013116661579896),(138,136351656902713),(141,5906235424),(143,16644890819),(144,6174670880),(146,102816619053134),(149,1837537374155546696),(150,517972787932512298),(151,129205166858375),(159,9150548944140362776668),(170,981897978934591520),(175,1117019714201141382),(176,1058470169796780186),(178,106664238858374),(179,106664775729286),(185,517964540790104090),(192,1761467),(193,15503532199),(197,12282290311),(201,563008783400951850),(202,792356888744470835226753851424),(203,10738647175),(206,10268885137),(208,8080367507011749019670),(211,66526292402208),(213,14698537099),(214,12550774955),(218,4026990624),(221,1187983),(222,450406147661660194),(225,1392782),(226,74962034928281279789989975),(227,143),(228,1360014),(229,138553096110173),(232,118209782194321),(233,15089999661078417784864),(237,11409866894),(240,963883580156223569),(243,136904701657257),(246,124258908258418),(247,1360011),(249,83016886444082),(252,1121520564580032626),(254,127558852821175),(255,134702389682291),(256,98968060395688),(259,9150566931046450462752),(261,15772278918),(262,47834259308566),(271,76171477202630144468377625),(274,517967839459205205),(276,127005875323022),(277,98967590625448),(278,1269899),(280,15772115115),(281,15772115086),(282,12684034080),(283,12550758539),(284,12282085511),(294,1441184319908610073),(295,842273196212314227),(302,8523413693231168675955),(303,136904701427881),(307,8523413693231168536719),(308,569518312129322200471960215577),(309,129205234262170),(310,15503646887),(313,1117010369157972022),(315,76472638732920062094139546),(334,9150620944555164753952),(339,9150512850467526467616),(348,1117019716349083831),(350,571996610391704227035112325235),(351,74961296950412143437209632),(356,85771571773473),(365,9335038907827223019674),(368,109412145545351),(372,1022419931227078791),(377,1053962173465280650),(379,15705333875),(380,106662158483590),(381,13020512411),(382,8670987648019868377226),(384,129205166981262),(385,106664977424522),(389,1121499123901980838),(391,1237127),(392,69521278376644494559854707),(397,1532043),(400,127008022921399),(404,873801694353506438),(405,12550586507),(406,15503335559),(408,8634058125027579117706),(412,13892845722),(413,127005875388566),(414,15436898419),(415,120409074098311),(416,10336018567),(423,15235072138),(424,8670843515785872228486),(426,8634062630277010899082),(428,106665178652806),(429,118208708427926),(431,100616052613262),(434,3514715),(435,15503532177),(437,13825605713),(438,1925259),(439,15503540359),(441,102816552149107),(447,93469629620359),(449,856720399398657868939559256090),(452,1310874),(454,1695910),(458,842273746773524594),(468,126454307012641),(473,837770147146154099),(487,70730241085243671794761843),(488,8744810645413869043827),(504,12765664863547799822362),(515,1121511768487010418),(539,873799495061684358),(540,986407080079573106),(566,4612167953620597448730),(573,1017933376915914866),(584,12765628834750780792858),(600,76473265944736565080514675),(656,10470228001),(659,138554371571884),(663,842273197286178931),(668,120410617757883),(676,986405979695562867),(680,1585333595462623264),(708,1117012560395837527),(719,1245217),(745,119860592590929),(749,10470162465),(794,102814740168732),(813,3514703),(821,3514711),(832,15705358563),(850,13892796566),(863,103367400792108542871592982),(886,119857237147681),(958,113258959781966),(962,119856029548634),(1093,986406528176316550),(1094,10201727009),(1095,1139517370903298205),(1096,6899906535768877908119),(1102,102814740168737),(1106,13892706439),(1111,1597584),(1133,106664641511558),(1151,3514721),(1155,138547727220860),(1160,1139531116141191322),(1185,120409073827982),(1187,106394770266968804477763616),(1189,102814740168794),(1200,183623744045070),(1213,15503745190),(1239,120409074057386),(1251,129207784136843),(1264,3481963),(1268,8523413693231168536710),(1272,10268844167),(1275,1695887),(1285,3449191),(1326,138553096011869),(1333,138548934844507),(1350,1585317101915340829),(1384,193520221151264),(1402,136353804386393),(1407,963883580156223566),(1440,100616052621465),(1485,981870489935855709),(1500,113260167282721),(1513,1135024764043100249),(1519,963872585039945786),(1521,100616052547719),(1539,10738671751),(1542,856730678146176996341057290266),(1549,109417084888092659004588074),(1589,1585335794418704416),(1603,139100771664029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc44064888b06b5 0x32406580070766 0x163c20a4037803e 0x9b419081fd057a) (w 0x8c00f80c9006e 0x4a01bc00d05ee 0x1c08d81210b6a 0xee05d819c8027)) (q (w 0x13c12682250379 0xdac01d8aff0e6a 0x206440e84a50026 0x9743ed881f0ef6) (w 0x1b431382f7003e 0x1c0068037002e 0x74c09540138046 0x10842da800b005e))) (q (q (w 0xd456881010072 0x282c00983a30036 0x1b404486830d72 0xbdc01b801704ba) (w 0x7c0118007001a 0x403f8238801b 0x1a403c834e8027 0x4c1368321020a)) (q (w 0x10e401980a48037 0x7c00d80c90b6a 0x74452e400d801a 0x16d401981210396) (w 0x3600f801b001a 0x412009c013003d 0x9b415c834f00f2 0x6e009801f023e)))) (q (q (q (w 0xbc0ca80b30e5d 0x46c0058039083a 0x1b401986270d06 0x6c2da8007002e) (w 0x2f4a011c00d003e 0x2c20e8bdf032a 0x1b401986270236 0x6c2da8007002e)) (q (w 0x7c01180bb001a 0x1fc03c88da8017 0xd3a00dc1050676 0x6c06289e903de) (w 0x2c136802392f6 0x1e003800d003e 0x4c13681bb0391 0x2e001800700b6))) (q (q (w 0x16c44680bb0035 0x2c0098003000e 0xd7c02684368017 0x2f8c2cf825b1682) (w 0x96c181400d8276 0x176c44680cf01ee 0xc02d800d801a 0x1cca005c0070016)) (q (w 0x16c457803b0286 0xe00580070006 0x1cd439c86bf0e79 0x2343358030800f) (w 0x104c02c84188017 0x12c4231804f083a 0x4540da828304fa 0x244416d8277019a))))) (q (q (q (q (w 0x20c1ac40138006 0xc0d682970456 0x4b42a888628037 0x7fc19985af08c6) (w 0xc13e80170a92 0x7c14e87cc803f 0xf4400980170036 0x69403686831222)) (q (w 0x14bc00140138006 0x7e11880028037 0xa017c1070005 0x3e4001403184f2) (w 0xd613d80028067 0xa01bc27f0005 0xa04001403984fa 0xf60d680028077))) (q (q (w 0xa020c2370005 0x11c00140439296 0x11e1ca8002808b 0xa024c2e90005) (w 0x93c001404b83f2 0x14e17e800280a3 0xa02bc3010005 0x101c00140658636)) (q (w 0x1ae194800280d3 0xa038c32b0005 0x9ac00140738c6a 0x1de0b0800280eb) (w 0xa03dcc870005 0x8cc001405f80be 0x20629c800280fb 0xa041c1250005)))) (q (q (q (w 0xc2c0014085867e 0x2261a88002810f 0xa045c12f0005 0x1bc001408f8162) (w 0x246447800280df 0xa04ac9af0005 0xd640014097913a 0x27e0c080028133)) (q (w 0xa050c3730005 0x1540014025804a 0x24e049800280ab 0xa052c8910005) (w 0x42400140a79286 0x26c01583308007 0x271c029402b914a 0x2a6015802c8137))) (q (q (w 0xcf404d805100a5 0xf4049809880a3 0x1d42d5852680a7 0x7c03b80ed00be) (w 0x4c037405f805e 0x1a9405681a10846 0x27c02f802f002e 0x28401783cf067a)) (q (w 0x16dc19e809f00be 0x4ec19c83ce8027 0xbc050805f0026 0x142009c09f067a) (w 0x5ca028c01f00c2 0x114054405f88d6 0x4c028806193ee 0xafc0e24075813e)))))) (q (q (q (q (q (w 0x1d404f8051002e 0xb8401640758026 0x27c4fb804505e6 0x1bb4211810280ef) (w 0x2440e283a91772 0x1c4007409b8276 0x19c056819d180e 0x5c02d821f0016)) (q (w 0x27c028813b00ee 0x125c1dc80a28017 0x26c00585890846 0x4ec03b80f3002e) (w 0x4c04f805100ea 0x22403f807c8017 0xc3c46d400f86da 0x6ac352805903da))) (q (q (w 0x2c017800f0d02 0x2bd41a080028017 0xa9c017809f0846 0x2c04f801704e6) (w 0x2e09d83888007 0x3a001c02f0006 0x182009c01f05f6 0x1460098003013e)) (q (w 0x7cc0f182350071 0x1fc1a08139022a 0x1ba02dc0990073 0xe402d806b01de) (w 0x14400e806d0c4e 0x16e23584908073 0x210443188230eca 0xe40758033034e)))) (q (q (q (w 0x5c0468365003a 0x4c0288003013e 0x4d460380968027 0x4ec04881c70a42) (w 0xe60058012803b 0x14603b808b0415 0x1cc021846d0ef9 0x4fa030c22d01d6)) (q (w 0xd946068061180e 0x72c075809f011a 0x14403e80f30066 0x8b416481bb026e) (w 0x4ec00180390066 0x4da001c013003a 0x2009c9f700a2 0x4e200ec003010a))) (q (q (w 0xe600080c500fe 0x209c40a805b0ead 0x17c3aa4051905e 0x81c1d1805b902e) (w 0x15c046836500a2 0x31403f818b008e 0xe407580330002 0xc00e8015013e)) (q (w 0x71c1af859e8003 0x600180010276 0xbc352830f0031 0x56017800e8007) (w 0x70a00cc0990035 0x26404a401d8132 0x7600e807911b6 0x8340d0802115fd))))) (q (q (q (q (w 0x29c1d880ad002e 0x1403f834106aa 0x27c0018015003a 0xa40164003805e) (w 0x114352807d05e6 0x9a2002c09f13ee 0x1e40e14015884a 0x27c04c847b11b6)) (q (w 0xc00786810032 0x1e00a80068033 0x174c027803f14d5 0x16d44a381e106d6) (w 0x1b400c86830682 0x27c00b8001000a 0x27dc03e40058006 0x8b407f80030056))) (q (q (w 0x7c17d4019800a 0x2e6c1f8401d800a 0x8b401980eb0086 0x1c9c5468738803f) (w 0x2b405c80068043 0x5540a48020800f 0x3ac02d806d0d06 0x1c0cb80150066)) (q (w 0x2341b2801f0cd6 0x5c00180050032 0x27c40f04015813e 0x236c090804f06d6) (w 0x542da847b0396 0x27c000801d0d02 0x1411680330006 0xbc1c440038032)))) (q (q (q (w 0x65a002c0030276 0xd94005801f000e 0x27c00b808d0cd6 0xa003c13b0026) (w 0x9c1bf400b8016 0x1a0423d803111b6 0xb240dd813700fa 0x14003813b013e)) (q (w 0x2c11680330006 0x14c05281388007 0x6d41218087038e 0x1ac01e8092800b) (w 0x40028283006e 0x14c17d40058006 0x340008003000a 0x1c5a000c0010006))) (q (q (w 0x1c9438f87130326 0xe392871f011e 0x804026818303b5 0x4151803511b6) (w 0x1fc024805c800b 0x57a003c0010132 0x4003836f00ca 0x2e02c86a4800f)) (q (w 0x401e836f02c9 0xf400d800d845a 0x4e000809f004a 0x5600081830719) (w 0x278460d80e90391 0x694046809d0cb6 0x128c173801506d6 0x79c12f83670306))))))) (q (q (q (q (w 0x15400385b50456 0x5601e80010026 0x40dd832d05f1 0x1b43728002802f) (w 0x2c00b809d13c2 0x5402580690946 0x1c2da81a50082 0xe000801300aa)) (q (w 0xdbc01d806511b5 0x122001c0010006 0xc404c847b00fe 0xc009802f013e) (w 0xdbc0b380048017 0xcc116800d0016 0x400385b50006 0x27dc17b82668007))) (q (q (w 0xf40068229001e 0xc136809f004a 0xde401140058002 0xc13680050106) (w 0x1df2000c001013e 0xe3c2890718d6 0x2002c0090001 0xb0c0004007858e)) (q (w 0x2e16280008013 0x3603280050021 0x2e6a007c0dd0001 0xe8c090800300f6) (w 0x20404688ff0fe2 0x1c0028065001a 0xe0a001c0010016 0x18c09a80eb0066)))) (q (w 0xcdc00189610276 0x1fe43f8800f100e 0x20404683650cb6 0x1c000800500ca) (w 0x2c00483970016 0x1c4400040038376 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h48 h55 h56 h59 h61 h73 h79 h95 h111 h112 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4091,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1286 u73 73),(R Z2191 u59 59),Z3517⟩,⟨(R u79 Z344 79),(R (R Z1499 u95 95) u125 125),Z2364,Z3756⟩,⟨Z654,Z1779,Z2732,(R Z3895 u8 8)⟩,⟨Z949,(R Z1982 u55 55),(R (R Z3093 u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4111,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1341,(R u48 Z2228 48),Z3596⟩,⟨Z460,Z1546,(R (R u48 Z2460 48) u64 64),Z3791⟩,⟨Z720,(R u98 Z1827 98),Z2789,(R Z3915 u8 8)⟩,⟨(R u82 Z1011 82),(R u56 Z2017 56),(R (R Z3201 u61 61) u64 64),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1393 u95 95) u123 123),Z2269,Z3642⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u48 (R u32 Z793 32) 48),Z1880,(R (R Z2935 u59 59) u61 61),Z3937⟩,⟨Z1071,Z2086,Z3321,Z4037⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4159,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1441 u96 96),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z612,(R u98 Z1740 98),Z2647,Z3866⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z1918 34),Z2978,Z3956⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3439,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4097,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3525⟩,⟨(R Z400 u88 88),(R u32 Z1504 32),(R u63 (R u48 Z2385 48) 63),Z3761⟩,⟨Z664,Z1790,(R (R Z2747 u119 119) u125 125),(R (R Z3900 u8 8) u23 23)⟩,⟨Z953,Z1988,(R u128 Z3110 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1358,(R u48 Z2235 48),Z3615⟩,⟨(R (R Z509 u66 66) u73 73),(R u63 Z1566 63),Z2512,Z3803⟩,⟨(R u79 Z752 79),(R u98 Z1837 98),(R u56 Z2871 56),Z3921⟩,⟨(R (R Z1044 u22 22) u23 23),Z2041,(R u128 Z3217 128),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4143,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1401 32),Z2281,Z3661⟩,⟨(R u79 Z557 79),(R u98 (R u65 Z1695 65) 98),Z2597,Z3837⟩,⟨(R u79 Z808 79),Z1887,Z2948,Z3942⟩,⟨(R u82 Z1107 82),Z2096,Z3326,Z4042⟩⟩,⟨⟨⟨Z329,Z4166,Z329,Z329⟩,Z1464,(R u48 Z2332 48),Z3721⟩,⟨Z616,Z1751,(R Z2671 u20 20),Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2992,(R Z3981 u23 23)⟩,⟨Z1247,(R u98 Z2151 98),Z3456,Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R u82 Z1316 82),Z2211,Z3575⟩,⟨(R Z404 u88 88),(R u32 Z1516 32),(R u63 Z2396 63),Z3765⟩,⟨Z685,Z1795,(R (R Z2752 u119 119) u125 125),(R Z3905 u8 8)⟩,⟨Z963,(R Z2006 u111 111),(R Z3121 u123 123),Z4007⟩⟩,⟨⟨⟨Z175,Z4121,Z175,Z175⟩,(R Z1367 u59 59),(R u48 Z2242 48),Z3619⟩,⟨Z521,(R u32 Z1618 32),Z2538,Z3809⟩,⟨(R (R u79 Z772 79) u111 111),Z1850,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3926⟩,⟨Z1053,Z2064,(R u63 Z3246 63),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4149,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1413 32),(R Z2300 u61 61),Z3671⟩,⟨Z569,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨(R u82 Z1121 82),(R Z2115 u73 73),Z3333,Z4047⟩⟩,⟨⟨Z333,(R Z1473 u61 61),(R u48 Z2342 48),Z3733⟩,⟨Z637,Z1763,(R Z2699 u120 120),Z3879⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z2998,Z3985⟩,⟨Z1256,(R u98 Z2158 98),Z3491,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨(R u1 Z421 1),Z1534,(R u48 Z2453 48),Z3784⟩,⟨Z703,(R u34 Z1802 34),(R u56 Z2767 56),(R Z3910 u8 8)⟩,⟨(R u82 Z998 82),Z2011,Z3197,Z4013⟩⟩,⟨⟨⟨Z194,Z4126,Z194,Z194⟩,Z1381,Z2257,Z3635⟩,⟨(R u79 Z543 79),Z1659,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1867,Z2922,Z3930⟩,⟨Z1064,Z2076,Z3317,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,Z1429,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z597,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,Z2968,Z3951⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2122 34),Z3341,Z4052⟩⟩,⟨⟨(R u79 Z340 79),Z1490,Z2354,Z3739⟩,⟨(R u79 Z647 79),Z1769,(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨Z937,Z1958,Z3071,Z3992⟩,⟨Z1268,Z2166,Z3498,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4092,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1288,Z2192,Z3519⟩,⟨Z345,Z1500,Z2365,Z3758⟩,⟨(R u79 Z658 79),Z1780,Z2733,(R Z3896 u8 8)⟩,⟨Z950,(R Z1983 u55 55),(R (R Z3094 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1343,(R u48 Z2229 48),Z3602⟩,⟨Z471,(R Z1552 u96 96),Z2488,Z3799⟩,⟨Z722,(R u98 Z1828 98),(R Z2800 u120 120),(R Z3916 u8 8)⟩,⟨(R u82 Z1012 82),(R u56 (R u48 Z2019 48) 56),(R u128 Z3214 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1394,(R Z2274 u112 112),Z3644⟩,⟨Z548,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u48 (R u32 Z796 32) 48),Z1881,(R (R Z2938 u59 59) u61 61),Z3938⟩,⟨Z1072,Z2089,Z3323,Z4038⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,(R Z1446 u96 96),Z2329,Z3716⟩,⟨Z613,(R u98 Z1742 98),(R u56 Z2652 56),Z3868⟩,⟨(R u82 Z901 82),(R u34 Z1922 34),Z2989,Z3958⟩,⟨Z1235,(R u34 Z2134 34),Z3445,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4098,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1302 18),Z2198,Z3553⟩,⟨Z401,Z1507,(R u63 (R u48 Z2388 48) 63),Z3762⟩,⟨(R Z669 u73 73),Z1791,(R (R Z2748 u119 119) u125 125),(R Z3901 u8 8)⟩,⟨Z960,Z1991,Z3113,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1363 u59 59),(R u48 Z2236 48),Z3616⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 (R u24 Z1608 24) 32),Z2513,Z3805⟩,⟨(R u79 Z755 79),(R u98 Z1838 98),(R u56 (R u24 Z2872 24) 56),(R Z3922 u23 23)⟩,⟨(R (R Z1046 u22 22) u23 23),Z2044,(R u128 Z3218 128),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1404,Z2294,Z3665⟩,⟨Z558,(R u34 Z1719 34),Z2598,Z3840⟩,⟨Z814,Z1892,Z2958,(R Z3943 u23 23)⟩,⟨(R u82 Z1108 82),Z2102,Z3327,Z4043⟩⟩,⟨⟨⟨Z330,Z4167,Z330,Z330⟩,(R Z1469 u61 61),(R u48 Z2333 48),Z3722⟩,⟨Z618,Z1752,Z2681,Z3876⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2994,(R Z3982 u23 23)⟩,⟨Z1248,(R u98 Z2152 98),Z3458,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4102,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3577⟩,⟨(R Z405 u88 88),(R Z1525 u22 22),(R u63 Z2399 63),Z3767⟩,⟨Z694,Z1796,Z2753,(R Z3906 u8 8)⟩,⟨Z964,(R (R Z2008 u111 111) u119 119),Z3177,Z4008⟩⟩,⟨⟨⟨Z176,Z4122,Z176,Z176⟩,Z1369,Z2247,Z3620⟩,⟨Z522,(R u32 (R u24 Z1620 24) 32),Z2539,Z3810⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1852,Z2912,Z3927⟩,⟨Z1057,Z2065,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1423,(R Z2302 u61 61),Z3680⟩,⟨Z571,(R u98 Z1730 98),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,(R (R Z2964 u123 123) u125 125),Z3948⟩,⟨(R Z1126 u88 88),(R Z2116 u73 73),Z3335,Z4048⟩⟩,⟨⟨(R u79 Z334 79),Z1478,(R u48 Z2343 48),Z3735⟩,⟨(R Z639 u15 15),Z1764,Z2700,Z3880⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z3015,Z3986⟩,⟨Z1260,(R u98 Z2160 98),Z3493,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨(R u1 Z423 1),Z1535,(R (R u48 Z2456 48) u64 64),Z3786⟩,⟨Z713,(R u34 Z1810 34),(R Z2778 u22 22),(R Z3911 u8 8)⟩,⟨(R u82 Z999 82),(R u48 Z2013 48),(R (R Z3198 u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1389 u95 95) u123 123),Z2258,Z3637⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z777,Z1868,Z2932,Z3933⟩,⟨Z1065,Z2077,Z3318,(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z275,Z4155,Z275,Z275⟩,Z1430,(R Z2324 u111 111),Z3686⟩,⟨Z599,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),Z2969,Z3953⟩,⟨(R (R Z1178 u88 88) u119 119),(R u34 Z2125 34),Z3384,Z4053⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1495 u95 95) u125 125),Z2361,Z3741⟩,⟨(R u79 Z648 79),Z1770,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R (R Z938 u20 20) u23 23),Z1959,Z3085,Z3993⟩,⟨Z1274,Z2170,Z3500,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4093,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3521⟩,⟨(R u79 Z346 79),(R u32 Z1501 32),(R Z2377 u112 112),Z3759⟩,⟨(R u79 Z659 79),Z1781,Z2736,(R Z3898 u8 8)⟩,⟨Z951,(R Z1984 u55 55),(R (R Z3096 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1346,(R u48 Z2230 48),Z3613⟩,⟨(R Z483 u2 2),(R u63 (R u32 Z1557 32) 63),Z2499,Z3800⟩,⟨Z723,(R u98 Z1829 98),(R Z2802 u120 120),(R Z3917 u8 8)⟩,⟨Z1023,(R u56 (R u48 Z2025 48) 56),(R u128 Z3215 128),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4141,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1395 32),(R Z2275 u112 112),Z3649⟩,⟨(R u79 Z555 79),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u79 Z804 79),Z1882,Z2946,Z3939⟩,⟨Z1074,Z2091,Z3324,Z4039⟩⟩,⟨⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),Z4161,(R (R (R Z321 u8 8) u15 15) u23 23),(R (R (R Z321 u8 8) u15 15) u23 23)⟩,Z1447,(R u48 Z2330 48),Z3718⟩,⟨Z614,(R u98 (R Z1745 u66 66) 98),(R u56 Z2653 56),Z3873⟩,⟨(R u82 Z902 82),Z1929,Z2990,Z3959⟩,⟨Z1236,(R u98 Z2145 98),Z3446,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4099,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1303 18),Z2200,Z3559⟩,⟨(R Z402 u88 88),(R u32 Z1512 32),(R u63 (R u48 Z2390 48) 63),Z3763⟩,⟨Z671,Z1792,(R (R Z2750 u119 119) u125 125),(R Z3902 u8 8)⟩,⟨Z961,Z1997,(R u128 Z3115 128),Z4005⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R Z1364 u59 59),(R u48 Z2240 48),Z3617⟩,⟨Z512,(R u32 Z1612 32),Z2525,Z3806⟩,⟨(R u79 Z761 79),(R u98 Z1839 98),(R u56 (R u24 Z2875 24) 56),Z3923⟩,⟨Z1051,(R (R Z2058 u112 112) u120 120),Z3222,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4147,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1406 32),(R Z2297 u61 61),Z3668⟩,⟨(R Z562 u73 73),(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R (R Z829 u96 96) u112 112),Z1893,(R (R Z2959 u123 123) u125 125),Z3944⟩,⟨(R u82 Z1109 82),(R Z2112 u73 73),Z3328,Z4044⟩⟩,⟨⟨(R u79 Z331 79),(R Z1470 u61 61),Z2339,Z3724⟩,⟨Z625,Z1754,Z2682,Z3877⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z2995,Z3983⟩,⟨Z1251,(R u98 Z2154 98),Z3488,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨(R u1 Z415 1),Z1532,(R u48 Z2446 48),Z3773⟩,⟨Z695,Z1799,(R u56 Z2755 56),(R Z3907 u8 8)⟩,⟨Z966,(R (R Z2009 u111 111) u119 119),Z3194,Z4011⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4123,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1370,Z2252,Z3632⟩,⟨Z528,(R u32 (R u24 Z1623 24) 32),Z2541,Z3813⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1854,Z2920,Z3928⟩,⟨Z1058,Z2067,(R u128 (R u127 Z3291 127) 128),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1424,Z2309,Z3682⟩,⟨Z581,(R u98 Z1731 98),Z2623,Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,Z2965,Z3949⟩,⟨Z1167,Z2117,Z3337,Z4049⟩⟩,⟨⟨(R u79 Z335 79),Z1479,(R u48 Z2344 48),Z3737⟩,⟨(R Z640 u15 15),Z1766,Z2706,Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),Z3016,Z3990⟩,⟨Z1262,(R u98 Z2161 98),Z3495,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1331 82),Z2223,Z3594⟩,⟨(R u1 Z424 1),Z1536,(R (R u48 Z2458 48) u64 64),Z3787⟩,⟨Z716,(R u34 Z1813 34),Z2787,(R Z3912 u8 8)⟩,⟨(R u82 Z1000 82),(R u56 Z2014 56),(R (R Z3199 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1390 u95 95) u123 123),Z2259,Z3639⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u32 Z789 32),Z1874,(R (R Z2933 u59 59) u61 61),Z3934⟩,⟨Z1069,Z2080,Z3319,Z4034⟩⟩,⟨⟨⟨Z276,Z4156,Z276,Z276⟩,Z1436,(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z601,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z2972,Z3954⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2128 34),Z3385,Z4054⟩⟩,⟨⟨Z342,(R (R Z1496 u95 95) u125 125),Z2362,Z3745⟩,⟨Z652,Z1777,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R (R Z940 u20 20) u23 23),Z1962,Z3087,Z3994⟩,⟨(R Z1282 u73 73),Z2172,Z3505,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3524⟩,⟨Z397,(R u32 Z1503 32),(R Z2381 u112 112),Z3760⟩,⟨(R u79 Z660 79),Z1789,Z2745,(R Z3899 u8 8)⟩,⟨Z952,Z1985,(R u128 Z3108 128),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1349,Z2233,Z3614⟩,⟨Z498,(R u63 (R u32 Z1560 32) 63),Z2511,Z3801⟩,⟨(R u79 Z751 79),(R u98 Z1836 98),(R Z2805 u120 120),Z3918⟩,⟨Z1043,(R u56 (R u48 Z2028 48) 56),(R u128 Z3216 128),(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1400 32),Z2276,Z3651⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1694 65) 98),Z2594,Z3835⟩,⟨(R u79 Z805 79),Z1886,Z2947,Z3941⟩,⟨Z1075,Z2093,Z3325,Z4040⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4165,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1452,(R u48 Z2331 48),Z3719⟩,⟨Z615,Z1746,(R u56 Z2664 56),Z3874⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z2991,Z3960⟩,⟨Z1242,(R u98 Z2148 98),Z3449,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4100,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R u18 Z1306 18),Z2205,Z3572⟩,⟨(R Z403 u88 88),(R u32 Z1513 32),(R u63 Z2394 63),Z3764⟩,⟨Z674,Z1794,(R Z2751 u125 125),(R Z3904 u8 8)⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),Z3117,Z4006⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,(R Z1366 u59 59),(R u48 Z2241 48),Z3618⟩,⟨Z516,(R u32 (R u24 Z1617 24) 32),Z2537,Z3808⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1841 98),(R u56 (R u24 Z2878 24) 56),Z3924⟩,⟨Z1052,(R (R Z2063 u112 112) u120 120),(R Z3228 u125 125),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4148,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1407 32),(R Z2299 u61 61),Z3670⟩,⟨Z565,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z830,Z1894,(R (R Z2960 u123 123) u125 125),Z3945⟩,⟨(R u82 Z1120 82),(R Z2114 u73 73),Z3331,Z4045⟩⟩,⟨⟨Z332,(R Z1471 u61 61),(R u48 Z2341 48),Z3726⟩,⟨Z628,Z1756,(R Z2696 u120 120),Z3878⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z2997,Z3984⟩,⟨Z1254,(R u98 Z2157 98),Z3489,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1323 82),(R Z2220 u123 123),Z3589⟩,⟨(R u1 Z420 1),Z1533,(R u48 Z2448 48),Z3774⟩,⟨Z702,(R u34 Z1801 34),(R u56 Z2756 56),(R Z3908 u8 8)⟩,⟨Z967,(R (R Z2010 u111 111) u119 119),Z3196,Z4012⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4125,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1375,Z2253,Z3633⟩,⟨Z532,(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1866,Z2921,Z3929⟩,⟨Z1063,Z2070,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1428,Z2320,Z3683⟩,⟨Z588,(R u98 Z1732 98),Z2636,Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),Z1903,Z2966,Z3950⟩,⟨(R (R Z1176 u88 88) u95 95),(R u34 Z2119 34),Z3339,Z4051⟩⟩,⟨⟨Z336,Z1481,(R u48 Z2345 48),Z3738⟩,⟨(R u79 Z646 79),Z1768,Z2719,Z3882⟩,⟨Z917,Z1955,Z3017,Z3991⟩,⟨Z1265,(R u98 Z2163 98),Z3496,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4109,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1332 82),(R u48 Z2224 48),Z3595⟩,⟨(R u1 Z426 1),Z1545,(R (R u48 Z2459 48) u64 64),Z3789⟩,⟨Z719,(R u98 Z1826 98),Z2788,(R Z3913 u8 8)⟩,⟨(R u82 Z1010 82),(R u48 Z2016 48),(R (R Z3200 u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1392 u95 95) u123 123),Z2265,Z3641⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u48 Z790 48),Z1877,(R (R Z2934 u59 59) u61 61),Z3935⟩,⟨Z1070,Z2083,Z3320,Z4036⟩⟩,⟨⟨⟨Z281,Z4157,Z281,Z281⟩,Z1440,(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z610,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3863⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2977,Z3955⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2131 34),Z3417,Z4055⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1497 u95 95) u125 125),Z2363,Z3749⟩,⟨Z653,Z1778,(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z948,(R Z1979 u55 55),(R (R Z3092 u59 59) u64 64),Z3995⟩,⟨(R Z1285 u73 73),Z2179,Z3506,Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
