import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2456432 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859250413626) (lf 90119) (lf 90119)) (lf 12550774955) (lf 132505178595529) (lf 1990771)) (node (lf 5301723143) (lf 7852171315) (lf 119311441649815) (lf 1056865)) (node (lf 5838659591) (lf 4094124077) (lf 6510321749) (lf 3211591)) (node (lf 8117414157133615890572) (lf 113813212455051) (lf 1908841) (lf 3252619))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 1728595) (lf 2007157)) (node (lf 114908697059465) (lf 31339772698647) (lf 66526426882073) (lf 3383707)) (node (lf 48929945346069) (lf 56630151012359) (lf 6510338135) (lf 3424599)) (node (lf 53328528744465) (lf 7315628109) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 1812062219) (lf 131956025983066) (lf 1812062219) (lf 1812062219)) (lf 11812520078) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 3422773267) (lf 66524279136297) (lf 136904298930389) (lf 3162407)) (node (lf 7969822186296669536392) (lf 1035945575462789254) (lf 106390194929471084095471648) (lf 3440993)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 1062978719843958954) (lf 102264782405656))) (node (node (lf 86321394720907) (lf 63225878470707) (lf 16443449557) (lf 1990843)) (node (lf 99516339626131) (lf 1531963) (lf 12765570287955624935450) (lf 3506487)) (node (lf 120407060603019) (lf 14564270217) (lf 16242229475) (lf 3457387)) (node (lf 11879653543) (lf 62127843434573) (lf 130307833036972) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 12550758539) (lf 132505178595473) (lf 63228563054643)) (node (lf 9731956871) (lf 12416622771) (lf 118761685926038) (lf 3162371)) (node (lf 118207768879251) (lf 103916399599773) (lf 6510321693) (lf 3359055)) (node (lf 1288047087359016974) (lf 120410416439435) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 63228026216531) (lf 8121131093)) (node (lf 114910844559501) (lf 1396146124410372118) (lf 53332287234073) (lf 3359007)) (node (lf 101715631349911) (lf 12027736550504451858438) (lf 6376087631) (lf 3211609)) (node (lf 123705863905425) (lf 13758980237) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 1369121227708629008) (lf 981902380739747986) (lf 136905641238745)) (node (lf 12013707411) (lf 101717107974297) (lf 123709622395033) (lf 3162411)) (node (lf 3959660571) (lf 7047028807) (lf 123709823844560) (lf 3228003)) (node (lf 100616656707719) (lf 114912858300615) (lf 62129722712109) (lf 119856968712216))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 16443416725) (lf 133056612221114)) (node (lf 117110136348821) (lf 1414163272303001642) (lf 14832853195) (lf 3391803)) (node (lf 981886983818403986) (lf 50033081294923) (lf 1612345848116297798) (lf 3309933)) (node (lf 12416589993) (lf 53331750412305) (lf 13577380161132188991536) (lf 1490998)))) (node (node (node (node (lf 2617368583) (lf 1753174) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 132506252353737) (lf 1666395090623021106)) (node (lf 13892706439) (lf 12685090997) (lf 1777753) (lf 3260675)) (node (lf 118209782145171) (lf 1745097) (lf 123709890977949) (lf 3490127)) (node (lf 1288081172219478030) (lf 1053955576194228362) (lf 136905372803303) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 119861129461846) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488486540) (lf 12470404365078758055954) (lf 136905641320629)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 136903762043093) (lf 3490079)) (node (lf 119307817394325) (lf 127008023060679) (lf 778319) (lf 3473755)) (node (lf 123156108083344) (lf 15906611405) (lf 1630362445917274154) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 131956831289446) (lf 13624254603) (lf 13624254603)) (lf 16174686377) (lf 1744981) (lf 136905574121688)) (node (lf 14161207443) (lf 136901614297241) (lf 9150562459341049888920) (lf 3211569)) (node (lf 6107127827) (lf 14027399367) (lf 1013430876934635680) (lf 3457383)) (node (lf 15503515783) (lf 114363102478534) (lf 7584194605) (lf 100066027552796))) (node (node (lf 774704907479523466) (lf 133602810945683) (lf 48934106587159) (lf 7852499005)) (node (lf 1677910035) (lf 12685107379) (lf 1810525) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 50033081278475) (lf 128108608643271) (lf 3482023)) (node (lf 15637881001) (lf 62128917192777) (lf 132507057856689) (lf 123157516910646)))) (node (node (node (node (lf 4765048839) (lf 1917034) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 8855446076609906966728) (lf 16309313747)) (node (lf 44532435656719) (lf 16443220149) (lf 66526963769431) (lf 3449251)) (node (lf 963870386017198226) (lf 47834058006599) (lf 123709890863261) (lf 3293523)) (node (lf 6509830173) (lf 6241755211) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 133055269191766) (lf 756688309946753158) (lf 756688309946753158)) (lf 11476983951) (lf 118211795902611) (lf 136355885252788)) (node (lf 7674638256168252833928) (lf 101167352037526) (lf 123709622509721) (lf 3227941)) (node (lf 119309428072601) (lf 127007486173319) (lf 53332555735073) (lf 3342685)) (node (lf 1482925) (lf 1695823) (lf 15906726059) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 1080961228892078224) (lf 14832804051) (lf 136904768684216)) (node (lf 7748434236364146507923) (lf 1116994424628740264) (lf 51133398278171) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 14564335817) (lf 194621209362531) (lf 3342697)) (node (lf 7046766631) (lf 114363102445710) (lf 132507057873069) (lf 117658213859356))) (node (node (lf 1171471) (lf 837769598330101906) (lf 12617996333166656798742) (lf 1711438234393477180)) (node (lf 47832447000599) (lf 12550758555) (lf 53332555816989) (lf 3260741)) (node (lf 8117288054694580748428) (lf 12175328513094859710474) (lf 1044962122311188646) (lf 3473779)) (node (lf 58827831877675) (lf 123709085573325) (lf 132506990739632) (lf 136351656640566))))) (node (node (node (node (node (lf 141838208024582) (lf 123157785346106) (lf 141838208024582) (lf 141838208024582)) (lf 11611234443) (lf 114912858284177) (lf 64329148555347)) (node (lf 9961593089371192508422) (lf 4094107701) (lf 118211661586583) (lf 8658034801)) (node (lf 5838921751) (lf 4094124061) (lf 53332555767837) (lf 3342663)) (node (lf 2214813719) (lf 120410282221707) (lf 66528037642343) (lf 3375481))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 50033618231379) (lf 8121131123)) (node (lf 97317584773263) (lf 1396146674501828646) (lf 66526963769429) (lf 3244303)) (node (lf 48930482233367) (lf 56630687883271) (lf 6510338127) (lf 3473751)) (node (lf 88521223381137) (lf 14027432139) (lf 1080992019110232232) (lf 3539327))) (node (node (node (lf 5033287691) (lf 136354072559706) (lf 5033287691) (lf 5033287691)) (lf 11409866894) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 5570256915) (lf 66524279136281) (lf 123709622493337) (lf 3211559)) (node (lf 7969822190145161576584) (lf 1646665) (lf 106390194929471083827036192) (lf 3490145)) (node (lf 1324114368224616454) (lf 12322848423588720623630) (lf 1941613) (lf 1245208))) (node (node (lf 95117487743115) (lf 63225610002451) (lf 14564368533) (lf 1925339)) (node (lf 117108525670547) (lf 33539064487963) (lf 12765570287405265141786) (lf 3522871)) (node (lf 120409073868947) (lf 15638012041) (lf 16242262243) (lf 3506539)) (node (lf 12416524455) (lf 53331750412361) (lf 131957301805228) (lf 133051376877596)))) (node (node (node (node (lf 9799024774) (lf 133053390143546) (lf 9799024774) (lf 9799024774)) (lf 15772115115) (lf 132506252353741) (lf 1666395641519816786)) (node (lf 113809185431687) (lf 12685058227) (lf 972895731106496662) (lf 3187075)) (node (lf 100615582834823) (lf 103916332548268) (lf 105180088500219139439820828) (lf 3408207)) (node (lf 1288081172622163990) (lf 129206509461643) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 50033618214931) (lf 8121131061)) (node (lf 114910844559497) (lf 101717107957927) (lf 66526963769369) (lf 3408159)) (node (lf 101715094462601) (lf 118211393167559) (lf 778331) (lf 3359067)) (node (lf 88521156264080) (lf 14832771277) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 9597722763) (lf 133055940280416) (lf 9597722763) (lf 9597722763)) (lf 11879686289) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 14161191059) (lf 136901614297269) (lf 136904298930329) (lf 3244331)) (node (lf 6107144219) (lf 5973352521) (lf 123709823844512) (lf 3309923)) (node (lf 127005875314855) (lf 114912858300559) (lf 7315742797) (lf 123155503644696))) (node (node (lf 112710479126669) (lf 100617462112403) (lf 9003002018649834406036) (lf 8657805373)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 14698569931) (lf 3506491)) (node (lf 981886983818403978) (lf 58829174317131) (lf 1612345848116297766) (lf 3285391)) (node (lf 11879653513) (lf 62127843434513) (lf 13577380161132188794928) (lf 113261912113206)))) (node (node (node (node (lf 4764852231) (lf 1785946) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 123709085524113) (lf 16443662547)) (node (lf 927820697673220230) (lf 12416622741) (lf 53332287348821) (lf 3293443)) (node (lf 118209782145159) (lf 1745101) (lf 121510733455517) (lf 3244369)) (node (lf 1318945) (lf 1053962173263995018) (lf 132506789404873) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 11879669927) (lf 12470512451469814947858) (lf 136905641074869)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 119311441764505) (lf 3522847)) (node (lf 101715094446217) (lf 118210990497927) (lf 1843297) (lf 3490139)) (node (lf 160532187676712) (lf 14832738445) (lf 1630361895557480490) (lf 123154966773776))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 16174686353) (lf 6241820755) (lf 136905574121656)) (node (lf 12013756563) (lf 136901614280857) (lf 9150593986187708924056) (lf 3244337)) (node (lf 3959644171) (lf 14564270279) (lf 1859683) (lf 3506535)) (node (lf 127005875298439) (lf 936862535504150670) (lf 7315497005) (lf 102265050841116))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 47834326425623) (lf 1711438234930479196)) (node (lf 1677910023) (lf 12685107371) (lf 53332555817045) (lf 3178821)) (node (lf 121506572181645) (lf 58829174300683) (lf 128108608413863) (lf 3506545)) (node (lf 15637749897) (lf 53331750363153) (lf 132507057660081) (lf 126456051843126)))) (node (node (node (node (lf 9597689991) (lf 1966192) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 8265082710607389065360) (lf 16309313715)) (node (lf 44533509398543) (lf 16443154581) (lf 53332287348761) (lf 3482023)) (node (lf 963870386017198214) (lf 56630687899719) (lf 1008927827197329612) (lf 3342675)) (node (lf 2214797329) (lf 7315497035) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 123159932829786) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768433111182) (lf 133605361361107) (lf 2039929)) (node (lf 1204243) (lf 100617260679318) (lf 136903762043081) (lf 3260709)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 53332287299617) (lf 3318163)) (node (lf 12081004712) (lf 44535523139599) (lf 130307900137643) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 133057014022256) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 16443416787) (lf 1121530463204868280)) (node (lf 86321931657363) (lf 1116994424628740248) (lf 51133398212635) (lf 3359031)) (node (lf 102814874558611) (lf 15638077641) (lf 194621209395299) (lf 3359083)) (node (lf 3825606697) (lf 113813011087502) (lf 132507057627309) (lf 119857237147676))) (node (node (lf 1140973579) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 25636634718)) (node (lf 3691175955) (lf 846779546229620890) (lf 6241869909) (lf 3293509)) (node (lf 8117414157133615939732) (lf 12175328519691929477130) (lf 1044962122311188646) (lf 3506547)) (node (lf 58827831861259) (lf 132505178595533) (lf 1085497268139327664) (lf 1523770))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 15772000427) (lf 132506252353743) (lf 64329148555315)) (node (lf 9731956875) (lf 7852204085) (lf 118761685926086) (lf 8658034785)) (node (lf 47832446984199) (lf 4094009373) (lf 6510321741) (lf 3162443)) (node (lf 2214780943) (lf 129206375243915) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 11208417415) (lf 123159127523406) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 63227757764691) (lf 7852679253)) (node (lf 97316510998665) (lf 1396146674501828630) (lf 53332287332377) (lf 3244315)) (node (lf 48932092846103) (lf 12027664488512367419398) (lf 794719) (lf 3490135)) (node (lf 123705863938201) (lf 14832738507) (lf 1117020816129196200) (lf 83572547584016))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 133605361344659) (lf 13872528070710125068344)) (node (lf 10134659219) (lf 11511025036863824265240) (lf 136903762026649) (lf 3309863)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 123709890961617) (lf 3514795)) (node (lf 12282306727) (lf 12322848423588720590862) (lf 7584194667) (lf 113259898847256))) (node (node (lf 112709673787531) (lf 11289668611578937106450) (lf 16443482325) (lf 1925307)) (node (lf 99516339658901) (lf 33539064422427) (lf 121510733439179) (lf 3211577)) (node (lf 120409073868939) (lf 8560262142083443769480) (lf 1892455) (lf 3539307)) (node (lf 11342766217) (lf 62127843434569) (lf 1974385) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 15771984011) (lf 123709085556881) (lf 1666395641519816754)) (node (lf 13892722831) (lf 12148170901) (lf 118761685827734) (lf 3195139)) (node (lf 118207768879239) (lf 178126521466952) (lf 123709890978005) (lf 3440975)) (node (lf 1288081172622163982) (lf 129207314768011) (lf 13282196222757367775272) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 133054732320846) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 63227757748243) (lf 13724918087124272185396)) (node (lf 114910844690577) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3440927)) (node (lf 119307280507017) (lf 127007486189767) (lf 6376054863) (lf 3391835)) (node (lf 123156108116120) (lf 15906513101) (lf 1630362445917470794) (lf 1179664))) (node (node (node (lf 10403029131) (lf 136354475212896) (lf 10403029131) (lf 10403029131)) (lf 16174686381) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 10403111059) (lf 101717107875993) (lf 136903761928345) (lf 3309867)) (node (lf 50031738724379) (lf 7047094345) (lf 123709823778976) (lf 3342691)) (node (lf 12282290311) (lf 114912858267791) (lf 7315742765) (lf 128653061865496))) (node (node (lf 112711552868493) (lf 133602945179827) (lf 1761367) (lf 7852630109)) (node (lf 954862087519273109) (lf 1414163272302936090) (lf 14698504347) (lf 3522875)) (node (lf 981886983751221386) (lf 58829979623499) (lf 1612345848116068390) (lf 3375473)) (node (lf 15637815465) (lf 62128917192781) (lf 13577380161131920359472) (lf 117659958689846)))) (node (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 132505178546321) (lf 134706483716307)) (node (lf 1187857) (lf 16443187381) (lf 66526426882133) (lf 3326211)) (node (lf 819738705199775878) (lf 14228750536) (lf 121510733389981) (lf 3162451)) (node (lf 2214830105) (lf 1053962173398212746) (lf 132506789404841) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 11879669903) (lf 120410953392339) (lf 136355885498580)) (node (lf 7674638256168252850316) (lf 101167352135846) (lf 123709622509769) (lf 3178789)) (node (lf 119307280490633) (lf 127008023109831) (lf 53332555800657) (lf 3539291)) (node (lf 1417385) (lf 15906480269) (lf 15906726115) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 6241853525) (lf 136905573990584)) (node (lf 14161240211) (lf 136901614182553) (lf 1794139) (lf 3162419)) (node (lf 6107127819) (lf 15638012103) (lf 63229100089443) (lf 3178857)) (node (lf 1035927981128999046) (lf 936862535504150670) (lf 13429734148749316948012) (lf 1277980))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 12617996333166656897094) (lf 1711438234930479164)) (node (lf 3691192343) (lf 12550824107) (lf 53332555817037) (lf 3195205)) (node (lf 121508719730837) (lf 58829979607051) (lf 127558852821190) (lf 3391859)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 132506789224625) (lf 128655075131446)))) (node (node (node (node (lf 13355786375) (lf 1982578) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 8855378520966094717072) (lf 16309182643)) (node (lf 44533509529617) (lf 9002857885867424759956) (lf 66526426882121) (lf 3514795)) (node (lf 963870385950048390) (lf 56630687948871) (lf 995415378645057692) (lf 3359063)) (node (lf 6509830169) (lf 6241787981) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 126458467762266) (lf 900812294652502150) (lf 900812294652502150)) (lf 11812552870) (lf 133604958691475) (lf 66528306077785)) (node (lf 1812127763) (lf 1515577) (lf 119311441666201) (lf 3309861)) (node (lf 7969714099905612644488) (lf 963883583378350214) (lf 106390194929471084095537232) (lf 3375457)) (node (lf 1368103) (lf 44535523106831) (lf 15772442795) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 14295916693) (lf 1990891)) (node (lf 99516071190675) (lf 1116994424628641944) (lf 12765570287955625001034) (lf 3408183)) (node (lf 120407060603027) (lf 14027399305) (lf 133606435250403) (lf 3391851)) (node (lf 7046832169) (lf 1712209) (lf 131957302051020) (lf 123155772080156))) (node (node (lf 5301739535) (lf 1089973376486105234) (lf 119311441748167) (lf 1056889)) (node (lf 5838659603) (lf 1548349) (lf 6241869901) (lf 3342661)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 127558852591782) (lf 3539315)) (node (lf 1342104577746755594) (lf 114912858316945) (lf 132506990543024) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 123709085573265) (lf 64329148424243)) (node (lf 113809185431691) (lf 7852236853) (lf 972895731106496662) (lf 8657969249)) (node (lf 100615582834835) (lf 103916399665309) (lf 53332555702301) (lf 3342667)) (node (lf 1812127759) (lf 129207314800843) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 63228026200147) (lf 7852679221)) (node (lf 114908697043081) (lf 1396146674501730326) (lf 66526963769417) (lf 3522845)) (node (lf 84122774184073) (lf 12027736546106405347334) (lf 6376087639) (lf 3539287)) (node (lf 123705863938193) (lf 15906480331) (lf 1117024664621220008) (lf 85771570872336))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 62125695672337) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (lf 10403094675) (lf 11511308765289616048152) (lf 136904298930377) (lf 3326247)) (node (lf 1269787) (lf 5973286983) (lf 123709890896033) (lf 3539297)) (node (lf 15503532199) (lf 12322848423038629232654) (lf 62129722712141) (lf 117657945423896))) (node (node (lf 112710479093899) (lf 11289920815357093109778) (lf 14832803989) (lf 1794235)) (node (lf 117108525703317) (lf 32439015923739) (lf 121510733439131) (lf 3277113)) (node (lf 981870491076804746) (lf 1663051) (lf 57731273482279) (lf 3244397)) (node (lf 15637749927) (lf 62128917192783) (lf 13577380161132188991568) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 1687630) (lf 1543626759) (lf 1543626759)) (lf 1053944578930204810) (lf 132505178579089) (lf 1666395641519685682)) (node (lf 13892706443) (lf 16443154611) (lf 118211594469526) (lf 3227907)) (node (lf 118209782161559) (lf 1679561) (lf 123709890977997) (lf 3457359)) (node (lf 1288081172622131214) (lf 981897982156300426) (lf 13282196226605859799080) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 136353267253326) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 63228026183699) (lf 136905641320661)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 123709622509781) (lf 3473695)) (node (lf 101715631349909) (lf 113812943986823) (lf 778327) (lf 3440987)) (node (lf 123156108116112) (lf 14027432077) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 11879653521) (lf 1089990970954113170) (lf 136904835801273)) (node (lf 12013723795) (lf 136901614297257) (lf 9150593986187843240136) (lf 3326251)) (node (lf 3959644179) (lf 7047159881) (lf 123709555343520) (lf 3424615)) (node (lf 15503646887) (lf 113813078204559) (lf 7584194637) (lf 136349643374616))) (node (node (lf 112711552966797) (lf 102816485367955) (lf 48934106587207) (lf 7852630077)) (node (lf 1237015) (lf 1414162721943142426) (lf 990912328639266970) (lf 3350935)) (node (lf 1286173) (lf 58829979639883) (lf 1612345298024710182) (lf 3457393)) (node (lf 12416524425) (lf 53331750395921) (lf 132507057856721) (lf 119858981978166)))) (node (node (node (node (lf 4764917767) (lf 1884262) (lf 4764917767) (lf 4764917767)) (lf 7315234859) (lf 132506252353681) (lf 134706483585203)) (node (lf 26940249612303) (lf 12685058197) (lf 53332287348809) (lf 3350935)) (node (lf 963853893275631750) (lf 1630279) (lf 123709890928797) (lf 3277139)) (node (lf 2214830097) (lf 5436448843) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 128657222615126) (lf 110512261177481) (lf 110512261177481)) (lf 11879637135) (lf 133605092925651) (lf 134706416484532)) (node (lf 7674638256168252850312) (lf 101167352135830) (lf 136904298930391) (lf 3195173)) (node (lf 119309428007061) (lf 118211393151111) (lf 53332555800609) (lf 3244381)) (node (lf 1482921) (lf 8707854109071898132620) (lf 15906726091) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 14564368595) (lf 1121530463204868280)) (node (lf 14161436819) (lf 833265998702641304) (lf 51133398278219) (lf 3277107)) (node (lf 6107389979) (lf 13490512009) (lf 194620672491619) (lf 3309929)) (node (lf 3825541159) (lf 114363102478478) (lf 132507057873101) (lf 113260167282716))) (node (node (lf 918828892453732493) (lf 133602945163411) (lf 12617996333166656897046) (lf 1711438234930348092)) (node (lf 5838675991) (lf 12550824091) (lf 6510321755) (lf 3227973)) (node (lf 6936696433977169445004) (lf 12175256455500821782538) (lf 127558852821158) (lf 3424627)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 132506990739664) (lf 131953610063926)))) (node (node (node (node (lf 10134610055) (lf 2031736) (lf 10134610055) (lf 10134610055)) (lf 12684992683) (lf 8855446076609772716176) (lf 1099011914909499570)) (node (lf 88520417992841) (lf 1499191) (lf 48934106505241) (lf 3547567)) (node (lf 1253401) (lf 47834057990151) (lf 6510338139) (lf 3408215)) (node (lf 6509830161) (lf 7315529805) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 11812552846) (lf 133605361377491) (lf 66528305946681)) (node (lf 5570224147) (lf 66524279136309) (lf 136903762043033) (lf 3326245)) (node (lf 7969822190145161576596) (lf 1035941177416278150) (lf 106390194929471084095537184) (lf 3408225)) (node (lf 56628540153895) (lf 43435743043599) (lf 15772246187) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 136355683172466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 14832836821) (lf 1990875)) (node (lf 117108257235091) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3424567)) (node (lf 102814874558603) (lf 15638143177) (lf 15705358563) (lf 3441003)) (node (lf 7046897705) (lf 53331750412365) (lf 131957302050988) (lf 126454307012636))) (node (node (lf 5301723147) (lf 1482805) (lf 119311441748119) (lf 1056881)) (node (lf 3691175943) (lf 4094124085) (lf 6241869853) (lf 3162439)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 127008761233574) (lf 3309941)) (node (lf 1342130966025822218) (lf 123709085573321) (lf 132506722107568) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21861f385230781 0xf5a431c3590629 0x1aa2432c3db06a2 0x160c42646a98f32) (w 0x55c0c54867908a 0x21ae1fe83d690d3 0x1e1c3c2486d811a 0x21be0ab88028f0b)) (q (w 0xc52438c55d0ae9 0x1e1c3a04873897a 0x21de2c1864090eb 0x19ea43cc6a90e79) (w 0x1e0a350c6a10f2e 0x1e6439e487b8f32 0x21fe3cc879690fb 0x150c440c67b0e7a))) (q (q (w 0x1bec39d86bc9107 0x1d42442c30d0366 0x221e2b787518d36 0x19ec43fc87f0f05) (w 0x1b6a445c8771113 0x79c2d346db90f6 0x223600f83d890f7 0xf64447c3a310c5)) (q (w 0xc541c0800a9123 0x1db2449c32b066e 0x225e3cb88958f32 0x22661fe84030629) (w 0x1aca3c4c69d0f11 0x82c121489b8d3e 0x227e0e682b8913b 0x1e8a450c7a10cf5)))) (q (q (q (w 0x1acc451c67b0d3e 0x229607782b68d67 0x632453c10d0919 0x22441ed48a982ae) (w 0x20c419a883c9123 0x22b620383d89157 0x169236ac78b0da9 0x18e2457c3550ae6)) (q (w 0xbfc33a4639852a 0x17e2458c67d0c56 0x1232459c5ff075a 0x63a45ac35106b2) (w 0x9e245bc19d01ea 0x69440a48b98512 0x22f62c885f89177 0x1bda45fc457111d))) (q (q (w 0xc3439b86f78f02 0x73c2bb47378a16 0x1fa440b85911183 0x1962461c81f1036) (w 0x132c32c48c5897e 0x2326202854e918f 0x1d0a465c2cd0275 0x1dc438748cd8e8a)) (q (w 0x2346208854e919f 0x1b7a388c7450e21 0x21e42a046998d32 0x5740b0800a8dbf) (w 0x1cae3cc872a91a7 0x1a7437548d58e7a 0x1ba63c986e891af 0x235c39948d98d56))))) (q (q (q (q (w 0x56c0af800a91af 0x2376395878e91b7 0x19ea46fc33507a1 0x228c371479d8f3a) (w 0x23861c4880e9147 0x5a2439c4b310e5 0xc520b4c16b0012 0x238e407816b87f2)) (q (w 0x1912472c52f1021 0x1a7437047898f12 0x239e3c387208dc3 0x23ae23c88e98d5a) (w 0x1e0c38ec7990e39 0x23be34c86ac91db 0x1c323c4c7890e49 0x73c15d48f191ce))) (q (q (w 0x1fb424c87f891e7 0x1c7439e47f98fe2 0x23de3c9879091eb 0x195234ec69d0d61) (w 0x1e3435b46b1897e 0xc3247cc1b30dca 0x1a5c35f48fb8de6 0x110424446978366)) (q (w 0xbac37486dc8d7f 0x1e6438448fd8552 0x1e4c39648ff8e7a 0x137c481c71f1203) (w 0x6264778188920b 0x15ba483c67d103d 0x233c35746098c12 0x242e08481409213)))) (q (q (q (w 0xa5c233817501d5 0xf441d2831482eb 0x23ac0c7490d8a9a 0x24361fc890c921f) (w 0x90a488c1cf0af9 0xd0402e8913839e 0x245604783d907ae 0x245e40984291039)) (q (w 0x245a48cc6670cc2 0x15b248dc6630cba 0x1554423491d8b06 0x2486104823e923f) (w 0x10e42444923811e 0x1692493c4b3124b 0x24a62fe85f906b6 0x63a3d0c7450f41))) (q (q (w 0xd7c2ff492b8d66 0x1a6c3b7492d86b2 0x1f7427f883a8d37 0x178e1d685e28edf) (w 0x24be1888313083d 0x1d6e3c187990eb5 0xb6e16e81b705b5 0xe4a16ec7870eed)) (q (w 0x1dde1ec83db0746 0x1e660278055015d 0xaa498c33707b1 0x7c41b24933866e) (w 0x24de1ee83d8926b 0x1dd249cc78b0d11 0x96c15947758f26 0x1a2c34480029277)))))) (q (q (q (q (q (w 0x1a2e1a883408d13 0xf5a49ec6230c1d 0x83a345c3db0d16 0x90c120893f843a) (w 0x250e1be83da9283 0x2a4a2c4010629 0x252600f8947819a 0x19da34fc69f0dd9)) (q (w 0x225438446ed8c46 0x3d40c482a48e13 0x42424341898586 0x16041b2489590e6) (w 0x62613081889297 0x8fa3b0c7710ec1 0x8fa4a6c2230452 0x8fa4a7c21f044a))) (q (q (w 0x984175495183c2 0x1d763c9875c92a7 0x1c56379878b0e29 0x1c124aac5810ad1) (w 0x10142a447058f16 0x25662e2867892af 0xc524adc2c3103d 0x123c244832b095e)) (q (w 0xdf4005844112bb 0x257e29588130712 0x258629583891025 0x204a4b1c1110016) (w 0x258c4af49658a56 0xd4c19f495f91ca 0x203a4b1c48f0912 0x257e4af89678a62)))) (q (q (q (w 0x25a625a832b0919 0x11642a483c90919 0x25a44ae831508ae 0x14944af881492d7) (w 0x223c01083d892bf 0xa4246848f08ae 0x203c4af802511ca 0x17142f5488f8a62)) (q (w 0x1d3e3c3874e92bf 0x238a3c3c33507b5 0x15224b6c80f07fe 0xcac23e83150a1e) (w 0x25be4b683d1086a 0xc524b8c80f086a 0x143c18a49738656 0x14c19584ef12eb))) (q (q (w 0x15224bbc3d707a2 0x6aa4bcc4af0a1a 0x234c2a683d7011a 0x257425c850f09de) (w 0x25dc00581110912 0x6ac2a5497792f2 0x143408784ef11a6 0x101c4b6895d095e)) (q (w 0x204c4b8897707f2 0x203c292852b102a 0x239444781cd0a62 0x25c618187d4911f) (w 0x9413088fd11a6 0x25743fd881d01de 0x13bc333865f028e 0x1fa447281bd0a1a))))) (q (q (q (q (w 0xee44b68965111e 0xa424748fd87f2 0x117c18a4977804a 0xeac45a848912f7) (w 0x25fe292881492fb 0x25cc1e848fd91fa 0x25ce4bc84ef0a1e 0xedc33188b30bbd)) (q (w 0xc54469850f00e2 0x14ac409897912e6 0xf44047808d0656 0x6d40f081e707ae) (w 0x237c4bf888f03aa 0xf4a038c8e511fa 0x23f403880210052 0x25a4407407192ce))) (q (q (w 0x22ce19583d0911f 0x203a47ec80f12da 0x1c4472853112de 0x10d44b2496f92ca) (w 0x25fc03888e512de 0xdf44bc831480e3 0x149429588151026 0x1c447283c90656)) (q (w 0xdf418a496f92ce 0x14c440a880f095e 0x239422084850a4a 0x2c4b2896f00e2) (w 0x25e6038805712e7 0x110424284b512fd 0x23944bc852b1026 0x1c402b800b12de)))) (q (q (q (w 0x203c4b683d892f3 0x25bc2928531102a 0x25cc4bcc31112f2 0x148c470881292e7) (w 0x6e412c48e18a3e 0x1c44b089729303 0x10d4257848492c3 0x14a44098383062a)) (q (w 0x20544bc896f11ca 0x2386038897311c2 0x23864708961101d 0x25dc45fc8bf0919) (w 0x944b7807111ca 0x844b783d911c2 0x1692038c96711c2 0x23862fb85fd03da))) (q (q (w 0x258625784b50629 0x24ca4b7c337091d 0xc54005848d06c2 0xe2421a84411126) (w 0x25744bf436186fa 0x203c1be807106c2 0x131c18a43618a62 0x25941b088e49127)) (q (w 0x23944b0848686c3 0xdf41b083cf09ca 0x96c15d493392ca 0x15244b088e492e7) (w 0xf2c4b2837d1266 0xb7a1b0c97f06c2 0xd844b343cb836a 0x24ce298896c86c3))))))) (q (q (q (q (q (q (w 0xf4440749798a92 0x10d449983610a62 0x25944bf88e5091e 0x260e22c83149267) (w 0x194432c82950c6d 0x2394298888e930b 0x20740c487e8911f 0x207c0ca865f0576)) (q (w 0x1fec25c84b70f86 0x3540b180d30912 0x234c00588e50faa 0xf5c03c802300a6) (w 0x204c499836100e2 0x14344ba4189828e 0x6260c4896692eb 0x1434287888f0629))) (q (q (w 0x11f4472488f9026 0x62444784ef0a92 0x14ac49983611026 0xd8625086448313) (w 0x25b41fc843512b9 0x14ac2988813101e 0x6264bf818911ca 0xcac24284e511f9)) (q (w 0x258428683150772 0x2062447c97f0a1e 0x259a47ec8170aaa 0xdf41e9488f911e) (w 0x12d4257896111c6 0x3340058027090a 0x1212471c80f1292 0xdf44b085490792)))) (q (q (q (w 0x14c440788e309de 0xf26447897f0312 0x13bc02e80570485 0x238e1e4888f00e2) (w 0x238c02c80530485 0x25fa038c0710792 0x62423f888f12f2 0x168a038c071086a)) (q (w 0x626328865503e2 0x16c2038c07112c9 0x1c447243c98ec2 0x5ae1ff816a80e3) (w 0x1bca447c40507a1 0x1bce18680031272 0x238e24484590a95 0x152a472c4110629))) (q (q (w 0x1344499c54f0756 0x152a49cc30f0626 0xc524a4c54d06b2 0xd4c19e4037806e) (w 0x259e1fa854292cb 0x229a3b9c7450ee5 0x7c432a48a790e6 0x3dc0c5496d8ca2)) (q (w 0x9ac15b49798a5e 0x26263c986aa930f 0x191633d887f0c89 0x220429f487f8c46) (w 0x2636480879a9317 0x13dc4c7c67b09ba 0x1bca4c8c51f0d02 0x12224c9c36906e2))))) (q (q (q (q (w 0x69c20e4995896e 0xc4c18885490a96 0x26661d885e0932f 0x266e2d982e70c21) (w 0x2676241848108d5 0xf24cfc5c50b59 0x26860f7801d06ae 0x150a4d1c5910bfd)) (q (w 0x1cb247ac47911ea 0x1384434872d9312 0x1bdc389498982ae 0x1bca1fbc3f7061a) (w 0xc5237bc42b0846 0x224a389c4c90986 0x102c47248938982 0xdbc0a584e091cb))) (q (q (w 0x17dc1148998934b 0x80c0dd49a78bfe 0x7440e389a98016 0x26b643c85429357) (w 0x1ef24d7c1490315 0x123a4d8c7a5032e 0x13dc27049b3866a 0x25464a88242936b)) (q (w 0x26de02d805307ad 0x26e626f88d50a7d 0xde434a86ef0e0d 0x1dcc3a149bb8006) (w 0x16141f885e68ee7 0x228e45182a4937b 0x1b8615286e10e49 0x1dc43cfc79f0cf5)))) (q (q (q (w 0x62a387c3c70e1e 0x1f449547718d66 0x1c8443a853e937f 0x11dc474818e8e43) (w 0x26b64d6818a90eb 0x62a4e0c3e70bcd 0x18402f48eb91d6 0x27161f185429387)) (q (w 0x1e8633d87a10e49 0x1e6c33d49c788f2 0x272e27b898a9393 0x19ec3c887930f35) (w 0x13dc3c9c6730f23 0x1bf637e830c8f37 0x19424e3c103138d 0x21f429e45ef8bde))) (q (q (w 0x1d1439247978f2e 0x21f60d4854e8e4b 0xbbc4e6c69f0f45 0x1bc437149cf8cf6) (w 0x121401384888dc7 0xf5c01183d093a3 0x2756168865493a7 0xbaa4ebc01f07b5)) (q (w 0x1e5433c49d98606 0x12123a1c7430e8a 0xd023cac9d1067e 0xae24edc3d113a6) (w 0x19624eec029004e 0x12dc0c449df859e 0x278e25b854893c3 0x15224f2c1030315)))))) (q (q (q (q (q (w 0x19ea4f3c3b1075a 0x160c2b44897912e 0x27ae0f482b893d3 0x16642bb81e30cb1) (w 0x27be0e5857693db 0xa419e49f18b32 0x27d62ba89f38aee 0x15fa4fbc3390afd)) (q (w 0x194243dc57510f6 0xb4415c49f98b22 0x27f61bf89da93f7 0x153a4ffc31502d6) (w 0x79c2d14a018326 0x1382502c6591407 0x1bec1864a0782ae 0x15bc0ec858e8df7))) (q (q (w 0x12dc3ca458f8ad2 0x1e5e3cb867a9413 0x1f41e188ff0a81 0x1c5638a830c91ff) (w 0x1cca505c4c50ca9 0x273433d47338e8a 0x273608182a48e8b 0x11aa506c07302fd)) (q (w 0x1d141754a0f81ce 0x220644085408e8b 0x263633d898d09bd 0x28462a6845f0a9d) (w 0x2182509c31d0781 0xcd42424861863a 0x285e2c885f6942b 0x21da50cc07d0319)))) (q (q (q (w 0x149445b48778d06 0x249e0848926916f 0x26d2434c52b10d1 0x1a1c4b349b58a3e) (w 0x265e28b899692cf 0x272a47ac52111e9 0x14944d64a1b8a3e 0x26e628f89b8935b)) (q (w 0xa486c30f1219 0x1a5400146938d26 0x1a3634680028d2b 0xa347c68f0005) (w 0x1ad40d940038d22 0x1ad635b81b28d23 0x6ca35bc6b90365 0x1af40d946b98d76))) (q (q (w 0x1aee37a830c8367 0x19ea186c6f90619 0x1bc4353467b8f46 0x1af63c586fe8d4f) (w 0x1b22360c78b0d81 0x1e3434646c98f16 0x1ad63c686b48d1b 0x1d2235dc78d0d75)) (q (w 0x1e0434746f18f02 0x1ade3c086b68d1f 0x1ae2001c76b0005 0x1dac18646b98ed6) (w 0x1bd639d8718861b 0x1bea349c73b0d25 0x1bbc36346f98e76 0x1b3e37786ce8d8f))))) (q (q (q (q (w 0x22ba34ac6ef0d29 0x14bc4f246ef83ce 0x1bfe29589888df7 0x286a38cc0051229) (w 0x14bc4e3473b8d02 0x11ec0c383c68e93 0x240447388cf09c6 0x1dae4e4879d0f3e)) (q (w 0x179a3c0c36f1425 0x2404385478b8b8a 0x6d42d285fe8f1b 0x27623d1c5e10452) (w 0xab445c48af829a 0x245648089c89173 0x17f24c4c36f131d 0x162c442498f8762))) (q (q (w 0x225c2f549c78b12 0x1b6634986d893b3 0xf1a4f2c37d13b5 0x52c37d4a1391e2) (w 0x2876484818c9437 0xf4450fc0570725 0x8a42f04a2187b2 0x1a52511c5f70bfe)) (q (w 0x63c512c10101fa 0x19e446e84e0944f 0x237618184ff029a 0x179a514c62f13f1) (w 0x13fc4d24897912e 0x28b606884489457 0x1034517c1a70a99 0x6f42be4a318a32)))) (q (q (q (w 0xfac50e83c29467 0x52c4bc4a1d80fa 0x28de2c889a6946b 0xf5a4ecc5c513b1) (w 0xcec2474a3986fa 0x28f62608a289477 0x28fe30582dd0e19 0x1d4a520c42f1325)) (q (w 0xc742b484dd0e66 0x1e4433b4a4386de 0x141a083d8948b 0x29261c98a4780ae) (w 0x19dc457860709bd 0x181e3038676915f 0x11da525c0ef0919 0x840054a4d81f2))) (q (q (w 0x229612d88a4949f 0x1da23abc6f90ead 0x1da610d85d50df2 0x155443b875b133d) (w 0x66c4bc475b8c46 0x17442e7888494a3 0x1a54381832694a7 0x29562c889f48e07)) (q (w 0x195252bc4210911 0x22ba52cc2bd0c42 0x15a2457c4ff029a 0x13fc26f4a5b863a) (w 0x8c2474a5d8296 0x1c5638a843294bf 0x1e5a194c0130651 0x1714339479787ce)))))))) (q (q (q (q (q (q (q (w 0x1214068844c94c3 0x164c2ba4a63891a 0x1a52533c33114cb 0xcc42ba4a698102) (w 0xd541a885f694d7 0x10cc37a874a94db 0xca41e04a6f8ab2 0x43c24643298786)) (q (w 0xe741cc83c094e3 0x10c007869494e7 0xe4253ac3c50782 0x10c1bd4a77874e) (w 0x12321bdc3c50782 0xe642d64a79862e 0x1a5c3ac4a7b8742 0x29863118a608eb3))) (q (q (w 0x15da53ec03303e9 0x123253fc57f06aa 0x1b7c0c54a818676 0x2a0e472854c8dbf) (w 0x11d2542c1011325 0x173c2f34a87863a 0x152a544c3e10b9f 0x298a545ca83095e)) (q (w 0x298a546c31106a2 0x288a547c3110662 0x295a548c30f0b26 0x144c18a4a9381de) (w 0x1b2c0ff4a958a2a 0x1d5c2c646cb8d6e 0xc0c3a18540952f 0xa2413e47438a12)))) (q (q (q (w 0x11ea54cc2bb0572 0xc5254dc42d01fa 0x12c418a4a9d8b36 0x165c2ba4a9f8976) (w 0x29ae2cb8a6a9543 0x2a8e28084930a79 0x2a962ba835313e9 0x2a9e26684c50629)) (q (w 0x27e4554c4651309 0xeac4314aab8b22 0x166c4c2486388be 0x175c2fb4aad8622) (w 0x2ac62b982b8955f 0x23d249dc2bd1275 0x261247ac19d01ee 0x1c1a559c31106b6))) (q (q (w 0xdec03f80810d2a 0xdee18e8a9b078a 0x2ad634886c903f9 0x2ade3ce82dd0c15) (w 0x9cc15d4ab98aaa 0x2af616586549577 0x277a55fc2990c6d 0xcc0a14ac18b32)) (q (w 0xe8c1d289e29587 0x168c0db8636958b 0x29062138a40958f 0x2aba543c429150d) (w 0x1e845434aaf91ca 0x2b261ee85fc8f43 0x2a4255ec6311579 0x3d40c54acb86b2))))) (q (q (q (q (w 0x1e2e1f3878a959b 0x29aa567c4210f29 0xc0c4574ad18aba 0x2b4e2eb8314915f) (w 0x276a56ac3350ae9 0x15a256bc3d106a6 0x18cc32a4ad98aaa 0x1b4635a86d095b7)) (q (w 0x223619b888d0919 0xde256ec08707b5 0x2932382c8fb0e0a 0x740a04a4d8936) (w 0xc9a56fc341004e 0x5e23b8475002e 0x2b86188832b14c5 0x26ca571c05507ad))) (q (q (w 0x37c06c4ae58222 0x2ba635d870095cf 0x6fe2c581bf0ad5 0xf5a2c5c103031d) (w 0xc5c2b44aeb86ce 0x1be43bf862c95db 0x1dfe1d2897a8c5b 0xf5a577c89b10d1)) (q (w 0x4442444af18716 0xdfc4354af38886 0x2bd61d385f690d7 0x2bde1fd859111be) (w 0x288a4a2c3fb1289 0x2be618a84010b36 0x27f2459c4011165 0x287c1ec49fd861e)))) (q (q (q (w 0x133a50fc33511be 0x21a257dc30f0626 0xd7c2674afd8206 0x1e8e1d387a2899f) (w 0x238257acaf51445 0xd9c1ed47a38f46 0x28841aa8a2295ff 0x1004187865f0cba)) (q (w 0x260e1d289829603 0x992444c8890c8d 0x160451146d78dae 0xf5c18b837d0ad2) (w 0xf3c2774b0387b2 0x7ec2d943cf891e 0x2c1e0e989f6960b 0x2852584c4570899))) (q (q (w 0x2c2e19a848d01a2 0x2c3606a80cd1365 0x2c3e2ba835f10f5 0x1962588c7250ef5) (w 0x2a82589c59905aa 0xeb418a4aa1865a 0x2c5e2148476962b 0x17b258cc42908e9)) (q (w 0x10a443a4b1b8b06 0x240c23d487581ee 0x235c1764b1d89ba 0x2c7e1a98a2091af) (w 0xbb23b1c7110ec5 0xec42fb4b218d3e 0x16442ba4b23862a 0x2c9e2328abe964b)))))) (q (q (q (q (q (w 0x194a594c4610c6d 0x18a45294b2b8532 0x53426f4a538c56 0x94068800a965b) (w 0x2cc619b848c965f 0xf5a599c3030cf1 0x54c34a4b35811e 0x145c18a4b37829e)) (q (w 0x2cee2a48b398a32 0xf5259ec37f10d9 0x2241204b3f874e 0x2d0e129823e9683) (w 0x8fa2f9c5f3047d 0x25342fc4b45849a 0x2d1e04783da929b 0x90a5a4c4570891))) (q (q (w 0x24125a5c95103aa 0x90a482cb190852 0x9c430f4b4d8052 0x2d46107823c969f) (w 0x224a487c0f7121d 0x902557c4c1155e 0x115c5164b5384a6 0x14fc46a84dc945b)) (q (w 0xc745098a8691ab 0x138c48184749427 0x2d56203854c9207 0x2d5e070815b02f5) (w 0x31e0be80c70301 0x8f25acc1e703a9 0x8ac0394b5b838e 0x6325aec17902f6)))) (q (q (q (w 0xc525afc14b0a56 0x23c005432d865a 0x2d8e0de824296c3 0xf4e19b808b07a5) (w 0x4445b2c1130015 0x2aa6554865096cf 0x2b1e4c28ac70311 0x9ea5b4c6210cad)) (q (w 0x2cbc2464b6b851e 0x198c2b14b6d890a 0x9344944b6f8afe 0x17d411f4b71836a) (w 0x2dd612681ba96e7 0x2a5bbcb090919 0x22fc1ec4b79819e 0x2dee2e68674917f))) (q (q (w 0x13ba5bec44112c5 0x73c15c43918722 0x2e0619a857e96ff 0x183a5c1cb77091d) (w 0x2ba41924b8584c2 0x107e1d5841e95d3 0xa8a5c3c7750c1d 0x22fc4d94b8984c2)) (q (w 0x224245fc3350f0e 0xf5a5c5c45708fa 0xd542464b8d8702 0x29643074b8f86be) (w 0x84011857e94b3 0x2bae1ee8aea9723 0x1004511835507b1 0x2e562c885769727))))) (q (q (q (q (w 0x2e5e2a7851702d5 0x25ca569c92d15a5 0xe941c94973837a 0x25564aa86509733) (w 0xd025cdc3550681 0x166c2fb4b9d86a6 0x2e861f585ec973f 0x11da5d1c73b1025)) (q (w 0x67c3d64ba58206 0x5243ee4ba7902a 0x2eae33f85e69753 0x27025d6c3e70785) (w 0x1a4c36649c18d0e 0x14c52746cd83fa 0x9ea527c23f047a 0x2a5d7c2fb0cc2))) (q (q (w 0x11642264bb18412 0x8040dd44e789ce 0x2ed61268a4e9767 0x17fc5dbc3ad0bc1) (w 0xdbc4094bb98bf2 0xa2415582d89777 0xce40154bbd83c6 0x2efe53f833c8057)) (q (w 0x2f0640b831d1021 0x2f0e0f481e30479 0x11225e2c3170afd 0xc409e4bc788b2) (w 0x90c10289408063 0xfa41fa882a9793 0x2f360e682429797 0x1f2246ec36f11b9)))) (q (q (q (w 0x17fa5e7c8430956 0xdbc1e04bd191ca 0x2f56221896297a7 0x1f6a5ebc1cd0575) (w 0x20b25ecc4f70a12 0x19845c14bdb8c46 0x152c499851c9707 0xbec0678bae97bb)) (q (w 0x1c863908b1697bf 0x1bda5f0c5550fe5 0x1ca5f1c37106d2 0xc4428e43b38766) (w 0x2f643b74be5861e 0x25265f289488edf 0x2f9e5c881d10481 0x199433085630aed))) (q (q (w 0x1034209831497d3 0x7c012824097d7 0x15825f7cb7917db 0x280a5f8c5c10cba) (w 0x2fce329865506be 0x18dc23083111409 0xc4c20d4a0597e6 0x2fd61f385408837)) (q (w 0x2f0c1208055041d 0x2fde0f481e3036a 0x4f25fcc5830bd1 0x23945484bfb806a) (w 0x23942a44a918622 0x2ffe1b784e097fb 0x2f72600c4150629 0xcfa601c54b08ca))))))) (q (q (q (q (q (q (w 0x30162268a63000e 0x225e33f85c5112d 0x7c4603c35f0b4d 0x16642bb4c098c9e) (w 0xcf400384489817 0x303602d816c867b 0xf5a607c38707ad 0x304e2038c11811a)) (q (w 0x276c1a083a51441 0x305e3408814982b 0x221e2aa88870f3d 0x1f0258ec4291639) (w 0x2db260cc80d0942 0x169a60dc0050052 0x12843e54c1d86b6 0x126c4264c1f8932))) (q (q (w 0x9f23e7cc1f0f9e 0x185e147861701ae 0x2dce1ad8b730b45 0x307e18883130839) (w 0xa3c15a4c218a92 0x179e3b685e69847 0x1e52612c0d50911 0x1f32613c48506aa)) (q (w 0x8f23e6c8470936 0x33c13e4c2980aa 0xea615c2b9056a 0x30a41204c2d86ba) (w 0xc3c38988d09853 0x194c2308ad2985f 0x902569c6591772 0xf62618c1ed03ce)))) (q (q (q (w 0x2e4a619cb9b16e6 0xe4c4324b93861e 0x16745dc4c35861e 0x2b360ca8acc986f) (w 0x2a5a367c6cf0e0d 0xf9c3f54a978632 0x25842a74c398fee 0xb4c07281449877)) (q (w 0x11fc5164c3d954e 0x139e06a84e6945b 0x257a503c52b140d 0xc1c5ab495f8cfe) (w 0x10062008b9e96af 0x2562376c67d0dd9 0x14bc5d249598cfe 0x2c5e2938b16974b))) (q (q (w 0x2f5a61fc2051689 0x14a44d24bd78226 0x1e062948780934b 0x286252ec52b14b9) (w 0x14a45154a198a62 0x2a8e2908aa29457 0x22a2546c3591519 0x14a454348a98a56)) (q (w 0x2a6e2978a9a950f 0x162a51ac1951469 0x1a1c5fa458b8a5e 0x2436189890c97eb) (w 0x23d23c5c6870f15 0x14a43d048f58936 0x30de0da8c368f43 0x222a54bc31d152d))))) (q (q (q (q (w 0x19f443f488b8d06 0x279618789e490ff 0x28723cbc6870f2d 0x149c4814a1d8a62) (w 0x21d629588749207 0x289a487c52f121d 0x14b4521452f8a5e 0x1dae298876a944f)) (q (w 0x46a1bdc53106f5 0x26f208cc119000e 0x1a04551411b8d0e 0x26f633f8a888a63) (w 0x2c62290c5211499 0x12ec5704a438a4e 0x2a262918bac949b 0x2fd2551c6671705))) (q (q (w 0x1a0c5304b198a46 0x1e5e291879694c3 0x1d0a4c4c5291311 0x149c48247438d02) (w 0x284e2968a12920b 0x30ca58ec5271639 0x1a8c0414b8392a2 0x7c52f4bad8d1e)) (q (w 0x2fd60e68a9894bf 0x1e2652186230f11 0x1576438855d13e5 0x2d62438c5550ad5) (w 0x1f5a4f9c0290ae6 0x83a619c7a707d2 0x16ec02e8c418446 0x8f46148c409887)))) (q (q (q (w 0x311618785e09883 0x156a623c1bd0481 0xf342bf455b8e9a 0x312e19f848c9893) (w 0x24a2626c61b1721 0xae2627c1cf038a 0x31142d24c51803e 0x9b413b89a8988b)) (q (w 0x314e61a83409353 0x158a62ac059149d 0x29fc2d34c578b7a 0xc5c4884c598aee) (w 0x1b941624c5b8b02 0x10742a446b58d6a 0x1b96188831308b2 0x24122c6c7590b19))) (q (q (w 0xfac41247598ede 0x9ac15a4c5d8f66 0x3186136856298bf 0x217e429858310bd) (w 0x1a2a5dfcbbf0afd 0x20ca631c0050716 0x20ce425883b162e 0x20e2632c36f09c5)) (q (w 0xdbc2d948398c46 0x59e066816698cf 0x2ca634c3b500e9 0x19942b14c6b811a) (w 0x31be08782b698db 0x3162638c51912c1 0x9a40dd4c73839e 0x31de22d863698eb)))))) (q (q (q (q (q (w 0x2b1a63cc55513d1 0x155452d4c7b88ca 0x31f62c1864294b7 0x1a52368c6d10491) (w 0x9a417d4c7f81e6 0x31d415b4c81860e 0xaea641c0250392 0xd4c4bd4c8585ea)) (q (w 0x2c5a4bdc489091e 0x846284c878942 0xd6c1ac865898a3 0x2c46588860e9913) (w 0x322e13a82690c6d 0xada646c15f1901 0x323e13982fb019a 0xada622cc451771))) (q (q (w 0x73c15a4c918222 0x19f43c886ec9927 0x325620285fe8f23 0x194c64bcb290cb1) (w 0x326e13082a49933 0x6ea64ec0570015 0x274264fc2cb059e 0x2746594863708b6)) (q (w 0x1ace03e86b31151 0x22a4594c1490fb5 0xb743564ca1831a 0xdbc41d4ca38c1a) (w 0x103c18a4ca5904a 0x2ca60ab8b28994f 0x1f1e08180f50f8d 0x262a654c0ef0911)))) (q (q (q (w 0x200c3e086850956 0x1a14441497f92fe 0x32b60a587d29957 0x32be3e080f70ffd) (w 0x1f1c3df80f70fd9 0x66c0ce87b28f7f 0x1fb620485fe8f8f 0xa9a658c67f0f3d)) (q (w 0x118431c4cb38206 0x32d6086800a8c73 0xb2c08a4cb78212 0x32e6004800505a6) (w 0x146a65dc4610c69 0x32f60bd817700d6 0x2e12419c7251065 0x28401d4b858852))) (q (q (w 0x146438940a186ba 0x330618e83c4997f 0x13821e5c1b90795 0x8a405a48d791ae) (w 0x13c40be4cc3845e 0x331e28086f8998b 0x1bf22e7c3ed0b9d 0x2712664c5050a02)) (q (w 0x141466349c5894e 0x332e3008c2a998f 0x70a4fbc1d113ed 0x30c462c4015802a) (w 0xafc34b4ccd8aee 0x1e41ec46978582 0x3346106823e999f 0x16ba490c0851241))))) (q (q (q (q (w 0x13dc2a04cd38ec2 0x335e047823e99ab 0x2cba66cc0911281 0xe241eb4cdb8712) (w 0x54c3444cdd810e 0x33862c8865299bf 0x302a671c4cb0ca9 0x88c5dc4c0b838e)) (q (w 0x2c8433d4ce5917a 0x339e1288b749643 0x2faa674c4070a9d 0x33ae2a7854b0a2e) (w 0xaa2676ca310e26 0x16ac2704cef837a 0x28f44724cf18cf2 0x33d61fc89e499e7))) (q (q (w 0x335267bc1bd0475 0x153a66ac67f07ea 0x3fc3444cf997d6 0x33f61fc871299f7) (w 0x14940ab84f70dbd 0x36c08e4cff8d02 0x340e39689a49a03 0x15225acc02116b1)) (q (w 0x166c5e84d0582d6 0x34265f585509a0f 0x342e54184c10a95 0x2faa686c4630301) (w 0x343e2a5854d0986 0x107e432841f07ad 0x196a63ec68318f9 0x12444fc45a18b42)))) (q (q (q (w 0xec418a465b8c42 0x344e2fe892d1a23 0x33ea66fc14f19bd 0x129c29e4cfb81f6) (w 0x234644988d09a2b 0x5ac68bc8930a9d 0x224a68cc5170a32 0x346e2a6854f0a32)) (q (w 0x344a517c417145d 0x1ca42564d1388be 0x176c54e44ad8d76 0x3002394c5fd0bfe) (w 0x34763948c01881e 0x2fba68fc0690169 0x73c5bf82b51852 0x2fcc1478a0497df))) (q (q (w 0x2fce2aa8610940b 0x2d460e28c2916a1 0x17fa4f7c1f113dd 0x19622c9c593082a) (w 0x13361688597099a 0x15544e4875d0b65 0xa2c14882b49a43 0x34960e28c2a9a47)) (q (w 0x343a693c8930a95 0x2b4c2fc4d0f8352 0x99e36c826695a7 0x162a36cc4f71085) (w 0xc240dd4d2980fa 0xc5c2be4d2b860e 0x1a3c35281589a5b 0x1a96048824082b3))))))))) (q (q (q (q (q (q (q (q (w 0x17fa133c0c104cd 0x23c4a84d2f8b3a 0x8b411288bc9a63 0x206c12989a29a67) (w 0x34de04882429a6b 0x1ee21b1c3630075 0x1ebe5e587af07ce 0xa723dcc42914b9)) (q (w 0x16642be41318262 0x34ee2328c8a9a73 0x208a69ec67f1091 0x150c27b8d3f87d2) (w 0x13dc5224d418a7e 0x167412b85fe948b 0x92c11f4d438812 0x1f0a6a3c2011a8b))) (q (q (w 0x6f4696495b92b6 0x93c0e282409a5b 0x352e16986549a93 0x3536399847109bd) (w 0x290a193c701064d 0x35343b84d4f862e 0x11da6a6c98b1142 0x262c3b8872509b2)) (q (w 0x16ec53b44d99142 0x13dc3d845bb80ba 0x3546278817e94ef 0x1bf2681cd0316bd) (w 0x2d7a281c5070a06 0x55c6a645079136 0x354e0ab87709a9b 0x19626aac1cb1855)))) (q (q (q (w 0x40c3f74d578b22 0x5443794d599062 0x357634e8b5e9ab7 0x19cc33b839f0ed1) (w 0x347e12a8d1e8ed3 0x2204480839709c1 0xaa6afc4f51392 0xb4085808b03a6)) (q (w 0x35861ee80b88057 0x1f9a6b1c4091a3d 0x1ac0bc4d6582ae 0xedc0638c0c9acf) (w 0x144c07381789ad3 0x35b6072813a9ad7 0x31ba561c2cd1585 0x2c26b7c2c904da))) (q (q (w 0x322c32a4d7180c2 0x35a66b4817c9ae7 0x34526bac2610e89 0x290426f4d1587c6) (w 0x18c432a4a4189c2 0xb4c0dd4d7785a6 0x352e3198d4a9af3 0x35ee41485c51055)) (q (w 0x35f624b83e31105 0x35fe2fc822d1771 0x5e26c0c4f7107d 0x2ada115c30b0456) (w 0x23e41634d838c46 0x36160de8bc491f3 0x1f526c3c4250de5 0x12446a74d898332))))) (q (q (q (q (w 0x2c5c0c184de9a9f 0xdd427141838852 0x8740dd4d8b82aa 0x141e28387349b1b) (w 0x28761b7814b1439 0x6660cc819f0f4d 0x29605580a5076d 0x1f72283c5071455)) (q (w 0x6743e147dd832e 0x126c07b84d89b1f 0x1f14255882e89b3 0x364e255880c9b23) (w 0xfa43dd84ab0f49 0x1eee29f85411b22 0x1eea6c8cd930f81 0x6743d24d9389ee))) (q (q (w 0x35ec33c47a5833e 0x2c5c47488689b2b 0x36661f388829b2f 0x364c53b8bcf1a81) (w 0xe9402f47bb8f76 0x366e587848c9b27 0x134a031c0630165 0x5842774d9d8626)) (q (w 0x216e43f885a9b3f 0x2b726cdc3351b35 0x336c46f4add8716 0x21ec60e8a15151e) (w 0x316419a8ad5161e 0x30760db8d5490f7 0x123242dc85b10b9 0x160c4444cdb866a)))) (q (q (q (w 0x1a8433685e69aab 0xf9c2c1888b0f2e 0x36862ca8bb88bcf 0x237c2fe83a71441) (w 0x12044b24da3866a 0x52c4004965804e 0x41c4c34da58fa6 0xc342e8811a930f)) (q (w 0x18ac16286e70d72 0x1e0c43b88890c52 0x1a843b685830b9e 0x1ae62c18896858b) (w 0x369e4d788690fb5 0x15da6d4c5c50f25 0x36b60e58dab83da 0x30ca6d7c3890015))) (q (q (w 0x36c64c588830a12 0x1ffa3e6c7cd106d 0x1f626d9c7c10936 0x330a6dac7bd0936) (w 0x17762ef85dd075a 0xf26dbc6231115 0x36e605780b506ba 0x31a26ddc73d0f75)) (q (w 0x6c050422f845e 0x2862968cc08037 0x362a296c52917a5 0x19fc2e7452b8a56) (w 0x271629189c48b9f 0x3352341c68317f1 0x1a1468a4bd38a3e 0x1b9622b86e497f3)))))) (q (q (q (q (q (w 0x33b2634c3111a0d 0x65c50e4cc18346 0x149629286de943b 0x1c8236fc6811489) (w 0x14a438747218a3e 0x60e29381828e1f 0x2712293cc0f1605 0x148c5fc49c58d0a)) (q (w 0x29162948bfe8a47 0x1e22559c3591565 0x19fc4ec47898cfa 0x2c0e12a8d1c93b3) (w 0x290228fc51f0dbd 0x14a435946df8a52 0x106e188841a8a53 0x1ace52f802316ed))) (q (q (w 0x211a520c2230375 0x3dc4d74a5f8b8a 0x153c50884d096ef 0x2fe634d86829423) (w 0x1f225ffc45709dd 0x1e9a66ac7b10336 0x1dbc3c84ced8336 0x153a683c84d1096)) (q (w 0x14342878beb0e26 0x65467647139a1e 0x130c54149b19362 0xc7441e44c38a96) (w 0x2842676c479162e 0x282508c54f163e 0x24e45084b1f87d6 0x1c8627b87209273)))) (q (q (q (w 0x200a508c2730015 0x1b5a3ffc7ff0932 0x21fc42f46d78006 0x3114494485f9112) (w 0x6643ee87b2988b 0x1ece0478c628333 0xad23eec85f10b5 0xaea42dc1cf0c36)) (q (w 0x73c1208bed189a 0x15ac00c8ae890bf 0x292e18b8a4a8033 0x2ba65f8823507ad) (w 0x21ea5f6c1b71a49 0x2b545c08d9b03ce 0xc0c0a482ea83cf 0x2fac4b088e290f7))) (q (q (w 0x124452b440d881a 0x143c548831491c7 0x110c572450d8a1a 0x1ffe3ff880c94af) (w 0xc5c30889730add 0x25ce244848d0842 0x2502572c1bd10e1 0x9cc6484c4d837a)) (q (w 0x34560cf896698c7 0x30a24b9c55512e5 0x9dc6484d1d838a 0x33460428cd09a4b) (w 0x2826c5c1110d7d 0x1840d64d9b87ce 0x20720d6c0b70166 0x36de40b881b1b6e))))) (q (q (q (q (w 0x2fc41eb82290bc5 0x8341c5808f047e 0x36f6311851e8bc7 0x36dc6dfc4ab0f85) (w 0x197c27b88129b83 0x36fc6e08d8f1316 0x25ce08789729b83 0x183c32181bd1275)) (q (w 0x20742c1891d0c46 0x35c54c460f902e 0x1d3c307493b8576 0x27243ce87830eea) (w 0x123418b84210d42 0x204408784910912 0x206c6db8dc10932 0x17140ed8bf88c1f))) (q (q (w 0x20641628d551962 0x47c14f865d102e 0x76e40d8dc10c1e 0xd9c40783dd1669) (w 0x13dc4c88989112e 0x205c40988190b06 0x1084579865d0016 0x20440878489087e)) (q (w 0x183c0ed84910932 0x208a0edc81b1b82 0x2bc2162c7fd1aa6 0x43c35f443f810e) (w 0x126425588110f86 0x68c09d460f8922 0x122440846bf81b6 0x2fe6248849915e3)))) (q (q (q (w 0x43c6c88869179d 0x68c0bb4bcf81de 0x204c632880e9aab 0xfcc0414c659032) (w 0x1a3c37e86a31afa 0xfce00780fd0d2a 0x1c526bec0350161 0x238c26f4d91817e)) (q (w 0x238e45087331316 0x714149813705bd 0x349457982bb01b2 0x36de08882770886) (w 0x37063b880ef11c5 0x187a3c6c78d0a59 0x76c40f46398c72 0xc4422b8c4a83b7))) (q (q (w 0x13e44c54c4b889a 0x370e40887d50932 0x40407e831b0de5 0x1e6a6e2cb171486) (w 0x30a462788390b86 0x323439d849919ce 0x370c33081db0412 0xfec03b479b9026)) (q (w 0x1f8c4b987e080ef 0x12ac0a587bd0fbe 0x2f644c58dc10922 0x19943ce874f05ba) (w 0x17457147e38f36 0x2b8e0428b429073 0x207440c89730f85 0x7145ba4973902e))))))) (q (q (q (q (q (q (w 0x24ac03c8243047e 0x34c45ba4c4f81de 0x1134188833f1246 0x12446278489091a) (w 0x1e6c00481db0e76 0x19843f18209191a 0x10a45f9479b9026 0x13dc3b488808fc7)) (q (w 0x313e24c881097e7 0x221c40c4dc38e76 0xc5c6e3c817103a 0x1cec248848d1b93) (w 0x2c0888abb037a 0x19843cd86651b86 0x354c3fd479b9026 0xc8c1a286f69b97))) (q (q (w 0x2c5c429847908ee 0x214e62589628647 0x202c1f9c3f31151 0x2284392869d1b8a) (w 0xfc4c584f509e6 0x202c1f988049017 0x1c9427984f50646 0x22844c58cab0d3a)) (q (w 0xc8e4088499007e 0xf621f9c0ef1b95 0x2a6404781bd1b92 0x32ac1ee83f310a6) (w 0x25ca1f9c3230012 0xb741f984910956 0x1e6c191879d0e9e 0x204424c89ca8647)))) (q (q (q (w 0xf5c2f985c087e7 0x17ce106838b011e 0x214c0878dbf0e75 0x158419183f30be6) (w 0x238a191c00903b6 0x2cd43fe43f382ae 0x10844c8898906ce 0x1ffc08783dd0912)) (q (w 0x1cec4bf88810922 0x1ffe299880709ee 0xfca405c4990e75 0x13dc450869d179e) (w 0x1ffc40588110e76 0x94468e43f38f36 0xc8c32e83f28fff 0xc3c1d388e08647))) (q (q (w 0x2fca1f9ca2107a2 0x15b431e86a10f1e 0x1e743a784a70946 0x17946e385a9102e) (w 0x444248848d062e 0x2fe449d81bd03b6 0x370c00581110e76 0x2a31ec3230f36)) (q (w 0xc8c31e8dc31b6e 0x9440e2823c8647 0x1e6e2ec8b708c7b 0x2062191c3231025) (w 0x13ba405c8171572 0x1904210858115ea 0x1e0c27883dd156e 0x1a844c588830aaa))))) (q (q (q (q (w 0x188c40b86631032 0x1084331880a92ff 0x20443e1810f17f2 0x188c4bf84990956) (w 0x43c53c480b903a 0x76c405832292ff 0x272e5e0880e9017 0xc8e191865f1015)) (q (w 0xde2cf803706c9 0x271a2cfc94507a1 0x1904182842706da 0x1bb44dc84e104fe) (w 0x20640dd87d50c46 0x1cac40b881d1026 0x1e1439f88f70e7a 0x2ed45ec853f0e82))) (q (q (w 0x2402c815f0ffe 0xc160ed8323028e 0x262a39fcdc31025 0xc14005815b17b2) (w 0x43c3e143058646 0x12ac2488c4f0912 0x37044094305860a 0x113c005815f17b2)) (q (w 0xc8c0a3830501aa 0x43c3548dba860b 0x19a23a0c853179e 0x14243ea4305860a) (w 0x36c41ee89b69017 0x1640b08ae31106 0x574405898a94f3 0x25ca53cca790016)))) (q (q (q (w 0x12443ce874f05ba 0x29e424c88110956 0xc1619181db060a 0x17cc3a049738cca) (w 0x2e8c24c881115c6 0x1584191800900b2 0x15864b981db060a 0x251c5fc80d50015)) (q (w 0x198c19185611746 0x34fc3d84305860a 0x16c029868a8ac3 0x1d0633083048be7) (w 0xf7453b89b71a81 0x1a84441898b0e7a 0x204c27b88e292e7 0x25cc33d889b179e))) (q (q (w 0x51c005805915c6 0x1d040ed873f0646 0x18e631c8c908e83 0x1d0406980d515e6) (w 0x157c18283230e7e 0xc8c32f83048647 0x204a182c3050cba 0x32f417e881d1b7a)) (q (w 0x36242998ba70326 0x1cfe2aa8c668647 0x16945dc4741901e 0x33443cc8203006a) (w 0x363c0c987ff15c6 0x238e2998ba704a6 0x207440c85551b05 0x199413980d90842)))))) (q (q (q (q (q (w 0x2c06d8107102e 0x19024b9cd891b1e 0x10841cd8bf9138e 0x137c3c982ff0602) (w 0x13dc3118791136a 0x55c40e832308a2 0x1a843c188130ff6 0x36c08389c91202)) (q (w 0x25cc6c48d8f0016 0x76c182881711c6 0xeac2d285fa8647 0x8b40bc851b061e) (w 0xb2465e830b00d2 0xaec15b843d038a 0xc8c330827701b2 0x238c005810701b6))) (q (q (w 0x363c5d38d8904a6 0x76c18281930a66 0xe6e62a800a8647 0x14f44da8397138d) (w 0x1cf4480862b0c52 0x1a844e486451112 0x204c0dd821109ee 0xadc0e282bd0592)) (q (w 0x33406a8bf90576 0x205c129839b01a6 0xc8c0a38d8f174e 0x8460ed83050a66) (w 0x35ac05a8035194d 0x2b8c03080850f32 0x1e6c0dd432384a6 0x155435f88190066)))) (q (q (q (w 0x188c43f860d057a 0x41c06c826b04b6 0x10241ec439b81b6 0xc5c4e585fb811a) (w 0x1084220881108ea 0x1e7447382dd0736 0xc8c005860f103a 0x2e9c6c488170326)) (q (w 0x8440ed8d8f0a66 0x9dc06c439b860a 0x41c06d839b088a 0x64c0ed83230016) (w 0x36242998ba71b1e 0x362446983050422 0x361a108c3050422 0x102466e4305885a))) (q (q (w 0x1116108881e8737 0x2502307c4910911 0x198c54c862b803e 0x1c002865f0cce) (w 0x224a3cdc1cd0c8b 0x73466c48e386fa 0x2fd253bc00512e7 0x2445c54a79800e)) (q (w 0x25be19b896f091a 0x1c3594ab98226 0x5ac21b895c8d67 0x12d457043f987f2) (w 0x2b86088800a92bb 0x18a59ac17f0355 0x18e04381bb04aa 0xcfa5b8c11116f9))))) (q (q (q (q (w 0x2c2c0054b7d86aa 0x2ed621a816a9617 0x30725e0c38b168d 0x3341c84bcf93de) (w 0xdfc4b043918012 0x2fd6094811497e7 0x62260ec0ef1365 0x2ba42fe4c4b98f6)) (q (w 0x313e199848695d3 0x17fc1b281eb0071 0xd9627285488073 0x30da272c5911549) (w 0x12e42a54c3783c2 0x28a421b8a0898ab 0xb5c32c4c7b896e 0x27e44f685910c66))) (q (q (w 0x329e1048b4a93db 0x2912655c3510909 0x20043fe88070f1a 0x256e4ad87e88f1b) (w 0xd4432886130909 0x87402f4cd186b6 0x24545224cdd844e 0x203c33e814d1a3b)) (q (w 0x1fec40987d51032 0x96269fc071103e 0x27cc5b64d41844e 0x15fc4f388e09b07) (w 0x121422c86190a3a 0x2a040054d8797ca 0x116428e89e711c2 0x2a065f284890886)))) (q (q (q (w 0x24c0518c410bf9 0x361c54080271282 0x19744d38d830cc2 0x35e40d54a818a8e) (w 0x17f432a824d04a6 0x14743ca89e70c26 0x2a0463d8a370b3a 0x151c5f2865d134e)) (q (w 0x19742788d3e9503 0x7c2464d3f8cc2 0x19fc46e4d838046 0x204c40c880f0b8a) (w 0x2376038881b0faa 0x1f5c3ed8a450fc1 0x1ba448082ed0606 0x1c45948da70d56))) (q (q (w 0x361e32e88dc8fb7 0x6a444d8acd0f81 0x2694566c7ab0e6a 0x1f4c404814b143a) (w 0x1f9c40087fd100e 0x19742788a811b0e 0x1952540c0710cc2 0xcfc309848d17ea)) (q (w 0x34fc32e8a370f2a 0x24002854717ca 0x1f43d34a819502 0x28ac0a58acc8f4f) (w 0x201c3e98809143a 0x361c3f388010ffa 0x1c4330865d1502 0x187437782ba8ffb)))))))) (q (q (q (q (q (q (q (w 0xaea377c489091a 0x1224005861d1836 0x6aa30ecaf316ca 0x43c3ed81f715c6) (w 0x187432e86ef01de 0x43c0d546ef8326 0xcfc0dd848d1606 0x31ec51b8abd0b3a)) (q (w 0x151c32e89a7000a 0x2f9432e89a70dde 0x13c43fe861d0a8e 0x19f433f885c8c3b) (w 0x1fec30e8d868ddf 0x31ec69f461d8cc2 0x1f6e30e8bdd17ca 0x361a3fec67f1055))) (q (q (w 0x52c3c647db8fb6 0xc5c3ed88010fa6 0x2f741ee8459090a 0x1974278861d0a9e) (w 0x306c315461d8cc2 0x12142218115000a 0x2ce41aa8b8f0c57 0x19742a381a5134e)) (q (w 0x153a3c6c6610c3a 0x187428b878d11ca 0x24ac03e87b08f1b 0x203c3edc0711aa6) (w 0x2fdc16b4a1d8dde 0xd5432c86510c62 0x287431586610cba 0x69433080ef1672)))) (q (q (q (w 0x1e340c9861d034e 0x55c409462b8cba 0x1bbc450873318ca 0xd5459c4a1d80e2) (w 0x10843098a1d0ca2 0x19743158489091a 0xb12309c78d0c3a 0x137a162c0710fb6)) (q (w 0x20f2315c07102ae 0x20fc42088430d72 0x15d445087330c56 0x121437784210c32) (w 0x19741ad835119a2 0x347235cc07107ba 0x1ae459c47db82ae 0x187427886130a9e))) (q (q (w 0x184e33087fb0f1a 0x1ae6434872d0c55 0x166c07789070589 0x69c4d38b39171e) (w 0x23942a781930a8e 0xdbc40c42c58a2e 0x28643d6478d8dfe 0x108431587351136)) (q (w 0x55c3c680ef0912 0x69c3c6c80f1026 0x197430e84f10326 0x335448a862a943b) (w 0x43c37784210f1a 0xd4445a8cd1090a 0x2fac038865d083a 0x145c2788a1d0a9e))))) (q (q (q (q (w 0x187416286130a32 0x19843fd865d0cc2 0x14661268728858b 0x184e3d287c70f95) (w 0x206440980710fb5 0x18764078c170cba 0x2052162c2c509e2 0xb143fd46ef9b1e)) (q (w 0x94c3d642c58cc2 0x1cd444d81571432 0x204c40c8157148a 0x205427885451a26) (w 0x1ca632e82c5101e 0x1e3625a8b3911b9 0x1ca440a82c50cba 0x1e9603889148e53))) (q (q (w 0x6543e147c7948a 0x94c4d847db8faa 0x12e425a8d131672 0x94c68944b58a8a) (w 0x12d428d8ba70756 0x1e3440a44b588be 0xb1432e8729096a 0x53418188d6858b)) (q (w 0x1ca61b784b580e2 0x16c452282e512b1 0x1a843b087330f1e 0x171433f8cb11142) (w 0x18723c6c36f00e2 0xb1616284f10a66 0x262a30ec0711315 0x1fea46bc0710d02)))) (q (q (q (w 0x263a162c661058a 0x16744ef48dd8756 0x22e606788b8922b 0x206a4c5c2d118dd) (w 0x1c4350498f8cfe 0x220603888808d43 0x21024d8ca5f1091 0x267a4efc82307ce)) (q (w 0x104c43e4a1d86de 0x229e19988a690fb 0x1c44ad88a30fd1 0x2a066c4881494bf) (w 0x4f22c9c2530b25 0x1f5a566c0db0212 0xfa447f4bdd94ba 0x2fd60da8da091ff))) (q (q (w 0x2d0247fc07111fd 0x128c38a4b4183a2 0x31be25c854e8e2b 0x34e2668c3e710ad) (w 0x7442bf4cd5838e 0xdbc6684d1d8676 0x334603883c7078a 0x1e5247fc19f11fd)) (q (w 0x34f269cc45908be 0x11940c44d3d8d02 0x361e03e87aa9a7f 0x340e3ea8d031031) (w 0x2632378c6f10ecd 0x16742fb476780e2 0x28b651682b6931b 0xb143ca8d391809)))))) (q (q (q (q (q (w 0x2f6e5ed882e9b13 0x368659c8c71151d 0x2b8615d8bd715c1 0x63a0c5c0710315) (w 0x1c423a418f80e2 0x150e038854288eb 0x63229fc0710a7d 0x1c40c8418d80e2)) (q (w 0x138603884e08323 0x137226fc07109bd 0x1c42a044dd80e2 0x14f6038853c8a83) (w 0x11ea23cc07108f1 0x1c423b447b80e2 0x138e03884e288ef 0xf121e1c0710785))) (q (q (w 0x1c41e043c580e2 0xf1e03883c68783 0x259a495c0711255 0x1c443f496780e2) (w 0x26be03889ae90ff 0x19ea451c0711145 0x1c43ce467b80e2 0x272603889c88f3b)) (q (w 0x1e7a450c0711141 0x1c4194479f80e2 0x29d60388a748653 0x1dc24e7c071139d) (w 0x1c4457477180e2 0x29ce0388a72915f 0x5a3a1c0710e85 0x1c4441401780e2)))) (q (q (q (w 0x2cb60388b2c9107 0x221a44bc071112d 0x1c455b488780e2 0x222e038888a956f) (w 0x32823c9c0710f25 0x1c43c84ca180e2 0x1d1603887448f23 0x33c2658c0711961)) (q (w 0x1c44ec4cf180e2 0x34860388d2093b3 0x357a6a6c0711a99 0x1c45904d5f80e2) (w 0x26fe03889be9643 0x35d226cc07109b1 0x1c43ee4d7580e2 0x36a60388da88fbb))) (q (q (w 0x341a2f3c0710bcd 0x1c46764d0780e2 0x369e0388da699db 0x1eea5bbc07116ed) (w 0x1c444447bb80e2 0x84603882109113 0x31926d8c0711b8d 0x1c40ed4c6580e2)) (q (w 0x36660388d9883b7 0x354a475c07111d5 0x1c468a4d5380e2 0x235603888d49a2b) (w 0x325a038c0710889 0x30a2222cce10b22 0x7c5e64c9783da 0x35766ae88a0979b))))) (q (q (q (q (w 0x17f44ed83a71491 0x226c0c54a49880a 0x25ac27080ef0e6a 0x23aa4b5c367158a) (w 0x25d46c448eb81ee 0x36ee03c823e9b6f 0x2b5a6dec72508f1 0x36fe25b840511c6)) (q (w 0x1f0a370c6e108ed 0x20443f486e101f2 0x28b6516861e8dc3 0x1b8439182e70791) (w 0x187c21084751206 0x170c0dd82890596 0x2f442fb822903d2 0x132c24882bd0c9e))) (q (q (w 0xb9e47284b71022 0x2bf225ac4ff0969 0x11e4370c7271136 0x6ea481c19301f2) (w 0x28b41368dc18a32 0x194c2ce89030fd2 0x203c4e5836f05ce 0x204c25b88110922)) (q (w 0x206426587c311ca 0x27741ec42e78abe 0x28b413b800b18a2 0xd040148d369207) (w 0x2c1388b7493bb 0x1b8423b42718122 0xf64138861f0842 0x240c3f480f913ba)))) (q (q (q (w 0x2bd449f859d0c9e 0xb9c56b8a49148e 0x204426384910abe 0x64c4728813096e) (w 0x9c63fd84cb0f86 0xf5c18b8079121d 0x1b860c983d105cf 0x239c1538d2d08f1)) (q (w 0x16b43b2875f0dc6 0x203c272836f0aa6 0xb2c3f480f90dc2 0x7a42e185db0376) (w 0x285c5e88af5057a 0x2064138859119c2 0x197426584910f86 0x204c25b88110cc2))) (q (q (w 0x2a0c44988e50cbe 0x1b860cd890e84e3 0x17dc2ed82510375 0x18c4472889317a2) (w 0x9c65fe82710c92 0x3dc3f482d10f85 0x13042a4475f8206 0x286c3d3490384e2)) (q (w 0x11ec393889b031e 0x6ac097846b0842 0x204133412f8326 0x21a40c589cd00fe) (w 0x1c9c44d86e3031e 0xa4c235842108f6 0x4bc0d282d704fe 0x64c18e82bd0fd2))))))) (q (q (q (q (q (q (w 0x63c4348d86825f 0x127c008899284cf 0x15b405083c10856 0x1d3c467847b08f2) (w 0x99c35686af11ce 0x4bc16886610f86 0x19544b684510ebe 0xc7431786510b02)) (q (w 0xf74260854b0326 0x203c51e8817082e 0x255c63d89031022 0x207413884c10622) (w 0x4bc32f8812825f 0x66c3d6412f903a 0x15b403c8c4684cf 0xf7446787510142))) (q (q (w 0x26943ea4271863a 0x34423d3c80f1032 0x240e32885f70c5e 0x1ca41b389db101d) (w 0x145cc44b5896a 0x2d8a394cc1513b6 0x1d441e3856d00f2 0xdbc5228731119e)) (q (w 0x53425a81f71396 0x205c40c87d50ff6 0x160439484b5901e 0x19743308903146e) (w 0x4bc278881d1672 0x19744d347299026 0x4bc40e87290b36 0x197433084b48e53)))) (q (q (q (w 0x2b5c2fb85811026 0x1dfc40e84f11672 0x224c1d88a17098e 0xe225ac729025e) (w 0x69c0d2859b0656 0x121201cc4b71672 0x25aa2fbc88f1306 0x42400547298296)) (q (w 0x1224609808f0356 0x1aac48084df0842 0x1f540c9814b16be 0x22342a783d700f2) (w 0x64c01c87d50e52 0x12dc162854f111a 0x4bc278881d096a 0x9c439840399026))) (q (q (w 0x16042fa865d0f4e 0x28f44088651102e 0x2ce463d880f0c5e 0x1044202854511ca) (w 0x13c440e88130072 0x23a423d4039825e 0x7a411481ba84e3 0x18c42088c69173e)) (q (w 0x131c2cd86510cb2 0x4bc40e803912ea 0x8fc01081d48073 0x12d64ba8548825f) (w 0x75461480930481 0x1aac48084de83ab 0x8f45ac823e8e53 0x208c2148bdc8e63))))) (q (q (q (q (w 0x21a465647a79042 0x237428e49038316 0x1f40c7451d97fa 0x26961be88de92d7) (w 0x8c2359c01f0d65 0x292c1e242318402 0x355c14a8c7693bb 0x1840bc4a4b93f2)) (q (w 0x2d8e2888da096b3 0x129625284a90df9 0xf12254c29505ad 0x30dc5f44b9f862e) (w 0x19525eec5910cca 0x2efa61bc2cb1846 0x30ac10e8bcd18da 0x311e0e78b7f17de))) (q (q (w 0x324263dcd130a9d 0x4444924c9184d6 0x15041d085ea924b 0x32b61f6873d0eda) (w 0x1502598c1131661 0x8c2688c3df09ea 0x2562118c30900d2 0x2a412c4d2d89e2)) (q (w 0x242648483c49b0f 0x6325c7cb8f0b45 0x7a45f64da18292 0xb2c6118ce09b87) (w 0x1400481169847 0x1aa439e85429b8b 0x114c06186f28d53 0x371e22089b28187)))) (q (q (q (w 0x72c2ca82cd14f9 0x285c11489a28397 0x37262ec88bc94fb 0x126445088cd0a79) (w 0x32ec14e4dcb8d0a 0x373643180b89977 0x226c33d4dcf827a 0x35c26e9c1911ba3)) (q (w 0x23dc4e44d71810e 0x375e3718cb29bab 0x32ca6ecc89b031d 0x4f26edc6ad0d32) (w 0x73444e4ddd8346 0x378658b88129bbf 0x2d826f1c0851a8d 0x66c3e14de59a6e))) (q (q (w 0x37a618b87769bcf 0x1fea6f5c07d0f59 0x197440c4ded8cc2 0x149e20285269bdf) (w 0x17a6f8c2390eed 0x284203bc3d700ee 0x37ce15c82b7039a 0x321c31188ed06c1)) (q (w 0x23b61058b4a86c3 0x23c605088f1150d 0x1dda643c1cf0afd 0x3b406c4df58052) (w 0x10a43b340ed888e 0x37e613881909bef 0xf0a2fcc24d0bf1 0x10a42714dfb80fa)))))) (q (q (q (q (q (w 0x37fe2aa88589bfb 0x289a700c72d09c5 0x2abc4fc4a278aaa 0x1d4456c4e038b22) (w 0xb9e173888e9c0b 0x15343ea81a71bd5 0x284c26e84f109fe 0x1c7c48084290816)) (q (w 0x13044ff880f150e 0x164440b8491098e 0xe43318813155e 0x12dc4088893131e) (w 0xbb2509cc17120e 0x7dc0ab862b0cd6 0x19945f887fb0cd7 0x1a7c4808a1306ce))) (q (q (w 0x203c54387270e3e 0x1644214881713fe 0x198c55785d71026 0x130426384910072) (w 0x241c44984b71022 0x205a4ffcc17131e 0xc5c2c0859115b2 0x203c1eb83d915ea)) (q (w 0x1eb443a896b00f2 0x1f5468d8a310326 0x1c8c44d8751146a 0xe407b8b170e4e) (w 0x1f0c25b88110922 0x241c449840b0996 0x27fc40c8c17131e 0x102c1be82e68e47)))) (q (q (q (w 0x1f5451887ac85cf 0x23ac487814900fa 0x139433389cb0ff6 0x204424882e7101e) (w 0x158c26587c3096e 0x64c01c860113fe 0x1c8c40989750a9a 0x241c449840b098e)) (q (w 0x255a173cc17131e 0xe430082e71552 0x1c8e60b8907131e 0x1f0c18b80f71639) (w 0xe405181a907b2 0x204c27884051192 0x241c391859b12ea 0xb9c4c78c1712ae))) (q (q (w 0x6ac3af8ade90eb 0xc542338b3b1192 0x204c18b8b1d074a 0x276c1b384f112ea) (w 0x101440887230b36 0xe430089571556 0x263c48382e7182e 0x2d7c33287d291d7)) (q (w 0xf6403c890f9942 0x23240c9887511d6 0xe9452383931676 0xd9c26e87351136) (w 0x1804555840513b6 0x204c01c842909e2 0x2044391859b12ea 0x263c60b8957120e))))) (q (q (q (q (w 0x243c409487585ce 0x2cec464819300f2 0x1c8c2cd8975080a 0x263c60b8957120e) (w 0x7405948c985ce 0x23241ec8b9b11d6 0x226c43a85fd045e 0x10a426e83930e6a)) (q (w 0x204c1b38a47074a 0x166c59d897513b6 0x255c2788aab0e46 0x263c01c8601080a) (w 0x20441738c17120e 0xe3e1d2838e845f 0x137c3fd814d0fa9 0x40c23d871f1202))) (q (q (w 0x6ec1198c370fd2 0x26343328bf1043a 0x2aac27889e711ba 0x10a430082e70a92) (w 0x241c4c780391026 0x27543e14723982e 0x254c23d81210fd2 0x1a9c34f88e702e2)) (q (w 0xc0c48287350e5e 0xb9c3ea814d165a 0x241c4c780390852 0x1fea090c813182e) (w 0xc5423281210cca 0x153c0c9838f0e46 0x2aac40b831d09e2 0x2f94117880f0c02)))) (q (q (q (w 0xe440882e70a92 0x5c660b8907131e 0x279c1d2820d17e1 0x1fec0908465062a) (w 0x64c5f281710cca 0x205c18e84f10a9e 0xe430085491556 0x241c4c782e7182e)) (q (w 0x5c6408822f101e 0x15240b88aad12e9 0xb9c60b80390c02 0x2ce20b8c907131e) (w 0x18042a48171155a 0x263c1738c170072 0x289c40c4171920e 0x166c4ba88130852))) (q (q (w 0x203c40889a70b02 0x2aac40b84f1045e 0x305c01c86010a92 0x5c4483898f05ce) (w 0x11ec3af865882e3 0xc74050870d11ce 0x203c4088907102e 0xb9c03c83dd045e)) (q (w 0x6ec2ec85f8871f 0xf1418b857d03c6 0x154c3058779119e 0x1884319865913ea) (w 0x241c01c838f13f2 0xf74117880f05ce 0x263c0b888e50822 0x204a1c7c079182e)))))))))) (q (q (q (q (q (q (w 0xe3c21485f98cc6 0x305c483898f0072 0x324235438f9022 0x24ec54c82bb0c96) (w 0x151c08187e90572 0xb9c48380390c02 0x3bc60b898f11ca 0x4f409187c28a8f)) (q (w 0x2ce423284670242 0x3bc2a3854b09e2 0x23c4332847b0ff6 0x6f433188130852) (w 0x1c34473874f0ada 0x205c00d831d0142 0xe3c2c085910b3a 0xb9c483803900f2))) (q (q (w 0xf74117880f1022 0x263c0b888e50822 0x296464d4121982e 0x1c9c38f86e30eea) (w 0xe4081826108f6 0xb9c60b8907131e 0xe3e61f81ba8247 0x151e48a86550c66)) (q (w 0x24542a382cb071d 0x5c447281230fd2 0x19943fd82e70242 0x204433188130852) (w 0x305c483898f0072 0x18cc0f1838e8247 0x16444fc8d570afa 0x48c18b831d102e)))) (q (q (q (w 0x204417389070242 0x5c4472822f101e 0x205a090cc17131e 0x263c18b831d164a) (w 0x8bc4078811120e 0xaec1c881168247 0x6f43f4864505a2 0x18342b7825b04c2)) (q (w 0x1c2c38687750e9e 0x20642aa81230816 0x194422d86211552 0x199c3fd88e505ce) (w 0x4842b18a55102e 0x5c420880390c02 0x263c483822f182e 0x6ec126894c8723))) (q (q (w 0x2fdc1c883c500f2 0x48c1ee880f0cce 0xe430081210ac6 0xb9c3288633045e) (w 0x263c0b888e5120e 0x28fc2964391982e 0x18841c888130852 0x203c40882e70ca2)) (q (w 0x205c2aa812307ba 0x1044300856314aa 0x48440c822f02e2 0x305c483898f0072) (w 0x1c4403e83c48723 0x102e2c085690ea6 0x1eb41ee880f0722 0x205c2aa8123082e))))) (q (q (q (q (w 0x1044300856314aa 0x48440c822f02e2 0x305c483898f0072 0xe4420586588723) (w 0x48c52a88170aaa 0xf74117880f05ce 0x5c420b87ad0822 0x263c01c86010ac6)) (q (w 0x48440c8c17120e 0x306c5d886688243 0x180403c82411b76 0x17d421c84350072) (w 0x305c472845b0ca2 0x263c17389070242 0x30419086cc8247 0x15a44cd8045042e))) (q (q (w 0x138c63385ad0c22 0x24043ae87750e9e 0xdbc2aa870b0e1a 0x5c409183c282e3) (w 0x203c1ee85a906de 0x10d44098421102e 0x282422d86510b02 0x101401c8601155a)) (q (w 0x48460b898f11ca 0x37aa091c2e7120e 0x263c202880f082e 0x19ac5f84171982e) (w 0x1ba448084e306ce 0x5c445481570d56 0x48c40c86650ff6 0x10d422d88130bde)))) (q (q (q (w 0x18045568a090842 0x241c17381210072 0x305c4c788e5080a 0x24244b541238326) (w 0x1214077831700fa 0x64c0918a4b0912 0xb9c09080390c02 0x105c3d683dd120e)) (q (w 0x305c4c78405101e 0x2a2c5558d388247 0x2ab420288e50246 0x305c01c86010242) (w 0x48e4c7890705ce 0x2aac6db888d0015 0xe43008aad0a92 0x241c1738c17131e))) (q (q (w 0x18c0b8c1230242 0x2aa42ce89250596 0x2aac6db85f71342 0x116424481290356) (w 0x152423286550a9e 0x48455681231676 0x241c17380390c02 0x31aa031cc17131e)) (q (w 0x6e465c807504a6 0x26840d5806305ae 0x119424486550252 0x2cec2a7831308b2) (w 0x36dc2fb8aa90b3a 0x18040908aad1556 0x15244c789070072 0x18e1738c170246)))))) (q (q (w 0x2dd405182d30355 0xa6c48581aa80eb 0x1d405186550c6e 0xf5c051803b02e2) (w 0x18c28e8315158a 0x22342a78b3b12ea 0x2aa42ce8aab1b6e 0x48455681230a92)) (q (w 0xb9c60b80390c02 0xf5c047898f120e 0x36dc0318315158a 0x2ab409185491556) (w 0xe430082e70242 0xe660b898f120e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,1324114368224616471),(11,846849518089030855946956030024),(12,59485062437019035034756677438475403335),(13,114910240563337),(21,8523328107792261324935),(24,65289410570967669760229511),(27,4888595568657767060404891605606545),(28,129),(56,9150620989088540393569),(59,40047192331988312521137636160897663115),(80,12322888959833724805134),(82,71334740848004539675189385),(97,28110587807869520008265734),(99,8117414157133615882380),(118,329429556983314167756427346892381201023123),(140,117659959230615),(141,13577312604388663763017),(151,8486322025807008301223),(152,604180330333784201347477020825),(172,27202970889757340920266758),(179,981870491076845706),(180,119859250954395),(181,123709286916303),(186,121508719665298),(193,856757874586225719177231654945),(196,9187577558973267247304),(197,157232310468630),(198,157232310468622),(199,157232310435854),(200,157231907782670),(204,123155772473377),(214,554660008236408864685138469000),(217,222104838832168),(223,13208413748962376736809),(229,72846303851798961763590289),(234,69520835506151446361014406),(237,74962256289190918019350625),(243,74962330121229603585056975),(264,74961887142613322904313953),(277,544750745893543643508466991252),(280,8707705472689861009553),(307,9663946777),(312,1292580927314640918),(354,1094496220117393614),(365,136351858475160),(366,3449203),(386,34759827421229969580310534),(390,220457719136328),(401,596753293527842446849910907019),(403,14462706763836066160646),(404,827042477460455760500823244872),(406,1040448076048335047),(414,65894353330339971014918343),(432,316949224306261705258512359446),(433,1049431081818857606),(434,8302021240249109840075),(445,56831271429371022594851252093598687308),(455,1085496714893525134),(461,1085487920612253835),(473,995390085313699978),(480,1504246261309063238),(481,1504246261309063182),(482,1504246261309030414),(483,1504245711217672206),(484,1914089222441615402),(485,136351858401432),(487,544759813907237043329574289551),(489,7933036814230610911367),(505,614091105900292572028834799814),(507,29017319088589939268976656),(508,8966131047950527881366),(512,1121528814205788361),(518,8302003221998886633617),(525,1008923428546789520),(527,72543814313632103021019278),(543,1058460275534078091),(546,9187568552323835166900),(570,1540279456911474758),(571,1540279456911474710),(572,1540279456911376406),(573,1540278906820018198),(594,1837521980254421017),(596,1103483625746530456),(598,36271058496239748084465688),(602,1013430327178821832),(609,1085491220019675289),(614,1121523314298642585),(615,9150634522432981614804),(620,4722803382067117948953),(622,1558296054712647754),(623,1558296054712647706),(624,1558296054712582170),(625,1558295504352788506),(626,75264524642109967430238414),(627,133055739748507),(641,1837521980522823709),(643,3948013102772791779342),(646,8892384612849502888155),(652,1121528812595183789),(655,63778184716348),(656,12618009843415447429145),(657,12987052816778924777545),(658,38689205310393581574504470),(659,886437914210985293532225134690),(660,4722776353870404911121),(661,1558304301049856011),(662,12322906976431257542726),(663,15090724729618744590346),(664,1585320400987529296),(670,12987084341976316444752),(671,12987084341976316444704),(672,12987084341976316379168),(673,12987084341976047943712),(685,224308023345251),(686,73450914556265487358607560),(688,8043708236831950323793),(709,1288077325875019790),(710,36271648864101102147436584),(711,891425031574052344718489616454),(713,132506654941329),(719,1085484072322023622),(720,9187577545777181294761),(733,130305953980587),(743,1657386792259428429),(750,8855504637145870639246),(753,1080993118621917323),(755,38690090848697360554065999),(761,8486466158036507517062),(764,1925210),(765,132505044304017),(771,114852675747837181495312435),(772,108203104070562660382826534),(775,118211594076249),(777,123155504037921),(779,134704335896755),(782,576514084792107040),(789,1558296054712647739),(790,36272091640008665385730100),(796,5030639288877022623496438497558675),(798,132503433461929),(813,1121528813869506649),(829,3539072),(833,13577348635934797389872),(836,213856219643910),(837,8486466158039661658246),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,222652312666118),(842,224851335921670),(843,1842038771873669164),(844,3449143),(845,3481969),(846,3514655),(847,3547451),(848,3383424),(850,113811265994887),(852,10589007612393806233632),(856,1121530462063755417),(857,1089990971020664967),(858,2103172047373022330904),(859,218256548134952),(860,3394610782212584636438),(861,216059672625224),(862,3187015),(863,55616380669045303061651592),(864,3186983),(867,3350823),(868,3186987),(869,3910943954999190028298),(870,2140020494574620327942),(871,2711851),(872,234214121611264016),(874,3186995),(875,17531416866987303042629638),(876,1117012562409168989),(877,3088695),(879,856689267197407851383156326406),(880,3247018808625047150606),(881,3547447),(882,8855450582408893153424),(884,3416379),(886,1711434386572542012),(887,15033630753),(888,2990435),(889,3099395317538511470598),(890,3318099),(891,27506272503542194532073478),(892,222656742391880),(893,1288077325875019802),(894,224306009833544),(895,3394610777814538125334),(897,30830486416546749686562822),(898,32039633624114613744893962),(900,3023183),(903,4722776353871411855374),(904,3514703),(905,1013430323420274833),(906,2454453841690544221455374980022290),(908,7896143326083057901707),(910,3383639),(912,316947410253449497213042688022),(914,3514711),(916,1292583676697788442),(917,3383643),(918,2842911),(920,1049465169229775018),(921,3514715),(923,29017651170518961222123548),(925,53332421574688),(927,109412029908202684592807978),(928,109415387251655096578826282),(929,3984933613069542883357),(930,576493741612089370),(932,576509136654090295),(935,3449191),(936,3481959),(939,198467486580808),(940,4543799540227452726747481758023706),(941,36574249303445074409619530),(942,3416427),(944,3481963),(945,2974031),(947,576511335945879578),(948,7707632597100673135379230344486984),(949,38688983926947801589170246),(951,123159933321309),(952,70370891874326),(953,3023201),(954,3416435),(955,8634058125027579117706),(959,121510599155912),(960,100949254004974105169363023),(962,3449209),(963,1040449725315760270),(964,36574249204355436173115448),(965,13577312603838975057999),(966,4169446096402129739835),(968,66528171753532),(969,70376529690716),(970,8486475169637500305608),(971,508960090381549647),(972,6494024117452704669832),(973,14698340487),(974,3440768),(975,3473536),(976,38689869442725882091987023),(977,74962293200719307437859016),(978,2842752),(979,104580127140965141401460814),(983,1080977169931051089),(985,1058472370632253579),(988,1558308699096408093),(989,7140022264638931450027757563289632),(991,117659959230487),(995,4722848418613416288282),(998,8634085150470546735193),(999,1117015863091470423),(1005,10470228001),(1006,614091408353108355086780399672),(1009,111829881547431942942285874),(1014,1085495067438088337),(1020,9150593984536427307062),(1022,131955220815950),(1023,132503433453707),(1029,10469777501),(1049,1062225701984066208323351543830),(1052,114363102224523),(1065,599232500292500697545736077446),(1069,1094501718279258295),(1071,1094501715326402695),(1072,100949475365906288218857546),(1073,14832836817),(1074,113813011112078),(1075,9150621011627119288416),(1076,1288079525166710806),(1077,1058459725644046478),(1078,113813212446865),(1079,1008908577555570715),(1080,13208386729564038815782),(1081,119311441690777),(1083,13872496542763753201752),(1084,2892063),(1085,172627285393437),(1086,1013428676904296593),(1087,66528171720760),(1088,576514084792041504),(1089,576514084523606048),(1090,3099395317540793450536),(1091,4722884455657577693222),(1092,576527279736946744),(1093,544999334170386520),(1094,972895730972352647),(1095,1085491219147604166),(1096,977397681265098894),(1097,136904298930380),(1098,7933045819780329840787),(1099,62129588469840),(1100,116562259992721),(1101,3547423),(1102,129205166981262),(1103,101167351906439),(1104,3506304),(1105,576491542320398358),(1106,101167351095319),(1107,968386083560824967),(1108,1288079525166710798),(1109,8043712770668483002454),(1110,1013423728900579470),(1111,940939013525417476616874319901),(1112,1711434386102509621),(1113,1085485721589465289),(1114,118211527385238),(1115,1288082823433101326),(1116,102266997989527),(1117,88521223381088),(1118,1121528814205984944),(1119,1040449725315334286),(1120,127558852821175),(1121,1017879494000427062),(1122,1121523864993988761),(1123,1121523865665077401),(1125,55314591967526261657600136),(1126,3514721),(1127,3481935),(1128,9187564039926302974112),(1129,120407060603014),(1130,316941969902793790644325793824),(1131,53332488683552),(1132,2580767),(1133,102814874558598),(1134,132505983885488),(1135,1040449725382910154),(1136,9150670557827942711496),(1137,9187491979034602627275),(1138,132506252378321),(1139,3449175),(1140,2810143),(1142,8671005645374336647302),(1143,2547999),(1145,127005875388566),(1146,4722803379867625242649),(1147,3416445),(1148,4427475311459307946008),(1149,213310893555784),(1150,128658296430691),(1151,4722803382616337235985),(1152,3416411),(1153,10552375365460568571926),(1158,1013423729370775712),(1160,127558852591799),(1161,127005875323022),(1162,1121528812863414441),(1163,133055537406035),(1164,12550070355),(1165,15771295827),(1166,13208413754460270542886),(1167,8634085096041432768608),(1168,102816149545099),(1169,113812004274315),(1170,972895731307700371),(1171,118211795427475),(1172,9150670557827942449320),(1173,70370891841550),(1174,132505715417264),(1175,1080987070167130256),(1176,968388282986643591),(1177,123709555318944),(1178,65289669010057027776749704),(1179,113812742193233),(1180,5030617005654120920731282910216344),(1181,8929174493463661822102),(1182,1666398390298755122),(1183,1053944579265749130),(1184,1053944578527314058),(1185,986402131606552718),(1186,132505379938511),(1187,85222285721734),(1188,1013429776415981724),(1189,7969930299079226622057),(1191,12684992654),(1192,11409891470),(1193,11585073225236054728730),(1194,108208048433055081740124230),(1195,1085491220020134095),(1196,1711429987989159996),(1197,136351656902713),(1198,8929237561452778873033),(1199,1657386792460615728),(1200,123709622509772),(1201,8486470663288824971398),(1202,119310837670039),(1203,12987016787981636993041),(1204,1013428127551529110),(1205,1288072926284922897),(1206,136905573990569),(1207,118211392749703),(1208,10469482555),(1209,8634008573885799284871),(1210,123709890977992),(1211,118211594215559),(1212,1288077324331466777),(1213,995413729243398294),(1214,995413729243439254),(1215,972895729294188615),(1216,1080963428250878096),(1217,121510196502728),(1218,1121529363693240532),(1219,828762948898070675),(1220,4722848418613416312911),(1221,1121514516997619865),(1224,53332421525578),(1225,27506161805062804009533446),(1226,1121520016703504534),(1227,8855450584058294812829),(1228,130307833176236),(1229,7505387856700126030729720984199195),(1230,73752592532275843088703636),(1231,1630365194696540234),(1233,1121528813870252208),(1234,8523382168583667310797),(1235,1085496168627806416),(1236,8965941876972418564230),(1237,1040430481446068370),(1238,38689205292379183065022486),(1239,1288061931168702486),(1240,1080992568462647392),(1241,1040449725517127830),(1242,1558298803491651610),(1243,114363102093451),(1244,316941969902793790644325449754),(1245,32039412254177976394006534),(1246,1657386792259280973),(1247,576504185160384529),(1248,13577312604388730871887),(1249,61057026490673648194666635),(1250,12987052816778052313120),(1251,36573880323514957748928556),(1252,3408000),(1253,126458200178759),(1254,1396163716999209010),(1255,576493191252230170),(1256,1103514964042612871),(1257,114363102478471),(1258,1121530462130856089),(1259,932356186828890247),(1260,62129588273200),(1261,8486466158589753508040),(1262,100953275899579284265820174),(1263,8855419053355559501905),(1264,75264635363109005894017224),(1265,1121520017039089872),(1266,8486488679886492393677),(1268,13208413754460270772294),(1269,824256049930616982),(1270,616566985868164852638689968280),(1271,1040455771153162409),(1272,1121523315976364201),(1273,128106460790951),(1274,8560329705974331457736),(1275,127008761307271),(1276,1121530463808970968),(1277,1121496923670519958),(1278,8671005660219488985293),(1280,123709555343393),(1281,1080992019110232231),(1282,75264561576132708304052391),(1283,1558296054712582203),(1284,75264118786712700272099528),(1285,1121530461929537689),(1286,4462635249165255837419295248351370),(1287,73752592536779443454320793),(1288,842273747645841542),(1290,1040450275608510671),(1291,1121528814205984976),(1292,1288072926284955665),(1293,10551947485560401297437),(1294,13355951674954057736271),(1295,70730683825120790760251596),(1296,8634058125577939419334),(1297,1085496168627699916),(1298,224855966539786),(1300,9187573055923462799573),(1301,1558304301049831453),(1302,604188189753717388217981264050),(1303,1085491220019650705),(1304,123708816728209),(1305,127558852591655),(1307,9187564044875917402320),(1308,986402681496641678),(1309,1040449725516660871),(1310,9187573055923462873301),(1312,130304208887976),(1313,12618090910408166268998),(1314,12765628834750780792858),(1316,4888640139939974774716667598012592),(1317,9187568552323835429075),(1318,9187568539678377894089),(1319,96768433021074),(1320,1288077323928805393),(1321,4464639049123836264488),(1322,75264524642109967228846280),(1323,8966158069548157690003),(1325,108203104088588605979287631),(1326,190221619183645),(1327,9150404799263593086998),(1328,14020070494803673833564),(1329,8929206035155875692742),(1330,1085494518957547718),(1331,1085494518957662409),(1332,1842015679511912458),(1333,1121523315976626377),(1334,132506990485703),(1335,34458149440711615975153682),(1336,972895730301067417),(1337,1504253408134668358),(1338,123624987840968476690931730),(1339,1053956124741918855),(1340,1089973376687194247),(1341,1630361895557636173),(1342,1121528813870252205),(1343,127008761258150),(1344,15033663521),(1345,1085491220020101280),(1346,225331384385924658206475477010),(1348,12322934001327489499150),(1349,1085491220020125856),(1350,1089990971021205705),(1351,8929264583050610270409),(1352,1085496168560730313),(1353,118761684885527),(1354,121510733349021),(1355,297137346941367964621597106216),(1356,8929061901822569136274),(1357,1540294300318351379),(1358,1121528814004502732),(1359,136903762043084),(1360,1121523315976560841),(1361,968382784086392978),(1362,8560329705974532849870),(1363,136903761952921),(1364,1121529363693281496),(1365,9187568552323835470040),(1366,1121529364297220297),(1367,9187564045425740357849),(1368,8597223179276330131606),(1369,136905439715529),(1370,2140056523923073073162),(1371,576524531696156754),(1372,118211393020039),(1373,842273746773524627),(1374,1121529912375042229),(1375,134706416484541),(1376,1121523315305275561),(1377,65288746528717261354746001),(1379,75264561576132710451806408),(1380,132506990280785),(1381,1085496168560664777),(1382,65289927079803932852248712),(1383,8486475169637231820883),(1384,9187573052624927908041),(1385,9187564043773251289260),(1386,1044962122311327951),(1387,8486479672687237652682),(1389,1121515068766748853),(1390,1058459725174284427),(1392,968374537145335946),(1393,132502560841867),(1394,13208620921142909927527),(1395,64383048328715367900954771),(1396,72846488553456568914010314),(1397,113808983597131),(1398,1612398074985767010),(1399,1950108670390173718),(1400,118761349890134),(1401,1094493471136735379),(1402,1085496168627699915),(1403,9187564043225576104141),(1404,9187564044874642219212),(1405,1117015867454570701),(1406,10551947485560669921312),(1407,113812742193227),(1408,133606837706953),(1409,1121528812594897041),(1410,13355924648406880313355),(1411,1040455772629557383),(1412,1089990971155439762),(1413,8523368657784717525126),(1414,1040449725315375251),(1415,9150666051479267909830),(1416,1544798451580682290),(1417,1121523315305160857),(1418,130306356682952),(1419,12618090910408166268950),(1420,12987016787981905813536),(1421,111225898316026437949849648),(1422,34760011924705551143452694),(1423,100949475365900790123339790),(1424,576493741612023834),(1425,8892375600151817486536),(1426,1121528813870399686),(1427,134706416558269),(1428,119857236893723),(1429,1121523863249158325),(1431,116009685147786),(1432,972895730905047175),(1433,14020102016151365050397),(1434,544750442739634438176733528204),(1435,224854087524358),(1436,123709890822301),(1437,1013428677374443677),(1438,129206509478033),(1439,8744693553474032943246),(1440,127005405356167),(1441,132502560841870),(1442,132502762373262),(1443,113813011087499),(1444,981904030141407378),(1445,1035927981263011974),(1446,109412816633991),(1447,9003105606938620502163),(1448,8633913996643887579305),(1449,132502292406414),(1450,1013430876330262673),(1451,8117409665079062012051),(1452,66496823744058005491163275),(1453,127005405561001),(1454,544755278406032920444406988938),(1455,1288079523354746894),(1456,113809252540550),(1457,8929264586899236511901),(1458,968374535333232778),(1459,118209782145162),(1460,1121523865061097589),(1461,1103514961828012178),(1462,972895730300936330),(1463,1089998118115131558),(1464,69521315270132644193656966),(1465,8597218681173321253006),(1466,132503232192680),(1467,10551929455767185498137),(1468,98416425255046),(1469,14020102020550418202669),(1470,1049465170840576134),(1471,127005942538390),(1472,1040455773166624934),(1473,70428415458710186940809350),(1474,111829918476942290041921591),(1475,1878064824006098994),(1476,11437499272096421175334),(1477,977399330801049742),(1478,936862535705018507),(1479,8855486620552029077654),(1480,127008760782983),(1481,1085496166949920910),(1482,1121528813870399654),(1483,8302030247448095752349),(1484,1053963823470960778),(1485,1049465171377447046),(1486,1035947225669755014),(1487,1504311682318065678),(1488,111225898279992691517685777),(1489,119853277708320),(1490,1540279456911474743),(1491,15033565217),(1492,1008892084880891931),(1493,1657386792527921232),(1494,2877773149089082458118),(1495,56826413423925238221193362),(1496,102815814008966),(1497,102816418193576),(1498,8302021239699354034383),(1499,130307833077932),(1500,1085496168627437740),(1501,119853948723275),(1502,136351858450599),(1503,8523413693231168536710),(1504,129206509420683),(1505,12416532649),(1506,127008760971335),(1507,995415378779332754),(1508,837764649587949706),(1509,1080977166776803345),(1510,100616723685511),(1511,8929264587446643253417),(1512,1085495068646342832),(1513,12987016787981838319633),(1514,73450730012249808406995078),(1515,118209782366343),(1516,119857237205085),(1517,1117025762320228430),(1518,1121528813870080169),(1519,56826413423925238221193367),(1520,8486321992267675230262),(1521,27506272503543844001349638),(1523,127008761053319),(1524,127558852501670),(1525,123709286916241),(1526,1089973376754573481),(1527,127005942538416),(1528,1062978720112394410),(1529,8670983143871089336523),(1530,1085496168560328873),(1531,128655344214185),(1532,945838393240854617),(1533,65289410570967669760229521),(1534,1085491220020134100),(1535,8117553800061904306330),(1536,132505379938449),(1537,9039918025895102906524),(1538,4908912642396202648349303235002568),(1539,1117024664621359272),(1540,131957033476281),(1541,136904701657257),(1542,981896331680506002),(1543,1058466322915647630),(1544,114363102478481),(1545,123708951314577),(1546,4746653366473757432139193024839814),(1548,9150422813659485626426),(1550,1040449725517127703),(1551,1080981022584717456),(1552,72543851202621599353782416),(1553,9187564043223428407462),(1554,972895727415115923),(1555,8597218685024632193230),(1556,11812520075),(1557,8929061902373466046630),(1558,941344690761965702),(1559,1085491218744606873),(1560,15637749902),(1561,7600761199081552486428),(1562,8634058125027780444298),(1563,1121515066753458342),(1564,8855364996965891448886),(1565,1013428127618662560),(1566,75263159357832243644145800),(1568,1067481767030948006),(1569,130305752514731),(1570,74962293200719305290121384),(1571,599232802376341104124293972141),(1572,8523413690482456576143),(1573,75264561576132710787383496),(1574,1053944576916668455),(1575,7969961829224621981831),(1576,101167351849095),(1577,4746653365566915461945481910894726),(1578,1013430876867133593),(1579,16242204843),(1580,9150666051479267508390),(1581,127005874790471),(1582,8265069165717538734161),(1583,828762948898177171),(1584,1053967119656853683),(1585,968376736571383955),(1586,12766200861180406939674),(1587,13355924648408021327914),(1588,1121528813467541680),(1590,16242204859),(1591,1013428127618302105),(1592,1013431426757615773),(1593,9150666051479267631272),(1594,842273747646120104),(1595,134706416476340),(1596,108203325485551235583762502),(1597,8892344074954157195424),(1598,13872496542763753201720),(1599,1841985993033531402),(1600,6899906541816393212058),(1601,6899911046515666509959),(1602,842273747109200022),(1603,127008761233591),(1604,136903225057464),(1605,1103498469489172659),(1606,6899906541816393212043),(1607,6936818046012461760659),(1608,968375087236817043),(1609,127005942538418),(1610,1085495068646301872),(1611,128104447393931),(1612,1121529363692978356),(1613,11437499272096421175318),(1614,111610229284998),(1615,136901614297260),(1617,1292596872448065586),(1618,8265123242997524987979),(1619,8486344547101800751238),(1620,118761685925911),(1621,972895731106586825),(1622,124524082295749764014538784),(1623,963872585039691799),(1624,3473521),(1625,1396163716999208998),(1626,968358042658816138),(1627,118207768879242),(1628,1121498024188764299),(1629,614091407504369007302144311444),(1630,4543799557155107736773363735101585),(1631,1013431426757140633),(1632,123705595469969),(1633,8744693534779314937998),(1634,6936696433977169379421),(1635,222657614946376),(1636,224306882388040),(1637,6863017558368784269427),(1638,9150666051479267491982),(1639,114363102445583),(1640,827016490425324027076103684110),(1641,1914089222441812010),(1642,136904701427881),(1643,113811266027659),(1644,8634008573884658434183),(1645,1040450275608486038),(1646,7453281838030795161739),(1647,213858971246598),(1648,1121530463808970936),(1649,1121530462734844057),(1650,75264524655624065786445995),(1651,16174710961),(1652,1013428677307007121),(1653,1013428674152865937),(1654,846820508149126327687409426454),(1655,1396207697397170198),(1656,7708172342584394489531290641326106),(1657,9187573055923462873297),(1658,8486515704233438339277),(1659,96768432914471),(1660,1013428677642551441),(1661,213858702778378),(1662,1013429227197423769),(1663,3579078221850168524822),(1664,64684246671374755394920582),(1665,70727916245988002899427342),(1666,1013430876934668495),(1667,74962330049164858022953020),(1668,8302025743848803926161),(1669,1121528813467697312),(1670,66498926925102680015872140),(1671,123709823328401),(1672,106390194929469433955590176),(1673,1085489020795486384),(1674,1585329197751664657),(1675,1121520016233693344),(1676,9187491980133442781341),(1677,1121520016233332893),(1678,127008761372807),(1679,72845455256526777952116878),(1680,4722884455657577725994),(1681,103916131229862),(1682,1094492919300546707),(1683,1121520017038999712),(1684,10551929466763845304337),(1685,103916399558813),(1686,1711489362019835964),(1687,1121528812326486185),(1688,113810863366283),(1689,1121528813870096557),(1690,1121523314768093296),(1691,113810863341703),(1692,8486497687635838484680),(1693,1103503417291497651),(1694,16107962497),(1695,75264487744115471537578184),(1696,1080961228623446157),(1697,1121528812259319953),(1698,95119165497486),(1699,102815948218510),(1700,100616656527502),(1701,1121515068766724249),(1702,38689205310399632579715104),(1703,12618550336945597931607),(1704,6936682921528617173085),(1705,576510784042172438),(1706,56825306493165181198278796),(1707,1121528813870317752),(1708,981902378725490711),(1709,27506161791550352840015878),(1710,576510782230208526),(1711,4722803382066446860314),(1712,6493974569610130817105),(1713,72845418363038630533013646),(1714,837769592356388891),(1715,66498483964537087903039633),(1716,39216688545572550453213186462837874828),(1717,66196547657538609962229900),(1718,55617266144289887205113992),(1719,1094492919233421465),(1720,62871780292669494613074056),(1721,75263602219316446341030067),(1722,4722884429816101527578),(1723,1121529912375025817),(1724,1121498023584923801),(1725,1080992567254687822),(1726,62871558931738411075223692),(1727,1085496168627544240),(1728,1053962166686457949),(1729,118761685377159),(1730,127008760193063),(1731,8855378505021028368525),(1732,69521389070625237620080840),(1733,986407080079843475),(1734,98967926169768),(1735,10201341985),(1736,34457559077345613054541847),(1737,66800715464475091397607563),(1738,940906974040069925068044091452),(1739,34759975017706603835293718),(1740,4722875442959758254112),(1741,100949475365906288218857486),(1742,9150593986187239162008),(1743,8117553796212875042955),(1744,1288061931168702478),(1745,596757829619378413292138127536),(1746,981886983817609243),(1747,10552519480646496944150),(1748,576524531562012764),(1749,1040455770616176806),(1750,1040455771018895529),(1751,986402131471908998),(1752,8929278100440655380518),(1753,7896044216647773003834),(1754,7895909108658951888924),(1755,69521536658088626178605256),(1756,435805674616520401644369838214),(1758,1932092624492609558),(1759,75264524637605818181296335),(1760,9187564032779745657000),(1761,1089973376687415465),(1762,117657945956491),(1763,8523382168583599734931),(1764,9187564045425672847533),(1765,544988887400505424),(1766,66801158213357756927279240),(1767,4482848325663525781442146834940040),(1768,2351232),(1769,70370489188366),(1770,3121280),(1771,1950106471165780006),(1772,238046415077390),(1773,1292580925569687590),(1774,65287787225962336526409864),(1775,1058448729051349127),(1776,12618554794363924963350),(1777,102815948218507),(1778,932338592495321231),(1779,10200817681),(1780,8634058125023820988487),(1782,1990714),(1783,1990762),(1784,70730204160225930078642314),(1785,842274297670189194),(1786,70730204160208885702017159),(1787,4722884447410435317786),(1788,3210102802479558344718),(1789,1504246261309063185),(1790,12765664862997775466522),(1791,9150638968851158327395),(1792,1292583126337929242),(1793,9187577559523358728417),(1794,15680250435441118732358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456432,get4 s2456432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa444b6821f0375 0xb546bc40638caa 0xc5450b89fc80eb 0x8f2051c401128a) (w 0x23a423b4121825e 0x4be3998a448247 0x5c63e180f90fd1 0x86e10d821705d9)) (q (w 0x111a117cc270ca1 0x9468042e7980a 0x23140fa81450286 0x245412b82d50066) (w 0x380445443918b3a 0x10a426f440b82ae 0x1476214847a8823 0x151e6d389031001))) (q (q (w 0x1e722b7c49b1105 0x17be306859d85ba 0x17de4fa83510ae9 0x6ea322c6a10ed9) (w 0xc6c2b4464b840a 0x19ae39288a08637 0xe641bc86cf03fd 0x18ac27182150092)) (q (w 0x1a7c39982ef05d6 0x55c308877d0ef6 0xde60cd892a83ff 0x11ea353c2051a89) (w 0x375433a46cf8e4a 0x64423983c68e17 0x2e1c4e444738e22 0x138c2958d5a8e1b)))) (q (q (q (w 0xc6448084fd09f6 0x1dac4e48989063e 0x11ea18cc42906de 0xefe2718191077e) (w 0x1e7a38fc4090bf9 0x2ce426143c98792 0x42c4654723985e 0x13dc29f402f805e)) (q (w 0x1d7e1b788fe8ea7 0x1de6035840f0171 0x3aa3bdc2530e3d 0xa4459540eb88ce) (w 0x1944254865888cf 0x21d63b0879e8953 0x1c2e2e2867f0e15 0x2d6a464cb9f0af9))) (q (q (w 0x1e7a465c1c71b56 0xcb2474c56b0ea2 0x22641eb83d906fa 0x23ae06b827a865b) (w 0x21f2478c3f50a81 0xf9c2a144c98992 0x23fe01c86a090fb 0x15e2481c1d11a6d)) (q (w 0x15e612085ff079a 0x241657a823707ad 0x2282391c1a50e45 0x8dc1ec49078e22) (w 0xf261b783c89213 0x3192485c4f71101 0xdbc271490f922e 0x1fac3fa8429122b))))) (q (q (q (q (w 0x18fc5c249178fde 0x1b8c0818ba51936 0x1cbc16e88e70e6a 0x25d42a5463f8852) (w 0x1cd64f488168e5f 0x253624984970df9 0x1bf23c0c9070f01 0x22021f0c3e507c2)) (q (w 0x22821f2c6810a12 0x263e18e898d9b7a 0x1dfa4d0c6230f25 0xd4e1eb83d906a6) (w 0x279e4f184b71b6d 0x244a4f4c555156d 0x7a461449f59722 0x90c042825893fb))) (q (q (w 0x13fc3c849ff9852 0x289e01c89c89427 0x101c046835319d1 0x1f8251ac4070a9a) (w 0x21d42d94a3f89fe 0x290c6ac84788b67 0x273e13089ce90eb 0x2d6a523c67f1141)) (q (w 0x23640c84a5984a2 0x28a46cc87b0292 0x3d46a940a38bae 0x2b160d18bfa950f) (w 0x4fa56cc9970831 0x5da04fc141013e 0x9c42c54adf82b6 0x218c6894b2b8206)))) (q (q (q (w 0x9d464b8c98965b 0x2e1615882ad04d2 0x1a6c2f687af18b9 0x2fa42c0818f0d5e) (w 0x2fbc22282451036 0xe4047807901de 0x35ca3d7c085174e 0x32642d1831106be)) (q (w 0xab41afc26904ea 0x2dd65ba823c970f 0x9d45c287af170e 0x82415882ad04d2) (w 0x9a431e8b748f5f 0x34ec6108c8a96eb 0xd7c62384b70caa 0x2dd413482750376))) (q (q (w 0x2e141588209055a 0x9a6042808f0f5e 0x276213ac5550bdd 0xbd4121435f87ce) (w 0x1ebe58884768bdf 0x20a441387e31041 0x2112416c823105a 0xac42f7491f923e)) (q (w 0xab61568c510bdf 0x2ce451881a71a4d 0x147618e851c9623 0x2042156c2ad1421) (w 0x45a5bac81d1bc2 0x17ba5c2ca9f154e 0x1132134c2ad04d2 0x2c2432a82ad88b6)))))) (q (q (q (q (q (w 0x2e9c0af8b588bdf 0x22a25c3c1931502 0x13dc35c4b9f9ba2 0x13dc3af4be58852) (w 0x2fee27b8d4c8ebf 0x28a467084c505ad 0x6d40dc8b030c5e 0x30166798a7c85af)) (q (w 0x338260bc3eb0789 0x2af260dc2cb0c62 0xb2c1368631145a 0x231e16888c6945b) (w 0x196207cc0f908f1 0x244c2f94abd9126 0x12045ce45f380b2 0x2d465a881ba9843))) (q (q (w 0xe8e1ed83a307b1 0x1d1261fc4290d71 0xae2452c771114a 0x1f8c4094c4784d2) (w 0x206440b8811103a 0x205c13a881c98bb 0x21da13ac0391032 0xcdc4a148778932)) (q (w 0x126429f49438122 0xad662382b498d7 0x42c0e482cd0565 0x72416782b4988f) (w 0x1c9c44d81909917 0x1f540cb87ac992f 0x328608f86ee832f 0x261a0cac19516ed)))) (q (q (q (w 0x1c5b849878592 0x72e12b81ca96e3 0x1d4a478c68711e1 0x1a1c43e47538d02) (w 0x846342821090fb 0x32b2342c30f114d 0x6a451a48a78d0e 0x78e0f189fc946b)) (q (w 0x1c24fec3111a71 0x19f41b040718072 0x2dde06b848886c3 0x13622f9c0530be5) (w 0x1ff46ca419d833a 0x19fe33f8da889b3 0xe4201bc311006d 0x11b443a43918346))) (q (q (w 0x21d61888ad88ffb 0xc8a2f3c6870bcd 0xe452f43238346 0x1f7633e87dc94bf) (w 0x84256cc0271841 0xe46d842118c76 0x11160dc84449843 0x2682656c0cf16ed)) (q (w 0x142f9467d8cfa 0x1a1e3438d988be7 0x21d201bc415006d 0x58419144158626) (w 0x1f7631d87dc8647 0x22f44d182d7176d 0x21d603c877685af 0x26864328b1507ad))))) (q (q (q (q (w 0x2dea30ac6150909 0x88c4944b158602 0x210c51588589253 0x51c66247e58fca) (w 0x15fa515c4e309ba 0x17143a14b7b98ae 0x220c1f28db48e87 0x212c48f88e8976f)) (q (w 0x13dc3e4484b908a 0x23a62a185410936 0x20544078bd91a05 0x1cb40c64bd99026) (w 0x5ec3ed44df89be 0x3d43f7472d8326 0x1a40bf4cc58f92 0x5a4026818099d3))) (q (q (w 0x8ac0bd404d82da 0x8ae0ab891482d3 0x27aa48ac2050241 0x13439641e183c2) (w 0x14c0b6472d8326 0x1c004809293d7 0x211c4d883c899e7 0x26c669e883b104a)) (q (w 0x204a680c4f70cfd 0x228434e87fb10d2 0x64c0be8a809a07 0x349e0ab8b209a27) (w 0x1d8e2d687630785 0x632577caef0ec9 0x42435f46a98d52 0x34e64398acc8d7f)))) (q (q (q (w 0x203c3d685290ff5 0x362294c0391026 0x27ac0bf4d3b8212 0x1340bd4d3d8096) (w 0x351627b8822809b 0x90a6a6c31d08e9 0x2de41068d5b9bca 0x2dfc64981cf020e)) (q (w 0x1bbc24d87209ae7 0x1c863e18039102a 0x1c1435d8001064d 0x138c58b847b093e) (w 0x13ec27e890111ce 0x21a435c86ab0d5a 0x40c3f9400182ae 0x117c4318b22864f))) (q (q (w 0x206c1f3880e893f 0x1aee22f8d3e8d73 0x34ba591c4bf0911 0x8344ff4d2f84a2) (w 0x150c1f18cc893ff 0xe8439b4d3f8a7e 0x346c2098b108743 0x2b7e06d8ade8e6f)) (q (w 0x1052588c6210cfd 0x25842038beb082e 0x6aa20aca311876 0xe44504a319316) (w 0x2c5c6ccc7251b2b 0x12d66df84b4962f 0x9dc692864d0c3d 0x295c2af863915e6))))))) (q (q (q (q (q (q (w 0x18e657982770886 0x2aaa326c8f7144d 0x123224fc591093e 0x295e08782d11562) (w 0x349c3c7890119e1 0x2ac60ab86a11392 0x207a579c2d119c5 0xe440d88171636)) (q (w 0x34961b783c29637 0x2eaa63cc31d18f1 0xa4c09e4d278b8a 0x2ca46d24da78286) (w 0x1ca6394818a9b4b 0x243a6d4c4cb1aad 0x11ca3d2c0390f4a 0x15c1db44738d3a))) (q (q (w 0x35966b287ee921f 0x36ae5af858b0fa1 0x20fc4188c791079 0xe44954db19086) (w 0xf6402b8b0a9b6b 0x15a2585c88d11be 0x197c16240198032 0x2f560038bd49b77)) (q (w 0x220c61984f90ac1 0x180455644f98c3a 0xe5c1cf85ac8ac3 0x77c0eb856a872f) (w 0x22f41d689a283bf 0x64c5418ba6873f 0x28e18980a28ad7 0x2ab613b80cd11e5)))) (q (q (q (w 0x30ce21b84b30911 0x20126dec6810f25 0x1fd26e8c8070aaa 0x12644414be197c2) (w 0x378638883c69bab 0x25d26f2c2c90375 0x7cc1b14deb8992 0x1eb43918de683e7)) (q (w 0x40c43485f886c7 0x381e27b8dca9bcf 0x15ba704cde70ff5 0x267a2b7c0391942) (w 0x1f0c01588170aaa 0xe43cf87610ade 0xae40d881506ce 0xe1c40984291321))) (q (q (w 0x20541b3802b1032 0xf742048407103a 0x2c04583db07b2 0x1f540738ddc8057) (w 0x124407b814b0f86 0x1ccc521847b09c6 0x204c21488a10e4a 0xe44e98c0f06ce)) (q (w 0x207a1c3c81d0116 0x290a2b7c49913f6 0x198c409856f0cd6 0x101c40a88f50f86) (w 0x21ac18a838707ba 0x22c40e88110072 0xcbc014801d004e 0x199c62e401d862e))))) (q (q (q (q (w 0x1dd454c82bb04b6 0xa4013801d1392 0x2c01c802b0672 0x16a44a0401d9022) (w 0x7340458def0cc2 0x2bb200ec01d0016 0x25cc005402b8b02 0xacc1648d8c8117)) (q (w 0x1f0c12d810b188e 0x226c34f8a5105de 0x1eb401c867b03ee 0x34dc04882410ff6) (w 0x17e2159c00b039a 0x22c3fd82b302ae 0x2c0488dde8567 0xbbe408801d0566))) (q (q (w 0x16bc060866d1bed 0x1e7c1ba87610dae 0x181458388171a42 0xe414f881d0ac6) (w 0x2064170800d1022 0x7dc33082811026 0x3172060c1cd1a6e 0x19842b18b070b3a)) (q (w 0x205a060c0390182 0x20742b18b0713d2 0x10a406088190072 0x20444098661103a) (w 0x7415982ef0cce 0x20ca00ec8110016 0x31b2060c8a11106 0x1c00e42b38cc2)))) (q (q (q (w 0x2a40bb432f800a 0xe944e940a9815a 0x2bcc0d543398756 0x2ae4197437588ca) (w 0xe1e1648d6c865f 0x206a2b7c94507e5 0x167640a87ad12ce 0x329a302c4530865)) (q (w 0x8f2335c005011e 0x1b5e0e68201049a 0x1ee640e87b90fa9 0x65c0c9840d0a9d) (w 0x103654087db0972 0x65a419c7db021e 0x21ae3ed8a81146a 0xe04032883900bd))) (q (q (w 0x1cba032c087136e 0x6dc4c044c98992 0x2e440e88ccc8e5f 0x15dc0f88c5891eb) (w 0x25ce0858a7892cf 0x26062a68cfd0a95 0xc541a8861514cd 0x27e418a8ad11446)) (q (w 0x16441cf8a9f1452 0x2e042fa89088c2b 0xc52484c33515aa 0x12dc2a749e98746) (w 0x288e2218b4e93f7 0x21a2528ccab0f29 0xcd44f44a6781ea 0x9c6428a9893d3)))))) (q (q (q (q (q (w 0x315c5bd8bbf000e 0x2b464b284a89573 0x232603c82371191 0x37c2384c7091741) (w 0x2092576cb81066a 0x242a3e3c8470f8e 0x69c20a46818d02 0x30bc4ba84c2882b)) (q (w 0x143c46889748987 0xf8c37e450f9a16 0x129430e888309e6 0x129645088cd1a22) (w 0x138a30ecc7b0a99 0x1ccc0a88771017e 0x9442bc48d19142 0x37a22bcc595038e))) (q (q (w 0x8cc5dc490b80f2 0x9400f889c960f 0x3e625080f8969f 0x153a617c2d30539) (w 0xb4415b4c4786a6 0x10ac07e83be98af 0x31b614488f2877f 0x31ee1ed805d0eed)) (q (w 0xd04345805d1869 0x32862c88ce4990b 0x329e0e681cf0421 0x17fc12089f307b1) (w 0x16441e685749957 0x12dc6034ce59346 0x268c64a85f6980f 0x14442a54c958b22)))) (q (q (q (w 0x251e029894699fb 0x5dc69e8b630361 0xb2469182931b8a 0x21464988f3039e) (w 0x16044644b638096 0x206c1f58ba11193 0x1f545b181bb049a 0x23dc34d88cf115e)) (q (w 0x1aac35786e91202 0x198c40981570322 0x203c3d6865d103a 0xe4005808f010a) (w 0x2f0c07786650ff6 0x8f412280791926 0x23cc4898947039e 0x8941138d508d5f))) (q (q (w 0x24040dd87b90c56 0x64440f86ab0596 0x2074409815706c2 0xaf432e86631236) (w 0x2dd40ab8c9686c3 0xd843e147b99026 0x44408380c51022 0x2f0c03c89470d5e)) (q (w 0x1fec0e78913047a 0x23cc0778c930cca 0x459d81968d5f 0x29fc1e684910e42) (w 0x1ee440983b9011a 0x246c2de8b7b103a 0x1e432e86631572 0x19943fd85a90aca))))) (q (q (q (q (w 0x73c570881101de 0x83400581070f86 0x1e22000c8f30d5e 0x198c5bd8813062e) (w 0x207c32e84a1103a 0x9040f481bb0596 0x204408387c30002 0x8141068ae10016)) (q (w 0xaf447981cf0d5e 0x66c0c740019926 0x207c25088888d5f 0x1f0c4088581193e) (w 0x42c5eb8bc90afa 0x40028027003e 0xe44798c93057a 0x2f32000c665039e))) (q (q (w 0x2a6400582ef1572 0x2f0a177c665039e 0x30ac16f89ef0b7a 0x433281cf04d6) (w 0x37141774721823e 0x19940e787211532 0x305a177c63b023e 0x23242f64721920e)) (q (w 0x1a843cf876d119e 0x1ee2464c24507d6 0x2f2403c866301ee 0x9ac61582cf0376) (w 0x43fd81cf0012 0xbbc40f86651022 0xba4337860c8f73 0x1db434f87750bd2)))) (q (q (q (w 0x154c350867b1392 0x15f42bf81f70b02 0x9140058027179a 0x308c5f7881b13fe) (w 0x2a640db81b90596 0xbbc40f87b904fa 0x96c3fd81cf0072 0xbbe332881d0002)) (q (w 0x8f403c80f706c1 0x34c06482051792 0x30ac13e81bb0012 0x128440f8c371582) (w 0x1fec0e782ef0922 0xbbe33288110002 0x198c409842903fd 0x92c2a987ad1192))) (q (q (w 0xb4440d89671226 0x30ac6738d8d0376 0x16a40e7803904d6 0x2074000825b0ff6) (w 0x25aa1b0c6651b86 0x1df40bb889b0326 0x188c46c860d0faa 0x12c3d6881f0aa6)) (q (w 0x203c5df8079128e 0x35cc48982531846 0xa34077820d13fe 0x2c0dc82c90516) (w 0x370c1b0827d1532 0x412d87fb039e 0x1f0c4b9881d1022 0x192a1b0c66505de)))))))) (q (q (q (q (q (q (q (w 0x2fbc11e8289059a 0x73c17787c306c2 0x7c44d442ef8002 0x73c5f7823d17ce) (w 0x22e46048b7686c3 0x6e41268c2b04fa 0x15c2f885c08c97 0x6ec135800b13fe)) (q (w 0x73c4608d1d0c96 0x199432e8dc30002 0x188c651464b9226 0x1eb40cd881f031e) (w 0x27fc04287c31846 0x31440778b79021e 0x6ec13582891532 0x2074000825b039e))) (q (q (w 0x19be03c86650cba 0x35c4d988c9101d 0x9f440d87ad1172 0x6e4126824b1856) (w 0x244c32585530cde 0x370c00081cf0072 0x2a6213ec6650cba 0x8346c6826b16ca)) (q (w 0x19940e78dc304fa 0x27ba106c65d0002 0xa2410281bb0b7a 0xbbc1068bef047a) (w 0x60e780010cba 0x17f2106c7891025 0x73c4b38c87079a 0x2b241e2426b97de)))) (q (q (q (w 0x9ac407879f119e 0xc5c0e7803912ce 0x42b18079190e 0x362c5dd426b97de) (w 0x73c4078bbf078e 0x321c18b80011032 0x204407b86ae84fb 0x9f40468b810f5a)) (q (w 0x19ec3cf889b119e 0x9ac168864f0f86 0x1e446081cf0072 0x2fbc00085631722) (w 0x1545c88c410016 0x42b181cf046a 0x73c4b28c3684d7 0x124461b427d990e))) (q (q (w 0x9f45c08811131a 0x158c64383170072 0x9f607781cf0002 0x1f0c177c19b12d5) (w 0x2efc33d810f1136 0x17d43d683d7101e 0x3bc13e8c5904a6 0x14004805d1532)) (q (w 0x9ac12089411b1a 0x23040e78039179e 0x9ae17a80010ac6 0x1f0c33384a10419) (w 0xb2c1648811103e 0xaf41048bb315c2 0x2c08383ca841b 0x226c177427d841e))))) (q (q (q (q (w 0xf5c3e1880f0cf6 0x17d402a82c90f5a 0x30a402e8d8d04a6 0x230401c896704fa) (w 0x9c4f7820d01de 0xc5c13588f31926 0x20740008563190e 0x234133420d839e)) (q (w 0x2b845df82ef9256 0x36341208c2900f2 0xe416882cb0f86 0x23cc01380ef039e) (w 0x9ac64989ef190e 0x83610680010ac6 0x43c41983630c25 0x23c4078bbf137e))) (q (q (w 0x3bc4fa89130072 0x232c62c82530f5a 0x83411e80010ac6 0x1284370426b839e) (w 0x44408388110f86 0x94c3d6826b0016 0x321c18b881f18b2 0x27d446581cf047a)) (q (w 0x244c03c80010ac6 0xbbc3e1426b841a 0xe40888107177e 0xbbe0778079039e) (w 0x1eb41e5c709182d 0x2c0478085101e 0x9ac31d88c305de 0x16042b28039053e)))) (q (q (q (w 0x27d464383171182 0x244c03c80010ac6 0x73c106823d048a 0x204407b837884d7) (w 0x1f0c1e5880f1702 0x206c4b387ad05a2 0xa240dd8ce70496 0x9141358b7f11e6)) (q (w 0x244c11e88cb00f2 0x321c2c08317041a 0x73c01c85631182 0x66c6da420d8002) (w 0x23cc07781070f86 0x244047800b04ee 0x316c23c426b841a 0x34f428387d485df))) (q (q (w 0x66c32f8dbb1026 0xa4c16487c31b8a 0x93433081bb1a46 0x1eb467980931852) (w 0xd821bcc01f101e 0x23cc1448ce70c36 0x440c81f106f2 0x73c10687ad04d6)) (q (w 0x34f45fe8bd883e3 0x120c6dd865f08d6 0x1f0c6e289650336 0xa5414982c911e6) (w 0x19840dd826d1a46 0x24c3ff8c29049a 0x40f889110046 0x9ac0e7820d19e6)))))) (q (q (q (q (q (w 0x9b4673419b8f5a 0x66c0f8cc9317de 0x217c005419b841a 0xd8610681cf1852) (w 0xe42c086451741 0x1c821bcc7ad1036 0x9141bc8911062e 0x203c0cd881b0072)) (q (w 0x33cc1b087ad04d6 0x216a0cdc7ad04d6 0x83412c8dad03d2 0x66c1208913043a) (w 0x1e1c08b426b839e 0xd8602e8009000a 0x6842a18dd90e8d 0x68601c83e90956))) (q (q (w 0x45c6dd8b351515 0xd8440781a1102a 0x140048059009e 0x207c1498d230f5a) (w 0x7c416487c31836 0x6ec13688f301de 0x244c10e826b04a2 0x8340e7819b0482)) (q (w 0x9ae33089408343 0x40e7819b0342 0x1f4407419b841a 0x9ae03c826a8343) (w 0x36b21bcc1e91bc9 0xde464989a90c36 0x14120821d022e 0x73c106826b0012)))) (q (q (q (w 0x40cd80791226 0x23cc0f089a8822f 0x73c1208913041a 0x41358005022e) (w 0x73c0cd8079041a 0x244419a81a0822f 0x73c03c824103da 0x2b841b081a083db)) (q (w 0x6ec1368d6f11e6 0x90410e811703da 0x1eb40cd80791226 0x319a08bc20d039e) (w 0x204c407872d15de 0x17432f87871b76 0x2143fd891303ee 0x20640888b670cc2))) (q (q (w 0x23cc0778d230002 0x259c2a9829306f2 0x9b464982cb039e 0x92c12781bb041a) (w 0xbba0cdc11704a6 0x128445088890e4a 0x1f0c40f819b1022 0x3bc15e83790596)) (q (w 0x6ec13688f31926 0x83401c824b049e 0x198413e419b822e 0x64c0bb87da8343) (w 0x16bc3b2889b031e 0x88445e881b0b8a 0xb2c64f8a41043e 0x7dc5f788190342))))) (q (q (q (q (w 0x3bc0008aad00f2 0x154c47980c5020e 0x2c13b8ae1177e 0x23411e8c29041a) (w 0x66c5a081cf0482 0x19845fb4117822e 0x8340cd8bef022e 0x197440e40018002)) (q (w 0x66e45487c0822f 0x20720d0c553161d 0x188c38541ed8cbe 0x886330881c843b) (w 0x14b2135c3351615 0x155450e426d920e 0x1f44ee896a84fb 0xd8612987ec85df))) (q (q (w 0xde624884a90f9d 0x125c29d8be30781 0x1c4418e898f08f6 0x23ea1e5c8a10e4a) (w 0x1faa235c4f309ea 0x210a279c7a900fa 0x11ec21487c90942 0x239468d44f588f2)) (q (w 0x3d43e145078a2e 0x14b630b84888a2f 0x15ba2dec40507ad 0x15be2d2831106aa) (w 0x34da2d2c07d163d 0x19b455b46179bea 0x1e7c3b085ad1312 0x2a30dc03906de)))) (q (q (q (w 0x2f5440e4645810a 0x197e21c88948c97 0x3840bb83b316ad 0x65c0dc815b060e) (w 0x87440d43b38326 0x4e465d46619032 0x132626584c88cdf 0x1f6c0cb81930e25)) (q (w 0x343c69688188d5f 0x1f54181881b0cba 0x1f6c0cb86a10f1e 0x37ba32ec0391502) (w 0x130c40984ff1562 0x1f6c18181930cba 0x197601c87d51502 0x1d143b3878f0c0d))) (q (q (w 0x13fc303c0390d42 0x5240c984c31026 0x1f5454087db0606 0x207c33186608987) (w 0x240445788130992 0x1a844e4878f0dd2 0xc0c0c9881d0986 0x1f5454087db032e)) (q (w 0x37b4261c65d0072 0x197612781ba8993 0x18cc67146a18496 0x130c3fd46e185a6) (w 0x10a43118ab68987 0x5441df47098072 0x1c2e39a881a877f 0x367a389c0851385))))))) (q (q (q (q (q (q (w 0x2072390c389152a 0x187c40e46318c62 0x18d630086348c3f 0x158a31bc6010c6d) (w 0x186440e45638c02 0x9ee300827a8c33 0x150a226c6010899 0xe429f45438072)) (q (w 0x191e01c86468a7f 0x190a320c0390c81 0x10dc40e46438072 0x10ee21d881c886f) (w 0x111a21ec43d1039 0x180422544478c02 0x113e300844e8897 0x17aa221c4431039))) (q (q (w 0xe433945eb8072 0x19e601c86788ce7 0x19d22f4c0390bd1 0xe42a046758072) (w 0x14f601c853c8a83 0x19a233bc0390ced 0x18bc40e46698c02 0x9de13b881c8c5f)) (q (w 0x26122f6c0390bd9 0xe4451472d8c02 0x1d1601c89ac8e6b 0x1d223b2c0391371) (w 0x180453147498072 0x1e26514881c8efb 0x1daa3dcca3d1039 0xe433d476b8072)))) (q (q (q (w 0x1e7601c879c8cf7 0x26223cfc0390f3d 0xe43b847cf8072 0x20ce01c88ae8ee3) (w 0x2a3a42dc6011555 0x1804559485f8c02 0x22863008a8c912b 0x29323d0c0390f41)) (q (w 0x2c0440e48a38c02 0x22be3008a989153 0x2b1a441c0391105 0x180455f48b98c02) (w 0x23263008aa89187 0x139a46cc601164d 0xe444344e78c02 0x241e01c8ab6910f))) (q (q (w 0x22022aec55d1039 0xe429248818072 0x246e30089d08a4b 0x1c3a3c9c0390f25) (w 0xe4678470f8072 0x251e3008a049257 0x1da24b3c0391a41 0xe46af47698072)) (q (w 0x262601c8b20930b 0x35d20cec0390339 0x18043ee49a98072 0x79e30081e68fbb) (w 0x1eea4d6c6011a0d 0xe444447bb8072 0x26e601c8b329113 0x25724dfc60117d9))))) (q (q (q (q (w 0x1804610495d8c02 0x76e01c81da9387 0x1aca4e4c0391aa5 0x180449d46b38c02) (w 0xfe61fc881c9277 0x2352429c60110a5 0x18045e748d58072 0xb16162881c93a3)) (q (w 0x312a3b3c0390ecd 0x18045ed49dd8c02 0x27d63008a4a93df 0x3442222c6010889) (w 0xe46fb4a058072 0x28f63008dc29453 0x3b2173c60105cd 0x18045b540ed8c02))) (q (q (w 0x29363008c769497 0x2a1a4e7c039139d 0xe44c74a638072 0xc6601c8318931f) (w 0x16ca543c0391ab9 0xe41e445b38072 0x1e0601c87808793 0x374a545c03918d5)) (q (w 0xe44c64a8d8072 0x2a3e01c8bfa931b 0x2072474c03911d1 0xb5c40e4a999836) (w 0x2aa63008c5c85af 0x17ba555c6011931 0xe445245ef8c02 0x20b6300882c914b)))) (q (q (q (w 0x207213ac60104e9 0xe45db4aad980a 0x2ace3008b089563 0x212e01c86011095) (w 0xab2386c0390e19 0xe458a42ad8c02 0x28b6516881c956f 0x1d7a354c0390d51)) (q (w 0xe427c475f8072 0x1e9630087a489f3 0x2e7a55fcdbb1039 0xe46814ac18072) (w 0x2b2601c8d3e958f 0x127a31cc6391039 0x288c40e449f8c02 0x1f1e01c87c69447))) (q (q (w 0x29e2252c0390949 0x18044b94a798c02 0x2bbe619881c92e7 0x2072475c60111d5) (w 0x180455c46158c2a 0xe430080c09573 0x234601c88d08183 0x2072106c6010419)) (q (w 0xe46ea41f183e2 0x9b601c826c9603 0x2dba01cc0390795 0x180433743cb8c02) (w 0x19be6bb881c8c03 0x343a264c4c91039 0x12fc296481d9bd6 0xb44358898b021e)))))) (q (q (q (q (q (w 0x1b96372844c8a5b 0x1d0640b87411025 0x4be27f812f1b29 0x12244c5c4390e59) (w 0xc0c49582ec9613 0x2ae20a6c14d09fe 0x155466942ed839e 0x209c41483038f3e)) (q (w 0x20ec24c88429257 0x16bc2aa88169573 0x7dc2e1879f0ec2 0x2c3e17387949617) (w 0x2c2e2dc8b0b1031 0x178427783130895 0x2411185b91332 0x30dc6394b1580b2))) (q (q (w 0x22bc2408a410be2 0x230464389d10482 0x1540048563039e 0x2b8417640558b72) (w 0x3840bf42ed839e 0x2c7e2dc881893a3 0x2c865ca82331941 0x207a583cb070aed)) (q (w 0xb743f48261127a 0x108459087fb0f3a 0x177c58a84ef00aa 0x158c2dd86691332) (w 0x16e411180591616 0x16ee074817e80ab 0x329202ac20900a9 0x2cc3dd81ab1506)))) (q (q (q (w 0x2efc30786468f77 0x1eea307c239103e 0x31430780b30ad6 0xf44ad829d0196) (w 0x2f9c17a866705b6 0x2ce17c82f313a2 0x36f433e87e513dd 0x3654399876f194a)) (q (w 0x15243008a828c1f 0x2cc06e860f0c03 0x23343c287610b62 0x170c6ca879d0f3e) (w 0xc3c3338b1f03ee 0x2c841898635075a 0x27442c082f505da 0x29042f88be70016))) (q (q (w 0x2c2c2b18b070b2a 0x26642f083b50bbe 0x15410782f905e6 0x204a02ac2230b72) (w 0x15602a80b383da 0x170c40c83c9101d 0x15602a85b903ee 0x2a64176c55f1459)) (q (w 0x22ac702879e875b 0x1f7a2cac317107e 0x2a1c3f045f196be 0x1d442f885690aaa) (w 0x17c633d879f1136 0x34bc52089d10766 0x1e418b83b51332 0xbcc17c800b011a))))) (q (q (q (q (w 0x274c1a0846d0b2a 0x8d45dc8581061e 0x83c333822107ae 0xe9c2cf83fb1072) (w 0x15411185e10626 0x1244444460f8b72 0x31406d848912b6 0x15ac2f8817f0196)) (q (w 0x2b842ca860f103e 0xc3c4cc834108da 0xc4c2cf8317076a 0x2c11c808d00f2) (w 0x88433382f913a6 0x160410782f505e6 0xe9c1eb82351772 0x1542f083fb1072))) (q (q (w 0x36aa2b5c2230b72 0x63c3ec80ef11e6 0x15243f8459596be 0x3bc248849911e6) (w 0x10a423d8a431656 0x188c27f86728be3 0x23dc47385f10fb2 0x8842ca86ab0d5a)) (q (w 0x3bc4798d588b2b 0x1dbc06e86008be3 0x23dc473867309ea 0x17c40c786ab0d5a) (w 0xecc2ca88ab0c46 0x2fd440f8a4113a2 0x15ac2b28aed1642 0x88417982f50ac6)))) (q (q (q (w 0x8d400582f90cce 0x83c18b8079011a 0x20e42cf83d713a6 0xc4c1fd83a7076a) (w 0x16e42e189990bc2 0x1f7a02ac0550446 0x2012107c7e1110e 0x177a1d9c807110e)) (q (w 0x1562dc822300aa 0x31e063816d02f9 0x9d2111c079126d 0x1cd21dac7e904c2) (w 0x2040c8456b84c2 0x233429186de8b2b 0x19d22cfcd950e66 0xc3c6ce45b98b86))) (q (q (w 0x18064ad887e8be3 0x188c37683a10ce9 0x183e0218dfc8743 0xc2a339c1350161) (w 0x4d468446df844a 0x1eee01a8b3901ce 0x152a3ecc1a719d5 0x260465f87df972e)) (q (w 0x19b444047e1834a 0x27cc59f85e08fcb 0x90420487ed0e3e 0x29b43be471f811a) (w 0x22ae4508b0e8fdb 0x299249bc24d1179 0x40c3b8499994da 0x27be1018cd693a7))))))))) (q (q (q (q (q (q (q (q (w 0x29060da82010241 0xa8a2e9c5d30cf1 0x2e200ac2a5002a 0x63a532c25500d2) (w 0xf7444141238246 0xc6e1a6831a94db 0x1fc200bc429002d 0x94c1cf434d8e76)) (q (w 0x2bb661881ba9507 0x111a585c457088d 0xa540dd4b1588b2 0x9441268d5713f2) (w 0x1b6636c884c963f 0x18d2367c6cf1b29 0x284c3ea4b278626 0x198440f4a139026))) (q (q (w 0x155c37885d48cc3 0x295427285608bab 0x1bc627f841089cb 0x26a451486710e19) (w 0x2562338c2610852 0x1714181464d8c9a 0x2cae371867a92b3 0x76c599c11314f1)) (q (w 0x2cfe0d38cfc966b 0x2d065d380870015 0x2d5e1108667089d 0xf525afc389168d) (w 0x65a5b1c0871132 0x2a5b2c19302f2 0x11fc59880d1168e 0x2dae0ab8e0096cf)))) (q (q (q (w 0x21a2133c2670f85 0x2404513486996d6 0x6c422e816a96d7 0x36942788a2b02fe) (w 0x2dac21084e309ba 0x2dbe17e82fb1026 0x26b2563c267158d 0x9640388c8d12ae)) (q (w 0x253c22c86570376 0x88417d877d055a 0x2dcc0288b6f158e 0xac415783d91a62) (w 0x16c489823f0486 0x2cc4005838900ba 0xd9c08780d108fe 0x34464e80ef16ce))) (q (q (w 0xac65b3847f1662 0x34423f8b310015 0x2b1e2a786ee935b 0xac404382af0485) (w 0x2d9c4d6805d135a 0x21142c1884a935b 0x195c038884d1092 0x90c48981bd1406)) (q (w 0x10dc22d847f1662 0x101c44c84090806 0xac404389ad07b2 0x2c5b3805d0716) (w 0xac6068847f1662 0xe2e15880d10039 0xf6a425c5111301 0xe24435884b1682))))) (q (q (q (q (w 0x5e2425c193000a 0x64c5d380610be6 0x12c5b249818992 0x16c0bc404b80a6) (w 0x152c4c049ad80a2 0x1124227845d0326 0x212e4258b49178e 0x260641d88691005)) (q (w 0x694501cda50ee1 0x195c03889810a96 0x90c6988b73055e 0x108407787191226) (w 0x2d246e2884b000a 0x112422d8311178e 0xd9c06882b116ae 0x1761c5805700ba))) (q (q (w 0x2d1a158c1a51359 0xe2c5af838b00ba 0x3bc367881080bb 0x17424183170842) (w 0xe2e0d18b5880bb 0x7c01384eb07b5 0x195e02e80d1023a 0x212e40a8b01103d)) (q (w 0xe4a4b8c9710ff5 0x9c00283db022e 0x113c02e811d003e 0x34432b84490626) (w 0x26046d28524889f 0x5b40d88b5d0ede 0x184c21080ef169e 0x3441b38115000a)))) (q (q (q (w 0x7c44683db07ba 0xc4c068805d022a 0x45c3be845908ba 0x195e227847f0906) (w 0x195c0868bc10015 0x195e227848301a2 0x223622780d11969 0x7c1ed85bf1a6d)) (q (w 0x174068888d022a 0x113c2418b2f111b 0x113c241865715ba 0x7c00546578cc6) (w 0x120c1ed898181a2 0x113c2418b47089e 0x31ec1214add89d6 0x23c63d8cd69663))) (q (q (w 0x204a5a4c5631212 0x2d2a434c7fb10d2 0x2d240478b4f98f6 0x32e43584b4996da) (w 0x71c6f181e70376 0x2a045014b578cd6 0xf6c02d838b16ae 0x28845a4892f010e)) (q (w 0x3bc5b68025022a 0x158c06882ad00ba 0x116422e83130cae 0x113c23f84830efa) (w 0x26b4540402595ba 0x23c598405b8326 0x113c0128add0906 0x275c00540258cae)))))) (q (q (q (q (q (w 0xc4c06880250726 0x2b7423f84830efa 0x36d2012c657089e 0x2d3a4ebc0ef199e) (w 0x280e0028db500f2 0x27a41ad861915a9 0x275c21b8a03011e 0x9432b8add01de)) (q (w 0xd6e02e844f0906 0x9421b8899174d 0xc5230cc35b089e 0x2d8c1c080511afa) (w 0x10dc30c8ba7010e 0x4542278483004a 0xd6c0c980d1000a 0x434309402580ba))) (q (q (w 0x21d46da435b8016 0x120c06880ef06b6 0x113c012865715ba 0xd6c046877686b7) (w 0x120c32b8add004a 0x2ed41ec4025889e 0x113c24189810eee 0xd941ea435b804a)) (q (w 0xd6a1b2c43502d6 0x113c2418b2f111a 0x65c15883da86b7 0x19ac434404b8096) (w 0x152c09486b103ce 0x117422d85630096 0x5ac2028983086e 0xf641b383ff080e)))) (q (q (q (w 0x2f040478b4706ca 0x941ad8005022a 0x174227847f0906 0x96068842101de) (w 0x12e224844b03d9 0x206440d87430ff5 0x2f4a02ec7d5102a 0x24f2068c95f0ee6)) (q (w 0xfd406842b184c2 0x1204259889081a3 0x45c2af861e86b7 0xf5622682c486cb) (w 0xffe0338d9302f9 0x8c2224c0e502ed 0x320c15a42318496 0x2e72225c1b90596))) (q (q (w 0xe9c439444f88fa 0x9ae13588df0bfa 0xe9e50a802519b5 0x120657b847f953e) (w 0x5ea241c2e31399 0xe9a30cca9502ba 0x944120461f896e 0xe9c43188de8caf)) (q (w 0xe9c25788908e87 0x322c0dd44af866a 0x11f419e444b8896 0x1fc0aa818c867b) (w 0x21a60788c7e8ee7 0x62c6da815114d1 0x1bbc252877310d2 0x19ec44d88150f86))))) (q (q (q (q (w 0x195e0e38656894b 0x21d62d488fd0b65 0x2042446cc010bf9 0x108424547a58f4a) (w 0x122e2b48611062e 0x9624c0c6330629 0xcac32549d7844a 0x2b9a501c443091e)) (q (w 0x11644bd4a158872 0x6d448a4a698a36 0x11de0618476922b 0x204c40c86231a01) (w 0x1d244084add903e 0x1d92573c317066a 0x1d9640a881309ee 0x1c0a57bc0ef117d))) (q (q (w 0x125c02081510026 0x2c5c6da87710d9e 0xd1c32047038852 0x2fc22c4c5890ad2) (w 0x29cc3794b2f86ce 0x1c3c26e84e30082 0x10a424e84951326 0x2cc612685fc892b)) (q (w 0x2d264d1841b0e59 0x11aa5a7c49b0a85 0x1a741f1877319f6 0x2d5e6ca888311ae) (w 0x14d4235834704d9 0x2d6662f8cca8a6b 0xa9615288ef0315 0x23be1d384bf03cd)))) (q (q (q (w 0x69456681ef027d 0x2a2a0d2c0db0972 0x1ac6aa41ef90f2 0x26341de888290f3) (w 0x2d7e2aa8856877b 0x30ea5b1c4b90911 0x69401d830f06ba 0x38c5ae4b65959a)) (q (w 0x243618b890c96bb 0x2f1a5b3c1090911 0x141c68543d587aa 0xe9c55989b28a0f) (w 0x30a42fa83d696df 0x158c0e7808f1182 0x1a2a460c38903da 0xe24002846d011e))) (q (q (w 0x2e9c1b1819696e7 0x12442a1881486c7 0x1dc45d4880296eb 0x2ddc405888096ef) (w 0x23345ba848901de 0x1c840cc84351b2a 0xf5c1ee8945086a 0x2044459839b0b7a)) (q (w 0x23c1c488c116e6 0x270a405c6630cce 0xc5c2f188b3837a 0xe245a389130486) (w 0x14c02c880b03da 0x80c12c8c2880a7 0x244c0e78ccd13e2 0x27c651e82589183))))))) (q (q (q (q (q (q (w 0x83c1d981491311 0x80c4f88c29037a 0x335a107c31703ee 0x83c02f89511a82) (w 0x158c1c48b471182 0x25c440581ed0cc6 0x1a2a107c053011e 0x2dda460c389000a)) (q (w 0x25ec07786bb03b6 0x14460843509de 0x30da4bdc3150712 0x80c0dd88af170a) (w 0x25ec48981cf18e6 0x21b46a48c1310ca 0x23c3318563041e 0x24002805310d6))) (q (q (w 0x14e40581ed0712 0x341445c81db1029 0x73c460844f086a 0x1c8454a80251276) (w 0x140478b4710ca 0x14c40581ed0712 0x26a43f440538cce 0x2d2a107c7fb0407)) (q (w 0xe243c3800500b2 0x207a227c053011e 0x13c443188c90f22 0x10d439084ef12e2) (w 0xf5c43289450bea 0x14c227866b03da 0x113e04783890f0e 0x1db440d895f1031)))) (q (q (q (w 0xf5c1ee844f11fe 0x91404783890cc6 0x113c4598c28889f 0x2d1c18b81ed0cc6) (w 0x113e04783890f0e 0x9c608182710df5 0x5840a38971041d 0x1e1e02981ed02ca)) (q (w 0x24bc20f804b09dd 0xe2404783d70012 0x2ee2025c787089e 0x1fa2405cc2913e6) (w 0x1fe2457c6e31966 0x1c9c23a847b0206 0x5044ad44759022 0x27d423a88af057a))) (q (q (w 0x3a4210802508ae 0x15dc03b81bd0e42 0x6ec40585f5160e 0x14c4088b47062e) (w 0x251433181ed0ac6 0x1a2c32b803b07ae 0x16f40028865089e 0x23c1c487870736)) (q (w 0x1dc12689ee80ef 0x17c4a88d8680ef 0x2ffa02fc08f19ba 0x1f6c02e439b90c6) (w 0x19546d3829302ee 0x18cc08e839b00c6 0x304c44c80ad0156 0x33342cc8aed04b2))))) (q (q (q (q (w 0x17c02782330aee 0xf5c1ee800919ba 0x113c33380050d16 0xe240f6856300a6) (w 0x1dc04787870cc6 0x36e46b58a8080bf 0xde44c640638326 0x2a54074838b0f7e)) (q (w 0x2264031805d1022 0xf7418b88651826 0x1dc333866307ae 0x71c5a3805313e6) (w 0x1a2c0048c291356 0x8fc0278005089e 0x23c1c4878700be 0x17608186ce809f))) (q (q (w 0x25d427784210fd2 0x1e1c03b804f0096 0x219418b844f1022 0x14c1c4808f168e) (w 0x2d642c08ae48097 0x85c366404f8cb2 0x14e1b78c670b5a 0x1e7a02fc1cf1845)) (q (w 0x1dc2031c8710ea2 0xef46da4077828e 0x2b6623854c8157 0x3a62c88b1f1691) (w 0x4760e7808d16a5 0x205c40d85a50f59 0xde60448b52842f 0x45c00f866514f1)))) (q (q (q (w 0xe260f481ba803f 0xaea15cc2410572 0x2f2415c889f0512 0x73400f889d000a) (w 0x12443ec87ac8573 0x26bc4c7896b0faa 0x744078001102e 0x204400380050ff6)) (q (w 0x44c077867b1136 0x73400f889d0572 0x207c250898c803b 0x22b400089cb0f86) (w 0x64c13387db0e6e 0x42c01380ef003a 0x7c15c81131022 0x7e1b98b04803b))) (q (q (w 0x73635080e51aa9 0x19e215cc8bf1021 0x1a421cdc3010436 0x94c40d43bd8d12) (w 0x11d658580d8889f 0x27e41c886330375 0xf262e283c88723 0x128618e8de11b29)) (q (w 0x16661cf8a9f13f1 0x11162c8844515a5 0x16961cf8a9f1aad 0x166232bc0f50549) (w 0x195a2d2c5a5052a 0x31b45bf42c38586 0xb0e13082c28caf 0xf1a078c0f10d25)))))) (q (q (q (q (q (w 0x1fea1e3c0810642 0x11aa390c81302ae 0xf0c00983470d12 0x1dcc0a884db0782) (w 0xf0e27b867c8783 0x33ec5ab84a311f5 0x136e6ca869d0ee6 0x369a393c24b174d)) (q (w 0x147a3c3c10d005a 0x3bc546451f8c42 0x1c0634687008fb3 0xe9a405c2610e19) (w 0xc21adc8bf06b6 0x2ba018c4bd021a 0x2c205bc0b7075e 0x24d2044c06b0112))) (q (q (w 0x1a418a81bb0666 0x360c058433380d6 0x2e9a432c193005a 0x2b1c0c988650a9e) (w 0x64c56348658326 0x2ce40b98030913b 0x39c19940318aa2 0xb43c38143027a)) (q (w 0x22740868031174e 0x2a02018c19310ca 0xc60c980310a9e 0x2a045d3802d0111) (w 0xc40c984b910e6 0x22620a82668063 0xcce37781738fb6 0x2ce42a540318062)))) (q (q (q (w 0x99c5d381970972 0xd76018835d0326 0x219637784150fb5 0x36321aec35d005a) (w 0x2276120824303d2 0x144459c83d5189d 0x1c073816b0a96 0x12e4086813d0062)) (q (w 0x22be1ae819302e6 0x4f445780eb0a95 0x5cc08684b91b4e 0x3ae1ae80070326) (w 0x7a4457c7270375 0xc5405b87870286 0x4f40738d830d0a 0x2a04377835d021a))) (q (q (w 0x4f60758193174e 0x64c09d80e50cb9 0x19765d38a810dde 0x89432e82910711) (w 0xd740c98023016e 0x1bbc09e8873021a 0x123a011c0eb174e 0xe2607586ef021a)) (q (w 0x12442f3c5e71029 0x226440784bf103e 0x4f42598c011036 0xc40758ba70dde) (w 0x154c5dd87628cbb 0x1e401085a70af6 0x1b7c18580b7036a 0x5e440c80e50b8a))))) (q (q (q (q (w 0x64c226816d022e 0xd64540835d07ba 0x226440783af097e 0x2e9c2598c011036) (w 0x218c32e8817000a 0x8c1c480070062 0x3ac377813d10e6 0x188c0d089068043)) (q (w 0x197440b802103da 0x207c01183890842 0x4f42598c01097e 0x3ac0188ba70dde) (w 0x28ea011c2210043 0x179c01188171566 0x43400380210cce 0x203c25f881f0922))) (q (q (w 0x12cc600881b1132 0x3ac5d386ef027a 0x1ccc51540218062 0x45c40c836f1b2a) (w 0xcec2478421089a 0x199c40985e7102e 0x207c248810d000e 0x203c600881b097e)) (q (w 0x845d384b31132 0xc443983af0326 0x3ac377813d1502 0x1fa440587fa8047) (w 0x15f41c481d30842 0x190440b85810676 0x23fc3c186230bce 0x8401180c703da)))) (q (q (q (w 0x22641d7880f1036 0x12cc439881f1802 0x4f42488863097e 0x3ac3778a81174e) (w 0x860c980050062 0x20640be82fd0439 0x64c030866302c2 0x13ba011cba71502)) (q (w 0x225a018c44102ba 0x1ac42c081331ac2 0x8c40f84bf0e5a 0xc2c116888d1036) (w 0x5f407288c30dbe 0x58440c838b1ad6 0xc400580610cc6 0x1bbc010819303da))) (q (q (w 0x252a018cba71502 0x9141e285ed062e 0x2de05880b900f2 0x1e6417482fd0399) (w 0x19ec34f871303ee 0x1843fd819304c2 0xd454080210016 0x2c2075cba70dde)) (q (w 0x1fa408788b5010a 0xd4030819301d6 0x2afc5d386ef152a 0x2c0b080310096) (w 0x2b12075ca810042 0x42406d8a9510e6 0x1bbc018851501d6 0x1b7a018cba71502)))))))) (q (q (q (q (q (q (q (w 0x1841c5817d01ca 0x9144ec881a81d7 0x2c405783dd1802 0x35ac40c8315006a) (w 0x1841c680570706 0x2e9c54086ef0326 0x2a5401a8d3880af 0xa2c0b440af8a2a)) (q (w 0x110469d80af02f6 0x64c02b800b01b6 0x2e9c54086ef0042 0x84540803111a6) (w 0x14440c98c548063 0x1abc01880890062 0x228459c40318062 0x25843ef854b058a))) (q (q (w 0x22659489a880af 0x30b2057c4150985 0x64c0848acd034a 0x121a086c4b90042) (w 0x10741ea83510fb2 0x1f460f89330a96 0xc40c987210f5a 0x65c08687230972)) (q (w 0x2be057880f04ce 0x1212086c26d1031 0x30940bc4133886e 0x2b1405383150756) (w 0x36c0848193159a 0x4f6000820e814f 0x4f4086c1170219 0xf740108317067e)))) (q (q (q (w 0xc4390880f1026 0x218c0c082fd097a 0x36c0c98873075e 0x123c0578a810dde) (w 0x218c1d7817901aa 0x42406d80a710e6 0x2e9c54086ef0326 0x13dc3cb40a7815e)) (q (w 0x206c01888151026 0x12445d3880f1802 0x75c154413d815e 0x9b414186e30d96) (w 0x273c2b582150cf6 0x43c3f4820f04c2 0x1c84226848901de 0xf7418b810d0062))) (q (q (w 0x203c40987fb0dde 0x29c005803f0062 0x29e09e8021015e 0x205440984f70ecd) (w 0x108405780310e42 0x29e053813d090a 0x64c0048d890099 0x2a086c0311502)) (q (w 0x83c17e810d0cbe 0x1c84010833f14e2 0x12cc18983110062 0x43654086ef01ce) (w 0x10bc25385951325 0x138429e881f01de 0x13c442d8a690c56 0x4f6466869d1026))))) (q (q (q (q (w 0x1084244810f041d 0x13dc3fd86ef0c56 0x204c0c9804d05fa 0x2a040188721102a) (w 0x58409e8d9482c3 0xc439088150ff6 0x203c086892716d6 0x39c25984510626)) (q (w 0x147a086ca810dde 0x249c0268a0f05fa 0x106408682c5086e 0xc4418984b301ce) (w 0x2a044098815014e 0xc40c980af0dde 0x173c38240a787ba 0x2be2c184a7112e))) (q (q (w 0x9fc086c1d711f1 0x96c13c87350552 0x2bc40f862f06ca 0x1b8c4da853d0736) (w 0x233437488f70eda 0x289c47f867b0e66 0x13dc01f87e91b2a 0x249c0778cb7021e)) (q (w 0xee41ee843715de 0x114408f88130ff6 0x1c8440a88171132 0x21cc1d3881b0062) (w 0x2e9c20486ef07fa 0x277402640af814e 0x249c27b860705fa 0x39c40987fb0326)))) (q (q (q (w 0x1c8440a8a810dde 0x2cbc4da413d8062 0x7dc40a881315ba 0x1fa45d589cf0b86) (w 0x4f440f81db0b06 0x23fc6ca876d0e66 0x2054390881b015e 0x1fec1ee80310042)) (q (w 0x205c44c84030812 0x2e9c1fe8873074e 0x622057c0a70dde 0x18bc1b2413d8c42) (w 0x99c3f0819682c3 0x29c057840702d3 0xcac0128484814f 0x31bc5d340af92d2))) (q (q (w 0x28020b6c19304ce 0x310c5a1417b814e 0x24fa0d0c08d11c2 0x90412188390b7e) (w 0x29c0b6808d07ae 0x68440d891d037a 0x2341eb83d9062e 0x29c0b6879d0e9e)) (q (w 0x12220d0c817103e 0x34e400541a58886 0x68418780351ae2 0x840c9817b1502) (w 0x206a0d0c0a702da 0x6ec14c8a230eb6 0xcc1298727018e 0xd4c40c855f06ce)))))) (q (q (q (q (q (w 0x2cf443680b1016a 0x64c032800b011a 0x205c24880310042 0x12cc18a806b103e) (w 0x2a04053816d097a 0x5b443281a10972 0x64c63740c7814e 0x68619980a702db)) (q (w 0x1fb20dac3c31029 0x2da0e6c8e10622 0x2c03088150a76 0x64c18780351a72) (w 0x2e9c54080a70042 0x108415887e8816f 0x2dc19f879514e2 0x840e6881b1116))) (q (q (w 0x1c443b68333014e 0x188c51387751b2a 0x205c47f81b50b86 0x204c40f80c7101e) (w 0x2de0d087fb0062 0x12f444588e11035 0x6d42e180b70922 0x204c19980a70c46)) (q (w 0xc40d08817103e 0x686084864a816f 0xedc2eb85e71035 0x20620e6c81f070a) (w 0x124443981cd0456 0x18440b8d950e66 0x27ac07541cd974e 0xcfc1ab80b90162)))) (q (q (q (w 0x10840e681d3891a 0xb14053819312c6 0x203c01888130ff6 0xccc0d0800b00c2) (w 0x2dc2648021018e 0x1a8405c41cd974e 0x1840728279824e 0x219c1dd8baa84ff)) (q (w 0x2a342e185d71092 0x206418a83b709ee 0x10dc271876706de 0x365439988130842) (w 0x1e52145c8ff0eda 0x2c401a828b025a 0x5e44d6814713d6 0x1840e680ef04fe))) (q (q (w 0x64c5d3880f0016 0xb1426480a70042 0xccc05b81a10062 0x12e42a8412d818e) (w 0xccc05b82c5025a 0x29c0188193018e 0x624588881a816f 0xcc01a81bb1ac6)) (q (w 0x21c21f8d711032 0x2e9c54086ef0326 0x4240d2408789e2 0xb1433780870016) (w 0x27ec37784bf0042 0x2c0c6bc40c78326 0x42406d8927027e 0xb4c358412d897e))))) (q (q (q (q (w 0x21c0328af90c66 0x350c096800b087e 0x2a0401088a313ba 0x27ec37784bf174e) (w 0x1fa2043c0c70326 0x3bc08782bd0ad6 0x34e45be88530cb2 0x27f418780350efa)) (q (w 0x8406380871b12 0x1bbc25f8ba71502 0x2312043c19313f6 0x15ac15e85ef184e) (w 0x214c077810f0fd2 0xb9a063c4bf0042 0x36c4938963158a 0x2a0401080c70212))) (q (q (w 0x31e37784bf174e 0x122418a80d51acd 0x4b608480db124e 0x1234156831712a9) (w 0xa6436f41a18912 0x4ac09386b1009a 0x15543ce874f0342 0x10fc6b880b51032)) (q (w 0x4b40058b4100c2 0x2a0401080c71146 0x1bbc25f8817174e 0x64c4fd87fb010e) (w 0x31e01880a7016e 0x8a407380a50629 0x3ac0dd8181181a 0x2d401980350dbe)))) (q (q (q (w 0x2c5a080611ae2 0x2e9c54086ef0326 0x424501812c814b 0x1b7c4f580b481d7) (w 0x49e030804d0716 0x49c0e9819304fd 0x3ac00580a500c2 0x8404380c70cde)) (q (w 0x1fec5d38a810062 0x29c4fd86ef097e 0x2c22043c0b70326 0x1f3c40c85c10ae2) (w 0x6ec10f88f305b2 0x35406b81770522 0x123409f80330842 0x21c0c98acd0912))) (q (q (w 0xc440980db0212 0x1e5c40a40a5901e 0x94c59640b78922 0x203c27880b71036) (w 0xb1405280b78e86 0x1ac1d883a50e86 0x249c0188b39062a 0x2b12052c4f1010e)) (q (w 0x114c53740c7897a 0x1d7427084e30b5a 0x170c6ca8a270e66 0x20641ca836f076e) (w 0x2ec0048565022e 0x2ee4078813028e 0x1fec05d88f30405 0x51c0698b0d05fa))))))) (q (q (q (q (w 0x29403581790302 0x64c23680c7062a 0x249c08480a70062 0x2d92052c0db010e) (w 0x64c0528ba70972 0x42420681090042 0x10846548190814b 0x36543b380810d3a)) (q (w 0x2ee40a881f0b3e 0xd9c2e185710b81 0x20642708bab090a 0x7dc399876d0842) (w 0x365447f87670f1a 0x160452b87e9139e 0x127c40d86b91192 0x217c40a87210176))) (q (q (w 0x204c3fd84f1058a 0xe9c0bd880f0062 0x1a8405a40bb810e 0x344c0c089eb01ca) (w 0x64c390820f05fa 0x2c0308031014e 0x2e9c5408021014a 0x49a063c17b0176)) (q (w 0x39c09f804d0522 0x64c0878489089a 0x2e9c54080a70062 0x84052817b0016) (w 0x4ca063c0c70176 0x94c2ee40d3933a 0x4fc0698315076e 0x8940dd82990522)))) (q (w 0x2d408b8033006a 0x16c02689eb0162 0xc4053819302f2 0x84052800b00c2) (w 0x2ec0bd8ba71502 0xc7818e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1892535),(1,220453289410566),(10,93702598165047054264844328),(11,6937391256114866212516770131591240),(12,7261360160768925175141195976376392),(13,114910240563337),(14,129207717257351),(15,13355924648407215857675),(16,14429511713),(17,554663636600229138920576524321),(18,14161666199),(21,1612416773058781282),(23,6752269527285920596103),(24,120410953170977),(27,72845750544066088493457553),(28,255044967901613269402349912070),(37,14698537099),(38,544759510679549847462585991314),(39,59488003666212613389503346504907972711),(41,7342497225312352008643820904333318),(42,1941675),(43,68010121102127860983005341),(45,8265132248550264102945),(46,47834259308599),(47,1121528813870047413),(49,517972787999858726),(50,936862535705043083),(56,1117019163707097185),(58,136901614207129),(59,10402136086),(67,126458267123745),(68,8043483040905179914295),(69,8634008573885799350410),(79,65288783350142316842197135),(80,12322888959833724805134),(81,9187564045424532250829),(82,968376184734900257),(83,118211527262241),(84,63173310847859545213141137),(85,3579064714900919287830),(86,1013424279260496014),(87,1013428677844263113),(89,933978),(91,69823731219504685808959633),(93,8154433776309117329441),(96,554663031952743786333545431062),(97,28110587807869520008265734),(99,7969961816027261206561),(104,34156102444244242884984849),(116,616566985868155845438965153907),(118,296761785104262134830914751935056557793395),(120,1823971594523983878),(124,12618117929805699014681),(134,4427475311459307937816),(139,1925234),(140,117659959230615),(141,13577312604388663763017),(142,1085494517682331793),(144,1035927981665894568),(145,3247018815222586720270),(150,4462664967887481000125215976611985),(151,481935193209544730),(152,604180330333784201347477020825),(158,9187559539076259971189),(166,114860719424477891580616733),(172,27202970889757340920266758),(176,9187514493733734596722),(179,981870491076845706),(180,123708950839329),(181,123709286916303),(182,1013428127618244641),(184,100065759387671),(185,123709487775777),(186,121508719665298),(189,1013428677844090913),(193,856757874586225719177231654945),(196,9187577558973267247304),(197,157232310468630),(198,157232310468622),(199,157232310435854),(200,157231907782670),(202,1288077326143430681),(203,10470162465),(204,123155772473377),(205,86445058975838579231752206),(206,53332421566489),(214,554660008236408864685138469000),(217,222104838832168),(218,1008872844702875739),(223,13208413748962376736809),(229,8892371075658583056529),(234,69520835506151446361014406),(237,9150666050926625734753),(239,1612345298024603689),(240,100617193595030),(241,12416524427),(243,74962256293718162583183475),(246,1794162),(247,10588976087196683132960),(248,1085494516138827890),(249,128102769434758),(255,284758249185828961998302830642),(262,15503646835),(263,837769593967050778),(264,1035928528602734689),(267,12323506031602050981967),(269,1414190210337841178),(270,544998784414605372),(272,1532018),(273,113812741693455),(277,12765628834200420999227),(279,75264635318065312367788238),(280,1062952328007753873),(307,10201727009),(308,1121499123834839191),(309,72846303995931744575815833),(310,481935193277063238),(312,3210102802481504583706),(314,1053968764427460658),(315,100617327632498),(316,515037463908248090024069963916),(317,819754100241612915),(318,109412029935226482185691215),(319,515031419168469552435939123339),(338,2066283061724913549334),(342,1103501769634365555),(345,1859771),(346,1121499123901980838),(348,1040445323443552342),(353,36574249060222102464053273),(354,995415378846400626),(363,616566985978867816384903127154),(365,136351858475160),(366,3449203),(374,75264266383184935540662386),(375,827030392408698227366784401425),(385,517973337956999210),(386,34759827421229969580310534),(390,220457719136328),(396,517972787127312463),(397,13208332681419567013961),(401,8892317018168329642123),(403,1035927976699158551),(404,827042477460455760500823244872),(406,8523382166934332252302),(407,13893034119),(409,14429650977),(412,121509928083591),(414,65894464010804413272228039),(422,8264961050187745640480),(429,1040449725315358862),(431,508965588275159088),(432,132506722099345),(433,16174415905),(442,616562149795892947707212562576),(444,132502292406407),(445,56831271429371022594851252093598687308),(451,55315034689386229911437448),(455,1085496714893525134),(456,5050916748231637524401333480923281),(459,1630361895557537869),(463,1121528813870227632),(464,7707615265637301317279372867502108),(465,113813212414094),(467,127008090284239),(470,75264524655616365983866994),(473,70730646787462470421659686),(474,8634112154473709068347),(478,1918659564040838266886),(479,104584702257691367991533587),(480,55501069833355360575853292907055546395),(481,544998784078979163),(483,1504258905692782599),(484,508965587872505898),(485,1040451923734741107),(487,544759813907237043329574289551),(489,7933036814230610911367),(496,1837530776011939919),(498,53331682918429),(505,614091105900292572028834799814),(507,29017319088589939268976656),(508,8302003222002040750194),(511,507612241893141447603477659787),(512,1121528814205788361),(517,3357676757270472687630),(520,12765664863547799822362),(522,123709487816849),(525,1008923428546789520),(527,72543814313632103021019278),(541,120410819158130),(542,117112149532786),(546,9187564043223495475315),(547,981902380739747955),(548,56826191963904516446953612),(549,1121499123834781831),(550,981901281160478835),(551,11879456880),(563,136904768463029),(565,1747449987975569480),(569,129660504260980009196535822),(570,4422102624257213091369524367876211),(571,56826383301802037027020098710056026118),(572,1540279456911376406),(573,1540278906820018198),(575,1121523315238363340),(576,1121528813870309583),(577,93694961028354603122876443),(581,61484056442545548688442607980019204146),(586,471006293541859169428238257925715126272006),(591,9187564043225978699891),(592,463918595677175822),(594,123155503603791),(596,9187523502580377649304),(598,36271058496239748084465688),(599,1040455223410811022),(602,616566985831266862540575596744),(609,12483526689),(612,10469916705),(614,1121523314298642585),(615,9150634522432981614804),(620,114856808354500720858873916),(621,2454411749915450809180565459435543),(622,1558296054712647754),(623,3394610782210772647950),(624,1558296054712582170),(625,1558295504352788506),(626,75264524642109967228846195),(627,121510196109427),(633,927841588460568591),(634,846825948315481241548315213846),(636,65894057930196371574030368),(641,1837521980522823709),(643,1121528813467205789),(646,8892384612849502888155),(647,1121528813467689120),(651,10200997911),(652,1121528812595183789),(654,103367400792108542871592982),(656,12618009843415447429145),(657,12987052816778924777545),(658,3579082725447983906838),(659,886437914210985293532225134690),(660,981897980947857440),(661,1558304301049856011),(662,1121514517198987417),(663,15090724729618744590346),(664,1585320400987529296),(666,117269752542751101043810383),(670,1585320401323098192),(671,1585320401323098144),(672,1585320401323032608),(673,1585320401054597152),(675,10552519497145680920598),(685,224308023345251),(686,71032952232058840738758770),(688,1121528812863561843),(689,15705333875),(695,614091105900306089425457766568),(700,1085494518957596841),(708,113652235457531251960594505),(709,1288077325875019790),(710,36271648864101102147436584),(711,891425031574052344718489616454),(713,132506654941329),(716,9187577559523090161840),(718,12987588814957059964960),(720,9187577545777181294761),(722,9187564043225575891120),(729,58830449360938),(732,208923115028540),(733,66498779238556251163148428),(734,1085491219147604110),(743,1657386792259428429),(745,1711418441103540269),(746,33853944816855327812714540),(753,1080993118621917323),(756,1657386792527921200),(757,1657386792527724592),(759,9187460449436949430387),(760,1117015867454496920),(761,963884131992952971),(763,8560329705974331482318),(764,1925210),(765,132505044304017),(768,9150404799263123857496),(770,12470512455318239862802),(772,108203104070562660382826534),(775,104576326557677773400432651),(777,123155504037921),(778,9187564043225575850098),(779,70730204160210534969458823),(780,66196068168295132548989075),(781,4243233075995502854223),(782,1085491219214500000),(783,1121523315909517519),(789,1558296054712647739),(790,36272091640008665385730100),(791,136905641074802),(792,136905640812658),(794,136355885252723),(795,134704402956403),(796,8634044614227690414194),(798,132503433461929),(799,104878779481598909382877239),(800,1693419988130267224),(801,1693419988130267192),(802,80274080784518),(803,1693419987324829752),(806,62129588371516),(811,127005875413142),(813,1121528813869506649),(816,1117024664687632444),(820,128657491705971),(821,1035941726299537547),(824,4243161012352003268634),(825,537328847096122236276697055372),(826,208914994790460),(827,208914994659388),(828,208914457788476),(829,432),(830,66528171884636),(831,63779258589276),(832,53332421509152),(833,13577348635934797389872),(835,508960090113040416),(836,213856219643910),(837,8486466158039661658246),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,222652312666118),(842,224851335921670),(843,1842038771873669164),(844,3449143),(845,3481969),(846,3514655),(847,3547451),(848,12081045649),(850,113811265994887),(851,129204227285134),(852,3579064711049474424846),(856,1121530462063755417),(857,981902925864427635),(858,2103172047373022330904),(859,218256548134952),(860,131955220553809),(861,9187559539076595622088),(862,3187015),(863,64986551913254707258335368),(864,3186983),(867,3350823),(868,3186987),(870,2140020494574620327942),(871,47834259308566),(872,234214121611264016),(874,3186995),(875,1085470326815826055),(876,1117015867520909405),(877,3088695),(879,103916332548273),(880,1121520016569049241),(881,3547447),(882,594279228978066643760893263987),(884,3416379),(886,1711434386572542012),(887,15033630753),(888,12765664862997775097882),(889,3099395317538511470598),(890,3318099),(891,27506272503542194532073478),(892,222656742391880),(893,1288077325875019802),(894,224306009833544),(895,3394610777814538125334),(896,179771359182854),(897,284757040223115861970487869462),(900,544998783407841367),(901,13208949747138566045766),(902,63779392602162),(903,409871001766641678),(904,3514703),(905,7453250304037310570635),(906,2454453841690544221455374980022290),(908,7896143326083057901707),(910,3383639),(911,72846414640353094082592913),(912,14631256091),(913,132506251927705),(914,3514711),(915,123157181997089),(916,3394610782210772647958),(917,3383643),(918,1121523865061326963),(919,131953543487632),(920,1049465169229775018),(921,3514715),(922,30790016974870),(923,1121520013012082833),(925,53332421574688),(927,109412029908202684592807978),(928,109416273159295822887477290),(930,3579064711049474424854),(932,48384350666807),(935,3449191),(936,3481959),(937,1585320401255989280),(939,198467486580808),(940,4543799540227452726747481758023706),(942,3416427),(943,481938492550144017),(944,3481963),(946,8265123178124660703258),(947,50583642456090),(948,940869492838205937824014409800),(949,3357699279667998572614),(951,123159933321309),(952,2147696662),(953,1288079526508888075),(954,3416435),(955,8634058125027579117706),(956,72845344589573134576918664),(957,132506990534801),(958,8043753311868605218931),(959,121510599155912),(960,3948067152569081397327),(962,3449209),(964,9187564043225643262066),(965,13577312603838975057999),(968,66528171753532),(969,7785513052),(970,8486475169637500305608),(973,14698340487),(974,420),(975,424),(976,4243215057748501389391),(977,74962293200719307437859016),(978,8634058128876406464538),(979,104580127140965141401460814),(983,35063091916325800731099158),(985,1058472370632253579),(988,9187564043226247241842),(989,68007981018575742270840969),(991,117659959230487),(995,70730425516595134570651674),(998,8634085150470546735193),(999,481935743771099215),(1005,10470228001),(1006,8855473049823051710520),(1007,1013428677307007133),(1008,123708950945945),(1009,111829881547431942942285874),(1010,526981086296277024),(1020,9150593984536427307062),(1022,103371201177185291808202822),(1023,132503433453707),(1038,123709756219537),(1046,7505070978810781986970028349177906),(1049,114860719424482289627127837),(1061,1117015858729320480),(1065,569518312461471699435135221875),(1069,9187564043225978830963),(1071,8523377665534265466995),(1072,100949475365906288218857546),(1076,224851805790218),(1077,13892812833),(1079,1008908577555570715),(1080,13208386729564038815782),(1081,119311441690777),(1082,1035891143395065898),(1083,113643491678320666228826199),(1084,61964384938171274156474513),(1085,172627285393437),(1086,12987016787981637378080),(1087,66528171720760),(1088,53332488618016),(1089,53332220182560),(1090,3099395317540793450536),(1091,517972787932479526),(1092,66527433523256),(1093,544999334170386520),(1095,1085491219147604166),(1096,977397681265098894),(1097,136904298930380),(1098,136903225057395),(1099,62129588469840),(1100,116562259992721),(1101,3547423),(1102,101716906524814),(1103,101167351906439),(1104,981902930294153331),(1105,9187460451637516640371),(1106,6789226010846232313882),(1107,15200626076826045120544),(1108,132505044328562),(1109,569518312498405754068289568883),(1110,1013423728900579470),(1111,1008905284457136161),(1112,1711434386102509621),(1115,1288082823433101326),(1116,75264487744112722489966707),(1117,88521223381088),(1118,1121528814205984944),(1119,1040449725315334286),(1123,1121523865665069209),(1124,1121523865396904051),(1125,127008761004201),(1126,3514721),(1127,3481935),(1128,50032745381907),(1130,29319845736440270149992480),(1131,53332488683552),(1132,134705007009907),(1133,102814874558598),(1134,132505983885488),(1135,1040449725382910154),(1137,9187491979034602627275),(1138,132506252378321),(1139,3449175),(1140,106393515591103980252037152),(1141,950359589014364275),(1142,8671005645374336647302),(1143,72544072590571531473723507),(1144,12987016787981905428497),(1146,1117024664487215239),(1147,3416445),(1148,4427475311459307946008),(1149,213310893555784),(1150,128658296430691),(1151,413),(1152,3416411),(1153,127007485935751),(1154,72846414752957380498432167),(1155,63779392733266),(1156,8892371099301170503857),(1157,8634058125023552004111),(1158,1013423729370464327),(1159,71334740861516985543000203),(1160,127558852591799),(1161,127005875323022),(1162,1058472368484516013),(1163,7018293144695921571928420030791706),(1164,12550070355),(1165,1103500118286458995),(1166,13208413754460270542886),(1167,8634112177563386011744),(1168,102816149545099),(1169,113812004274315),(1170,972895731307700371),(1172,74962293182675219765354664),(1173,70730646877534465519370282),(1174,132505715417264),(1176,968388282986643591),(1177,123709555318944),(1179,1121528814205984941),(1180,5030617005654120920731282910216344),(1182,1666398390298755122),(1184,1053944578527314058),(1185,986406529787338887),(1186,132505379938511),(1187,75264487744095128089059443),(1188,1013429776415981724),(1190,1837521980254511180),(1191,12684992654),(1192,11409891470),(1193,11585073225236054728730),(1195,1085491220020134095),(1196,517976086736068650),(1197,136351656902713),(1198,8302016736099458162803),(1199,1657386792460615728),(1202,119310837670039),(1203,517972787932512298),(1204,1013428127551529110),(1205,1288072926284922897),(1206,136905573990569),(1207,118211392749703),(1208,12483526717),(1209,837770146273615987),(1210,123709890977992),(1211,118211594215559),(1212,1288077324331466777),(1214,995413729243439254),(1215,972895729294188615),(1216,1121531011081502901),(1217,121510196502728),(1218,436899196801646618),(1219,100617461899411),(1221,75264192533156598530596979),(1222,48384350666774),(1223,463919145969901590),(1224,53332421525578),(1226,1121520016703504534),(1227,8855450584058294812829),(1228,1085497268072366281),(1229,7505387856700126030729720984199195),(1231,1630365194696540234),(1232,1067469673812541582),(1233,1121528813870252208),(1234,8523382168583667310797),(1235,1085496168627806416),(1236,517946946456313882),(1238,8117481711128026448011),(1239,1288061931168702486),(1240,72544183262030423676157994),(1241,1040449725517127830),(1242,1558298803491651610),(1243,114363102093451),(1244,1711427238203187229),(1245,32039412254177976394006534),(1246,1657386792259280973),(1247,837770698042974323),(1248,13577312604388730871887),(1249,1053968764359983142),(1250,12987052816778052313120),(1251,36573880323514957748928556),(1252,50031738748950),(1253,126458200178759),(1254,1396163716999209010),(1255,517946396431958042),(1256,66497856869814173953056908),(1257,47832447057946),(1258,1121530462130856089),(1259,1080967826297389200),(1260,62129588273200),(1261,8486466158589753508040),(1262,75264487744115471537471603),(1263,8855419053355559501905),(1264,75264635363109005894017224),(1265,1121520017039089872),(1266,8486488679886492393677),(1267,75264118786712700137881800),(1268,8523364152535823220878),(1269,981886983751221391),(1270,616566985868164852638689968280),(1271,113811266052235),(1275,127008761307271),(1277,1121520016703488160),(1279,8855495595862292480139),(1282,12986944727088460570656),(1283,1558296054712582203),(1284,75264118786712700272099528),(1285,1121530461929537689),(1286,4462635249165255837419295248351370),(1287,73752592536779443454320793),(1288,842273747645841542),(1289,981870488794849340),(1290,64987621918987124745617555),(1291,1121528814205984976),(1292,1288072926284955665),(1293,10551947485560401297437),(1294,13355951674954057736271),(1295,70730683825120790760251596),(1296,8634058125577939419334),(1298,224855966539786),(1299,416),(1300,517964540790104090),(1302,9187496482082192269426),(1303,1085491220019650705),(1304,75263565195218960382132368),(1305,127558852591655),(1306,123708950913169),(1307,9187564044875917402320),(1308,986402681496641678),(1311,1053928081825964123),(1312,1035930730847666349),(1313,12618090910408166268998),(1314,12765628834750780792858),(1315,3506289),(1316,4888640139939974774716667598012592),(1317,1103481976277581939),(1318,134704335847539),(1319,96768433021074),(1320,8486475169637500330190),(1321,4464639049123836264488),(1322,75264524642109967228846280),(1324,132506654687401),(1325,108203104088588605979287631),(1326,190221619183645),(1327,1116992773346967574),(1328,14020070494803673833564),(1329,409860005374984217),(1330,72845455256526777952116872),(1331,10551947470167238508569),(1333,1121523315976626377),(1334,114905475383328),(1337,1504253408134668358),(1338,123624987840968476690931730),(1339,1053956124741918855),(1341,1630361895557636173),(1342,1121528813870252205),(1343,127008761258150),(1344,15033663521),(1345,1121528813870227601),(1346,225331384385924658206475477010),(1347,50029926785038),(1348,12322934001327489499150),(1349,12987052816778924843040),(1350,1745010702),(1351,436899197472956448),(1352,1085496168560730313),(1353,118761684885527),(1354,121510733349021),(1355,297137346941367964621597106216),(1356,9187564043223428407410),(1357,1540294300318351379),(1358,1121528814004502732),(1359,136903762043084),(1360,1121523315976560841),(1361,968382784086392978),(1362,8560329705974532849870),(1363,136903761952921),(1364,111834272426527470155358258),(1365,1121523862913581171),(1366,9187564043226246914162),(1367,9187564045425740357849),(1368,7895909108658951815200),(1369,981904029939548275),(1370,2140056523923073073162),(1371,1711431637256331309),(1372,9150593986729276547159),(1373,842273746773524627),(1374,1121523865665241272),(1376,50031738748942),(1377,65288746528717261354746001),(1378,65289410557456870878118033),(1380,15054128484548048707616),(1381,1085496168560664777),(1383,8486475169637231820883),(1384,616564264862611900152912478359),(1386,1044962122311327951),(1387,8486479672687237652682),(1388,126458401448087),(1389,1121515068766748853),(1391,56826413324833400894414988),(1392,968374537145335946),(1393,132502560841867),(1395,1040445326731444279),(1396,72846488553456568914010314),(1397,113808983597131),(1400,118761349890134),(1401,1121530462734835865),(1402,1085496168627699915),(1403,1040449725315268631),(1404,9187564044874642219212),(1405,1117015867454570701),(1406,10551947485560669921312),(1407,113812742193227),(1408,544988887064903712),(1409,1121528812594897041),(1413,981904030141407347),(1414,1040449725315375251),(1415,569518312498405754068088193139),(1417,1121523315305160857),(1418,995415378779332723),(1419,517963990832963606),(1420,12987016787981905813536),(1421,13577920662914648899632),(1422,34760011924705551143452694),(1423,1121528813870317745),(1424,9187564044875917443243),(1425,1121514518809354390),(1426,1121528813870399686),(1427,136355885195379),(1428,119857236893723),(1429,311),(1430,132505983983792),(1432,132506990543021),(1433,968376186748067955),(1434,614090803521196144193589633121),(1435,224854087524358),(1436,123709890822301),(1437,1013428677374443677),(1438,129206509478033),(1439,1013430327178403985),(1441,132502560841870),(1442,132502762373262),(1443,113813011087499),(1445,1035927981263011974),(1446,109412816633991),(1447,12986944724889504055321),(1448,8633913996644156047532),(1450,1013430876330262673),(1451,29319808829436374234169367),(1452,6863017558367844589683),(1453,127005405561001),(1454,4462657536921223530864991035064458),(1455,8855491060922825105507),(1456,113809252540550),(1457,1013428127752462486),(1459,972895731106128019),(1460,1121523865061097589),(1462,972895730300936330),(1463,69823509831548701609443443),(1464,8486488680436113793171),(1468,98416425255046),(1471,127005942538390),(1472,1040455773166624934),(1473,70428415458710186940809350),(1475,8265132239754171080737),(1476,11437499272096421175334),(1477,977399330801049742),(1478,936862535705018507),(1479,8855486620552029077654),(1480,127008760782983),(1481,1085496166949920910),(1482,1121528813870399654),(1484,1053963823470960778),(1485,1049465171377447046),(1489,119853277708320),(1490,1540279456911474743),(1491,15033565217),(1493,1657386792527921232),(1494,2877773149089082458118),(1495,56826413423925238221193362),(1496,102815814008966),(1500,1085496168627437740),(1502,136351858450599),(1503,8523413693231168536710),(1505,12416532649),(1506,127008760971335),(1509,1080977166776803345),(1512,1085495068646342832),(1513,12987016787981838319633),(1515,118209782366343),(1518,1121528813870080169),(1519,56826413423925238221193367),(1520,8634112154473641828406),(1521,27506272503543844001349638),(1522,34760196392146287232024598),(1523,127008761053319),(1524,127558852501670),(1525,123709286916241),(1527,127005942538416),(1529,8670983143871089336523),(1530,1085496168560328873),(1532,945838393240854617),(1534,1085491220020134100),(1536,132505379938449),(1537,9039918025895102906524),(1539,8855486617803384610984),(1540,131957033476281),(1541,136904701657257),(1543,1058466322915647630),(1544,114363102478481),(1546,4746653366473757432139193024839814),(1547,12322933991431280402446),(1548,9150422813659485626426),(1550,1040449725517127703),(1551,1080981022584717456),(1555,8597218685024632193230),(1559,75264635128894884081246356),(1562,8634058125027780444298),(1563,1121515066753458342),(1564,8855364996965891448886),(1566,75263159357832243644145800),(1567,34760011924705550136508438),(1570,74962293200719305290121384),(1572,8523413690482456576143),(1574,1053944576916668455),(1577,4746653365566915461945481910894726),(1579,1121496924475826326),(1580,9150666051479267508390),(1584,1053967119656853683),(1585,968376736571383955),(1586,12766200861180406939674),(1588,1121528813467541680),(1592,1013431426757615773),(1594,842273747646120104),(1596,886401642377635721902182555727),(1597,8634058125027579355278),(1598,13872496542763753201720),(1600,6899906541816393212058),(1602,4746653365566915461945483857084550),(1604,136903225057464),(1607,6936818046012461760659),(1608,968375087236817043),(1609,127005942538418),(1610,75264524642109967967109296),(1613,11437499272096421175318),(1615,136901614297260),(1618,8265123242997524987979),(1619,100616522113121),(1621,8892267506062165672078),(1622,118761685672083),(1623,963872585039691799),(1624,3473521),(1627,118207768879242),(1630,4543799557155107736773363735101585),(1632,123705595469969),(1633,8744693534779314937998),(1634,981884784526180375),(1635,222657614946376),(1636,224306882388040),(1637,6863017558368784269427),(1639,114363102445583),(1640,827016490425324027076103684110),(1642,136904701427881),(1643,113811266027659),(1644,8634008573884658434183),(1647,213858971246598),(1648,1121530463808970936),(1649,1121530462734844057),(1650,75264524642109966758838415),(1651,16174710961),(1652,66497856833785376934101137),(1654,846820508149126327687409426454),(1655,1396207697397170198),(1657,113259563843727),(1658,8486515704233438339277),(1659,96768432914471),(1660,1013428677642551441),(1661,213858702778378),(1662,1013430327178428573),(1663,3579078221850168524822),(1666,1013430876934668495),(1669,1121528813467697312),(1670,66498926925102680015872140),(1671,123709823328401),(1673,8265132240304329556001),(1674,1585329197751664657),(1675,1121520016233693344),(1676,9187491980133442781341),(1677,1121520016233332893),(1678,127008761372807),(1679,72845455256526777952116878),(1681,103916131229862),(1682,12322906976431257542670),(1683,1657386792460812368),(1684,10551929466763845304337),(1685,103916399558813),(1687,136905372598441),(1689,1121528813870096557),(1690,1121523314768093296),(1692,64987289796530653948436616),(1693,64987511238522682488291475),(1698,981897974974750798),(1699,102815948218510),(1700,100616656527502),(1701,1121515068766724249),(1702,12618036865563303231567),(1703,12618550336945597931607),(1707,1121528813870317752),(1708,981902378725490711),(1709,113810863341714),(1714,981886985562406939),(1716,39216688545572550453213186462837874828),(1721,71032915230467808044458118),(1725,1080992567254687822),(1727,1085496168627544240),(1728,1053962166686457949),(1730,127008760193063),(1733,986407080079843475),(1735,10201341985),(1736,34457559077345613054541847),(1738,428),(1739,34759975017706603835293718),(1740,343),(1741,100949475365906288218857486),(1744,1288061931168702478),(1745,596757829619378413292138127536),(1746,119859250954267),(1747,7969808679346279465096),(1748,9187564043226247004313),(1751,986402131471908998),(1752,59487983428382150590640564383324520527),(1753,7896044216647773003834),(1754,2147663886),(1755,69521536658088626178605256),(1759,75264524637605818181296335),(1760,9187564032779745657000),(1762,117657945956491),(1763,8523382168583599734931),(1764,9187564045425672847533),(1765,544988887400505424),(1766,66801158213357756927279240),(1767,4482848325663525781442146834940040),(1768,8634112156672665083962),(1771,1950106471165780006),(1772,238046415077390),(1773,1292580925569687590),(1779,10552596003907011272736),(1780,8634058125023820988487),(1785,842274297670189194),(1786,70730204160208885702017159),(1788,3210102802479558344718),(1789,1504246261309063185),(1790,12765664862997775466522),(1791,9150638968851158327395),(1793,9187577559523358728417),(1795,544988887333396560),(1796,10552596058334715895840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184053819304f1 0x2e9c01080a50016 0x5ec54080c701ca 0x2e40f4814281a7) (w 0x243c05a40b98066 0x2e40dd86df045a 0x34c2468331062a 0x18404380a70326)) (q (w 0x2e9c01080a50016 0x31c07380e50176 0x35a2069c17b1502 0xd40dd83150452) (w 0x27ac05880b50066 0x39407380d31a26 0x2c03080bb018e 0x64c0bd8a81174e))) (q (q (w 0x29405380310042 0x6044f58672806b 0x2e9c54081931a26 0x1dfc05b8ba68177) (w 0x29c05d84b9097a 0x2c0308031010e 0x2e9c5408021014a 0x191205dc0350972)) (q (w 0x12e45d38021014a 0x94c2ef40c7806a 0xb1408b805b076e 0x34e5d38a8100c2) (w 0xeda075c5c30369 0x2e9c540806100b6 0x16c3bf80b680b7 0x4d411280d301d6)))) (q (q (q (w 0x31c4f480b1016a 0xc5440f80610176 0x2a045d388130016 0x12e425984bd097e) (w 0x840c980a5006a 0xccc04380a70062 0x5da01ac2210063 0x1c3a02dc0e5060e)) (q (w 0xc5c407807906de 0x20644be806507fe 0x204c226851b1546 0x2ebc333810f0cca) (w 0x81c0be817701ce 0xc2456f800b02be 0x840c981b900d2 0x2e9c54086ef0062))) (q (q (w 0x7846e64065806a 0x5f45d7810f1586 0xcc0c9803100b6 0x29612b8778810f) (w 0x874053c6651031 0x207c052881b0163 0xd40c984bf10e6 0x1bbc03281bb0066)) (q (w 0x2a0401882fd174e 0x2c44b6881e816f 0xcc052881b006a 0x2e9c03281bb0dde) (w 0x18dc01881931502 0x2e1a052c0350626 0x1bbc46c863701ce 0x78c0a240b19502))))) (q (q (q (q (w 0x2e9c37780330326 0xd4413f80b88177 0x29405d80e7062a 0x6ec04382fd016e) (w 0x16c5d3800900ca 0xc43778a8102be 0x13dc40a40b98326 0xd401187911026)) (q (w 0xb542d040239036 0x2e401b8023103e 0x2ec0738175062a 0xbf405b80a50162) (w 0x2401a8ba7010e 0x2a040af805b0376 0x1940c980310dde 0x373a011c0310412))) (q (q (w 0x6ec01986bf03d2 0x42406d805b02f2 0x64c011800b02b6 0x2a0437780310042) (w 0x2852011c065174e 0xcc18a81bb04de 0x56c08480db158a 0x1ac00588731a72)) (q (w 0x2e9c032802300c2 0x840c986ef1502 0x47c0b940218062 0x105401040238042) (w 0x8c0b687c28067 0x4bc05340358042 0x203c4ba88130296 0xc401a84070826)))) (q (q (q (w 0x343c01080330faa 0xce01080230f86 0x153c499866700ad 0x1f0c01981970972) (w 0x64c01880210046 0x14e410c86788043 0x1be45d585e90366 0x8e31485cf14a6)) (q (w 0xfc46e5866d1755 0xb0415f86410046 0x222447b876d0f06 0x8e24c8a2711fe) (w 0xc63b88a930ecd 0x1cf44e48a0509b5 0x174c186403391fe 0xb1c47c86e70602))) (q (q (w 0xa0c1428676806b 0x124c3d74035806a 0x336201bc4250c4a 0x20459b405783a2) (w 0x1e462682a880cb 0x21e33d8db50dc6 0x221a052c3cd0909 0x16ca053c0110026)) (q (w 0xaa2022c045008e 0x98415440b18206 0x1c845148812816f 0x2ee37c874a8173) (w 0x160435687850c8d 0x1a542ad831a818f 0x1140c640d397c6 0x1041ce847681b7)))))) (q (q (q (q (q (w 0x235c39283450026 0x36544c687711b6a 0x30658b80c11076 0x11aa075c0131759) (w 0x290c1a280170d7a 0x365446b88830e4a 0x42627888d6802f 0x34cc3c4845f1a19)) (q (w 0x208a034c0691606 0x1282087cb1719da 0xc1403f818d008e 0x233c53983e31a9a) (w 0x220c080889b11ce 0x19ec3ce879f11ae 0x1b12093c31d131e 0x20ea095c1c30d26))) (q (q (w 0x54c546413390de 0x70c361868d00fe 0x98464d82a90582 0x1ca209ac67b0dc6) (w 0x1b6c5c441458296 0xd820b6c5810c8e 0x40c05b41738b22 0x1fcc69487b4816f)) (q (w 0xf9c1cc837a82eb 0x365a0bcc8611632 0x40434a417b8206 0x2614512894c82fb) (w 0x290200bc0170e06 0xc9c38141a1849a 0x1a1c42841a5907a 0x20437941cd904e)))) (q (q (q (w 0x29cc54d83730142 0xc7443083e702f2 0x229c18241799632 0x7861f8888283a7) (w 0x78e3fa83190fdd 0x359400b860f1581 0x365439987f10fce 0x1bec3818132802f)) (q (w 0x365434e80170206 0x3443d440179022 0x7a637d891681a3 0x2bf2101c89d16fd) (w 0x24520f7c4f703de 0x160c01142078496 0xb445f740239036 0x8766ed858a8433))) (q (q (w 0x80a10fc59b1671 0x1382101c1cf0cae 0x80a112c8810776 0x1dc40c680ef00f2) (w 0x892114cd950d3a 0x365434e818d09ee 0x2404390822d902a 0x1244177424b944e)) (q (w 0x92e125881284f3 0x6d4384821b0ba9 0x55c11584e306d2 0x204c3fd881f0852) (w 0x159412580211022 0x289c48086e90bca 0x1f3a10dc117036b 0x201c54585230e2a))))) (q (q (q (q (w 0x281427b8753101a 0x8b4099815702a2 0x289c48081b50436 0x381a099cd95119a) (w 0x2a3440a89b50776 0x24040ab87e90206 0x84408881f144e 0x204c09987fb0002)) (q (w 0x25c445d861c8267 0x83c2278517082e 0x1e410187e90a52 0x55c4e48ac101de) (w 0x14cc1dc85e50ff6 0x12440c141b58266 0x153c480872509e2 0x105c5138d950a9a))) (q (q (w 0x64c010881106c6 0x1fa20c1c133036a 0x1c5c21981b58206 0x291446884530006) (w 0x80c40c836f0456 0x2b0407780790102 0x1dcc3fd81571392 0x289c6ca89010d3a)) (q (w 0x2ce2001c183022e 0x105c2a6854f1596 0xc0c983630992 0x204c0998183022e) (w 0x2b0403c8af68007 0x3062099c7fb1392 0x2e9457e87d30fc2 0x5c21487e914ba)))) (q (q (q (w 0x1c9440781331022 0x289c6ca89010d3a 0x4ce0018565041a 0x1f0a0c1c003101d) (w 0x32dc4d9421b81ee 0xd9c03c840b0842 0x237c1ec85f10702 0x8ae19a83a7143e)) (q (w 0x10841ee8c1d0a49 0x20543b2822b09ee 0x8ae0ab83a70922 0x256c57a80c714cd) (w 0x101425c888f0f86 0x1fec3f4881f0456 0xe9c19a8491022e 0x31e00081830266))) (q (q (w 0x1fa440f81ef1029 0xc4c18b8a2083df 0x2cec3e184d101f2 0x239c0a687d50e46) (w 0x1ab4374890111ee 0x207c40c8afd0d56 0x20440f78a910fd2 0x31c08b87fb0002)) (q (w 0x1d12099c1330306 0x207c40a81030932 0x4cc1ee84050fd2 0x31c40887fb02ae) (w 0x5b2063c0010306 0x2e0456a8491037a 0x31c4094133874e 0x203c08e8362818f))))))) (q (q (q (q (q (q (w 0x304208ec003018e 0xc5c6fc416d86ce 0xd9c1eb83d100f2 0x1fec40f863f1bfa) (w 0x102440984290e42 0x40c1b18003101e 0x84408811d0fd2 0x347c38f4183818e)) (q (w 0x45c0f7c08d04a6 0x47426484090326 0xd8c001880f0306 0x10240f74003818e) (w 0x47667d8690818f 0xce01984a716ad 0x4b4226845d0099 0x1360d1848910be))) (q (q (w 0x132096c1bd16b1 0x12e442f89711672 0xbf43e18811102a 0x83c53381030066) (w 0x14a444d80ef0fd2 0x203c33d89c90452 0xce3fd87211026 0x5c560807906b5)) (q (w 0xb0c3e183b90aca 0x1c8440980010fd2 0x204200bc0330ff6 0x272403c8103095e) (w 0x5c10687e91582 0x5e3fd88130066 0x204410686710fd1 0x1fec40f80170042)))) (q (q (q (w 0x287200bc8130e42 0xce34a874d0ab2 0xae2026c017022d 0x272403c80ef0206) (w 0x1c6c30241839582 0x206434a8c65148a 0x1fc08b80fb0206 0x2b044e487330102)) (q (w 0x203c00087e91b2a 0x1fec3908813002e 0x40c187e88347 0x60e40987fb0346) (w 0x1846e28d230891 0x244c10186a100b2 0x2340e782411282 0x1660108193174e))) (q (q (w 0x11cc040807f0065 0x45c40c8c6506de 0x1c94399875d077e 0x19ec6ca8a271136) (w 0x204c00b8565101e 0x2044001881b0e42 0x26b2019c1830042 0xe4c29e80e709e2)) (q (w 0xf6c1d183dd1132 0x2a34573807907b2 0x126400087e90206 0x64c3778ba7102a) (w 0x204447f873d0992 0x25c4ec40e78042 0x1f0a04bc7ad0132 0x22b451a831701f2))))) (q (q (q (q (w 0x40c5468079012e 0x1c9407380010fd2 0xcc02688191b2a 0x2044390881f1036) (w 0xc00b81830042 0xf7c28285408007 0x226c3888278802f 0xce33d8d951106)) (q (w 0x1cf459b80171299 0x2ac47f87710102 0x25c4376404d9b6a 0xa04bc4f10a22) (w 0x105c2a640998cc6 0x4d2055c19306c6 0x1d245d2831f085a 0x40c02640e78206))) (q (q (w 0xce1f48032809b 0x271437e84a31591 0x76400a40f9802e 0x1b1c34b86431712) (w 0x9843118ab701f2 0x1e7434c820d0fd2 0x23fc39e87830f1e 0x1fec40f8819101e)) (q (w 0x5640a85650132 0x20446ca872501cd 0x8343f440e78042 0x84408849901ce) (w 0x207c40a880f002a 0x2a0200ac5650ff6 0xf744d2405980b2 0x12444ad888310e6)))) (q (q (q (w 0x333a073c3a70266 0x12642c583dd15ce 0x226c07388111096 0x2642b180030cf6) (w 0x205440f87fb002a 0x32dc4ad40e78fd2 0x207c02581331b8e 0x83407340f98fd2)) (q (w 0x2e9c10680c681cf 0x5407381931502 0x6f41e540e78132 0x8343f48ae7016e) (w 0x204433d84990dc6 0x207c40a80e703ce 0xc2b180150ff6 0x7b400140158132))) (q (q (w 0x3fc0c74015802a 0x36d4032877081cf 0x3fc07d869480cb 0x3bc6da413380ca) (w 0x60e28680aa826b 0x1c8c0d1c51714bd 0x54130887b0faa 0x19ec34f87e90ff6)) (q (w 0x7be00181ed0002 0x17ac1cc8dfb0491 0x1ce41f086d30a16 0x80e16086970d6e) (w 0x2734077849115e1 0x10841018c9b10fe 0x24f417f830108a6 0x19842e28a6110f6)))))) (q (q (q (q (q (w 0x14cc00184d504c2 0x206440f87fb002a 0x1e3c3b687e9101e 0x1a646ca871111fe) (w 0x19ec34f879d05ba 0x7bc40d80010132 0xcb20f7c00303da 0x26bc3ea4203811a)) (q (w 0x20440818086841b 0x98402b800b01f2 0xc0f7804b0ac6 0x43f480990ff6) (w 0x2a3202bc00303da 0x70c2d8801105ca 0x1a4428586c10732 0xb042298739016e))) (q (q (w 0x1c343b086970d32 0xc043ce87350cfe 0x188c65885c505fe 0x206c330826102de) (w 0x1fec40f88190986 0xc26a85650306 0x40c00a85330132 0x15c3f480211022)) (q (w 0x2d5413340158002 0x337a02bc1930fc2 0x305c3488a8d063e 0x1eb40ee824700fa) (w 0xf745f5889712be 0x32c4467869b0206 0xc00a81ec80fb 0xd9c4688bac8007)))) (q (q (q (w 0xee43bb83db007e 0x129c3b4401580f2 0x13dc340873b0946 0x1a4201fc8ff0f1e) (w 0x17342d740f999be 0x46c664416f83f2 0xe5c2e38baa8307 0x7be25c88108387)) (q (w 0x8543b8811d0d69 0x16b4181804905ca 0xa0c3ce874f03be 0x6cc07980f0823b) (w 0x12417282150ee2 0x77c2d68303023a 0x3c6141879d0e9e 0x15b2079cac11025))) (q (q (w 0x1a5c0eb87e912fe 0x331c66487c30366 0x126425384ab1022 0x271c32186410922) (w 0x22c428285010602 0x188c3fd867d0cea 0x1d3c47f878f0f06 0xfc2fc411d8f3a)) (q (w 0x17942d4881f0c46 0x7e63318720807f 0xf5c5f989691675 0x204420a8529080a) (w 0x1f5439187c312f2 0x1e3c3fd88131066 0x19ec34f873311fe 0x63403c877101de))))) (q (q (q (q (w 0x16e2107cd950d3a 0x94c51785fd12e2 0x203c50c87ad082e 0x8a42028c0e8453) (w 0x63403c820f012e 0x188c01f881503f2 0x1a7447f878f103e 0x2cd43f4403f9b2a)) (q (w 0x20442e886fd0d2e 0x4742e784a3094e 0x31f42c1876d10ee 0x206c44588ff0f06) (w 0x207c3118003102e 0x1eec3ef8528812f 0x1f5445d813f0286 0x1e3c3fd88131066))) (q (q (w 0x19ec34f873311fe 0x1dc40778d95102a 0x1dc409287c30cc6 0x124415e809703f2) (w 0xfc40d888b18fa 0x1e0c40f8623102e 0x1e4201fc00311fe 0x25e0a982e30186)) (q (w 0x14fc3208501138d 0x25c3b880ef17f2 0x47410885cb001a 0x2adc3c1873d102e) (w 0x97c47f878f0c46 0xe8204bc4210ff6 0x524171879108a6 0x24a462240c382ae)))) (q (q (q (w 0x1eb46a482531686 0x63403c880f1432 0x1e440a86690a4e 0xed404b80c3031a) (w 0x1d3c3c185891032 0x23f448388170f3a 0x1e3c311803f04ea 0x1a743fd881f11fe)) (q (w 0x3c204bc0031b2a 0x206c3308c7d0b8a 0xfc47e8819012e 0x23fc51387830eba) (w 0x188c00188170ff6 0xd2c3b4403f903e 0x2ba04bc5410a7e 0x842057cb3918e2))) (q (q (w 0xfc0f640c38226 0x44e01f811681e3 0x10145c987a30b79 0x1cec2488030823b) (w 0x120c37d403189ee 0x36543998224824b 0x1bfa0a1c80f1582 0x7e627b8cff15d6)) (q (w 0x129c2518d910ecd 0x27245d184f7151e 0x207c01f8813130a 0x1f0a107c7fb0e42) (w 0x10cc07b82259a1e 0x114c27886950e36 0x3194522807f017e 0x2064390880f0a52)))))))) (q (q (q (q (q (q (q (w 0x204c4e48ac1001e 0x3e6ca87330ff6 0x204431c83d30015 0x1844bc87e90726) (w 0x2d43e1851700d6 0x26c3d681a7146a 0x1f5434183dd048a 0x160c0a685c5112e)) (q (w 0x2054007811d1036 0x1a74399869f041e 0x19ec03c876d0f1e 0x272456088ff1b2a) (w 0x204c39081131032 0x205c40f87fb007e 0x125201fc0f10006 0xc741df851d0202))) (q (q (w 0x1c94388869d0f42 0x1bda04dcd950e66 0x20403f898f093a 0x204427184a1030a) (w 0x127454240f18042 0x3c426b8d4d0d9e 0x1c941df84fd09f6 0xc746ca87330d3a)) (q (w 0x3c2089c0211022 0xc74522836f14e6 0x2472078c0211022 0x11bc0c886f70022) (w 0x2820c8c471093a 0xdc40c2810101a6 0x1ccc38880f1131e 0x10ac3ce874f1b2a)))) (q (q (q (w 0x203a069c0211022 0x13841b380d315ae 0x153c27884910ece 0x64c1b18417145e) (w 0x846ca87330992 0xdc40c880d281e3 0x1db40108811137a 0x1d3c2c1869d11fe)) (q (w 0x1ccc27087670f3a 0xcbc03840d39b2a 0x133c0fa4191902a 0xb340e48ac308c6) (w 0xe1c0dd802f04ae 0xf7435c802d14ca 0x6143f480a100e2 0x263c3a4871101de))) (q (q (w 0x1bbc40b81931b2a 0x207c40a8499174e 0x844e5880f1022 0xbe01f80030986) (w 0x1d2418b85fb0045 0x205424c8ba7102e 0x1fa40108811103e 0xc01f802f0322)) (q (w 0x206c08980d28047 0x204c390809b01e2 0x8c40b881f1022 0xc01f8021101e) (w 0x1c647e870a805f 0x1e743a7866303da 0x272c01785110156 0x130c001881f0042))))) (q (q (q (q (w 0x15a017c023007e 0x130c40880b909e2 0xfc010802f0046 0x17a2055c1170143) (w 0x1eb469385c5013a 0x108c1b683f6813b 0x2ce43b384e10686 0x3654399853309e2)) (q (w 0x27404a8d2700ae 0x206c2c180ab1032 0x23fc3b680a101e2 0x8440888130e42) (w 0x205c01f84c3103e 0xbc1dc80230006 0xc28880568007 0xfc2618023005e))) (q (q (w 0x8e34088008007 0x3242017c08101cd 0x2c0c0dd403f8596 0x2a3c408409d9a5e) (w 0x1a9c6a481ba8143 0x34e02a85fc8157 0x166454f8a4d0911 0x160403140e7873e)) (q (w 0x10d4258879480c7 0x44e25d856081e3 0x6b660082530359 0x26fa0e4c94d024d) (w 0x21a403241f5859e 0x157416b4065895a 0x83e2c882530b26 0x277a095c1d70255)))) (q (q (q (w 0x1f2a114c5430ea6 0x124425f8cc50e76 0x53c09582a88457 0x44095c2611936) (w 0xea40bf422d8082 0x36d41118882848f 0x66c662422395ce 0xe9c45f84bf00f2)) (q (w 0x3bc08180f51022 0xe9c25889e88337 0x92e3178a0a8493 0x115c4a2826b09a5) (w 0x95e1d3892d1366 0x155a095c1530255 0x376205dc3470176 0x150c0ab8747198a))) (q (q (w 0x1f843e9425f8d52 0xf6c5a68b4a84d7 0xa1c2c383bc84f3 0x1844306848b017e) (w 0x1e7416e874f05d6 0x2fe077867b0d3e 0x235a13fc0311079 0x124411581bf0db2)) (q (w 0x33ec14380bf0d22 0x155410a81fb0c1a 0x1d3c4d48261139e 0x3d407f879d05ba) (w 0x23c404140bf8ee2 0x1a543518cc91632 0x128c00c40838d1e 0x78625381e083f7)))))) (q (q (q (q (q (w 0x8ae204808d1955 0x21c447883490a05 0x2eb434a81590766 0x21c4a08263037a) (w 0x23fc39e84d50096 0x3744022879d0e9e 0x201c6da80a700f2 0xc92022c3b9100a)) (q (w 0x40c07f80fb0e02 0x6340238a8881f7 0xf74340404780fe 0x145c08181ee84c7) (w 0x426248810883df 0x20043d58bd31011 0xa162208b668507 0xa2e29a86bd0651))) (q (q (w 0x922158c6810fdd 0xf740b642b99146 0x171428489b882db 0x10140518d16857f) (w 0x15242cd89a68147 0xb062028dbf096a 0x2042161c7e10fa9 0xfac17742c58042)) (q (w 0x1bec00880f8858f 0x2da2008c58b016e 0x10842b6870d0b02 0x3bc2468489062e) (w 0x1d3c33d86e30552 0xcac0c440f98f3a 0x10843868621091a 0x3d43e184bf0912)))) (q (q (q (w 0x326c07789cd1022 0x984001867b0dc6 0x1ae43f289c0859b 0x18442b382cd101e) (w 0x12fc24484210e1a 0x204407780f50f86 0x9844e68b891936 0x19ec37188ff0eda)) (q (w 0x205c001879d05ba 0x27242fc42d59036 0x3e425f87c285af 0x204416b82a101ea) (w 0x19ec44d82611c12 0x3e615e88170006 0xa863fd881505aa 0xb1440981570ce1))) (q (q (w 0xb663fd866305ab 0x3e416642a18542 0xb1c3d640f98ff6 0x1cda163c4b7082a) (w 0x204410b81a7834e 0x1f5407c880f058e 0x1fec13082a110f6 0x206c52387110d3a)) (q (w 0x3e6001867b0d3e 0x99c10b87e1101d 0x64c16284c30e6e 0x206c523871101f2) (w 0x277207cc0030542 0x27ec2a582a1912a 0x116c45c42cd896e 0x15a171c99513c2))))) (q (q (q (q (w 0x45a172c1931a32 0x1a0440940f981f2 0x3434542e78d72 0x10ac1b38043175a) (w 0x1c843158a07151a 0x8440a84f70206 0xee46ca8733058a 0x23404a88130ff6)) (q (w 0x20401c42e9974e 0x205440d8d9b0206 0xbae6ca8711058a 0xc2e40987210061) (w 0x226c70488110cc6 0x2ba2186c8150cf6 0xc3e2eb83fb06fe 0x137403c831715fd))) (q (q (w 0x1c74395818f08f6 0xc6e3a3873d1136 0x40c40a8be51025 0x92c54e8658863f) (w 0x94c1154325954e 0x30f2193cba70457 0xc9c1864329805a 0x30fa193c0f9053e)) (q (w 0x151a195c8130206 0x254c37581030d3a 0x3bc4ca432d9652 0x98419682a51022) (w 0x116432a82bd0ff6 0xc544b88da508ca 0x224c4ab85611676 0x10141878d170326)))) (q (q (q (w 0xc07c83270cc6 0x6ac10f84a8854b 0xa961528116843f 0x28e0c980210145) (w 0x2a7c2b080f10629 0x2054026880e864f 0x125c0eb8034809b 0x2dc4e680370a6e)) (q (w 0xb1440a81030e92 0x23fc3c786ef023e 0xd6130867b0dc6 0x204c39084f70285) (w 0x50e3fd8037902a 0x1fea196c2a50cc6 0x198c196833185aa 0x3c4294432d822e))) (q (q (w 0x36dc4f38bfd082e 0xcb407c84b70226 0x2042078c003054a 0x19ec44d80f11bce) (w 0x222078c1170ff6 0x64c28787fb12e2 0xc07c832d01e2 0xcb407881930a0e)) (q (w 0x22608b80f90006 0x353c58940998132 0x165c4c040f199aa 0x19ec44d8e0881f3) (w 0x195216ac2d5054b 0x6ec169865901f2 0x14843e08aa701e2 0x200423f88110852))))))) (q (q (q (q (q (q (w 0x198c04480991006 0x198c6ca82d50e4a 0x22404c847f1022 0x6ec5538d4a81e3) (w 0xb9c40a40f98f92 0x3c4173c66305ab 0xf7412f40f185b2 0x205424884bf00f2)) (q (w 0xa7c1d382b911be 0xc3212fc0990112 0x3c60788b3d174e 0xb5215cc4f70171) (w 0x198c078830d8662 0x1204152881081e3 0x2e9c04480f10132 0x264078808902e6))) (q (q (w 0x14a41318d34854b 0x26404488151026 0xa9407885e50cc6 0x3a41c8872c84c7) (w 0x2a045418aa70b22 0xa941318ba70dde 0x3a604c808901e2 0x22423f837f04bd)) (q (w 0x3c63fd86630132 0x1fec078831f1021 0x176449b40f18cc6 0x226c023813284bf) (w 0x98e6ca87110cf6 0x26412f80f105cd 0x8fa078c0e90112 0x8145d38727011a)))) (q (q (q (w 0xc32102c0f101d2 0x3382152c2050cc6 0x60431b872d026e 0x127c30981990836) (w 0x34cc44a8255044e 0xa942c88a7d1b92 0x6e40788193040a 0x3a6044809901d2)) (q (w 0x13ec27e80bb04e1 0x10a40bd872103fe 0x15942d488130656 0x198c30f88110772) (w 0x984044809901d2 0xb9443540bb8ff6 0x26407480bb01e3 0x40c09586fa8177))) (q (q (w 0x21ec3ea82c71022 0x1b8c34f8711005e 0x98433d8d951136 0x15943fd881b101e) (w 0x2ec07480990112 0x4ae25b88108177 0x22f40dd85b51815 0x355c14a8b1f1b92)) (q (w 0x16440748aaf1c06 0xb6404480990176 0xfd404687ac8113 0x206c4098cff03f2) (w 0x22408b4099902a 0x40c02286fa8113 0x19ec44d88091006 0x1212022c8110112))))) (q (q (q (q (w 0xcdc4a18025153e 0x12fc142402592de 0x1f0c07a80868177 0x1fec130800b0176) (w 0x12c0018089004a 0x1a42022c045004b 0x273466f862703ae 0xed40b786fb016e)) (q (w 0x226c14f881911fa 0x289c3ae867b0dc6 0x41404340bb84c2 0x204402282610176) (w 0x96044804b004a 0x171413181831631 0x205440d880f1032 0x23fc3b6873d102e))) (q (q (w 0x22401287fb008b 0x8c0b6899e804b 0x201c40488030506 0x1d7447f873d1ba2) (w 0x8e0128089144e 0x1c8440c80bf1551 0xa7c40b88151036 0x984044879d05ba)) (q (w 0x940a18023004a 0x2dc08689cc8047 0x984162867b0dc6 0x1d74311816f0c4e) (w 0xb742aa860d144e 0x1bbc08f82610f3a 0x8c40c88170ff6 0x2d7c42840238112)))) (q (q (q (w 0x13bc28b8076804b 0x1f5421087e10a22 0x267c43d861106ce 0x1a7c40d881911fa) (w 0x1d743ce82dd0cf6 0x9840118089144e 0x161444b40778ff6 0xdac09986fd07c2)) (q (w 0xed44cf801f0c4a 0x206c407881911fa 0x289c3ae829f102e 0x1de03b87fb0112) (w 0x188440888a313c1 0x207a043c60d0fc6 0x23f41da80870c46 0xb7440b88131032))) (q (q (w 0x8c03b82610f3a 0x21e3fd8089053e 0x206205dc4b7045d 0x206c407881304fa) (w 0x1dc04380bf902e 0x1de0448a270eba 0xef2043c0f10005 0x15a421681d90382)) (q (w 0x7c3088627110e 0x23f41da89cb02de 0xa7c40b880f1032 0x984513875d0e9e) (w 0xb1400fc79d05ba 0x1fec01180870042 0x1672011c08900ee 0xe9c1248491011a)))))) (q (q (q (q (q (w 0x162c11686fa80ef 0x3322074c0b70206 0x2c640238133069e 0x1dc40789c110fa) (w 0x23fc3b6873d102a 0x3654388867b1136 0xb1c40740779036 0x204453580770c3e)) (q (w 0xc43d80e90faa 0x158c40d88190b8a 0x1b8c44d80230aca 0x3654388867b0d3e) (w 0x1de04487fb04c2 0x18ec0de8bc50069 0xb142b18003016e 0xd6044867b0dc6))) (q (q (w 0x2de03b87fb0046 0xf742fb8581112d 0x130c00182e51a36 0x840c9881b1032) (w 0x1dc0118563016e 0xe8c23f40238112 0x1aec2a54077866a 0x3a60f6830a816f)) (q (w 0x204408181ed0131 0x8c3fd804501d2 0x262022c089102a 0xc3fd829f0336) (w 0x226c01181ed008a 0xd3c37e40458cf6 0x1e2c00b82630a02 0x11440786871632)))) (q (q (q (w 0x205440c881b0ff6 0x22447f876d0e7a 0xbfc18086d0808b 0x225c4ec864d0b0e) (w 0xba204cc53b0a6e 0x2643a489cb03da 0x206c3fd8023033e 0x8416288151032)) (q (w 0x26640b8089008a 0x144c262843b141d 0x2b9a082c2030c5e 0xbfc1ed862d092e) (w 0x19fc211836706da 0x13dc31589b50c9a 0x23408288130e42 0xb14001863b0046))) (q (q (w 0xafc3ea8d950e66 0x20643fd88ff0f1e 0x363c04c881b0112 0x4160228ba7102a) (w 0x193417f83010b19 0x4361628537092e 0x1d2429e8505152d 0x1e2c29881dd021a)) (q (w 0x41440786b906be 0x206c001863b0ff6 0x1cf416288151032 0x22402288ff0eda) (w 0x204a022c0990aca 0x8c3ea81ed029a 0x23fc3c788190ff6 0x3654399867b0d3e))))) (q (q (q (q (w 0x298c05940998112 0x4163e187fb0046 0x22ec3f08cfd0a51 0x14cc26580991982) (w 0x26608280450006 0x152c17f84f10cf1 0x99c60f84cb00fa 0x203c68d87370b8a)) (q (w 0x206c16281931032 0x289c47b800301e2 0x1143fd80230992 0x9d2011c0890132) (w 0x36a022c81f0c46 0x1ee33d889b00f6 0x3d44088b230f85 0x98464d89cd01de))) (q (q (w 0x1dc40a7843080fb 0x6cc07a8a630dea 0x1f40ef88f90022 0x189c0b786110842) (w 0x9d440b88fd0c4a 0x19ec371889b1032 0x18ec513875d0e9e 0x463ce82dd04c2)) (q (w 0x1f604480030ff6 0x2a045d380c7003d 0x840c98023053e 0x1fec044807d058a) (w 0x2ec00f881080fb 0x7e14f83b50c42 0x108400f80870021 0x23f41308611008a)))) (q (q (q (w 0x1e7416e807d0ff6 0x34c09040118112 0x2a3c059401f9a5e 0x4440a80e91022) (w 0x2cec3ea407d8ff6 0x22a43b8814d03de 0x101416087211026 0x19ec34f88ff0f1e)) (q (w 0x8c3fd8d950e66 0x4400180891032 0x2640f6800e8133 0x1f603e80110112) (w 0x2664a289e515f1 0x330c05a806b0bc1 0xf7425085fd00f2 0x7b4409878106de))) (q (q (w 0x205c0638253101e 0xb140c984c9174e 0x44011829f1032 0xa059c07d0112) (w 0x4401184c90a0e 0x46059807d0326 0x1f620b82530c39 0x285c57a89a1101d)) (q (w 0x220c3d683dd07d2 0x12442308253046e 0xaf46ab8ce1088a 0x158c5ca81bd1712) (w 0x2ce33d86e30b22 0x170c441865b0ce9 0x1e3c4d188bd07ba 0x7b45d140b591fe))))))))) (q (q (q (q (q (q (q (q (w 0x205405a8b1f0922 0x7b41298528816b 0x205405984810c2a 0x8c00880030ff6) (w 0x12446ab40bb8112 0x40c0928223057a 0x2d405d8811009a 0x226c00880030166)) (q (w 0x8c3fd867b0dc6 0x42026c8150112 0xd602687fb006a 0xd45d38173041d) (w 0x8c14f804d0042 0x4aa01ac0030022 0xaf46d48d5702e2 0x2e540de8b890552))) (q (q (w 0x13614f856304c2 0xaf418b8a33054d 0x18c40b88ce108f2 0x6ec24884cb1022) (w 0x94458f8a3713c6 0x2ab43dc8bb911ca 0x164414f8035009a 0x19ec37180110006)) (q (w 0x8c3fd8d950e4a 0x4a407340118112 0x2f4425b85a513da 0x8e2c88c95088a) (w 0xd62c889051345 0x342c25b8b1f0045 0x2a442b1849f09ca 0x13600887e88047)))) (q (q (q (w 0x204c39080310141 0x205433180898ff6 0x1ccc4cd8dfc8143 0x1d743ce82dd1b2a) (w 0x2052059c429144e 0x2a7c1be83d714da 0x12c0058d8b0922 0x19a40268003065e)) (q (w 0x4241e740b58142 0x2c40984411b16 0x63440a80ef028e 0x1e40478db51582) (w 0x19ec44d832f016a 0x267a05ac04d0ff6 0x206c05dc81911fa 0xd9c513875d018f))) (q (q (w 0x284026832f0d16 0x141447840db816a 0x1c1c05d87ad06ee 0x1d7447f873d0a5e) (w 0x6340a98ac1144e 0x205440d867b1136 0x204406d8079011a 0x2843fd83b9016a)) (q (w 0x2260448814816b 0x22205dc9ef16a1 0x2d605a808983da 0x2d406dc0010099) (w 0x2344c380aa816b 0xcbc5d386ef0016 0x1fa401080e98f66 0x22ba07ac011016a))))) (q (q (q (q (w 0x7dc6d7823f130e 0xd9c05989671026 0x205c04685550d16 0xcbc0108ba70dde) (w 0x32143bb40b3858a 0x6ec39389ef047e 0x352405981ed145a 0xc2af8ba7011a)) (q (w 0x1fec01080f51032 0x4405a87e9065e 0x2ac1648d7281eb 0xcbc5d386ef011a) (w 0x16600887e900b2 0x22e2055c0b501ea 0x2d625b88a3124a 0x2e0c463821b05ad))) (q (q (w 0x2d4408868b0b7e 0x198c00e800b0ff6 0x13400180ab0bc6 0x2d41358cae81eb) (w 0x20040058db5150e 0x41403c80f2820b 0x742f180f500f2 0x2ac02680030cc6)) (q (w 0x760558087022e 0x3ce08884411329 0x11a415582af01b1 0x22542d18189157a) (w 0x13ac27485491a0a 0x1a2c67a88e309da 0x12c4a0800b01e6 0x7d400e8a770cd2)))) (q (q (q (w 0xb4410d40f58156 0x206440b804f1b6a 0x33d4449879d0e9e 0x19a45b080f31022) (w 0x2ac00180f500f2 0x13e00e804d14ee 0x12dc05783f90a91 0x1f843e189791022)) (q (w 0x27240a680ef0faa 0x2be40c87211026 0x2ba079cc530eed 0x226c34f87330f1e) (w 0x19ec6ca88ff0ff6 0xc00e80ab03da 0x36c0558087009e 0x2a7c56d8314803b))) (q (q (w 0x36cc46a404f8226 0x10a40058367130e 0x13c40887b30d16 0xc3c197838f0596) (w 0x198c40084f703ea 0xc52043c04d003a 0x2ae0898a9f124a 0x32bc1688aa70281)) (q (w 0x1504071831b01de 0x20441ee89450036 0x36cc4c381ba8037 0xd9c2db88d51662) (w 0x2be331880109ee 0x2bc56b856113b5 0x10a426f8da50036 0x23c00580ab1022)))))) (q (q (q (q (q (w 0x200427b808700f2 0x7d4187832f1006 0x13400e80030cc6 0x196423083148037) (w 0x16dc5c184010ca6 0xb2c027868b0b7e 0x21e187832f071e 0x23c19780ab0015)) (q (w 0x502057c04d003a 0x2aac31b81f301be 0x2a9c4ea8987020e 0x13dc26f40df85a2) (w 0x204440981570852 0x1e4331830f015e 0x13400181f5010e 0x6e40a801b003a))) (q (q (w 0x255c59d83750629 0x10144498d170ac2 0x7d4043808d0036 0x13400e8003061e) (w 0x2d7455888148037 0xf7420480df0362 0xd0427484ed07b2 0x2e4c57c80ab0d16)) (q (w 0xc334804b0016 0x13400d8a77003a 0x21c1fd8a38810f 0x21e00e801b0cd2) (w 0x6c334804b0115 0x2a545ae408b809a 0x36d2057c31102ba 0x36843de40e3995e)))) (q (q (q (w 0x36546da869d01ee 0x6c440880af01c6 0x12c57c80df0156 0x146401f81ba8097) (w 0x12c18983fb0132 0x21c03c808d0116 0x6c33481f514ee 0xb04026801d0006)) (q (w 0x7400d80030cd2 0x6ec12680ba8037 0x582025c01d0ffe 0x34bc0dd4087887a) (w 0x9dc04389450a32 0x2c08b81ed075a 0x7b41d6804b010f 0x6c001832f022e))) (q (q (w 0x158a00dc04d003a 0x22e5ca81bb04be 0x74001805f03ea 0x266026801b039e) (w 0x244444e83cd14f9 0xc2c8805f193e 0x6c0e7809903e2 0x2b200dc01d009a)) (q (w 0x28c0744099880a 0x2cc40c40a38042 0x7405187fb01e2 0x6c3f4800303ea) (w 0x17c04540a38022 0xc0fa80a3039e 0x17e00887e9003a 0x12c0788059010d))))) (q (q (q (q (w 0xcbc08b81ed075a 0x6c3f4805f0006 0xf5a00dc011003a 0x158425a401d95ea) (w 0x276a025c4051b7e 0x259c2e183670802 0x19466440598606 0x1714340811b02f2)) (q (w 0x1d7453d8455008e 0x220434e87110e4a 0x220c39e876d144e 0x205c47e88ff1b2a) (w 0x2064407881b0002 0xc31d801b0d72 0x2843fd804d102a 0x10d4396405f8112))) (q (q (w 0x19625b8995171e 0x1fec40782c70419 0x226c3cf88cf0036 0x25ac3db40878cf6) (w 0x19407780868113 0xc02f804d03ea 0x2e3c4c5885280cb 0x2ccc25b81f5132a)) (q (w 0x17c00d8003009a 0x309c396408780ca 0x151c20a89970dca 0x44400d805f096e) (w 0x19ec44d808701de 0x1360328003009a 0x263c3ea8491167d 0x20743e180f7032a)))) (q (q (q (w 0x6c3fd880f042e 0x226c3cf88cf1022 0x205c02f804d0cf6 0x25e4278822480cb) (w 0x204402f87210172 0x194026867b1136 0x206c032801b0a52 0x3a032c1ed009b)) (q (w 0x17c08b80650036 0x2062007c0db009a 0xb14182836b0cc6 0x125c0f6808100fe) (w 0xe44c786cf1026 0x366c43081850102 0x1e7c467831d102a 0xb1440b801b101e))) (q (q (w 0x136085889e8073 0x33e201cc039001d 0x132c5798d0f08ca 0xe402fc7370fb6) (w 0x3c3f480030326 0x24cc18a40398022 0x132c1688c1f1912 0x2e9c0cb82671a36)) (q (w 0x1fa400181930036 0x3182032c011001e 0x41c00581bb13fe 0x1345df8727049e) (w 0x73c10c8b7f1926 0x206c01c80210036 0x1fa437782d100ca 0x17c0018011001e))))))) (q (q (q (q (q (q (w 0x1fa4001819300ca 0xde2007c011001e 0x99a01cc211194e 0x64c00786ef00fa) (w 0x6f461b8cca809b 0x124432c85810ada 0x17e3cf8751024e 0x272c02f81ed006d)) (q (w 0x205c168852d1022 0x1fec40787e9102a 0x229201bc01b0022 0x1f54168814912e2) (w 0x1c8c00887fb0fd2 0xde0018037001e 0xc4c01e80850359 0xc9c08987ad0016))) (q (q (w 0x1e6c40a803316e2 0x129440981ed03ea 0x3c00d880f006e 0xf600180110fd2) (w 0xf4408849b024d 0x203c252881303da 0x6c01b87c3102a 0xf744f1403d902e)) (q (w 0x14a43d6851105de 0x19ec44d880f034e 0x12dc00d879f119e 0x31a44f3405f8006) (w 0x28643d68253082e 0x3c02f87d50292 0x226c40787fb007a 0x17e001801b0cf6)))) (q (q (q (w 0x25ac3ea81a70f59 0x17c40880f7032a 0xf4001867b1136 0xdc3e1880f0ff6) (w 0x204a01bc0db0036 0xf640a82c50572 0xc8c4e1812d0015 0x25cc1b1803d0cc6)) (q (w 0x6c407831d1502 0xb4440b82c5001e 0x13403e80110fd2 0xdc1b180030326) (w 0x1ac0c0403d801e 0x127c553846701ca 0xb442668d571556 0x1fa40c986ef1502))) (q (q (w 0xf42c88011006e 0x216a026c003001e 0x158c0268d0b155e 0x840c9801b09ca) (w 0xf40018591006e 0xd8c007401b801e 0x7b4176809c807b 0x72c0dd404d822e)) (q (w 0x103c0268a9900d2 0x1bbc16883250496 0xf400d84c90a0e 0xc01b81930fd2) (w 0x2c02001c00f0022 0x20a43db800f87d2 0x1c94087401190b2 0xb84001401b9b2a))))) (q (q (q (q (w 0xf63328002806f 0xf7442581fb1105 0xd9c18b81c307a2 0x21d438581e10b06) (w 0x206c40a881711fa 0x23fc3b68819103e 0xee43cf87610ea2 0x21744ac8854809b)) (q (w 0x196333800280bf 0xa034c26f0005 0x82c001406b860e 0x21617b800280ff) (w 0xa043c1650005 0x57c001408b82c6 0x28617c8002813b 0xa051c15b0005))) (q (q (w 0xdc13240af85f6 0x2e601b81fc8167 0xa05dc2210005 0x80400140db85e6) (w 0x396104800281c7 0xa074c2f50005 0xbc400140f584e6 0x41e1848002820b)) (q (w 0xa084c9230005 0xdc366410b9232 0x43e5518002821b 0xa08bcbdf0005) (w 0x2fa4001411f9576 0x49663a80028243 0x2ad2094cc810005 0x323c001412b806e)))) (q (q (q (w 0x4ce1598002825b 0xa09bc03702b1 0x236c00141439a8e 0x53663180028293) (w 0xa0a7cdf30005 0x34ac001415397ba 0x56615a800282af 0xa0adc2690005)) (q (w 0x19ac001415d9242 0x58636b800282bf 0xa0b1cbb10005 0x8c400141658342) (w 0x5be508800282db 0xa0b8c44b0005 0xdc029417391da 0x14e02d8002806f))) (q (q (w 0x6ea001cbaf0005 0x1ae42f5405b92a2 0x23fc3b685c90426 0x1e467b4179821a) (w 0x226c081858b0552 0x7140ac417b8dc6 0x37fc42a4181859e 0x2446fa86a48307)) (q (w 0x2db45598976830b 0x1c35982410052 0xa64ac87f2800f 0x6263cf8761017d) (w 0x204c06385ab0785 0x206440f8761009a 0x21da026c03d0f3e 0xb1440d88170c46)))))) (q (q (q (q (q (w 0x23fc40f8783009a 0xf40c4404d902a 0x136032804d018f 0x26c20cacc390561) (w 0x2ea0cbc1f700fe 0x1cfc415404d809a 0x369a0ccc8511082 0x6d46da419b8922)) (q (w 0x1ccc6fe8d58833f 0x6864088d950ee2 0x1b3c21481d31081 0x340c28317048a) (w 0x10424b80f30eee 0x40c2c580c100f2 0x10633d889b11fe 0x1a544c2894d1a29))) (q (q (w 0x3f408087f7175a 0x1bec0c680431ab2 0x226c40881a10316 0x10e47f873d0cf6) (w 0xf9c34383c11631 0x23fc39e867b1136 0x4da060cd950e22 0x2f407f83f507ca)) (q (w 0x2340c68db50f62 0x1241b3827900f2 0x15544ac899f03ee 0x1fbc420883d107e) (w 0x1e7c3b0867b1136 0x8540864049807a 0x26444dd89590c9a 0xfb424884890842)))) (q (q (q (w 0x3fc340873b09ee 0x5441dc8db501de 0x182415440bd82aa 0x20c1b381c11322) (w 0x1a041ee83f107ae 0x1e40c38777062e 0x19ec371815f017a 0x1e7c3a888ff0e7a)) (q (w 0x1240aa8151007a 0x1e4c248813c8107 0x213c2e2873b09ee 0xf7460887a8817b) (w 0x267c3408bd306ce 0x2f404187f517c2 0x1e7c3b088ff0e7a 0x20e4518049007a))) (q (q (w 0x3ec05ec7550b1d 0xc5c05e40fb99f6 0x1e405387770d12 0x1cec1a580fb1b6a) (w 0x1fdc01288570d02 0x5440aa808310a2 0x1d440af83b90c76 0xc4024803d0f3e)) (q (w 0x1b5447d40838092 0x124c14080b306da 0x1f8c4cf860b092e 0x1fdc3fa8be1069a) (w 0x694214804102a2 0x12404188110086 0x1e7c3b0815f0772 0x19401e879d05ba))))) (q (q (q (q (w 0xda020c0bb009a 0x1b2405c404391a2 0x140408d821311f6 0x11c4ac85c506be) (w 0x20f441f80171632 0x19ec44d88231082 0x1c4447f876d0e7a 0x35ec49540499b2a)) (q (w 0xf9c0cc88568107 0x161c00c40b38106 0x85414386250256 0x20a426c87930aaa) (w 0x3041f688271af6 0x1d4447f878f007a 0x55427b86810f3e 0x215c01780368033))) (q (q (w 0x55400c80251056 0xf4236803102a2 0x1e7c3b0867b1136 0x11ec1dd80ea804b) (w 0x162c0a8815509ba 0x20440f484290206 0x2f2c1a580b3004a 0x8a4024868109ee)) (q (w 0x1cf439287330ec2 0x36543cf81951136 0x2ec01e867b11fe 0x16a012c0650082) (w 0x23459e81730652 0x203a020c20700fe 0x2a045d3804105d6 0x19440b88130dde)))) (q (q (q (w 0x943f48193009a 0x1a840cd87488083 0x6140168317004e 0x57c04680f30eee) (w 0x1bbc5d382eb101e 0x1fa402088171026 0x940c98021058a 0x2212012c81500ca)) (q (w 0x129c25185cd0b96 0x2e8c18181bf04ba 0x205c40c88fd008a 0x4aa013c79f0ea2) (w 0x9741e1807b0b9a 0x1143d68027037e 0x1d4440b881911fa 0x207c11588130f3e))) (q (q (w 0x5943988bb8804f 0xf40138024805b 0x9e05d87e900ca 0x1e43bb802b0039) (w 0xd2c07d83dd1b6a 0x1eb45d1807b0d02 0x204c40b881911fa 0x1e7c3a883b90bca)) (q (w 0x18ec032822b02be 0x1fa4012803d004e 0x8ac5d388150176 0x10bc01b4025804a) (w 0x20643b9802f0c36 0x19ec44d880f11fa 0x2ec013c79f0ec2 0x9403287e91026)))))))) (q (q (q (q (q (w 0x147405d402f807a 0x203c6ca81030e4a 0xb143f488171026 0x960328025005e) (w 0x96c245402f8322 0x160c0618bd70922 0x20f46d886870aaa 0x1e7c3a888231086)) (q (w 0x76c40d879d05ba 0x11c46881788083 0x226c407836f0e7e 0x1d846ca87110cf6) (w 0x76c006881b0f3e 0xf9c24c828a809b 0x209c0e6836f1632 0x1c4439e81e1009a))) (q (q (w 0x13647f881b1b2a 0x60c1b780470085 0x19ec44d804d105e 0x1e7c3b08d950e22) (w 0x1040ed800d1036 0x20a46c08b188083 0x23fc39e80410087 0x31e440f40419036)) (q (w 0xb1440c8817101e 0x1e7c3a8881b0082 0x4600888368083 0x208c3d8800f1061) (w 0x11ac21387ce801f 0x234434a86890dfa 0xdbc5028773138a 0x226c008800f101e)))) (q (q (q (w 0x3e47f873d0cf6 0x2f5c00382510249 0x3c002c161000a 0x361088039001a) (w 0x32007c0a30015 0x10440f8039174e 0xbc01e802500ca 0x204190870e801b)) (q (w 0xb144688773006e 0x247c65288250136 0x211441d8847109a 0x1e7c44d8761001a) (w 0x19401e802f0cf6 0xf440c400d8176 0xc5c05380148023 0x6f407788871b6a))) (q (q (w 0x4941658159056e 0x25404681430376 0x2f4c3d640158302 0x5600a88ff0e7a) (w 0x17cc0578b8308cd 0x6ec079812501ca 0xcbc0c0808d0286 0xbf40a380ae805f)) (q (w 0x54409403983ee 0x205c008803d1036 0x5604681428023 0x106010802f174d) (w 0x2343bd8055047d 0x180c04b404784a6 0xc5c26e8569084e 0xf5c1ec858106ce))))) (q (q (w 0x1e3c39e85e5003a 0x1d446ca873311fe 0x13644083dd0f3e 0x60401f89251b81) (w 0x1ec62b87cc80f7 0x36d4005816f01de 0x12440268079011e 0xcbc44088d707ba)) (w 0x9b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1892535),(1,6936795525814429106322),(2,8892312546456552661107),(3,8043748786823534534771),(6,16644882656),(7,86322065784966),(8,5050914272049401258697867957903392),(10,13892952209),(11,1585320400450592800),(12,2676402517831195688740444854044793796674453531),(13,69521278336062065973321750),(14,8892384613398117736590),(15,9187564042675350323376),(16,1761313),(17,616566985978867840026416693363),(18,15436873910),(19,70730646877534464378331168),(20,69519949760660094558060586),(21,1612416773058781282),(22,8892384612296861024426),(23,616564870211051008993281892497),(24,968327252305772570),(25,968327251500466193),(26,75264524655623514487382183),(27,896300930824261719802469498886),(28,97860628865051),(30,235),(31,1121514516997644435),(32,616564870211078032790069370913),(33,871580517861063389125827895328),(34,1117021365884313650),(35,16174932113),(36,4868357730336064795778059676106784),(37,75264524637605818181214323),(38,22747306789300117625425688480161662300783217696800),(39,75264524570040276549542003),(41,6678442016945235763340),(42,1941675),(43,1013430876330237985),(44,41377109999037089874105318168368832554),(45,98967590617230),(46,47834259308599),(47,74962256289156282127835178),(49,1049401942277414950),(50,219),(52,12148170899),(53,12685058205),(56,108207716346633456483983430),(58,136901614207129),(59,1121523315238363278),(61,75264524574549925101494419),(62,132506251952273),(63,1925291),(65,72544183289045418263560234),(66,1466523),(67,14698111115),(68,86446829827249107821133846),(69,14698111123),(76,1085491219147260046),(78,10537361547),(79,65288783350142316842197135),(80,1400987),(81,10537361555),(82,7969961829225159319695),(84,63173310847859545213141137),(85,75264524570040276482154611),(86,1013424279260496014),(87,103366039781530),(88,1396163716932059174),(90,41377089716630811137409795305193496691),(91,616566683599811957234349965472),(93,114),(95,109416642166248092168994931),(96,4169401059855294529563),(99,1080990369037533299),(104,3691755108752020650921813969600544),(105,132505111232683),(109,1548459),(111,616555801533117185532126871667),(113,1417387),(114,1400971),(115,616566985868115293249096302707),(116,1466539),(118,296761785104262134830914751935056557793395),(120,136904298848289),(121,579425459663930110096941596806),(122,12282388627),(124,616560033880520178483312934936),(130,1548467),(131,12684992669),(132,13892976779),(133,712787),(135,118210788769938),(137,1121528812796452979),(139,6936795525814429106327),(140,117659959230615),(141,13577312604388663763017),(142,74962293200719308578742414),(143,100616455241875),(144,15571148966),(145,3247018815222586720270),(146,100617327837352),(147,34760417780097321146114080),(148,824258249020907674),(150,846777897297723539),(151,481935193209544730),(152,604180330333784201347477020825),(153,227),(154,10133700622),(162,3394610782210772672534),(164,10537361542),(166,118209849516179),(167,101167351906442),(169,136905372786857),(171,12684951709),(172,136901547188390),(173,136901480046743),(174,11812348043),(175,126457730220171),(177,11476811910),(178,132506587676845),(179,981870491076845706),(180,123708950839329),(181,123709286916303),(182,129753983197329),(183,100617327558790),(184,136901479989383),(186,708171222421128775677394935840),(189,130872713992857323024302112),(190,1842020077893992458),(192,16711606441),(196,8855491124151858086003),(198,157232310468622),(199,157232310435854),(202,72543592885135473153327136),(203,8855446081557709021280),(206,53332421566489),(207,100061396860942),(209,1116992773347008562),(211,136904298438801),(228,1010193832474650401088538771488),(234,69520835506151446361014406),(241,70730204047590304023961654),(243,74962256293718162583183475),(244,57494912166266088324436146942078353434),(270,3209985700643714891790),(271,41377109986659805396471185349784305808),(277,132505044172945),(291,66498484158208914511577236),(299,614091105789585084339478462614),(307,10201727009),(310,481935193277063238),(317,819754100241612915),(319,69521278376587316397604890),(336,75264487744115471537545331),(342,1103501769634365555),(353,123708950913052),(354,704545),(358,75264487744117670493290611),(362,1080987070502649888),(365,136351858475160),(366,3449203),(369,5050914272049659553664894428692595),(396,517972787127312463),(407,13893034119),(412,121509928083591),(414,65894464010804413272228039),(433,16174415905),(467,127008090284239),(479,104584702257691367991533587),(483,1504258905692782599),(484,508965587872505898),(505,614091105900292572028834799814),(520,12765664863547799822362),(522,123709487816849),(527,72543814313632103021019278),(547,981902380739747955),(550,981901281160478835),(563,136904768463029),(570,4422102624257213091369524367876211),(573,1540278906820018198),(576,1121528813870309583),(594,123155503603791),(596,9187523502580377649304),(620,114856808354500720858873916),(627,121510196109427),(633,927841588460568591),(634,846825948315481241548315213846),(636,65894057930196371574030368),(651,10200997911),(652,1121528812595183789),(654,103367400792108542871592982),(661,1558304301049856011),(663,15090724729618744590346),(666,117269752542751101043810383),(688,1121528812863561843),(689,15705333875),(695,614091105900306089425457766568),(700,1085494518957596841),(709,1288077325875019790),(711,891425031574052344718489616454),(733,66498779238556251163148428),(756,1657386792527921200),(759,9187460449436949430387),(761,963884131992952971),(768,9150404799263123857496),(779,70730204160210534969458823),(780,66196068168295132548989075),(782,1085491219214500000),(783,1121523315909517519),(794,136355885252723),(798,132503433461929),(816,1117024664687632444),(829,432),(830,66528171884636),(832,53332421509152),(835,508960090113040416),(836,213856219643910),(846,3514655),(856,1121530462063755417),(871,47834259308566),(880,1121520016569049241),(881,3547447),(882,594279228978066643760893263987),(887,15033630753),(888,12765664862997775097882),(893,1288077325875019802),(897,284757040223115861970487869462),(904,3514703),(905,7453250304037310570635),(908,7896143326083057901707),(913,132506251927705),(914,3514711),(918,1121523865061326963),(919,131953543487632),(920,1049465169229775018),(921,3514715),(925,53332421574688),(928,109416273159295822887477290),(932,48384350666807),(936,3481959),(939,198467486580808),(940,4543799540227452726747481758023706),(942,3416427),(943,481938492550144017),(944,3481963),(949,3357699279667998572614),(951,123159933321309),(952,2147696662),(953,1288079526508888075),(954,3416435),(955,8634058125027579117706),(958,8043753311868605218931),(959,121510599155912),(970,8486475169637500305608),(974,420),(975,424),(978,8634058128876406464538),(979,104580127140965141401460814),(991,117659959230487),(995,70730425516595134570651674),(1005,10470228001),(1006,8855473049823051710520),(1007,1013428677307007133),(1008,123708950945945),(1020,9150593984536427307062),(1022,103371201177185291808202822),(1046,7505070978810781986970028349177906),(1077,13892812833),(1084,61964384938171274156474513),(1088,53332488618016),(1096,977397681265098894),(1097,136904298930380),(1098,136903225057395),(1101,3547423),(1102,101716906524814),(1104,981902930294153331),(1105,9187460451637516640371),(1109,569518312498405754068289568883),(1115,1288082823433101326),(1116,75264487744112722489966707),(1124,1121523865396904051),(1125,127008761004201),(1128,50032745381907),(1131,53332488683552),(1134,132505983885488),(1138,132506252378321),(1140,106393515591103980252037152),(1141,950359589014364275),(1143,72544072590571531473723507),(1146,1117024664487215239),(1151,413),(1152,3416411),(1153,127007485935751),(1155,63779392733266),(1156,8892371099301170503857),(1157,8634058125023552004111),(1158,1013423729370464327),(1165,1103500118286458995),(1176,968388282986643591),(1180,5030617005654120920731282910216344),(1182,1666398390298755122),(1186,132505379938511),(1187,75264487744095128089059443),(1188,1013429776415981724),(1190,1837521980254511180),(1191,12684992654),(1195,1085491220020134095),(1196,517976086736068650),(1197,136351656902713),(1198,8302016736099458162803),(1202,119310837670039),(1206,136905573990569),(1217,121510196502728),(1222,48384350666774),(1224,53332421525578),(1226,1121520016703504534),(1228,1085497268072366281),(1235,1085496168627806416),(1241,1040449725517127830),(1243,114363102093451),(1256,66497856869814173953056908),(1257,47832447057946),(1258,1121530462130856089),(1259,1080967826297389200),(1261,8486466158589753508040),(1262,75264487744115471537471603),(1264,75264635363109005894017224),(1265,1121520017039089872),(1267,75264118786712700137881800),(1275,127008761307271),(1277,1121520016703488160),(1282,12986944727088460570656),(1284,75264118786712700272099528),(1286,4462635249165255837419295248351370),(1289,981870488794849340),(1293,10551947485560401297437),(1294,13355951674954057736271),(1299,416),(1300,517964540790104090),(1304,75263565195218960382132368),(1311,1053928081825964123),(1316,4888640139939974774716667598012592),(1317,1103481976277581939),(1319,96768433021074),(1320,8486475169637500330190),(1322,75264524642109967228846280),(1324,132506654687401),(1325,108203104088588605979287631),(1333,1121523315976626377),(1338,123624987840968476690931730),(1342,1121528813870252205),(1343,127008761258150),(1344,15033663521),(1347,50029926785038),(1359,136903762043084),(1360,1121523315976560841),(1362,8560329705974532849870),(1372,9150593986729276547159),(1383,8486475169637231820883),(1384,616564264862611900152912478359),(1387,8486479672687237652682),(1388,126458401448087),(1392,968374537145335946),(1393,132502560841867),(1402,1085496168627699915),(1405,1117015867454570701),(1413,981904030141407347),(1414,1040449725315375251),(1415,569518312498405754068088193139),(1418,995415378779332723),(1420,12987016787981905813536),(1421,13577920662914648899632),(1422,34760011924705551143452694),(1423,1121528813870317745),(1424,9187564044875917443243),(1426,1121528813870399686),(1427,136355885195379),(1429,311),(1430,132505983983792),(1436,123709890822301),(1437,1013428677374443677),(1442,132502762373262),(1443,113813011087499),(1445,1035927981263011974),(1447,12986944724889504055321),(1453,127005405561001),(1456,113809252540550),(1457,1013428127752462486),(1462,972895730300936330),(1463,69823509831548701609443443),(1468,98416425255046),(1472,1040455773166624934),(1477,977399330801049742),(1478,936862535705018507),(1480,127008760782983),(1481,1085496166949920910),(1484,1053963823470960778),(1485,1049465171377447046),(1491,15033565217),(1500,1085496168627437740),(1502,136351858450599),(1503,8523413693231168536710),(1505,12416532649),(1523,127008761053319),(1530,1085496168560328873),(1534,1085491220020134100),(1537,9039918025895102906524),(1539,8855486617803384610984),(1540,131957033476281),(1541,136904701657257),(1546,4746653366473757432139193024839814),(1559,75264635128894884081246356),(1562,8634058125027780444298),(1572,8523413690482456576143),(1579,1121496924475826326),(1580,9150666051479267508390),(1597,8634058125027579355278),(1618,8265123242997524987979),(1622,118761685672083),(1627,118207768879242),(1630,4543799557155107736773363735101585),(1634,981884784526180375),(1640,827016490425324027076103684110),(1642,136904701427881),(1643,113811266027659),(1648,1121530463808970936),(1649,1121530462734844057),(1650,75264524642109966758838415),(1651,16174710961),(1652,66497856833785376934101137),(1655,1396207697397170198),(1657,113259563843727),(1666,1013430876934668495),(1678,127008761372807),(1682,12322906976431257542670),(1687,136905372598441),(1689,1121528813870096557),(1693,64987511238522682488291475),(1698,981897974974750798),(1708,981902378725490711),(1709,113810863341714),(1725,1080992567254687822),(1727,1085496168627544240),(1728,1053962166686457949),(1730,127008760193063),(1738,428),(1740,343),(1745,596757829619378413292138127536),(1747,7969808679346279465096),(1754,2147663886),(1771,1950106471165780006),(1780,8634058125023820988487),(1790,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456432 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20618983fb0a31 0xb2c02783fb1719 0x23c0c08b450376 0x56204ac163009f) (w 0x38c11c81bb0596 0x360402640978302 0x104008884f107e 0x194012800d007a)) (q (w 0x7401583d8809b 0xcbc04a800a803b 0x2ac04081ba8057 0xae0c0802b007e) (w 0x4200ec5550039 0x335c005402b8056 0x3e406f80e3049a 0xfec4a28b4f11d2))) (q (q (w 0x11c197818107ba 0x3dc62b87c88103 0x23c6da816f01de 0x20c4040801d00f2) (w 0x1d4447f873d065e 0x18c6bf40818f3e 0xaec05781bd046e 0x36d40c680ef028e)) (q (w 0x18e03c867b1136 0x740fb808f02de 0x20434083dd00b2 0x1d44008832f007a) (w 0x14ba00ec02b0f3e 0x28a44a6852b030e 0x1a041f784290e06 0x1ed441a84f70e76)))) (q (q (q (w 0x226c399801d107a 0x11c1dc867b1b2a 0x104026802b0022 0x194012800d007a) (w 0x5c40b14011902a 0xefc53a401d81c6 0x281418e851d0392 0x20fc414883707ce)) (q (w 0x1cf433d889b109e 0x365439987250e22 0x46c00c402b91fe 0x11b46bd80830062) (w 0x155450e88ff0eda 0x10c024879f0ec2 0x9fa00cc8ff0e7a 0x12400c88270182))) (q (q (w 0x136401c84108033 0x20b46a2808304b6 0x4c34440399042 0x2c64692853511a2) (w 0x1a1c1b7826d0ee6 0x1ccc16e803907ce 0x226c39e878f0e22 0x1e7400c802b0092)) (q (w 0x206c33d88ff1b2a 0x4e01e801100ca 0x176c03688dd076d 0xfc05581bb081e) (w 0x94c0ae83950016 0x60441180330f62 0xabc44e4019800a 0x56c2f7812900c6))))) (q (q (q (q (w 0x1ec2468795003a 0x51c0a584910fae 0x1a04018873b07ba 0x44c19f88271052) (w 0xae01e8019000a 0x12440ae807b0015 0x220446b825307ba 0xda018cd810f6e)) (q (w 0xde1b78555078e 0x1cec4c88491159d 0xac019803106de 0x14089803d0032) (w 0x125c3ab858e800b 0x5c18e81270926 0x20f441f88310aaa 0x1d4447f873d1046))) (q (q (w 0x18844ea40178f3e 0x1cec3e289070922 0x20842aa819d0852 0x72200cc8271052) (w 0x20dc28e83bf02fa 0x20d2015c773109e 0xdbc46880370632 0x643b98a050056)) (q (w 0x1ccc3b08005002e 0x226c39e87110e4a 0x19ec47f8d950f3e 0x4c2f2803d0c76) (w 0x44012800d00ca 0x10a41b7876a800b 0x205c409880f063a 0xda006c2c51032)))) (q (q (q (w 0x1a7438887610ee6 0x20946ca88d10f3e 0x211441d8847194a 0xf4008800d000a) (w 0x2062002c0bb00ca 0x2a1c662400d8e82 0x466ca869d031e 0x5ac682898307ad)) (q (w 0x20fa009c4391716 0x1c200bc83d12b2 0x1e7c3a88c7b062e 0x660fb881900be) (w 0x63c54382c30a2d 0x2064014801900f2 0x206c00b8d950d3a 0x19401e81f7000a))) (q (q (w 0x20443df84f48033 0x47411a80d2804b 0x1401e8019080a 0xae28b87d08033) (w 0x1d84006c1f70019 0x19401e80190f3e 0x5e00b88408033 0xaa003c0e5000d)) (q (w 0x365434e818f0022 0x2bc12d80448023 0xc633082fd0057 0x1802019c03d0032) (w 0x255c2488ad70972 0x10142b789a715ea 0x1fa401388128073 0xb41288039004f)))))) (q (q (q (q (q (w 0xf400c881f0066 0x1fa200cc065000a 0x365434e88110b16 0x6600c80ba8067) (w 0xa63fa80290fed 0xab201cc0911261 0x28400c404181aa 0x57c30b8b4a8087)) (q (w 0x365434e818c808b 0x51c01e804500f2 0x6603280430032 0x19400c803d004d) (w 0x7ac0f2823c8033 0x10e37d87e8804f 0x2ea024c811028e 0x1a7402140198032))) (q (q (w 0x11ea021c8111b2a 0x256440b404d9bd2 0x1660fb88191036 0x101430e82350131) (w 0x6401e819300b2 0x2340b44059800a 0x640328059008a 0x24e202cc03d000a)) (q (w 0x15c3ef87e10a8a 0x2ea02bc0210326 0x1f41b1405980b2 0x164063405f8326) (w 0x1400c805f00ca 0x33bc11d40198176 0x1b8c6da807909e6 0x1fa428b80598cf6)))) (q (q (q (w 0x40c03c804c80c7 0x5c01484290066 0x20440af8d950e4a 0x101c50681aa8053) (w 0x116c4f181631a76 0x18cc234891b0626 0xb344f088b913ba 0x36c01484b71146)) (q (w 0x57c0fb80e301d2 0x1400c8065007a 0x228c07782e28053 0x1e40198db5096e) (w 0x640028029008a 0x2782014c065007a 0x228452888ab08b6 0xd543be404d896e))) (q (q (w 0x279c4f183111192 0x2fa026c4b7009a 0xf451380290eba 0x294022402980ca) (w 0x2774050804113c6 0x12425b88a313c2 0x10a020cd950d3a 0xa40a38041009a)) (q (w 0x19400c8005007a 0x3740098d3a8053 0x8d40dd816301d2 0x2bc14881408083) (w 0x113465681bb0196 0x1e409a848908b2 0xf40028041008a 0x139c0b389948083))))) (q (q (q (q (w 0x2cec01d801f0082 0x278c4fd8039043e 0x59403284b71146 0x1014697822b02be) (w 0xe60148019000a 0x30544ed83390725 0x106202856112ae 0x2044019890b0e91)) (q (w 0x1043f4849102be 0x1400c815f00ca 0xe601e80390052 0x17d4398800703a9) (w 0x105c22d865112da 0x15844f38a09161e 0x1b842544007896e 0xb412885f50376))) (q (q (w 0x14472800d02ca 0x3601e801b0922 0x16040ba8a5b0111 0x2cec46482530f4e) (w 0x15840068549003e 0x1d446ca869d0eba 0x124451389010f3e 0xcc02181870036)) (q (w 0xa40038811007a 0xe4002801900ca 0xa842a740078176 0x1c02f81930a96) (w 0x2632006c0050032 0x224c3df801b121a 0x3403284910996 0xb140c980050032)))) (q (q (q (w 0x1e05d80070042 0x28a46fe836f147d 0x204c09787d4801b 0x198200cc819101e) (w 0x7e05d801b85fa 0xb7c00980e101b1 0x4444ae81c50472 0x1f8405d8ae1029a)) (q (w 0xcbc0b180e5000a 0x3bc08f4029800e 0x3cc03c8239031e 0x39407481630052) (w 0xf46ca869d00ca 0x7c0158007065e 0x6ea00fc03d0176 0x4c0e280d90526))) (q (q (w 0x30d40778ae1029a 0x52c03c877101e6 0x3a40b18017150e 0x140fb80e301ca) (w 0x1f54032803d065e 0x4e00380bb003e 0x5e05d801b015d 0xf405d80130061)) (q (w 0x25c05a80f28027 0xcbc00280e502c6 0x227200dc0070176 0x265424282af079a) (w 0xab44f186590c66 0x27844ee85a31172 0x2ec25b80b51146 0x130405b401f8302))))))) (q (q (q (q (q (q (w 0x2c165894901da 0x3bc62b814f0356 0xcbc0798079031e 0x55c05d8d950d3a) (w 0x7c017801b015e 0x60401e8065000a 0x422014c0070026 0x604057802913ae)) (q (w 0x1400f802f0036 0x1c009803d00ca 0x356c15589468053 0x4c00d802901ea) (w 0x19400380bb007a 0x6e02b886a8027 0x14032801301e2 0x8e408e4013807a))) (q (q (w 0x3940b7800515c2 0x17fa014c007065e 0xa40798b9b046a 0xfcc003832f01ca) (w 0xaea014c005080a 0x4744ab823715b2 0x17fc1268125134e 0xfcc014863d0ade)) (q (w 0x14202800700ca 0x6ec01f80f28053 0x38c0728163012e 0xae0038181065e) (w 0x27ec59d816f1461 0xcbc25b88a3009e 0x12c0158047080a 0xf400380bb000a)))) (q (q (q (w 0x8dc32781588057 0x131c56b8a4915ea 0x101419780f30082 0x1c05d80050096) (w 0x23c5c98718805b 0x1014014802b005a 0xf400380050026 0x1940c480ba8027)) (q (w 0xda014c03d0026 0x204c1b7877311a2 0x1a7440b8819101e 0x1e7c3b08d950e22) (w 0xf400980650057 0x1401480bb00be 0xa7431988e48027 0xadc11980c50bfa))) (q (q (w 0x3a406d82cb02b2 0x38c00e81bb00aa 0x760038181000a 0x2c6a014c0a10025) (w 0x91400589b707ba 0xb6003832f149e 0x124403c848901e5 0x4b415e87dd031a)) (q (w 0xb400480cd01aa 0x4c0a3866105fa 0x23fc3b68d950d3a 0x1c1978065007a) (w 0x21aa014c029103e 0xa401085f3001e 0x2fc0038013065e 0xf43cf876100ca))))) (q (q (q (q (w 0x474015400f8176 0x365434e818d00f2 0x4c0a380650176 0x1401e800f00be) (w 0x3cc03c818c801f 0xcbc032801f0be6 0x3c0098147000a 0x1c01e8d950d3a)) (q (w 0x7c03280be803f 0x7e01e879f0ec2 0x8407880650f49 0x51c01e8005003e) (w 0x7e05d800f0026 0xadc5a282cb0375 0x1dc40c680ef00f2 0x6040a38d950d3a))) (q (q (w 0x7c02f801d010a 0x1c0028013001e 0x1fe4214805c800b 0x1c9440887fd1572) (w 0x8e42bf40079b2a 0x79c003831718f6 0x14032803d0ac6 0x1fa450d8812800f)) (q (w 0x3614153400f8faa 0x1f843df895b004a 0x1c94371800f0fd2 0x20446ca867b0d3a) (w 0xf42b1800503ce 0x6a007c00700ca 0xf4003800f00ca 0xf2440940078176)))) (q (q (q (w 0x3e0328819101e 0x1c0fb80139036 0xf400b8007807a 0x6e09d8266802f) (w 0xaa200ec14b1025 0x2044081801f9656 0x6f43f4856303ce 0x96c00288cb18b2)) (q (w 0xf42b18007002e 0x6a425c813e804b 0xa8c154895b01de 0x3bc5b140298fd2) (w 0x1cbc02c86e500c6 0x9ec14682d50052 0x6f433d86e304b6 0x158c0028c59177a))) (q (q (w 0x12e434388148053 0x206c151895b101e 0x33c24484910fd2 0x1b8c12d802901ae) (w 0x1462c81bd0cf6 0x2c43f440298ac6 0x31640de80291022 0x158c00b825b000a)) (q (w 0x19ec371800700ca 0x33ca014c03d004a 0x2d6c13d8243049e 0x9401481b7038e) (w 0x960038017000a 0x1b8c62c81bd0161 0x1401e85630cf6 0x1fa4162801704b6)))))) (q (q (q (q (q (w 0x33c00d4029804a 0x9c13d824f0192 0xa40db8b5b1786 0x5c00280250326) (w 0x31ea003c0bb000e 0x1fc19a8b810472 0x9042b98c7a802f 0x8e4624401b80fe)) (q (w 0x1fc5dc85fd0036 0x369c3df402581c6 0x1dbc4098b1d01de 0x9e4088afb035e) (w 0x2ff426881390261 0x18d44e88027015a 0xe4c1d48313074a 0xc5c2fa83d706ce))) (q (q (w 0x8d41198c7b0242 0x266400b803b004a 0x394032805501b6 0x38c2bc81bb0456) (w 0x1fc2b189f702c6 0x58c0348005000e 0x142bc81bb13ee 0x1fc2b180e3000e)) (q (w 0x9e1288bf4804b 0x1ca014c1e30fd5 0xb6c4e8829d164e 0x38420a87231672) (w 0x26442108d3a8057 0x204c407836f094a 0x3840158819102a 0x9401381bb01ca)))) (q (q (q (w 0x266406d806501c6 0x34740b1800700aa 0x9e03f8563000a 0x763ea801d0031) (w 0x1fc0128065004e 0x204c18c880e804f 0xb6408802b9032 0x9403f8065004e)) (q (w 0xc64409402581d2 0x2e9c115880f00ca 0x9e162805f1032 0x207c17e81571425) (w 0x512017c00514b2 0x1f54409810b09fe 0xc63f4810300ca 0x1c0578065005d))) (q (q (w 0x2de412b402f804a 0x24246d18109080a 0x33a2019c0051a3a 0x2d142448093165a) (w 0x339c08b80090192 0x296413d88eb0376 0x1d7c40a4037800a 0x20643d68813101e)) (q (w 0x68c3f4403995c6 0x1a400580390e46 0x3474082825b006e 0x1401280650066) (w 0x1c01e8563005e 0x1942b18033003a 0xce003803d005e 0x42c08184990245))))) (q (q (q (q (w 0xde40887e9102a 0x1c8c3f4895b0439 0x8f403c81bd006e 0x29640dd8ce7168a) (w 0xde40f8811000a 0x1b743ba810b1279 0x6f43f481030552 0x96c01b80691ab6)) (q (w 0x2044018881f1022 0x19401988110056 0xf40128007005e 0x2ec003803d004e) (w 0x2a012c0a1000f 0x9e051809d1206 0x1fbc2e284ff0cf9 0x1f544e987f70fea))) (q (q (w 0x207c0f38811004e 0x940038147000a 0x9e032803d0ac6 0x204468e81490031) (w 0x1c0a3800503d2 0x1ccc34e80650ac6 0x9e01e80271b2a 0xbe04580870015)) (q (w 0x2c34018c0311021 0x144818a4f0292 0xc2019c007004a 0x240c01989090292) (w 0x140128027000e 0x1e92013c03d0ac6 0x28c04e800b1a3a 0x158c01380650032)))) (q (q (q (w 0x1c0a38005007a 0x1bc401788128033 0xb140a381490faa 0x158c47a8d950e66) (w 0x640038005007a 0x94c0518a4e804f 0x9c02f83631502 0x2ec01280070032)) (q (w 0x1ff2003c0050002 0x196400cc4911b32 0x11d425440259022 0x9403a82930232) (w 0x39400d8777062e 0x38c60581bb00d2 0x140038065002e 0x111a00dc07f0ac6))) (q (q (w 0x1a414e80d90c66 0x1efc03a80dd004b 0x6c03c8db501de 0x6ec06d8065002e) (w 0x1403f85631816 0xa7200bc00701c6 0x123424786490196 0x6ec2ba802d00d2)) (q (w 0x38c03f85631816 0x1400380db00ca 0x2a9423e80d88037 0x15cc32986590536) (w 0x302c0dd80690036 0x14003807f0ac6 0x1df4016401b81c6 0x5c03285750c92)))))))) (q (q (q (q (q (q (w 0x158c60581bb0c66 0x1c071800500fe 0x15cc4b28658804f 0x6c062829d004e) (w 0x302c0dd80db00d2 0x1c07180050ac6 0xa200dc07f002e 0x1232013c67b1bae)) (q (w 0x1cb2016c5751812 0x10e40168573067a 0x2db2016ca6b01b2 0x2b42017c5751812) (w 0x2044016802f0ae6 0xaf403a8293004e 0x1a407281bd0036 0x158c60581bb00ca))) (q (q (w 0x1c071800500fe 0x33443e2401b802e 0x1c440ca88b7198a 0x36540cb8db50d3a) (w 0xb60d3802780fe 0x27c017c011000e 0x302c0dd86550536 0x194071807f0ac6)) (q (w 0xce03c8005000e 0x9e25f8c07004d 0x3940198cb7005d 0x42017c07900ca) (w 0x9c0178075005a 0x2efc18b80790126 0x6c2bb857f0482 0x58c0728065002e)))) (q (q (q (w 0x1c03f85631816 0x2042008c0e3000a 0x21e439740178032 0xa7408c8633062a) (w 0x660708069004a 0xf5c58a82470725 0x1cbc08c80a901b2 0x1a4070801900ea)) (q (w 0x39401880db00ca 0x38c60581bb02c6 0x1fc2b1823314fe 0x4411a800700ee) (w 0x1fc0fb8013000a 0x21042e285e88023 0x40c3678429107e 0xc5c47f876d0052))) (q (q (w 0x19440882450b02 0x34745f385770afe 0x158c00281d113ee 0x18cc617401380fe) (w 0x3840358619197a 0x2a8454086ef174e 0x1a4002800701e2 0x206c00780198326)) (q (w 0x7dc00981630022 0x1fc2b18c0b0376 0x2840718005000e 0x2dbc4778114801f) (w 0x6ec5b0894e8023 0x3c09988cb0006 0x1dfc2dd4013800a 0x15cc5a3889100a2))))) (q (q (q (q (w 0x292c14486530caa 0x2a844658157015e 0xc404782430266 0x4cc00880130016) (w 0x1940078005000e 0x45c47589b28027 0x33540dd8107015e 0x5ec3f4401b866a)) (q (w 0x3443f840258cf6 0x40c6ac87f70fea 0x2e6420f80791b6a 0x94122822702fe) (w 0x55c057825b002a 0x204401e85631196 0x8f40de801e804b 0x2ce43df817f044e))) (q (q (w 0x32401287e10fd2 0x6ec0ab80af04b6 0xf42b188cb1542 0x3c00280070036) (w 0x26009800900ca 0x124400dc8d71029 0x1c30f83a70ede 0x1e40cf401f800a)) (q (w 0x2400f8030804b 0x1dbc00d400980ca 0x6e00280070c3e 0x5c18b80251121) (w 0x2c2c06c8119098a 0x1954248801b1022 0x1ac14b82910532 0x4c0048069015e)))) (q (q (q (w 0x26032800f000e 0x6c2001c1570005 0x5dc0bf83b102da 0x12fc54f84b700de) (w 0x4e08380070912 0x1b8c00bc0b10051 0x20445df81bd0cf6 0x96c47580c90026)) (q (w 0x6ec08380af022e 0xf42b188cb0006 0x24032800f000a 0x24032801c8007) (w 0x5a001c03d0006 0x1c4c12c401384b6 0x5fc2b9877f047a 0x2a7c08a8067021e))) (q (q (w 0x194c2cb800b0d62 0x6e00280070caa 0x20445df81bd002d 0xa2433d86e30036) (w 0x96c034828d051e 0x194002806b015e 0xf409981b9036e 0xe004800f0006)) (q (w 0x24001803d0039 0x2c34008400380ca 0xf42b180650086 0x260018147000a) (w 0x2401e81490039 0x2e42001c00300ca 0x260e882430266 0x4600a808d00b5)))))) (q (q (q (q (w 0x1c00880f1174d 0x55c00980ae8023 0xb1433d86e3037a 0x1940088bbf003a) (w 0x8401e85631196 0x1400780090006 0x1e9c00688128027 0x446ca87330292)) (q (w 0x4c0a38065007a 0x2400182c50042 0x14a006c005001e 0x2c3778ba700c2) (w 0x64c00c80f110d6 0xb14032802b000e 0x3c0048003001a 0x2e01e8563000a))) (q (q (w 0xb4c2658c0319c5 0x1940a48a810fb6 0xc0c9800d0016 0x14003800f0012) (w 0x33452740038176 0x339452a80e7022e 0x34cc1268b45112a 0x2c840a981bb14fa)) (q (w 0x1401e80bb0ac6 0xa3c1448ce08013 0x20443ac88128017 0x362408035080a) (w 0x2e9c3b784f90f8d 0x52400680231026 0x124400580af028e 0x119c5dc8b1f04a6)))) (q (w 0xc5c0e880090372 0x19459281211642 0x2ec2c8803d0ac6 0x400280070006) (w 0xa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2456432 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4055,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1051 87),Z2043,Z2912⟩,⟨(R u15 Z318 15),(R u18 Z1297 18),Z2205,(R u63 (R u62 Z3267 62) 63)⟩,⟨(R u15 Z530 15),(R u62 Z1509 62),(R u62 Z2341 62),Z3644⟩,⟨Z723,Z1882,Z2647,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),Z2064,Z2965⟩,⟨Z386,Z1349,Z2233,Z3341⟩,⟨Z569,Z1765,(R u63 Z2388 63),Z3719⟩,⟨Z795,(R u34 Z1922 34),Z2693,Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4129,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2103,(R Z3092 u59 59)⟩,⟨(R u1 Z423 1),Z1403,Z2261,Z3498⟩,⟨Z615,(R Z1796 u97 97),Z2459,Z3760⟩,⟨Z937,(R Z1979 u55 55),(R Z2749 u119 119),Z3924⟩⟩,⟨⟨Z275,Z1248,(R u98 Z2157 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z491,Z1447,(R Z2300 u61 61),Z3578⟩,⟨Z653,(R u98 Z1840 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨(R u82 Z997 82),Z2014,(R (R Z2804 u114 114) u126 126),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1063 87),Z2047,Z2932⟩,⟨(R u87 Z332 87),(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨Z542,Z1534,(R u62 Z2345 62),Z3680⟩,⟨(R (R u15 Z745 15) u31 31),Z1893,Z2655,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2076,(R u62 Z2977 62)⟩,⟨Z395,(R (R Z1367 u31 31) u59 59),Z2241,Z3460⟩,⟨Z597,(R Z1770 u33 33),(R u63 Z2396 63),Z3726⟩,⟨Z821,(R u98 Z1938 98),Z2700,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1203 u23 23) u32 32),(R Z2112 u97 97),Z3111⟩,⟨(R u65 Z440 65),Z1423,Z2267,Z3517⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),(R (R Z2482 u111 111) u128 128),Z3769⟩,⟨Z951,Z1985,Z2757,Z3930⟩⟩,⟨⟨Z287,Z1262,(R u98 Z2163 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z504,(R (R Z1469 u31 31) u61 61),(R u125 Z2310 125),Z3591⟩,⟨(R Z667 u79 79),Z1854,(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨(R u82 Z1007 82),Z2020,(R Z2881 u55 55),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4068 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u87 Z345 87),(R u82 Z1325 82),Z2223,Z3323⟩,⟨Z554,(R u98 Z1736 98),Z2359,Z3686⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1901 u97 97),Z2678,Z3874⟩⟩,⟨⟨⟨Z176,Z4114,Z176,Z176⟩,Z1126,(R Z2086 u33 33),Z2995⟩,⟨Z401,Z1381,Z2252,Z3465⟩,⟨Z604,Z1780,(R u63 (R u15 Z2402 15) 63),Z3738⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1948 98),(R (R Z2724 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1215 87),Z2117,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1430,Z2273,Z3546⟩,⟨(R u15 Z631 15),(R u98 Z1826 98),(R Z2487 u128 128),Z3789⟩,⟨(R u87 Z962 87),(R (R Z2005 u111 111) u119 119),(R u62 Z2768 62),Z3944⟩⟩,⟨⟨(R Z294 u66 66),Z1271,Z2174,(R u62 Z3196 62)⟩,⟨(R u15 Z513 15),(R u125 Z1480 125),Z2329,Z3620⟩,⟨Z694,Z1867,Z2623,Z3830⟩,⟨(R u82 Z1011 82),Z2028,Z2898,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4074 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1087 18),Z2058,(R u125 Z2955 125)⟩,⟨Z362,(R u82 Z1332 82),Z2229,Z3333⟩,⟨(R Z561 u79 79),Z1751,Z2370,Z3704⟩,⟨(R u15 Z781 15),(R u34 Z1910 34),Z2682,Z3881⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4121,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u87 Z1167 87),Z2094,(R (R Z3017 u114 114) u126 126)⟩,⟨Z405,(R (R Z1392 u95 95) u123 123),Z2256,Z3491⟩,⟨Z610,Z1791,Z2450,Z3749⟩,⟨(R u82 Z910 82),Z1958,(R u125 Z2735 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1234 u96 96),(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z455,(R Z1442 u96 96),Z2283,Z3560⟩,⟨Z643,(R u98 Z1836 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨(R u18 Z974 18),(R (R Z2009 u111 111) u119 119),Z2783,Z3950⟩⟩,⟨⟨Z300,(R Z1282 u81 81),(R Z2195 u59 59),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z522,(R u125 Z1493 125),Z2333,Z3637⟩,⟨Z719,(R Z1875 u33 33),(R Z2643 u119 119),Z3839⟩,⟨Z1032,Z2039,(R (R Z2907 u119 119) u128 128),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u87 Z1052 87),Z2044,Z2920⟩,⟨(R Z323 u23 23),(R u18 Z1299 18),Z2211,(R u63 Z3269 63)⟩,⟨(R u15 Z531 15),(R u62 Z1510 62),Z2342,Z3651⟩,⟨(R u15 Z725 15),Z1887,Z2652,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z2065,(R u62 Z2966 62)⟩,⟨Z387,(R (R Z1363 u31 31) u59 59),Z2235,Z3385⟩,⟨Z572,Z1766,(R u63 Z2390 63),Z3721⟩,⟨Z814,(R u98 Z1932 98),(R Z2696 u114 114),Z3886⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4131,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2106,(R Z3093 u59 59)⟩,⟨(R u1 Z424 1),Z1404,Z2262,Z3500⟩,⟨Z616,Z1799,Z2460,Z3762⟩,⟨(R (R Z940 u17 17) u23 23),(R Z1982 u55 55),Z2753,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨Z276,Z1251,(R u98 Z2158 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z492,Z1453,(R Z2302 u61 61),Z3579⟩,⟨Z663,(R u98 Z1841 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨(R u82 Z998 82),Z2016,(R (R Z2805 u114 114) u126 126),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4062,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u87 Z1064 87),Z2051,(R (R Z2933 u59 59) u61 61)⟩,⟨Z333,(R u82 Z1319 82),(R Z2220 u123 123),Z3318⟩,⟨Z546,(R (R Z1548 u96 96) u126 126),Z2351,Z3682⟩,⟨(R (R u15 Z747 15) u31 31),Z1894,Z2656,Z3866⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,(R u82 Z1119 82),Z2077,(R u62 Z2978 62)⟩,⟨Z398,Z1369,Z2242,Z3462⟩,⟨Z599,Z1777,(R u63 (R u15 Z2398 15) 63),Z3733⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1942 98),Z2710,Z3902⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u87 Z1211 87),(R Z2114 u97 97),Z3112⟩,⟨(R u65 Z441 65),Z1424,Z2268,Z3521⟩,⟨(R u15 Z622 15),(R u34 Z1810 34),(R (R Z2484 u111 111) u128 128),Z3773⟩,⟨Z952,Z1988,(R u62 Z2761 62),Z3931⟩⟩,⟨⟨Z288,Z1264,Z2166,(R u62 Z3193 62)⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R u125 Z2319 125),Z3595⟩,⟨(R Z668 u79 79),Z1855,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u82 Z1008 82),Z2021,(R Z2883 u55 55),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4069 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),Z2055,(R u125 Z2944 125)⟩,⟨(R Z348 u79 79),(R u82 Z1328 82),Z2224,Z3325⟩,⟨Z558,(R u98 Z1739 98),Z2362,Z3691⟩,⟨Z777,(R Z1903 u97 97),Z2679,Z3875⟩⟩,⟨⟨⟨Z184,Z4115,Z184,Z184⟩,(R u87 Z1156 87),(R Z2088 u33 33),Z3007⟩,⟨Z402,(R Z1388 u95 95),Z2253,Z3467⟩,⟨Z605,Z1781,Z2435,Z3739⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1949 98),(R (R Z2726 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u87 Z1218 87),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1436,Z2275,Z3547⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),Z2488,Z3791⟩,⟨Z963,(R Z2006 u111 111),(R u62 Z2773 62),Z3945⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2185,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u15 Z517 15),(R u125 Z1482 125),Z2330,Z3632⟩,⟨Z715,Z1868,Z2630,Z3831⟩,⟨(R u82 Z1012 82),Z2029,Z2901,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4075 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),Z2059,(R u125 Z2956 125)⟩,⟨Z363,(R u82 Z1334 82),Z2230,Z3335⟩,⟨(R Z563 u79 79),Z1754,(R Z2376 u126 126),Z3706⟩,⟨(R u15 Z782 15),(R u34 Z1911 34),Z2690,Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4124,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R u87 Z1176 87) u95 95),Z2096,Z3071⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2257,Z3493⟩,⟨Z612,Z1792,Z2453,Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1962,Z2736,Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,(R u98 Z2151 98),(R Z3123 u128 128)⟩,⟨Z486,(R Z1443 u96 96),Z2285,Z3572⟩,⟨Z650,(R u98 Z1837 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z2795,Z3951⟩⟩,⟨⟨(R u15 Z302 15),(R Z1285 u81 81),(R Z2196 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),(R u62 Z2335 62),Z3639⟩,⟨Z720,(R Z1877 u33 33),(R Z2644 u123 123),Z3840⟩,⟨Z1043,Z2040,(R Z2908 u119 119),(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1053 87),Z2045,Z2921⟩,⟨(R u87 Z329 87),(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨Z532,(R u62 Z1520 62),(R u62 Z2343 62),Z3661⟩,⟨(R u15 Z729 15),Z1888,Z2653,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),Z2067,(R u62 Z2971 62)⟩,⟨Z391,(R (R Z1364 u31 31) u59 59),Z2236,Z3445⟩,⟨Z575,(R Z1768 u33 33),(R u63 (R u15 Z2392 15) 63),Z3722⟩,⟨Z816,(R u98 Z1936 98),(R Z2697 u114 114),Z3895⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2109,(R Z3094 u59 59)⟩,⟨(R u65 Z434 65),(R Z1415 u32 32),Z2265,Z3505⟩,⟨Z617,(R u34 Z1800 34),Z2472,Z3763⟩,⟨(R u87 Z948 87),(R Z1983 u55 55),(R u62 Z2755 62),Z3928⟩⟩,⟨⟨Z277,(R Z1256 u17 17),(R u98 Z2160 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z497,Z1455,Z2307,Z3582⟩,⟨Z664,Z1850,Z2594,Z3809⟩,⟨(R u82 Z999 82),Z2017,Z2859,Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R u87 Z1065 87),Z2052,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u87 Z336 87),(R u82 Z1322 82),(R (R Z2221 u111 111) u123 123),Z3319⟩,⟨Z547,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2356,Z3683⟩,⟨(R (R u15 Z748 15) u31 31),Z1898,(R Z2671 u50 50),Z3868⟩⟩,⟨⟨⟨Z172,Z4111,Z172,Z172⟩,(R u82 Z1120 82),Z2080,(R Z2989 u50 50)⟩,⟨Z399,Z1370,Z2247,Z3463⟩,⟨Z600,Z1778,(R u63 Z2399 63),Z3735⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1943 98),(R (R Z2721 u55 55) u61 61),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4139,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u87 Z1212 87),(R Z2115 u97 97),Z3113⟩,⟨(R u65 Z443 65),Z1428,Z2269,Z3524⟩,⟨Z628,(R u34 Z1811 34),(R (R Z2485 u111 111) u128 128),Z3774⟩,⟨(R u87 Z960 87),Z1991,(R u62 Z2762 62),Z3935⟩⟩,⟨⟨Z289,Z1265,Z2170,(R u62 Z3194 62)⟩,⟨(R Z511 u66 66),(R (R Z1471 u31 31) u61 61),(R u125 Z2322 125),Z3596⟩,⟨(R Z670 u79 79),Z1860,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u82 Z1009 82),Z2025,(R Z2884 u55 55),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4070 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),Z2056,Z2946⟩,⟨Z353,(R u82 Z1329 82),Z2226,Z3327⟩,⟨(R Z559 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2364,Z3697⟩,⟨(R u15 Z778 15),(R Z1904 u97 97),Z2680,Z3878⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,(R u87 Z1158 87),Z2091,(R (R Z3012 u114 114) u126 126)⟩,⟨Z403,(R (R Z1389 u95 95) u123 123),Z2254,Z3488⟩,⟨Z606,Z1789,Z2446,Z3741⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R u125 Z2731 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1440,Z2276,Z3553⟩,⟨(R u15 Z633 15),(R u98 Z1828 98),Z2499,Z3793⟩,⟨(R Z967 u81 81),(R Z2007 u119 119),(R Z2776 u50 50),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1274,(R Z2191 u59 59),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u15 Z518 15),(R u125 Z1491 125),Z2331,Z3633⟩,⟨Z716,Z1872,(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z1021,Z2031,Z2904,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4076 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2060,(R u125 Z2957 125)⟩,⟨Z373,Z1337,Z2231,Z3337⟩,⟨(R Z564 u79 79),Z1763,(R Z2380 u126 126),Z3716⟩,⟨(R u15 Z784 15),(R u34 Z1916 34),Z2691,Z3883⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4127,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2100,Z3085⟩,⟨(R u1 Z417 1),Z1394,Z2258,Z3495⟩,⟨Z613,(R Z1794 u97 97),Z2456,Z3758⟩,⟨Z917,Z1965,(R u125 Z2744 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,(R u98 Z2152 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z488,(R Z1445 u96 96),(R Z2297 u61 61),Z3574⟩,⟨Z651,(R u98 Z1838 98),Z2525,Z3803⟩,⟨(R u18 Z983 18),Z2011,(R (R Z2800 u114 114) u126 126),Z3952⟩⟩,⟨⟨(R u15 Z309 15),(R Z1286 u81 81),Z2198,(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u15 Z525 15),Z1500,(R u62 Z2337 62),Z3641⟩,⟨Z721,Z1880,(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R (R Z1044 u17 17) u23 23),Z2041,(R (R Z2909 u119 119) u128 128),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z2046,Z2922⟩,⟨Z330,(R u18 Z1306 18),(R Z2218 u111 111),(R u63 Z3272 63)⟩,⟨Z541,Z1532,Z2344,Z3670⟩,⟨(R u15 Z735 15),Z1892,Z2654,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),Z2070,(R u62 Z2972 62)⟩,⟨Z392,(R (R Z1366 u31 31) u59 59),Z2240,Z3458⟩,⟨Z593,(R Z1769 u33 33),(R u63 Z2394 63),Z3724⟩,⟨Z818,(R u98 Z1937 98),(R Z2699 u114 114),Z3896⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1198,(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨(R u65 Z437 65),(R Z1420 u32 32),Z2266,Z3506⟩,⟨Z618,(R u34 Z1801 34),Z2476,Z3764⟩,⟨(R u87 Z950 87),(R Z1984 u55 55),Z2756,Z3929⟩⟩,⟨⟨Z282,(R Z1260 u17 17),(R u98 Z2161 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z498,Z1464,Z2309,Z3585⟩,⟨(R Z666 u79 79),Z1852,Z2598,Z3813⟩,⟨(R u82 Z1000 82),Z2019,(R Z2880 u55 55),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4067 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1074 u81 81),Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u87 Z342 87),(R u82 Z1323 82),(R (R Z2222 u111 111) u123 123),Z3321⟩,⟨Z548,(R u98 Z1735 98),Z2357,Z3684⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1900 u97 97),(R Z2673 u50 50),Z3873⟩⟩,⟨⟨⟨Z175,Z4112,Z175,Z175⟩,(R u82 Z1121 82),Z2083,Z2994⟩,⟨Z400,Z1375,Z2250,Z3464⟩,⟨Z603,Z1779,(R u63 (R u15 Z2401 15) 63),Z3737⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1944 98),(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1214 87),(R Z2116 u97 97),Z3117⟩,⟨(R u65 Z446 65),Z1429,Z2270,Z3525⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),(R (R Z2486 u111 111) u128 128),Z3787⟩,⟨(R u87 Z961 87),Z1997,(R u62 Z2767 62),Z3938⟩⟩,⟨⟨Z293,Z1267,Z2172,(R u62 Z3195 62)⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3613⟩,⟨Z671,Z1866,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1010 82),Z2026,Z2897,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4073 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1083 18),Z2057,Z2948⟩,⟨Z361,(R u82 Z1331 82),Z2228,Z3328⟩,⟨(R Z560 u79 79),Z1746,Z2368,Z3703⟩,⟨(R u15 Z779 15),(R u34 Z1906 34),Z2681,Z3880⟩⟩,⟨⟨⟨Z186,Z4119,Z186,Z186⟩,(R u87 Z1161 87),Z2093,(R (R Z3016 u114 114) u126 126)⟩,⟨Z404,(R (R Z1390 u95 95) u123 123),Z2255,Z3489⟩,⟨Z607,Z1790,Z2448,Z3745⟩,⟨(R u82 Z907 82),Z1955,(R u125 Z2734 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,(R u98 Z2145 98),(R Z3121 u123 123)⟩,⟨(R u65 Z452 65),(R Z1441 u96 96),Z2281,Z3559⟩,⟨(R u15 Z634 15),(R u98 Z1829 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z2782,Z3949⟩⟩,⟨⟨(R Z299 u66 66),Z1277,(R Z2193 u59 59),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u15 Z519 15),(R u125 Z1492 125),(R u62 Z2332 62),Z3635⟩,⟨Z718,(R Z1874 u33 33),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z1023,Z2033,(R (R Z2906 u119 119) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4077 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1107 82),Z2063,(R Z2962 u123 123)⟩,⟨Z384,Z1341,Z2232,Z3339⟩,⟨Z565,Z1764,(R u63 Z2385 63),Z3718⟩,⟨(R u15 Z786 15),(R u34 Z1917 34),Z2692,Z3884⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2102,Z3087⟩,⟨(R u1 Z421 1),Z1398,Z2259,Z3496⟩,⟨Z614,(R Z1795 u97 97),Z2458,Z3759⟩,⟨Z926,Z1971,(R u125 Z2746 125),Z3923⟩⟩,⟨⟨⟨Z244,Z4165,Z244,Z244⟩,Z1242,(R u98 Z2154 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z489,(R Z1446 u96 96),(R Z2299 u61 61),Z3575⟩,⟨Z652,(R u98 Z1839 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨(R u18 Z985 18),Z2013,(R (R Z2801 u114 114) u126 126),Z3955⟩⟩,⟨⟨(R u15 Z315 15),Z1288,Z2200,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u15 Z529 15),(R u62 Z1507 62),(R u62 Z2339 62),Z3642⟩,⟨Z722,Z1881,(R (R Z2646 u119 119) u123 123),Z3848⟩,⟨(R (R Z1046 u17 17) u23 23),Z2042,(R (R Z2910 u119 119) u128 128),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
