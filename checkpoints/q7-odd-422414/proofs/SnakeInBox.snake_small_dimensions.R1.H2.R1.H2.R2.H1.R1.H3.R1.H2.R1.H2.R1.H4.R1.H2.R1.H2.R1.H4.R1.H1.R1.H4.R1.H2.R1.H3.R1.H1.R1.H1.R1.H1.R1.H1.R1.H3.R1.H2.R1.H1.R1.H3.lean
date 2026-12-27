import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1796059 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 50033618231379) (lf 16846250203) (lf 9518817198302440800262)) (node (lf 12416524455) (lf 123709890928797) (lf 3522881) (lf 12416524455)) (node (lf 16443220149) (lf 136904835670185) (lf 3375481) (lf 16443220149)) (node (lf 12953551024) (lf 64329148424243) (lf 123158187999296) (lf 12953551024))) (node (node (lf 5570453523) (lf 16443482325) (lf 1139548161054703804) (lf 5570453523)) (node (lf 7315267629) (lf 106390194929471083827036192) (lf 3440987) (lf 7315267629)) (node (lf 16711622837) (lf 1126029114627145898) (lf 3359103) (lf 16711622837)) (node (lf 14027399367) (lf 68727329415221) (lf 126458467762266) (lf 14027399367))) (node (node (lf 18143888220177) (lf 136904298930389) (lf 8658067521) (lf 18143888220177)) (node (lf 62126769446957) (lf 893029) (lf 3408231) (lf 62126769446957)) (node (lf 35738222026797) (lf 132507057627309) (lf 10469687324) (lf 35738222026797)) (node (lf 129207314768011) (lf 16712130803) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 1482915) (lf 53332555817037) (lf 3522845) (lf 1482915)) (node (lf 8855234388183685070992) (lf 1908841) (lf 3375473) (lf 8855234388183685070992)) (node (lf 139101174472877) (lf 62129722499121) (lf 16912769148) (lf 139101174472877)) (node (lf 1712209) (lf 136905641238745) (lf 1712209) (lf 1712209)))) (node (node (node (lf 13745036271623) (lf 133605361361107) (lf 2072701) (lf 13745036271623)) (node (lf 15637881001) (lf 139103053717661) (lf 3227973) (lf 15637881001)) (node (lf 2023609) (lf 1925227) (lf 3473785) (lf 2023609)) (node (lf 11953940565911115726914) (lf 1666395090623021106) (lf 704579) (lf 11953940565911115726914))) (node (node (lf 14228357269) (lf 52232775721031) (lf 1056879) (lf 14228357269)) (node (lf 15906218155) (lf 15101296848) (lf 3318163) (lf 15906218155)) (node (lf 136902151184565) (lf 62129722712109) (lf 3473791) (lf 136902151184565)) (node (lf 15638077641) (lf 112434676543674628493180980) (lf 133056342933606) (lf 15638077641))) (node (node (lf 53330676293661) (lf 1794139) (lf 8657969249) (lf 53330676293661)) (node (lf 106114751783085) (lf 13208364209916567371846) (lf 3309929) (lf 106114751783085)) (node (lf 68723570860085) (lf 1135039063399170220) (lf 1425571) (lf 68723570860085)) (node (lf 7315628109) (lf 2023667) (lf 7315628109) (lf 7315628109))) (node (node (lf 98967590600866) (lf 68725718605901) (lf 3326245) (lf 98967590600866)) (node (lf 11289920812058490978322) (lf 66527500755017) (lf 3482023) (lf 11289920812058490978322)) (node (lf 9298010295745849426076) (lf 111225898279995991730552880) (lf 1425494) (lf 9298010295745849426076)) (node (lf 15101206733) (lf 1121531563521933528) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 1155211) (lf 6241820755) (lf 14020102025498287898684) (lf 1155211)) (node (lf 129204361732267) (lf 6510338135) (lf 3162451) (lf 129204361732267)) (node (lf 1515577) (lf 13355938164155175485482) (lf 3219847) (lf 1515577)) (node (lf 14228750536) (lf 9224480056519836844210) (lf 827478) (lf 14228750536))) (node (node (lf 1286283) (lf 1540282755513507910) (lf 909375) (lf 1286283)) (node (lf 15906349229) (lf 106993846205060452603936802) (lf 3473761) (lf 15906349229)) (node (lf 34638710399019) (lf 68727060930605) (lf 9664380944) (lf 34638710399019)) (node (lf 58829979607051) (lf 136905641320629) (lf 138555109113976) (lf 58829979607051))) (node (node (lf 319523) (lf 1558297154291458122) (lf 3293443) (lf 319523)) (node (lf 97318524493969) (lf 128108608643239) (lf 3457387) (lf 97318524493969)) (node (lf 68723839311901) (lf 1648379043718709350) (lf 14631067738) (lf 68723839311901)) (node (lf 14832771277) (lf 66527500640313) (lf 14832771277) (lf 14832771277))) (node (node (lf 15503532199) (lf 68725987057693) (lf 3391803) (lf 15503532199)) (node (lf 1482805) (lf 108807456308923179341512744) (lf 3391859) (lf 1482805)) (node (lf 96716463925156082222497824) (lf 132506789224625) (lf 15436464230) (lf 96716463925156082222497824)) (node (lf 16175079633) (lf 1121530463204868280) (lf 16175079633) (lf 16175079633)))) (node (node (node (lf 24740957921293) (lf 14832804051) (lf 139105067180221) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 106390194929471084095537232) (lf 3490135) (lf 8633913990596238000266)) (node (lf 66524816023593) (lf 1126029664987136202) (lf 3441021) (lf 66524816023593)) (node (lf 15436677319) (lf 68727597867123) (lf 16241279062) (lf 15436677319))) (node (node (lf 1794187) (lf 66526426882073) (lf 2048246) (lf 1794187)) (node (lf 11812593834) (lf 133056343859362) (lf 3162467) (lf 11812593834)) (node (lf 1414163272303001642) (lf 132507057873101) (lf 704536) (lf 1414163272303001642)) (node (lf 129207314784459) (lf 139104933028021) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1400995) (lf 14698569931) (lf 3547567) (lf 1400995)) (node (lf 132504104607917) (lf 1108013067185963174) (lf 3162479) (lf 132504104607917)) (node (lf 139100906021021) (lf 62129856913489) (lf 15704809578) (lf 139100906021021)) (node (lf 13960298694) (lf 13872528070709319761976) (lf 13960298694) (lf 13960298694))) (node (node (lf 3825541159) (lf 123709890977949) (lf 3408193) (lf 3825541159)) (node (lf 7852236853) (lf 132506789404841) (lf 3277173) (lf 7852236853)) (node (lf 96718788228421268019740704) (lf 132506722107568) (lf 16644423800) (lf 96718788228421268019740704)) (node (lf 123709085556881) (lf 16980598971) (lf 123709085556881) (lf 123709085556881))))) (node (node (node (node (lf 1335435) (lf 63228026216531) (lf 16846250171) (lf 1335435)) (node (lf 15637749927) (lf 139103322218701) (lf 3547567) (lf 15637749927)) (node (lf 9002857885867424759956) (lf 1080992019110232232) (lf 3408249) (lf 9002857885867424759956)) (node (lf 12953518256) (lf 1666395641519816786) (lf 126456722931776) (lf 12953518256))) (node (node (lf 15944596496403) (lf 14832803989) (lf 1139548161054572732) (lf 15944596496403)) (node (lf 7315365933) (lf 123709890961617) (lf 3473755) (lf 7315365933)) (node (lf 12953526441) (lf 1941613) (lf 3383707) (lf 12953526441)) (node (lf 14564270279) (lf 68727597867093) (lf 136354072559706) (lf 14564270279))) (node (node (lf 35736342732825) (lf 136904298930377) (lf 8658034801) (lf 35736342732825)) (node (lf 62125695672337) (lf 958565) (lf 3424615) (lf 62125695672337)) (node (lf 35738222026781) (lf 1135039063399416012) (lf 126454307012636) (lf 35738222026781)) (node (lf 1053962173263995018) (lf 16712130791) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 1417385) (lf 68725987057755) (lf 3178789) (lf 1417385)) (node (lf 1466419) (lf 66528037642343) (lf 3408241) (lf 1466419)) (node (lf 139101174472861) (lf 111225898279995991999184976) (lf 12483674170) (lf 139101174472861)) (node (lf 62128917192781) (lf 136905641238713) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 40133852274697) (lf 14631469267) (lf 14020102025498824900700) (lf 40133852274697)) (node (lf 1400875) (lf 139103053652125) (lf 3260741) (lf 1400875)) (node (lf 1466535) (lf 59930564976683) (lf 3506553) (lf 1466535)) (node (lf 1679561) (lf 138005152948403) (lf 15435874371) (lf 1679561))) (node (node (lf 14228553877) (lf 52232641470535) (lf 1056863) (lf 14228553877)) (node (lf 12685025453) (lf 15101264080) (lf 3375457) (lf 12685025453)) (node (lf 136902151184553) (lf 68726792478797) (lf 3506559) (lf 136902151184553)) (node (lf 15638143177) (lf 112434676557187076642734132) (lf 138553901154406) (lf 15638143177))) (node (node (lf 35736342700049) (lf 52233044189267) (lf 8657969217) (lf 35736342700049)) (node (lf 97318524526737) (lf 13208364209916567371814) (lf 3359083) (lf 97318524526737)) (node (lf 33539064438813) (lf 7584211051) (lf 12886237248) (lf 33539064438813)) (node (lf 14027432139) (lf 2023655) (lf 14027432139) (lf 14027432139))) (node (node (lf 1368103) (lf 68725718605853) (lf 3162407) (lf 1368103)) (node (lf 16308936883) (lf 66527500754985) (lf 3506545) (lf 16308936883)) (node (lf 4362592315) (lf 132507057856721) (lf 14631157850) (lf 4362592315)) (node (lf 16174948557) (lf 1121531563521933496) (lf 16174948557) (lf 16174948557)))) (node (node (node (lf 1400971) (lf 7852433491) (lf 139105067245805) (lf 1400971)) (node (lf 129204361715851) (lf 6376087639) (lf 3359063) (lf 129204361715851)) (node (lf 35737953542169) (lf 138004616011979) (lf 3375485) (lf 35737953542169)) (node (lf 1630279) (lf 9224480056519836713138) (lf 15435874390) (lf 1630279))) (node (node (lf 1532061) (lf 1777753) (lf 778303) (lf 1532061)) (node (lf 97318524510375) (lf 106994141352965631956762658) (lf 3490145) (lf 97318524510375)) (node (lf 33539064487979) (lf 110016382146554406048989228) (lf 1335320) (lf 33539064487979)) (node (lf 14698520779) (lf 139104664576213) (lf 14698520779) (lf 14698520779))) (node (node (lf 417827) (lf 1558297154224275530) (lf 3350935) (lf 417827)) (node (lf 132503030849705) (lf 135805324288199) (lf 3539307) (lf 132503030849705)) (node (lf 106115557187765) (lf 1974385) (lf 15033720928) (lf 106115557187765)) (node (lf 15906513101) (lf 13872528070710125199448) (lf 15906513101) (lf 15906513101))) (node (node (lf 15503581351) (lf 123709890978005) (lf 3522875) (lf 15503581351)) (node (lf 7852171315) (lf 108807751488355205353373736) (lf 3424627) (lf 7852171315)) (node (lf 96718788228421268288241712) (lf 132506990739664) (lf 15704899690) (lf 96718788228421268288241712)) (node (lf 15101206673) (lf 16980599027) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 95118293082253) (lf 16443416787) (lf 139105067049149) (lf 95118293082253)) (node (lf 1417261) (lf 106389051217826615441096736) (lf 3539287) (lf 1417261)) (node (lf 66524816023577) (lf 1126029664987136170) (lf 3473789) (lf 66524816023577)) (node (lf 5973286983) (lf 66528306159701) (lf 16643981398) (lf 5973286983))) (node (node (lf 10478164998020239958036) (lf 66526963769429) (lf 8658067577) (lf 10478164998020239958036)) (node (lf 11812593830) (lf 133056612294818) (lf 3195235) (lf 11812593830)) (node (lf 1126003273486450858) (lf 139104127639725) (lf 15033171992) (lf 1126003273486450858)) (node (lf 15772377291) (lf 1117027414004367540) (lf 15772377291) (lf 15772377291))) (node (node (lf 1466531) (lf 1126020867820241098) (lf 3383707) (lf 1466531)) (node (lf 106114751733905) (lf 9076843046387410583718) (lf 3211631) (lf 106114751733905)) (node (lf 106115557138589) (lf 62129856716849) (lf 16107462768) (lf 106115557138589)) (node (lf 1704138) (lf 136905775554777) (lf 1704138) (lf 1704138))) (node (node (lf 3825606697) (lf 139103053766869) (lf 3440961) (lf 3825606697)) (node (lf 12685058227) (lf 136904835915945) (lf 3309941) (lf 12685058227)) (node (lf 106115557171377) (lf 1990771) (lf 16912859260) (lf 106115557171377)) (node (lf 132506252353737) (lf 16846315755) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 1327242) (lf 50033618214931) (lf 16846119099) (lf 1327242)) (node (lf 12416589993) (lf 123709890863261) (lf 3178821) (lf 12416589993)) (node (lf 12416606375) (lf 1117020816129196200) (lf 3424633) (lf 12416606375)) (node (lf 680003) (lf 1666395641519816754) (lf 133053792796736) (lf 680003))) (node (node (lf 29139004497941) (lf 16443416725) (lf 1139548160517701820) (lf 29139004497941)) (node (lf 11879686315) (lf 123709823844560) (lf 3490139) (lf 11879686315)) (node (lf 16711688377) (lf 68727060930667) (lf 3408255) (lf 16711688377)) (node (lf 15638012103) (lf 68727597867061) (lf 136354475212896) (lf 15638012103))) (node (node (lf 53328528777241) (lf 123159866671304) (lf 8658034785) (lf 53328528777241)) (node (lf 62126769446953) (lf 1892455) (lf 3457383) (lf 62126769446953)) (node (lf 68723839311931) (lf 1080994218401956012) (lf 136349911810076) (lf 68723839311931)) (node (lf 6241755211) (lf 2040055) (lf 6241755211) (lf 6241755211))) (node (node (lf 1482921) (lf 53332555816989) (lf 3227941) (lf 1482921)) (node (lf 63225878454323) (lf 62129454243913) (lf 3441009) (lf 63225878454323)) (node (lf 139100905971869) (lf 111225898279995991999184944) (lf 12886327360) (lf 139100905971869)) (node (lf 62128917192777) (lf 136905641107641) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 13423149193) (lf 16242082003) (lf 14020102025498824900668) (lf 13423149193)) (node (lf 58827831877675) (lf 9298154428528259072156) (lf 3293509) (lf 58827831877675)) (node (lf 2023591) (lf 13355938164705535475786) (lf 3539321) (lf 2023591)) (node (lf 1745097) (lf 134706483716275) (lf 14630469718) (lf 1745097))) (node (node (lf 10330573028833030774804) (lf 12617996333166656897094) (lf 1056831) (lf 10330573028833030774804)) (node (lf 11879686285) (lf 1859683) (lf 3408225) (lf 11879686285)) (node (lf 1531963) (lf 68726792478765) (lf 3539327) (lf 1531963)) (node (lf 1663051) (lf 139104933028083) (lf 138554572243056) (lf 1663051))) (node (node (lf 53328528744465) (lf 12765570287955625001034) (lf 8657838145) (lf 53328528744465)) (node (lf 132503030849709) (lf 13208364209916567142438) (lf 3391851) (lf 132503030849709)) (node (lf 68723570860077) (lf 7584211047) (lf 704547) (lf 68723570860077)) (node (lf 14832738507) (lf 2039929) (lf 14832738507) (lf 14832738507))) (node (node (lf 1324080283297005574) (lf 68725987057749) (lf 3326259) (lf 1324080283297005574)) (node (lf 16308986035) (lf 66528037642313) (lf 3539313) (lf 16308986035)) (node (lf 35738222010417) (lf 132507057856689) (lf 15033811040) (lf 35738222010417)) (node (lf 15101206729) (lf 1121531563521802424) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 1663115) (lf 7852433429) (lf 139105067245789) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1843297) (lf 3408215) (lf 6862972516324592599178)) (node (lf 66524816023605) (lf 130307900137643) (lf 3391869) (lf 66524816023605)) (node (lf 56630687899719) (lf 9076897096180008894642) (lf 15704342614) (lf 56630687899719))) (node (node (lf 1794205) (lf 66526963769431) (lf 1720445433782452286) (lf 1794205)) (node (lf 96768768688294) (lf 133606435250403) (lf 3514795) (lf 96768768688294)) (node (lf 1414164371881812018) (lf 110016824868412175078228012) (lf 1425432) (lf 1414164371881812018)) (node (lf 15772262603) (lf 139104664576181) (lf 15772262603) (lf 15772262603))) (node (node (lf 811043) (lf 138003542139083) (lf 3449251) (lf 811043)) (node (lf 132504104607919) (lf 127008828350631) (lf 3178861) (lf 132504104607919)) (node (lf 106115557187757) (lf 62129856946281) (lf 15435874339) (lf 106115557187757)) (node (lf 14027432077) (lf 13872528070710125199416) (lf 14027432077) (lf 14027432077))) (node (node (lf 1035923583082487970) (lf 123709890977997) (lf 3350935) (lf 1035923583082487970)) (node (lf 4094107701) (lf 136905372803303) (lf 3506547) (lf 4094107701)) (node (lf 96718788228421268288241696) (lf 132506990739632) (lf 16107552880) (lf 96718788228421268288241696)) (node (lf 16174948497) (lf 16980599019) (lf 16174948497) (lf 16174948497)))) (node (node (node (lf 114358941221000) (lf 14832836821) (lf 139104664395965) (lf 114358941221000)) (node (lf 3288703019) (lf 106390194929471084095537184) (lf 3359067) (lf 3288703019)) (node (lf 66524279021593) (lf 1062978719843958954) (lf 3506557) (lf 66524279021593)) (node (lf 7047028807) (lf 66528306159669) (lf 16912449622) (lf 7047028807))) (node (node (lf 10478164998020239958028) (lf 66526963769417) (lf 8658067569) (lf 10478164998020239958028)) (node (lf 11745444006) (lf 827491) (lf 3309923) (lf 11745444006)) (node (lf 1548349) (lf 139104396091597) (lf 16643981336) (lf 1548349)) (node (lf 14698504331) (lf 1135041812513849524) (lf 14698504331) (lf 14698504331))) (node (node (lf 1859747) (lf 1810525) (lf 3522841) (lf 1859747)) (node (lf 132504104607913) (lf 1108013067185733798) (lf 3285391) (lf 132504104607913)) (node (lf 139101174472885) (lf 62129722695761) (lf 16241680498) (lf 139101174472885)) (node (lf 1704134) (lf 136905775456473) (lf 1704134) (lf 1704134))) (node (node (lf 7046897705) (lf 139103053766861) (lf 3473729) (lf 7046897705)) (node (lf 12685090997) (lf 136905372803273) (lf 3342709) (lf 12685090997)) (node (lf 106115490054320) (lf 64329148555347) (lf 12482953274) (lf 106115490054320)) (node (lf 123709085524113) (lf 16846315739) (lf 123709085524113) (lf 123709085524113))))) (node (node (node (node (lf 4765048839) (lf 102157552558725185994768402) (lf 9298289549712696230074) (lf 4765048839)) (node (lf 15637815465) (lf 139103322218653) (lf 3195205) (lf 15637815465)) (node (lf 1515687) (lf 1117024664621220008) (lf 3449251) (lf 1515687)) (node (lf 811075) (lf 1666395641519685682) (lf 136352327729216) (lf 811075))) (node (node (lf 46731190542357) (lf 52232775721043) (lf 1139544861982818492) (lf 46731190542357)) (node (lf 12684992683) (lf 15101296856) (lf 3539291) (lf 12684992683)) (node (lf 16711622825) (lf 62129722712141) (lf 3441023) (lf 16711622825)) (node (lf 14564335817) (lf 112434528969722038816768052) (lf 128658296356966) (lf 14564335817))) (node (node (lf 53328528777233) (lf 136354006204616) (lf 8658034753) (lf 53328528777233)) (node (lf 62126769446929) (lf 61029808365639) (lf 3211625) (lf 62126769446929)) (node (lf 33539064504349) (lf 1135037413930401964) (lf 1425443) (lf 33539064504349)) (node (lf 7315497035) (lf 16577880295) (lf 7315497035) (lf 7315497035))) (node (node (lf 1482925) (lf 51133398294557) (lf 3309861) (lf 1482925)) (node (lf 63225878437907) (lf 62129454243881) (lf 3457393) (lf 63225878437907)) (node (lf 139100905906333) (lf 111225898279995991998988336) (lf 1425475) (lf 139100905906333)) (node (lf 62128917192721) (lf 136904835801273) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 1138699) (lf 1744981) (lf 14020102025498824769596) (lf 1138699)) (node (lf 96218878664843) (lf 6510338139) (lf 3342661) (lf 96218878664843)) (node (lf 135252279705766) (lf 13355938164705535475754) (lf 3187075) (lf 135252279705766)) (node (lf 1745101) (lf 9224480056519836844242) (lf 15033172054) (lf 1745101))) (node (node (lf 10330573028833030774792) (lf 1540282755513507922) (lf 909407) (lf 10330573028833030774792)) (node (lf 15906250925) (lf 63229100089443) (lf 3440993) (lf 15906250925)) (node (lf 34638710399027) (lf 68727060930637) (lf 11678122000) (lf 34638710399027)) (node (lf 58829979623499) (lf 136905641320661) (lf 136355683172466) (lf 58829979623499))) (node (node (lf 53330676293657) (lf 1558297154291458130) (lf 3162371) (lf 53330676293657)) (node (lf 106114751783081) (lf 13208364209366475784230) (lf 3441003) (lf 106114751783081)) (node (lf 68723570860061) (lf 7449960551) (lf 1335382) (lf 68723570860061)) (node (lf 15906480331) (lf 66528306077753) (lf 15906480331) (lf 15906480331))) (node (node (lf 11745435815) (lf 68725987057741) (lf 3359035) (lf 11745435815)) (node (lf 1089973376486105250) (lf 66528037642281) (lf 3359091) (lf 1089973376486105250)) (node (lf 35738222010401) (lf 132507057660081) (lf 1425509) (lf 35738222010401)) (node (lf 16174948553) (lf 1121531562716496056) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 13624500363) (lf 14564368595) (lf 139105067180253) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 53332555735073) (lf 3424599) (lf 8633859947400709554314)) (node (lf 66524279119897) (lf 138004481728715) (lf 3416479) (lf 66524279119897)) (node (lf 56630687883271) (lf 2007157) (lf 16107044950) (lf 56630687883271))) (node (node (lf 1532043) (lf 53332287348761) (lf 2056439) (lf 1532043)) (node (lf 96768768688294) (lf 128658297348258) (lf 3539297) (lf 96768768688294)) (node (lf 1414164371881812010) (lf 139104396091627) (lf 12885426200) (lf 1414164371881812010)) (node (lf 13758980235) (lf 139104933028053) (lf 13758980235) (lf 13758980235))) (node (node (lf 1368227) (lf 16846135515) (lf 3482023) (lf 1368227)) (node (lf 106114751766673) (lf 1108013067185963206) (lf 3244397) (lf 106114751766673)) (node (lf 106115557187741) (lf 62129856946225) (lf 15436374118) (lf 106115557187741)) (node (lf 15906611405) (lf 13872528070710125068344) (lf 15906611405) (lf 15906611405))) (node (node (lf 1384489) (lf 139103322218715) (lf 3375425) (lf 1384489)) (node (lf 3825639445) (lf 132506789404873) (lf 3539315) (lf 3825639445)) (node (lf 96718788228421268288176160) (lf 132506990543024) (lf 16241770610) (lf 96718788228421268288176160)) (node (lf 132506252353741) (lf 16980599003) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 114361021636748) (lf 16443449557) (lf 1139548161054703836) (lf 114361021636748)) (node (lf 7315234859) (lf 106390194929471084095471648) (lf 3391835) (lf 7315234859)) (node (lf 12953526453) (lf 1126029664986939562) (lf 3539325) (lf 12953526453)) (node (lf 7047094345) (lf 68727329415253) (lf 123159932829786) (lf 7047094345))) (node (node (lf 990895282651824268) (lf 66526963769369) (lf 8658067553) (lf 990895282651824268)) (node (lf 1450033) (lf 860261) (lf 3359079) (lf 1450033)) (node (lf 35738222026805) (lf 139104396091565) (lf 11678220316) (lf 35738222026805)) (node (lf 15772246155) (lf 1135043461982617780) (lf 15772246155) (lf 15772246155))) (node (node (lf 10773348927599370633250) (lf 53332555817045) (lf 3391773) (lf 10773348927599370633250)) (node (lf 132504104607889) (lf 1108012517094375590) (lf 3342703) (lf 132504104607889)) (node (lf 106115557073053) (lf 62129722695729) (lf 16644333688) (lf 106115557073053)) (node (lf 1654982) (lf 136905775325369) (lf 1654982) (lf 1654982))) (node (node (lf 11879653543) (lf 139103322218709) (lf 3506497) (lf 11879653543)) (node (lf 16443187381) (lf 136905372803241) (lf 3252619) (lf 16443187381)) (node (lf 12953551032) (lf 64329148555315) (lf 12885606464) (lf 12953551032)) (node (lf 1728595) (lf 16846315707) (lf 1728595) (lf 1728595))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc2d9c0c70ac9 0x16de0d381908b6b 0x15d22dcc5b506d1 0x12fa2ddc571069a) (w 0x148c23b44bf8a46 0x120622c84808b7b 0x11ec2dfc5070a09 0x141428384e48b83)) (q (w 0x5e22e2c3690b87 0x141c25745c7818e 0xf4a2e4c2a10a0a 0x148421a45cb85c6) (w 0x148c290445b88b6 0x173e21a84ab0b9b 0x12fc28045d18542 0xd3417185cb0592))) (q (q (w 0x11be291846e8ba7 0x17c24684a908cd 0x115c26245d58312 0x173428044c5859e) (w 0xd342ebc4350b9b 0x6ec12d45d98b96 0x177604183068bb7 0x7740e5c1cb0b6d)) (q (w 0x135e27f84d68bbf 0x119602f833508ca 0x62419a84d70911 0x12262e285ca866b) (w 0x77a26bc52b0869 0x13415044ff8326 0xa442c6452b83ce 0xa4c2cf45c5851e)))) (q (q (q (w 0x77a2cfc5c50b1e 0xb8c2dc45c58bbe 0x177e0b585628b73 0x5e415083d106d1) (w 0xf4623b84ab09c2 0xefa2f0c05b0009 0x52420645e381fe 0xdd22f2c43b074a)) (q (w 0xd922f3c37903a6 0xc9417183d90b86 0x10822f4c34f0876 0x11da2f5c0a70152) (w 0xcdc1b945ed88de 0x17c617a83748bdf 0x12b22f9c07305b1 0xaaa2fac5150a2e))) (q (q (w 0x153c00245f783e2 0x17ee0b581768bf3 0x11fc2fec4b50965 0x11e2300c29f0bff) (w 0x1272301c5150a2e 0x1816255849d8a46 0x12238c51708e1 0x127428945518aa2)) (q (w 0x15862b080048c0f 0x122a5c54b0009 0x2ac0b445538aa6 0x642304c17f0306) (w 0xa0c13f860b83da 0x182a306c2a70556 0x149c21a460b84ea 0x183e0f482a88a4f))))) (q (q (q (q (w 0xa0e141827f0321 0x642308c0af0301 0xe4002461383d2 0x17062e083d68c2b) (w 0x124a24bc507092d 0x185e28084938a46 0x12aa13ec27d0321 0x145c28a46198926)) (q (w 0x187604180688c37 0x1a230fc0c900d1 0x12140c4454f8a9e 0x17c22984688c43) (w 0x11a61d683ec88a7 0x187230fc0cf0c3d 0x15c1f683ef0762 0x188e2ff81768c3b))) (q (q (w 0xe42312c3f70871 0xad418d4627875a 0x127e28b849e8c53 0x18b6127862b892a) (w 0xa0c0c881f70549 0xfb41f783b705fa 0x15ec06a85ac8c5f 0x165c17a85928b5b)) (q (w 0x76c0e682a88c63 0x15c02d810e8c67 0x187c07d810e8c6b 0x2f230fc63500e6) (w 0x66400b863580e6 0x168231bc1dd03b6 0x14822d4c5a90406 0x148621a81770b7a)))) (q (q (q (w 0x16f629f81510af5 0x12166c2e30599 0x15c03a46398a92 0x69c0d5837880eb) (w 0x18f622b84e68c77 0x18fe2ba834b0ae5 0x19062b482350af1 0x132a321c1d30691)) (q (w 0x191628084cb8a46 0x13ca2e1c5c307b1 0x148c27744f38a0e 0x103c301817489df) (w 0x191e27784e08a47 0x141420784550a31 0x141630d850288ab 0x13c2227c50f089d))) (q (q (w 0x13bc28046498a2e 0x13c428b84c08c97 0x166c1e185928983 0x19360d0819889e3) (w 0x1044327c61b09c5 0x194e09e817e8ca3 0x19360ef864d03b5 0x29404c41bd837a)) (q (w 0x2f232ac0bd0176 0x195632a805700b2 0x5d42f6c5ed026d 0x195e219842b028a) (w 0x11ca32cc16902f9 0xe64207445988b2 0x196e02e82b888e7 0x10dc00980150641)))))) (q (q (q (q (q (w 0x197e19b831a8cbb 0x2f222bc45708f9 0x198e03586618116 0xda222bc45709cd) (w 0xcdc20f44e78b86 0xf0c1e082b88b87 0xf241e582b88ccb 0x9ee13d827c8573)) (q (w 0xe42fc82910aa5 0x87c1dd427d8b3e 0x134627484d08aa7 0x1954274c0130179) (w 0x107c08083ba8b3f 0x145c2664667884a 0xdbe1b78344899b 0x1242334c32306e5))) (q (q (w 0x62410384850a1e 0xaac139860a840f 0x7c41524491854e 0x19ae05f80ba8c17) (w 0x171e219842b0b8d 0xd9a336c3250821 0x141c261466f864a 0x141e0f686128987)) (q (w 0x642309c2750321 0x9cc1534671843a 0xddc04383048ce7 0x87c153467586e6) (w 0x19e612181908cef 0xe1a33dc1a30321 0x3fc1de43878c96 0xc0a07fc3e907de)))) (q (q (q (w 0x192e1f483ed0112 0x184233ec0930179 0x17e2308c6430162 0x12321c5510526) (w 0x3f40c045338a66 0x3400e467f8306 0x1212006c01f01b6 0x760c48001089e)) (q (w 0x9c011800b0012 0x26020802d005e 0x642005c0fb02fd 0x744153402d83f6) (w 0x63c123802f8556 0x5fa242c18b089f 0x69c15346818156 0x87c20f46838552))) (q (q (w 0x15a4149856a8d0b 0xc9413584108d0f 0x188c14e46898856 0x1a2e0f382a08c47) (w 0x11a2346c4b509d5 0x6ec0ec44698782 0x1a4613b84228d1f 0x1a4e1f4808907d9)) (q (w 0xe6421a85cd07ad 0x1a562e7829c8b9b 0x107a34bc49f0a49 0x17040ba46998162) (w 0x75c1a345c1888e 0x1a7606e83748d37 0x1a7e1a583250619 0x1a8611886190541))))) (q (q (q (q (w 0x7610282010039 0xde2102c3c307d5 0x5e41ec80bf05c2 0x90433c46a38236) (w 0xb60fb802c8cf3 0xde41b980af0d35 0xa740b783d68d37 0xdd41a0819082df)) (q (w 0x17241ec46a58c76 0x10e22e4c2e3047e 0xfcc20f46a787fe 0x1aae00a81da8d53) (w 0x8d41cc816f081d 0x93c302829c82df 0xe0c25a84f48d5b 0x1a3425944f5894a))) (q (q (w 0x14a629484348d1b 0x1a52357c2650a7d 0x1fc03a46b184ba 0x1ad60b1817e8d67) (w 0x14fa35bc5250869 0x98c132857b02b2 0x145428b852482b3 0x622292c4350a2b)) (q (w 0xfec21c448f891e 0x180e30184108d73 0x1aee0a2804f02ea 0x1ae235ec1e1053d) (w 0x12d424c46bf8782 0x10d428a84108933 0x87c11082a68a2b 0x1b0e0a7853e8d83)))) (q (q (q (w 0x1852362c1e106c5 0x53c09a45498a92 0x1b1e0f081da8c2b 0x60a364c1110305) (w 0x7c40ed46cb8112 0x12d428e84108d9b 0x8cc15344b38966 0x1b461e384388d9f)) (q (w 0xa7a2ebc5d70b95 0xb8c16446058c0a 0xb6404083ee8da7 0x3ac1c842fb85f6) (w 0x193c20543918762 0x177416f464f86c6 0xbd41f445dd85ae 0x1b5e1e486b88dab))) (q (q (w 0x159236cc3ad0d51 0xa0c36c46db8bbe 0x10f4224857b0ada 0x6d60da81da8dbb) (w 0xc0a36fc1910a0e 0xe5c20740838106 0x1b8e0f082a88dc3 0x186611886190531)) (q (w 0x5d2246c48d0311 0xcd2372c11b0086 0x7dc33a40a18142 0x1b9e0bb8564866b) (w 0x175a252c4b50949 0x12d62b885750b76 0x15b22ebc0ed0bbd 0x1a1c14885db04e6))))))) (q (q (q (q (q (q (w 0x9fc35446e98ad2 0x9742e7829e8dd7 0x10d434b824e8ddb 0xaa410e82aa8d2f) (w 0x1bc617083748ddf 0x1b7a379c2830d51 0xf4a36fc27d0dd2 0x110c2bc46e985c2)) (q (w 0x4941f646dd8dba 0x7840f985b88deb 0xade02e82b68b73 0xaea02dc05b01dd) (w 0x16404a40ef80ba 0x26602c8098812b 0x199204bc059012d 0x17415c42bb80ba))) (q (q (w 0x18a61fd86288573 0x172a332c3c30da9 0xafc17845cb8886 0xea616183a885e3) (w 0xeaa179c2bf05e5 0xb0c1d343ab8586 0x14e02980e88587 0xcca028c05100d9)) (q (w 0x154159406d8582 0x15602a82b081d3 0x14aa158c3f70d21 0x110c2e942b38892) (w 0xe9e1e0861c8667 0xbea295c4490d15 0x5ec30f42fb8786 0x174e14886a082f7)))) (q (q (q (w 0x7230ec44d0c45 0xa4430c401d830a 0xa4614786ac830b 0x1aea2e4c4450b91) (w 0x111c1e8461982d6 0x6228800087a3 0x17a228c46300bd 0x121c0c4405f88ce)) (q (w 0x626245818888c7 0xd42233c4db06a1 0x13641a8448789be 0x10d6296843486a3) (w 0x117222fc51708bd 0x120c230445d8906 0x120e28784b888c3 0xd42235c50f08d5))) (q (q (w 0x144425d43518a1e 0x118e28884628917 0x20c4c4dd0311 0x12a424640018952) (w 0x11b623a846c891b 0x1202bc0570009 0x174002406180c2 0x16602c800480bb)) (q (w 0x1223ac5570009 0x156c00244a98aba 0x12ee2af80048973 0x1a2002c5590009) (w 0x61c07440038006 0x1560c3805480d3 0x152034c2bd00d1 0x74c1b74055857a))))) (q (q (q (q (w 0x61e20085da81d3 0xa9a0bdc3cb02f5 0x76215ec219042e 0xfec368436f8326) (w 0xc94379857a89b3 0xd3c17183630646 0x194226dc6d70ae6 0x1b5c2b984db064a)) (q (w 0x137e0f8857489bb 0x53c15581e109ba 0x97410e82810a7e 0x143e018863889bb) (w 0x60c0bf80ab02d2 0x13942df83d90222 0x3ac26f84db05c6 0xa9c154823303c2))) (q (q (w 0x136a26fc5d70aca 0xc141bc44db8dc6 0x14461a380af00c6 0x136c2ba81f10cea) (w 0x137426f85290c7a 0x15cc0c8834f0af2 0x1a1c2b1857b0dae 0x4942b244db8ae2)) (q (w 0x14fa26fc5d709bb 0x7c415282810c2a 0xfb426f86b708e2 0x1a1c26d82410c96) (w 0x15cc0c88571069e 0x158c2bd80e30dae 0xe3c1ff83f3072a 0x1bd226dc6d7056e)))) (q (q (q (w 0x11042bc85650482 0xfcc2bd84db0876 0x1b5c0c882b7071e 0x10e226dc1910d82) (w 0x10ec2bd851787e6 0x64415e84da8a5b 0x136e1fe8438857b 0x113e22782bd857a)) (q (w 0x21c05580030bc1 0x5fc0c183eb01d6 0xe542eb856509be 0x1b5c15b844f0416) (w 0xaa2227c2bd031e 0xa1430744df84ba 0x1adc23886150a7e 0x15ec2b18687069e))) (q (q (w 0xe541f983ff01c6 0xaf415b8571071e 0x38e22786d70ae6 0x38a227c02f0579) (w 0x38e15e818f0416 0x3640bf80fb02d1 0xa1434d837707ce 0xbc15481f703ae)) (q (w 0x15d42bc856503ee 0x15ec21e843b0882 0xe3c1ca83f307fe 0x63c15b80e30416) (w 0x1592071c6d7057a 0x172a238c5df02fe 0x53c34485058a0a 0x1a6c29f8575096a)))))) (q (q (q (q (q (w 0x7a42bd8571050a 0xbac2ea45578ae6 0x155c15442e985d2 0x404182847103d2) (w 0xefc2f1856300ca 0x8cc21c83f307fe 0xaf40c78579089e 0x38c1cb86d70ad6)) (q (w 0x60c359810e85d7 0x103a1dfc5df0aca 0x183c12e82850d86 0x1a1c1df845b0a26) (w 0xe2c2b1844f07ca 0xeb42bd843907fe 0xaf42b8834f05d6 0x38c1cb86d70ae6))) (q (q (w 0x25e009809685d7 0xcd21c5c45b08ed 0x110c2bd8575067a 0xcd615e85790876) (w 0xa1401783e50c11 0xaa42bd84410aca 0x10f42ba81f70d4e 0xcd41d883ad0af6)) (q (w 0x38e07182eb057a 0x38a0dbc1b70c71 0x185c11740e389b6 0xbae0d981da857b) (w 0x74c0fb86dd0ae9 0xefe0f886ee866b 0x15e2071c3c901c5 0xecc1d7857b0876)))) (q (q (q (w 0xf9636880e28767 0xdcc1bc80af068d 0x108c0588344889f 0x16d41b344718dd6) (w 0x9422abc1e103e6 0x53c13584110c0e 0x156e1d786648ab3 0x44429a82390011)) (q (w 0x2fc1f481830af2 0xd8c1b3852f05c2 0xaac2b281e103e6 0x151c2b3856f02d6) (w 0x186c22e863d0d6e 0xc94208851f0a36 0x15a40a785750c7e 0x15cc0d881af078e))) (q (q (w 0x15ec110825d0bee 0x15d22aec2810a7e 0x15742ac83250bee 0x15ec2b982810a7e) (w 0xbb42ea455d854e 0xd8c00c802505de 0x118431e803d0076 0x104208851f0a36)) (q (w 0x15640d7814f04d6 0x7cc297850f0a7e 0x159c2b782a903c2 0x15ac1ff85630a8e) (w 0xc9431f857907fa 0x15ec36b85730aea 0x9a4208401987e6 0x114c0c0848f027a))))) (q (q (q (q (w 0xbbc17680bf0186 0x155c1b183670a5e 0x15bc15481e103e6 0xaa2012c5470ace) (w 0x14d400c803d83e2 0x1b5c2ae821d0cf2 0xfcc0c8820f01c6 0xff42b583ff0ac6)) (q (w 0xf941fe868707ca 0x64c15685dc8033 0x6be30181768187 0x17ea134c38b02f1) (w 0xc31c438b88ee 0x155e24280188a3f 0x15d431f83250a29 0x7a400c45158ae6))) (q (q (w 0x38403281688ab3 0x2ac0fc81f70a1e 0xfac168810e8abb 0x5a41d880fb072a) (w 0x82c2ae82a9050a 0x4940bf81830156 0x63c1e385df0aca 0x157e17a869a8abb)) (q (w 0xa1429f814f0a2a 0x175e2bd82a904ba 0xde419180bf035d 0x15d20d7c2f506e6) (w 0x15642eb45db864a 0xffc2b185570aba 0x1b5c12483e507e6 0xf92124c01901c6)))) (q (q (q (w 0x926124856b07fa 0xbaa1f2c0350a7d 0x64124868703d2 0x15d42ad85788033) (w 0x9fc2bd843d0876 0xd0c36e4249843a 0xecc36b857508e2 0x38c00c81910492)) (q (w 0xd0e120855a8493 0x9241a1852d0af1 0x38c00c8191078e 0x15d41a185788493) (w 0x9221a1c43d0876 0x6441a1857b07e6 0x15e2124c0e30032 0x15ec2ba843b0abe))) (q (q (w 0x1b5c0eb82830dba 0x64124833501c6 0x6412483350552 0x2fc09e81808033) (w 0x18f42898369081e 0x942071c4a3093a 0x15ac18c8249835a 0x86430880e30dbe)) (q (w 0x193c19285730cb6 0x6413981e10b76 0x9fc2bd857504ba 0x186c20740e38322) (w 0x15942dc85bd09c6 0x16ec2ba82e301c6 0x15dc1cc828104ba 0x15c40c8827f0af6)))))))) (q (q (q (q (q (q (q (w 0x38e2bc81f10032 0x64210cc3230815 0x181c12743358dde 0x93c315822e8687) (w 0x38e07183348767 0x10e219ac49d049d 0x38e07184718796 0x192a251c203049d)) (q (w 0x644110821d078a 0xf0c21c452d81c6 0x38e071852d0aaf 0x4a6094812b0a3d) (w 0x38e0c883bf01c5 0xd0e0a78343081d 0x128e289849d0945 0x100c2b983250816))) (q (q (w 0xe6410183430ac6 0x9742b485750af2 0x158a1a1c0190aee 0x53c19285730806) (w 0xd0a296c40f0816 0x15ac140853f0d0e 0x9fc2bd80e304e6 0x8742fb43438322)) (q (w 0x13721a1c3430322 0x5cc26e45598bbe 0x10442ac86b706ae 0x127c24e84810a26) (w 0x158c0a7824f094e 0x13820b9c2030222 0x9740f08363066a 0x15cc31f82ab064a)))) (q (q (q (w 0x9742ba81730806 0x5ce101853f0af6 0x5ca1abc19903b9 0xa0413f85690bee) (w 0x642bb82730ad6 0xd0c1f482e107da 0x87407184370442 0xe0412740e38322)) (q (w 0x38a0b9c40f0c2a 0x38e0c882730d0e 0x9ac0a884a3081d 0x5462b285790732) (w 0xce2b280330bbd 0xc8413fc0a90691 0x38c15343438632 0x135c24c822e8947))) (q (q (w 0x16d40258178894f 0x143424081f30a5e 0x159408d839907ae 0x1436249822e89bb) (w 0xf2c2b882bd0b95 0x138215ec5750732 0x15c417183630a1a 0x15ec20f83230796)) (q (w 0x7841018575057a 0xf2c2dd42bd8862 0xaf410184a70abb 0x15e407184390dde) (w 0x128c2b4821f0466 0xaf600c85770322 0x64222ac45507ad 0xe0a15ec2bd077e))))) (q (q (q (q (w 0x1a7a163c22d058e 0xe6415785cb0c8a 0x96612c81da877f 0x16d61cc84710969) (w 0x16e612d80150c71 0xaf42b584a3042e 0x1b2a15ec0e30322 0x1a1a2ebc307010e)) (q (w 0xaf415382170b72 0x116a15ec0e30322 0x15ec23b83f50c7e 0xcbc2ea45b982f2) (w 0xbb4012832f8662 0xf5c1e98117023a 0x15bc27085010a26 0x7c42ba85470ace))) (q (q (w 0x83c1cc850d0552 0x80c29a82330af2 0x15dc0c884a30ad2 0x9621880e30032) (w 0xf3c0c180bf06d1 0x2ac07041178222 0x1c4083818302fe 0xb84171857105b2)) (q (w 0xf622f1c5750af2 0xf4c2708501022e 0x178c28681178a02 0x942bd83f501de) (w 0x78411984370af2 0x15dc25185690406 0x7c42ba81f30032 0x10c407182bd0552)))) (q (q (q (w 0xfe40a8857a804b 0x159401985df0a7e 0x15a400c8577004a 0x194c2064025857a) (w 0xf4c1eb83550222 0xe0a019c5010a26 0x124c277822d0186 0xfd42bd83990066)) (q (w 0x15e4253863f0b76 0xce2ba84370aee 0x16cc08d804b0b71 0x94019856509ba) (w 0x7cc0f8852f0aea 0x642bb85790406 0x128c29a85690466 0x9607182bd0552))) (q (q (w 0x94019c5490ad5 0x942a48686804b 0x9412084a2804b 0x80c2b440258322) (w 0x30e1e284388097 0xd0a071c3b7083d 0x51429041518376 0x5ce1358172857b)) (q (w 0x9321a1c1010849 0x194c2b2435589ea 0x12430e441f881e 0x9740ac84248093) (w 0xbc603e82f082b3 0xa26144828b0321 0x199c251c21d0d09 0x13d6027853489bb)))))) (q (q (q (q (q (w 0x1b22a4c3250815 0x1b6205840f0146 0xf4c20582e10cd1 0x100e20184388b67) (w 0x14fc0b180df0301 0x13402285650a5e 0x3bc16b45b9809e 0x6841b945df87ea)) (q (w 0x6a41ba41a1834a 0xad418c45e386ee 0x16e62dc8534856b 0xbc61e982f107ad) (w 0xbc2301c15b0a3d 0xc62178c463098e 0x10e20dcc3390372 0x11429a44638802))) (q (q (w 0xda40e480a0898f 0xc32050c2e306c6 0xa720e2c1c9038a 0xa720e4c40f0bea) (w 0x15222fac1750bfe 0x69416c45498732 0x50c02442df85be 0x17fe01682a88093)) (q (w 0x8cc2da460784ba 0x1b922dac57b0556 0x25a2dec53f0b7a 0x3b409d8181014a) (w 0x25e1ff8515027a 0x113a076c48300d1 0x16ca09dc18b05ee 0xe0a17bc61b0b7e)))) (q (q (q (w 0x75c13f45b380aa 0x81213fc3190642 0x5d42078111072e 0x12dc25684810c36) (w 0xbd40d781e1053e 0x1826312856a835f 0x1a54088823307d9 0x10040dc461182ea)) (q (w 0x8740e885b68373 0x63417e80fe8b6f 0x836106825a8c2b 0xfaa30bc1450bf5) (w 0x123a30fc3b90242 0x13cc1c146238422 0x4841f6462b8a4e 0xef608083bc8c8b))) (q (q (w 0xfd419d81670849 0x192e1dc851e8677 0x9227ac4f50ac9 0x562327c18d031e) (w 0x59c28f415987f2 0x51430e43f982ca 0x1946090851e8c3b 0x14fa333c3f50871)) (q (w 0xcee12e82650676 0x19161e083b10c89 0x4ea0d7c145035d 0xd0428f4685834e) (w 0x102c0f086688d13 0x98c25585130532 0x13d609484f48cd3 0x9ec0c8833d0db1))))) (q (q (q (q (w 0x82c1c742098412 0x1a460a785628d17 0x5ca1b7c1ad06dd 0x64c0ee4173829e) (w 0x128424b822d0d3f 0x932250c203049e 0x124c24e822d06de 0x8cc2508568849b)) (q (w 0x143628684aa86df 0x1a9e0f086a18532 0x8cc2b4820306de 0x832356c57706df) (w 0x5460a8827f031e 0x9fe0c382170419 0x1ab435dc4630ad5 0x1b0610184a68d5b))) (q (q (w 0x15c2361c2330ad2 0x15cc1a7863f05ea 0xf9602283e48d97 0x11436ac50f0a7d) (w 0x1b2c34a856d0a6a 0x15b435682330ada 0x1b6619c8190808b 0x1a541f2c3e50a69)) (q (w 0x1b0c36fc56b0dbb 0x13d2361c2330aee 0xfac1b9844f0682 0xa7414c839703c2) (w 0x125c24984af0cd2 0xcc2bd8203045a 0x13d602685348067 0xb5c0c980330ad1)))) (q (q (q (w 0x1b0c1a7863f0ae2 0x114356857301de 0xce11985770ada 0x61a022c2330db9) (w 0x69c2db8191042e 0x15cc0dc81bb03b6 0x15ac022834f0b76 0xf0c15d857106de)) (q (w 0xce2bb856d0066 0xa7433385b90c7d 0x1a9c119824d0956 0x15b42b48203094e) (w 0x6e601982330aee 0x15c20d9c1b30419 0x6e430442bb869e 0x16dc2e141b98066))) (q (q (w 0xd3c2dd85730bde 0x1142b5436f8ae2 0xf742b4836f0d82 0x6e421b83c307b6) (w 0x8cc2bb856d0066 0x116333857a8067 0xe0c1c480f30755 0xdbe1db81908373)) (q (w 0xcd610183350955 0xa641edc2370a69 0x8dc2504335866a 0x1540dc46ad8a6a) (w 0x62424684f9097a 0x15dc19a856c8313 0x15a42bb86ad03c2 0x86c0c341b98ada))))))) (q (q (q (q (q (q (w 0x8dc117421b8442 0x12f60dc86ba866b 0xde41f780af0ca1 0xbec31f86cb06e6) (w 0x13e61ed86dc85f7 0x158a328c18f0365 0x13d42028565035e 0xfbc2978439024a)) (q (w 0x18fc36582fb03ea 0x3bc312857b09f2 0xcc2b68569097a 0x176a17dc1b90ad6) (w 0xe5c0c7840b089e 0x15ec2b983e901fe 0xb8434f82c881ff 0x116c28982af01fe))) (q (q (w 0x15cc1a785270986 0x38c0c840ff8aee 0x3fa071c3f704f6 0x15ac2b884630c4a) (w 0x7841f2829e81ff 0xd3c22d84ab01fe 0xbec2b884630ae6 0xcc2b681b90ad6)) (q (w 0x3fe0dd81508067 0xd9a0a8c1bb03b5 0x11c29741b98d1a 0xce1e2803285f7) (w 0xd641e983990089 0x93425585010532 0x15a432082030d82 0x15dc01985790ada)))) (q (q (q (w 0x12f6101822e808b 0x15a432082030d41 0xcc2b6804503c2 0x1162ba85770ad6) (w 0x146420581c700d9 0x1541c1835509e6 0xd4423384d50916 0xfd42bd83990d2e)) (q (w 0x1ba4334406d8612 0x12b417b84ae86a3 0xd46280835085ef 0xd4424984ef058d) (w 0x15ec163c2030732 0x80c1a983f500da 0x13bc24585b280db 0xe64163835108ce))) (q (q (w 0x10e2163c20306a6 0x15a432086c100da 0x15e42b6856b008a 0x8b2022c5770066) (w 0x1b60c381ff09fe 0x61a022c4630089 0x6ec036435584b2 0x1a9c250856a80db)) (q (w 0x15ea233c56b0406 0x116c28985490c4a 0x119c2b985750c7e 0xbdc1f2829c8917) (w 0x10e41fb857b0732 0x15a4233848b0943 0x64c0c2448b8aee 0xe641e982e105ae))))) (q (q (q (q (w 0x16fc21c83f70af6 0x122c0f08299095e 0x15b42b4864108ce 0x11407780330af2) (w 0x27418744678aee 0x1e402f832906ca 0xe741ec82cb091a 0xb8c0f281e30736)) (q (w 0x159c2b78575096a 0x140427082af0a8e 0x133429384c308b6 0x1e62b8834f0d6e) (w 0x27614c81e10941 0x1e2245c1930461 0x1b0414c856b013a 0x116c25585690c82))) (q (q (w 0x15cc2bc8571069e 0x15b402284670aee 0x57428f40458066 0x8642bd407982c2) (w 0x3040628452813b 0xa640dd86c68433 0x116c36084ab0ad6 0x1286101824c88cf)) (q (w 0x1142bb855d08cd 0x15b401986410ad2 0x17bc04e837288cf 0xa641e981e105c2) (w 0x27625585010a26 0x114c32d82c5090d 0x28c07a81bb0632 0x102c207856b0646)))) (q (q (q (w 0xc242a3856f058e 0x1f4256861b06a6 0x12bc2df83d707a6 0x86c2e1407d8aee) (w 0x15aa10dc43704f6 0x7bc0c8821b097a 0x1f42bd85ef03d6 0x12bc2df83d305c2)) (q (w 0x15dc04e8493086e 0x6ec24581d880fb 0xa640f084a10ad6 0x274249845b00fa) (w 0x124c25e407d8aee 0x9ec0f781da813b 0x12ac04e856b0376 0x16e414e421b8aee))) (q (q (w 0x15ec2e1821b058f 0x119c03e83970732 0x11421b85770af2 0x15b401986410ad2) (w 0x18fc36086de80fb 0xbc40ce81848437 0xf4c0c8832b041e 0x7ac0f7834f0816)) (q (w 0x116c30d85bf03c2 0x12ac25684af05ee 0xe641a985670ade 0x4440b7841e841f) (w 0x116c2e685010a26 0xb4c0ee416f8732 0xb4e205832306e6 0xb84227869b0ca1)))))) (q (q (q (q (q (w 0xb4c28c85bf07a6 0x15dc2bd8399086e 0x80c126835085a7 0xd3c2b882d30ad6) (w 0x83c14c81e102de 0x86c2b9857b0732 0x108a0b7c5770ad2 0xf2c2b8420f80f2)) (q (w 0x12ac22d834f049b 0x86c0b782c70ae6 0x1142bc857700fa 0x15b401986410ad2) (w 0xd92022c6b90067 0x13ec161407d817e 0x144c100840b091a 0x145422d84a70292))) (q (q (w 0x18fc1bd85670ade 0x158c2ba8573064a 0x15a41fe856b07fe 0xa640f181e50872) (w 0x15ec022863f0b9e 0x145c2ba80330ada 0x73433840458066 0xf64177845282df)) (q (w 0x78c0f28111091e 0x14042b2829902fe 0x5140a4814d0956 0x145422d8201027a) (w 0x159c2b78569094e 0x15ac31f85750a8e 0xffc1fe83fb0ac6 0xcc022857b0872)))) (q (q (q (w 0x11601985170ada 0x1140a4c3db0ad1 0xebc12240458ada 0x6bc2b2812507d6) (w 0x15ca0a6c2f50ada 0x86e1fd845b069e 0x158a163c34f08b5 0x113a0a6c3ff029a)) (q (w 0x1340c7852f03ea 0x5342b68535048a 0xcc2bd83fb0d0a 0xca0a6c04505ea) (w 0x76a0a6c14d0da2 0x135c0f084a50492 0x15cc255834f0532 0xff41fd821b0ad6))) (q (q (w 0x15b40a684390ae2 0xbf4227414d8066 0x1a22124c19103de 0xde422783b1010a) (w 0xbd433283ef06e6 0x6b4128856a85a7 0xd5a175c1db05d6 0x12941758249031a)) (q (w 0xb4c2b8834f09ae 0x116a169c6b90ae6 0x924255855b0576 0xb4c0f081eb0532) (w 0x15b40a686b90ae6 0xb4a0a6c0450066 0x10e215dc5790466 0xa7c2b884ab0436))))) (q (q (q (q (w 0x14bc0c884f50ab6 0x7840fa81eb03de 0x15b40a682330576 0x145c02285790066) (w 0x68c2e2414d8066 0x540ef41f5831a 0xaee0e785108437 0x5fa169c15b02fd)) (q (w 0x6dc0ed42eb8202 0x76c35581c2836f 0xff436b81b705ef 0xaec33a41b78872) (w 0x540e142bb83b6 0x6dc1fe81eb03be 0x124c2b4848b0dae 0x6dc0f082990956))) (q (q (w 0x6de21c83cd0c82 0xfec0ee81a5089d 0x15b20d2c1ef0316 0x5340228033036e) (w 0x12aa019c0330792 0x124c0364045813a 0x7842b682a10956 0x1b6019825d06aa)) (q (w 0xa841e9819f05e1 0x15aa04ec4ab0a02 0x9c429f8263006a 0x15b4019857b029b) (w 0xc6c0df8094833f 0xcdc19d81590632 0x6ac2ee415987ea 0x127c12941b785ae)))) (q (q (q (w 0x6b4101822f092a 0x15ac2bb856903b2 0x15ac022856884a7 0x94c0f082a10aee) (w 0x58c37340458ada 0xe5c2118253827a 0xd641ad818907a6 0x149c28082a103ca)) (q (w 0x124c2408649095e 0x8b424d8495092e 0x159c2b780450326 0x97c130840904ba) (w 0x15b401982650a7e 0x15ac2bb85690406 0xb140cf83f50612 0x2fc12940458aea))) (q (q (w 0xbe427b83750902 0x10941cb83f90706 0x56419b85c3055a 0x99429f825d008a) (w 0x15a4101856d0066 0x67c1fa856b0aee 0x8b40f0869e808b 0x135c25584990542)) (q (w 0x196c0ac85bb08b6 0x15b4019819f008a 0x15ac2bb85690406 0x56631f84a6808b) (w 0x1fc057861f0a3d 0xa840f0837906e6 0x64c1168497095e 0xf0c17a82d705b2))))))))) (q (q (q (q (q (q (q (q (w 0x109c17c83f88313 0xcf417b425386e6 0x124c04e839704a6 0x15bc0ee8193045a) (w 0x99429f825d0ace 0x5640c4857906a6 0xcc130825f058a 0x15ac101804501de)) (q (w 0x15b40cf85690aee 0x78428682a0813b 0x15a4101856d013a 0x129a04ec56b0aee) (w 0x15cc04e8571069e 0x15dc2b48203008a 0x15b42b483db0ad6 0x114312819e808b))) (q (q (w 0xdcc2ba409d8796 0x64c16482e106ba 0xc340f081dd0646 0x12ac26684c30542) (w 0xabc22d86b70a4e 0x61c0d68573069e 0xcc12e856d04b6 0x15c40cf804507ee)) (q (w 0x9620acc577013a 0x116c25582a103c2 0x15a20c3c573069e 0x5640c3804500da) (w 0x2742b880450ada 0x1140a4856c808b 0xf240cf8517008b 0xf1c28b4045808a)))) (q (q (q (w 0x2761e4851680db 0x1b520acc1e10ba1 0x15b4019856b04ca 0x61e101822c8067) (w 0x1142b683e50065 0x1160d181dc8067 0xaa20c4c3990b81 0x67e019864f0a0e)) (q (w 0x141c116c0450555 0x67c14280250c9e 0x7340ed419f8066 0x141c154828d04a7) (w 0x9660cf80330c9e 0x15e40ec82550b69 0x9d401286790346 0x964019864f0a0e))) (q (q (w 0xcc32785070552 0x68c347844e84b7 0x193c28380250356 0x98613a82a884bf) (w 0x193c283825b04be 0x3fa12dc2590066 0x96c15540ff8802 0x96e019864f0a0e)) (q (w 0x97428a80970d21 0x12042de85650552 0x7640dd863f086a 0x68c12f85790a6a) (w 0x15ec32785070486 0x640c5819f0a7e 0x964019825b0aee 0xcc32785070556))))) (q (q (q (q (w 0x25c14182a8812f 0x114019864f0a0e 0xaac019864f0a0e 0xce019864f0a0e) (w 0xf9c04bc07902fd 0x67e1bb8373010e 0xcfc20c812902fd 0xfb20cfc19f04b3)) (q (w 0xf84107425b8772 0xee4211420f85fe 0xcfc06e851f00f2 0x83e107837306f2) (w 0x64403c81d70841 0x8740d582ff07c2 0x108c19e836e84bf 0xbf417f8079084a))) (q (q (w 0x147c1dc83f085e3 0xde419f80dd0252 0x36432542f986e6 0xc6603c83770842) (w 0xcfc1b6812902f9 0xbe417f80790632 0xbfc03c817c8633 0x109a0bec37107ce)) (q (w 0x36403c851f0772 0x16dc0be83750d3a 0x8840c8417d84b2 0x1e40e884210677) (w 0x6a41b582ff05e2 0x147c1dc842083a3 0xdd434e80d900f2 0xd561da842286a3)))) (q (q (q (w 0xdca107c19f041d 0x11412f819103ae 0x15940cf820f043a 0x15ec2228579089a) (w 0x67e2248575087e 0x12ac10184930669 0x9941e0829b0aee 0x58c094853f07d6)) (q (w 0xedc2518423067e 0x7442dc85690a6a 0x7bc2db817d0322 0x8cc0cf81e103d6) (w 0x15e422685650ad6 0x15d421f857b088a 0x96c28f417d8892 0xbfc1bb80d90252))) (q (q (w 0xc6417c843704b2 0x1a4c03c8426833f 0x1e20ebc43704b2 0x74421183f10256) (w 0x10dc37a412b83ae 0xfc419f812883af 0xedc0eb81d106a2 0x67c0f581ef0322)) (q (w 0x15e42ba857b02fa 0x1114224843f0aca 0x19e20bec033089a 0x7c421d85790c66) (w 0x15b4019843d0aea 0x15d40f882ab02fa 0x15b4019857b087a 0xa0c30741d182fa)))))) (q (q (q (q (q (w 0x15b40ebc2430cf2 0x15d212cc1d102fa 0x9642bc8443007a 0xa0c0be856d0066) (w 0x110c2ba81f1008a 0x15b401982590af2 0x74430681d102fa 0x19e20bec17d0ada)) (q (w 0x74621f856d04c2 0x15d4107804504f5 0x15ec22684490aca 0x9dc00c81b2841f) (w 0x15b412186790482 0x7442bd83f7041e 0x19e20e8c17d0066 0xf141f5420f83d2))) (q (q (w 0xcfc10f812904b3 0xfdc17880e30322 0x15942ba857b03d6 0x15b42268449087e) (w 0x7440d385b7041e 0xf2071c17d0066 0x15b42bd857504ee 0x15e4222843b0886)) (q (w 0x38e0be803301c6 0x15e42ba819f0af5 0x1114224843f0aca 0xedc095419f889a) (w 0x7ac0f7827b0322 0x67c2b285750af6 0x4ae2268449087e 0x10f42ba81510491)))) (q (q (q (w 0x9dc13982750af6 0x546095856d054a 0x15b40a886730a0d 0x9dc305412b8256) (w 0x110c2b6857b0aea 0x4ac2bc84450876 0xce019817d01c6 0x54009831d080d)) (q (w 0x85c1a483950072 0x10e431c8245031e 0x54c07d810f05a2 0x21c05583030a3e) (w 0xf9c0d5818302fe 0xa72071c3dd07c2 0x175a095c2710966 0x14b2071c0e30356))) (q (q (w 0x10b41028557072e 0x79c0dc852a82a3 0x5f6080825882a7 0xf140cfc05b021d) (w 0x6e6023853e834f 0xe7c2b882e5065d 0xda420781510742 0x12c4256863d0c36)) (q (w 0x9c4023829d02a6 0x14bc0ab81e70a7e 0x1dc03f80db034e 0x60c05f80ab0a3e) (w 0x151c2b3856f0aee 0x15ec2ba8431085a 0xcc0be813d0466 0x9c402381c880ef))))) (q (q (q (q (w 0x36c29786d502a3 0xe5c0c180ab0a3e 0x5f403b83c107d6 0xcc216817f027a) (w 0x38c119856d0af6 0x15641ef840280ef 0x1340a983250ae6 0x60405f80d70a5e)) (q (w 0x156409481550a6a 0xcc218842d00ee 0x8cc2b6857b0aea 0x38e03f819e80ef) (w 0x2ac0ab815b0a3e 0x726263829c82fb 0x7ae28e81d18bfa 0x5f429f8271081e))) (q (q (w 0xcc21685770732 0x60c11986b9027a 0x916171848882fb 0x14bc1e581e70ae2) (w 0x10b40ad851f01b6 0x92605580bf0862 0x14642df85cb0499 0x92429f8271081e)) (q (w 0x4f4019842d0732 0x9241e485768493 0x14bc27a81528493 0x10b40ad851f01b6) (w 0x2ac05f80330862 0x7843558638849b 0x104428d863d06ce 0xc94126853f04e2)))) (q (q (q (w 0x2fc124817d0ae6 0xcc218842d0306 0x15b40bf813d0466 0x14d20bec5750af2) (w 0x147c06b852f0566 0x2141198249823e 0x142c2fe824d8302 0x8cc216839907ae)) (q (w 0x15c212cc0330222 0x16fc1ec82e30da2 0x10b41fd824d095e 0x93608882330066) (w 0xffc187808d0ac5 0x120c229843900d2 0xe941d18621091e 0xf5c17782ed03c6))) (q (q (w 0x18f42df836506ce 0x12ac25884af0996 0x10b42a385670ade 0x15c41e383250862) (w 0x924034c5770bd2 0x444119824d0ae6 0xcc0c08085017e 0x142a046c2590aee)) (q (w 0xcc21683d903a2 0x147a0e8c1110466 0x3f607e815f0246 0x57e216839908a9) (w 0x10420e8c27103a1 0x13642b9832503d6 0x15dc0e882e30ae2 0x3f429f827102be))))))) (q (q (q (q (q (q (w 0xcc216808d027a 0xf62046c1110466 0x5f20e8c41106be 0x15d403b8579011a) (w 0xcba03bc56d0af6 0x14d2046c3a50746 0xf640f2832f023a 0x159c2b7836906ca)) (q (w 0x1ec218842d0a8e 0x47621682ef07b2 0xda20bec3c507d9 0x10c421681e505da) (w 0x7ac08e808c83d7 0x5f42bc83a50746 0x16fc2078411072e 0x12b4257863d0c36))) (q (q (w 0x151c2b3856f0962 0x4f40c180bf085a 0x14fa08ec03302fe 0x147c0ad81eb898e) (w 0xa640f3852f01b6 0x2ac216811d053a 0x476019817f0306 0x103c1cb817d0c81)) (q (w 0x4f421684ad0c36 0x6e2124c17f029a 0x79c0d3829f02ae 0x36c1f7852f0782) (w 0x40428f808700fe 0x60c055842d02fa 0x924320803302fe 0x15d4019814d023a)))) (q (q (q (w 0x55e1e283ee823b 0x1dc2b6811d0af5 0x1364034857280ef 0xb8c1cc85710aee) (w 0x12bc2df83d907ae 0x147a034c033085a 0x14bc06b811d823e 0x15e4034829903ce)) (q (w 0x60405f8085024a 0x5f60888033085a 0x4a62ac81550251 0x1a430d85bf03a1) (w 0xcc21684ad095e 0x14fc09485790392 0x10b40be813d01fa 0x15d40a681110066))) (q (q (w 0x4a611b856880d3 0x15ec03b814900d1 0x98c30e40698ada 0x98c300861680ef) (w 0x53604580b88293 0x55617682ef065d 0x17d20bec34b0cdd 0x185a0d3c23f0236)) (q (w 0x6420dcc1450bda 0x72615282850502 0x44e09f811302e9 0x74622d81430715) (w 0x92610f8217071d 0x18b210bc2170415 0x9fa0c3c1870406 0x87430941bb8376))))) (q (q (q (q (w 0x16dc1298190849b 0x91a129c1f5043a 0x7cc15442598d06 0x7740e6867a84b7) (w 0x157c12341cd83b6 0xd8a10ec21d0d0a 0x13041c1425f8c8e 0x16402b80bc84c3)) (q (w 0x9fe01c85f884f7 0x195a14dc2af0705 0x2bc1a242b38116 0xbc62f0810e85a3) (w 0x194031807f0cb1 0x66203ac10f00ea 0xc5c0e141ef83de 0xaac37781cc8387))) (q (q (w 0x73613e81f304b6 0x75e13e81d70c19 0xaa20f9c63b0db1 0x83e13e82a7041e) (w 0x86c00986350331 0x7b434386430333 0x1aac2a8425b84fa 0xea12dc29304b6)) (q (w 0xabc1c240238046 0xc6c0e7832085f3 0x9943028250839f 0x2da18bc433085a) (w 0xc02b800300b2 0xa4218cc51f00b3 0xc2a543218406 0xde40e98346865f)))) (q (q (q (w 0x79c2e4433586ea 0x15c42b68575009a 0xd1e2bc85350a5e 0xfa040c0810175) (w 0x75614282a903aa 0x80c1a8c4330765 0xd6e1d6842086b3 0xa32004c32b0011)) (q (w 0x1a0c0c5c18b031a 0xd7612e86ce8657 0x7f60fc81fd0321 0xc7c18e83fb0cb5) (w 0xfb40d58082863b 0x214040408387d6 0xc7e17183648103 0x4ee0c6802d0275))) (q (q (w 0x63619b83430b85 0xb221a1c12702ad 0x9f403b426184c2 0x6ac1834077852a) (w 0x109a044c3e70112 0x189a1b1c28902ce 0x1314294436b87e6 0x8e42b4436f855e)) (q (w 0x14d41e283798af2 0xe2e33e859e8707 0x12ea1cfc10d0bf2 0xe7c11c810d0716) (w 0x14ca1cfc12d0706 0x4b41cf810d0716 0x2d21c1c3c50706 0x9ea05ac183020e)))))) (q (q (q (q (q (w 0x8e425d41998332 0x23c05a438b8a66 0x10e412b818a816b 0x47c0bf815b02ba) (w 0x95e09281568317 0x62c001838b0a9d 0x62e0bf81830156 0x2d600180c90169)) (q (w 0x47c05a838b0bf1 0x6640d482570316 0xe0c11982ab054e 0x62e02b82f0816b) (w 0x60c08080ab0006 0x66609283ed02fe 0x8d611a82390a75 0x8d429e82370b49))) (q (q (w 0x163c11f8538846b 0x66411ac2350b36 0x2d61c18233016a 0x33c11fc1230305) (w 0xbc0c840b5816a 0xfb41a183af0602 0x8e411b85870b02 0x8cc087805b0afe)) (q (w 0x8e42c3430180ca 0x1bc18081270afe 0x152c04780bc8603 0x161c090832f020e) (w 0xcea1a1c57f0472 0xaac01782a70352 0x161c2c083ed07de 0xd0c2bf8239046e)))) (q (q (q (w 0x8cc05a85370602 0x2d61c1816b025a 0xde211bc03900ad 0xaac0c881a904ae) (w 0xbe119864f005e 0x14d401781290ad9 0x10b409680b50db6 0x2d604980b8805f)) (q (w 0xcd41f5821f03e5 0xbfc19a412987de 0x7ce1f9835a8353 0x76a024c16b0091) (w 0x7f4070416f82de 0x2bc07441fd805a 0x8e61fd82b481d3 0xdaa12bc3c50c3d))) (q (q (w 0x110430b42b58782 0x5f621e817c85ff 0x19b2180c43b08e5 0xf1437a433b887a) (w 0x6361fa818c8687 0x44a034c27d00d1 0x10fc30c411382d6 0x6e60b581b886b7)) (q (w 0x1762031c0630351 0x110429141a98886 0x526147814886d7 0x54a0d3c445034d) (w 0xafc0aa41538892 0x54621f815082ab 0xaf2046c2c10119 0xafc174428f82d6))))) (q (q (q (q (w 0xafe13e8346857b 0x45a160c34f06dd 0x111c35141178886 0x2861a680a085d3) (w 0x15220d7c16b035d 0x11040dc43478886 0x52622681488373 0x61a0d3c04f034d)) (q (w 0x110414741878526 0xa4e14984a0851f 0x6ba050c4430141 0x64c10d41af889a) (w 0x28e05185d486df 0xc86017842d0641 0xaa21bcc3270ba9 0xc62129c2ab04a6))) (q (q (w 0x48c18cc3770162 0x7840c181810cfe 0x10cc216812a8707 0x14600380508257) (w 0xc5400b80a90131 0x7841bb81db0172 0x26609683830db6 0x2e218ac6790555)) (q (w 0x7bc0ef40918122 0x4c2a541ef83b6 0x4b436d80b90707 0xf642bc438b82d6) (w 0x4721cfc111024a 0x1bc41ec411d8246 0x15e415084af0b7e 0x49408e80b103d6)))) (q (q (q (w 0x10b40c181810222 0x26604c802f0866 0x3f60c180fd0301 0xe2a0f5c30b0271) (w 0x4940c143a18cfe 0x178c03983050747 0x29c05880b706ea 0x6041c583a100b2)) (q (w 0x1661c5823f0716 0x1641c580fd0131 0x12140fd80248133 0x19fc09181250632) (w 0xe2c21681830302 0x2642b640a780b2 0x30a02cc059014e 0x1cc041409987e6))) (q (q (w 0x5ac1c140a7878a 0x7ee1d1838a8247 0x15a42b582650641 0x8fe29f856d0aee) (w 0xb7e16c82df060d 0x16c2182c1830715 0xc12183c5ab05c6 0xb32182c0bb020e)) (q (w 0xe640a842cd8862 0xc660178433029e 0xc862bb86d70ae5 0x1a0c12e83010676) (w 0x60409e8485004a 0xf64281861b0716 0x15e402c857505c6 0xbc21681fb060a)))))))) (q (q (q (q (q (q (q (w 0xc1402c838b00d2 0x1a41c543838812 0x166182840900b2 0x9740af84db0aed) (w 0x1214012832b0d06 0x1640c080fd027a 0x10241c185710796 0x15e41c5802f085a)) (q (w 0x47202cc1fb060a 0x15ec0c1818102c2 0x1b24182838b00b2 0x29404a40598716) (w 0x15dc3148239002e 0x11442418055070a 0x103c2b9812f01ea 0x151c096817d0662))) (q (q (w 0xd9c19182c50ade 0x10b402c80bf0862 0x256333857280ab 0x5ac2b281110ca5) (w 0x3dc01385d481eb 0x14bc023803b0a6a 0x58c03c853f01b6 0x159c2b7854702fe)) (q (w 0x159419383290222 0x15ec25b846102d6 0x13bc30d805501ea 0xd9c17782ed079e) (w 0x2fc21884b10c7a 0xa6425684ab00b2 0x254017842d0866 0xf2c1e780550af6)))) (q (q (q (w 0x12b430d84ab09de 0x10cc14c84b10c7a 0x9e177842d005e 0x51c07981eb0ae5) (w 0x1562bb83a909b2 0x114c0a5809f0271 0x13ec02a839d0702 0x84c0e3848f091a)) (q (w 0x151c219824f04a2 0x189202ac5670ade 0x14fc02a856b0796 0x12ac24e84b708b2) (w 0x16fc1eb808d0af6 0x12c431e8367095e 0x10c401784330532 0x151c2168059017e))) (q (q (w 0xe741bc40558ace 0x26c2bb85730736 0x108408e83f307ea 0x15ec02a81630d6a) (w 0x9c1eb8397011a 0x5ac2b282ef05da 0x16fc2b3856f0a8e 0x18f41b38323095e)) (q (w 0xbc21982990962 0x10b402c80bf0862 0x67c0388096804f 0xfac0348257075a) (w 0x4b401385790ab2 0xb841e5816b0aca 0x5fa013c29506a6 0x36c06b8079023a))))) (q (q (q (q (w 0x14bc04ac06900ab 0x27e14a835303ce 0x1a204ac2950129 0x64c16d838d0d52) (w 0x1340a985d30646 0x67c08785690a6a 0x474070806500fe 0xbc2198431085a)) (q (w 0xa541a983cb017e 0x4b40b58565013e 0xaa026c52f00b2 0x99429f803f044a) (w 0x109421383f70ad6 0x2b4057806904ba 0x25402680670156 0xa5404f802704ba))) (q (q (w 0xb840b5856500b2 0x3b4187402786a6 0x17941a3813108a2 0x138c265861b0822) (w 0x10b4192817d09c2 0x151c02c80bf0862 0x80c1c3403f8ade 0x57c2b583d7025e)) (q (w 0x10e42bb84010732 0x4441e5802f09b2 0x1a0c12e85690af2 0x10b40928485004a) (w 0x8b2026c16b0aca 0x15cc01f80ad83c2 0x9742bc82c5009a 0x49424280250d06)))) (q (q (q (w 0xfe0b58565085a 0x61c21081930bbd 0x15ac03685770776 0x97401f857b04ee) (w 0x121417780250d06 0x5fc09285790ad2 0x19c04d80ab015e 0xb841e58059005e)) (q (w 0x15b4327816b0aca 0x67a01fc42d004e 0x1e40ae807f0a2e 0x4b40bf83cb00b2) (w 0x180a026c16b0aca 0x136c16e832b00e2 0x5fc1e580190346 0x1b60f082ab023a))) (q (q (w 0xb5c20381a30499 0xaa403680ef0872 0x18f41b381e10556 0x15cc192833b0a36) (w 0x10b402c80bf0862 0x4b40bf813d0796 0x159408e804d0af6 0x12c127406d82d6)) (q (w 0x144c24e804b8866 0x8142b585790602 0x10e42bb83bd0802 0x193c1e5806d09b2) (w 0x15ec0bf813d085a 0x5ac2b2811d009a 0x7f403280e280db 0x97415486830032)))))) (q (q (q (q (q (w 0x193c01f811d00da 0x16421680270ada 0xf2c0b58565025a 0x1004146402785c2) (w 0x121401685ff089e 0x5fc080815b040a 0x10b43278439012e 0x147c08e82e10796)) (q (w 0x9c2ba80d901ba 0xfe02c816b0aca 0x136422e80090ae5 0xa740958577096e) (w 0xc640078535079e 0x18e41388151008e 0x56c102853f0af2 0x5fc2d6813d0202))) (q (q (w 0xbc219842d012e 0xb842b3856f0a8e 0x147c08e80df0a5e 0x9c2ba80d901ba) (w 0x15b402c816b0aca 0x18242d64009807e 0xa74013c27104ca 0xbc219842d008e)) (q (w 0x159406f852f06a6 0x15aa01fc05902d6 0x1364200857706b2 0x17fc155825d043a) (w 0x193c04b8569005a 0x10b4238803f0ada 0xf2c0b58565005e 0x44006403f80ca)))) (q (q (q (w 0x18e4006c06d0356 0x15b415582a904ba 0x3841b481e1013e 0x194033803f0aea) (w 0x16405f8431085a 0x12ac004816b0aca 0x1340b4401189c2 0x4b402c817f0156)) (q (w 0xda201fc16b0aca 0x2fc218842d013e 0x240b5856500b2 0xbc216839e809b) (w 0xfa036c16b0aca 0x24280806d0022 0x25417d40118a7e 0x13427585fd0542))) (q (q (w 0x10cc2168575013e 0x5ac2b28059005e 0x9e1a98026809b 0x11c431283f3047d) (w 0x13406f852f008e 0x15941e5853f0ada 0x77a038c05902d6 0x3ac1ca810f05aa)) (q (w 0x10b414881ff007e 0x37c2978047005e 0x12742198251035a 0x134013856b0022) (w 0x15941e5853f0ada 0x11c11f805902d6 0x53c2198151072e 0x15b402680df0a5e))))) (q (q (q (q (w 0x1640b585650a7e 0xbd41f54027805e 0x136c2bb83190af2 0x53c0a88397004e) (w 0x14bc1e5802f0866 0x14fc2b6804d01be 0x9e02c816b0aca 0xd4c01380710b59)) (q (w 0x159402c856d009a 0x15aa013c53f02d6 0x136420085770096 0x4424e8471043a) (w 0xaa412e82ab012e 0x10b4327805903fa 0x9c01f806500ce 0x382008c16b0aca))) (q (q (w 0x9740088575001a 0x18e40fe82ab0552 0x19403380270c9e 0x159402c842d007e) (w 0x9540e1400d82d6 0x68c10d81d9036e 0x9415582a90872 0x15b41b4848503c2)) (q (w 0x14242ba804d0c7a 0x49408e806d01b2 0x2fc218842d001a 0xf2c0b5856500b2) (w 0x26287853f0012 0x1a3a006c64f0bfd 0xce4012828d0346 0x7f415583730d36)))) (q (q (q (w 0x16fc1e982e1001a 0xe64303840f0a32 0xf241e285770af2 0x15ec09e80fb00ea) (w 0x10b4327809702fe 0x147c1698009005e 0x16406c811d01ba 0x36096816b0aca)) (q (w 0xf142bb83190af1 0x15ec07d80750792 0x14bc004809702fe 0x147c169853f01be) (w 0x16406c811d01ba 0x15b4096816b0aca 0x3ec03a400d801a 0x47c169809702fe))) (q (q (w 0x199c15b401180ca 0x64341841d0d16 0xfcc0bf842d0c9e 0x24008807f033e) (w 0x4b402c816b0aca 0x65c0ca801c804f 0x54c18b8185038e 0x10b40f382650522)) (q (w 0x2fc01784330862 0x15c42b7854700b2 0x9c195401d8012 0x10400e856d0032) (w 0xbc400785690a6a 0x36c03f852f033e 0x34008856b0aea 0x1640b585650012))))))) (q (q (q (w 0x147a007c53f025a 0x24008800f0d02 0x4b402c816b0aca 0x1fc01882f0801f) (w 0x5fc055851f003b 0x15940048011001e 0x3e096805902d6 0x9431e80ad06d1)) (q (w 0xafc03684850a12 0x4742bc80d705c6 0x10b40078111024a 0x159402c80bf0862) (w 0x15d4004857102d6 0x784129400f801a 0x141c26f8292804f 0x10b43278027022e))) (q (q (w 0x5ac2b2802f0862 0x15a41e485770ad6 0x3c1e2857905c6 0x342ba80090ae2) (w 0x1b435a86ae804f 0x13942fe85bf0532 0x10c4216836909d6 0x16405f802f0866)) (q (w 0x14ba01fc16b0aca 0x1a401f81e700aa 0x15e417180270ada 0x1642b5800f078a) (w 0x242b8816b0aca 0x7c00d0aea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(1,98967590600843),(2,15704604778),(4,127005270466619),(5,106115221594291),(6,132502828605499),(7,119858444886075),(8,9076834018294750421166),(12,133605763907758),(14,1107986675282550941),(17,85837127663781805736271891),(18,1013422079767593088),(22,132506252378321),(23,5973205051),(25,11677712446),(30,16175079644),(34,14564327625),(36,240188780772721979183889514525),(40,161632974340135),(41,1378164161628233746),(42,1139516820476510353),(43,1368202),(44,11811676219),(45,133053390684339),(46,1859722),(47,14905419600110310195234),(48,1482890),(49,9298280541963685331113),(52,1135039062526664878),(59,2535541388330389482724588045860896),(62,111227706128470859347492968),(64,12416573609),(65,75264709168105197135134887),(68,131957033476281),(70,2535600817311215543840439949131810),(72,129204428857517),(76,16980582643),(78,2072819),(80,4103505916690493054526937070523963172245274690),(81,18112759891526742782501747786997104674),(83,9187577558970179903655),(90,129204428857483),(97,2048249),(116,130307833077937),(119,16242262243),(127,9298249016216605442267),(137,96718788228419618550841369),(145,105564592398395),(148,5111783788617615370635496721350828),(157,9298244509318174744777),(164,309514329630138468605683433504),(166,11812593707),(170,2535600816102142132265419658395682),(171,136904768684216),(172,517497626106237220104333410336),(175,309521584070553927758970847288),(183,121510599196872),(185,517286693199637728055689100903967705489437),(189,1040437629479690415),(190,13577366650333239574576),(196,2535600816705830098665558319235104),(197,16510288010),(198,1139543212648267957),(204,1121531561642565800),(207,9076888057641853943974),(208,132506990485703),(210,1135045111116079305),(211,299610809426589934044477620249),(212,36574286196931022201487422),(215,41377110001486067257503549450413891616),(217,9224462028925577101517),(218,15772287181),(220,4611978784841981575200),(221,9224462037171981476057),(222,15436832907),(226,13355938164155175641165),(228,1013428677374443677),(229,119311240405195),(230,1187935),(231,1126029114627170474),(232,2596420804488211714854709530722333),(234,1013422628717961364),(235,16980582495),(247,16175120586),(249,1139547611231781052),(250,1777865),(254,68009899714159784504950952),(258,1121530463204991160),(259,2028463815567242959403672777801746),(260,76473745663681217957617864),(262,9224462028925577101514),(263,16711909471),(267,14631510227),(268,123616834470152191827386402),(269,1622155),(282,16644833369),(283,1794215),(290,2596448045819939104729267943637040),(292,9224480055968940105941),(299,139104932921525),(300,1117016417411735764),(301,14630510679),(303,112132592644706963880214608),(304,287236849790274271574143680582),(308,316945898985377406598273957920),(317,1433738),(318,1835103),(319,1794134),(321,139103322218696),(324,139103053611165),(327,37782990570027480871469088),(333,13651113095330943262802),(344,1139544861244612796),(345,51686190902421527294574624),(346,1139547611231699122),(347,15705358563),(348,2023651),(349,76171477306278366437572808),(350,2454431560583041301546289728946210),(351,74962256289213460692205624),(352,316947410622438425180156444710),(353,13724918087124272185396),(355,15237587124467178127422),(358,108203325476538536287526950),(360,1080994218401956017),(361,106115221594269),(367,74962477695182193261084838),(372,62480206769714182103696266515259326489),(373,134703127920821),(376,135252279607434),(377,13282196226605859799080),(379,128657491886284),(380,13651113095330943262770),(383,11806479192865622065184),(384,14020088512500852293692),(387,9298276032309361516649),(394,136904298856652),(398,1062978720112394410),(399,911162559004888583535338512432),(400,11677876330),(407,864790096045736000),(409,36574286196931022469922886),(410,9298244509318241452204),(413,14020088508102268911676),(417,136905573990593),(424,3394610785512998977599),(426,9335178534809304006837),(427,15436742856),(429,309517654397557380915957006361),(430,15100256345),(433,9335151509361906786461),(437,309520072064607570598071566368),(439,1138759),(456,9224493568418230583477),(467,9187573042176412975271),(468,13724936101522781667380),(469,13724936103172250435636),(479,309521584070648513799190675530),(488,560805447551327495981420038560181316354080),(538,1945625415150977086),(552,14315123789751604543522),(553,15089887040847405711394),(555,3023169),(556,3547451),(557,1860057022230937662),(559,3416349),(561,16510705883),(562,2515288693821595256373964144181282),(564,1139547611231617208),(565,3186983),(566,3350835),(567,3383611),(568,2048231),(570,15436169318),(576,3547457),(578,16644841677),(582,14942313105852063088706),(583,15052993570294320398402),(584,15101288664),(585,3383639),(590,3383643),(596,16241475698),(604,16107257968),(605,16644128888),(607,3383655),(609,3449191),(613,3383659),(614,3416427),(616,3481963),(621,16510771419),(622,76473782579687914410311897),(627,2596448044913134032524009166798896),(628,11745411211),(631,3383667),(632,135797739929686),(642,14056963983500848717912),(643,15101231313),(655,98967724851368),(656,316945898985377406598542393376),(658,1715941834155081790),(659,1891582219622531134),(660,1909596618132013118),(661,106389641527148872540094481),(677,12886032448),(679,98967590600790),(681,1117027414004408500),(688,16912564348),(719,128655344132262),(724,8929260079443331440723),(735,3449209),(739,96718234961208694821617681),(741,13872496542763753201752),(744,316945899096188489724986900512),(753,132506990485680),(755,132506722082992),(756,309521583996834513706558095408),(757,1139548161054187691),(760,1121528814205984944),(761,1108013067185963183),(763,16175079640),(764,1130582),(765,96718788228420168709439520),(766,3514721),(773,132506252443864),(776,29232809524273668527150511229310910775569477500960),(778,76171514222288910778302665),(781,3416445),(785,123314123368387317909225538),(786,16980558043),(789,316947713149072761414828572734),(791,76473745677192017242423480),(792,1121524407836917846),(794,15503581354),(795,114362632495243),(796,1425546),(797,132505715417264),(798,3481969),(801,14630862943),(802,136905506881717),(804,3416435),(806,1884362),(807,123709353738368),(810,1053944579131490442),(811,37782437037097581654917152),(813,16242229475),(814,135805458464907),(815,9335178533710799323306),(816,11745411115),(817,11744403495),(819,16980558059),(821,11745411121),(826,9150670557827942711496),(827,134705275699413),(828,136904298930380),(830,129204361674891),(833,15101296841),(835,14631157855),(842,316945899096188491924547026976),(844,9335178535359059828909),(850,8892375597952793968813),(853,1704075),(856,547208187049086346701912391712),(857,126455716888743),(858,139101174431901),(859,1873567821113049150),(862,106393183441624262893076512),(863,16712098027),(866,111228886720091576758796392),(870,16175079626),(873,108203325476542386793103430),(875,1990891),(880,14020628948305098539068),(886,547208187049086346701375520800),(887,15101239504),(888,132506990280809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1796059,get4 s1796059 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1796059 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15940888125057d 0x67a013c00902d6 0x95c1f583ad0d66 0xb841718579078a) (w 0x14ac258863d06d2 0x9c35a853f008e 0x1a402a852f03ce 0x10cc218842d0ada)) (q (w 0x4b402c80bf005e 0x242b8816b0aca 0x832013c00d0aea 0x1a0c15381cb0032) (w 0x6613b83f70552 0x4428f801d02d1 0x5fc00c80ab078a 0x2ac01a8168803b))) (q (q (w 0xe642828300807f 0xf24154857704ba 0xfc032801103fa 0x642bd801d0af2) (w 0x15c40bf813d0156 0x17a419040118aea 0x14fc2bd814f02be 0x1a0c12e827904ee)) (q (w 0x4942428579004a 0x9c32780110222 0x10b40068575001e 0x4b402c80bf005e) (w 0x242b8816b0aca 0x3600a818a8013 0x1aaa007c27b0011 0x4041f5401183c2)))) (q (q (q (w 0x46008800e8033 0x43a00ec0eb021d 0x9607583b1014e 0xd22013c09304f5) (w 0x10dc013831b039e 0x4342cf403f8572 0x5fc0ae803f0083 0x19c1a98009025a)) (q (w 0x10432e854a807f 0x4b401f80418572 0x9ea01fc00902d6 0x11e06480cf0006) (w 0x10402c8009007e 0xfe004816b025a 0xbc218842d0489 0x1060088059017e))) (q (q (w 0x33c064800308e9 0xfe084803e8097 0xbc218842d09cd 0x1360088059017e) (w 0x12e2c1811f0095 0x47c09280030975 0x152a02ac0850192 0x54326406982d6)) (q (w 0x29431a8069002b 0x214090832f0012 0x1542c3816b00b2 0x156004805902d6) (w 0x1932034c1bf0c99 0x36162803f001a 0xbc4036c0130c69 0x342c1807180e6))))) (q (q (q (q (w 0x15401f800902d6 0xfc01c818a801b 0xfc0c5407580aa 0xbac1f5407980aa) (w 0xc0c0bd817e80ff 0x1e4064800300fe 0x15401f8059019e 0x1fe0048353001a)) (q (w 0x6640bf81ab0031 0x15401f800300fe 0x2400680cf0192 0xada00cc07900b2) (w 0x16bc1ca839307f6 0x9ac1a881ff0406 0x40407d815d0b62 0xb4c0bf854502f6))) (q (q (w 0x168c02a803f005e 0x64001859b00ea 0x3406780790192 0xa006c0590012) (w 0x2e06780c90016 0x5ac2a584e90011 0xab41ca85848033 0x8bc16581ff06fa)) (q (w 0xda42708493097e 0x160c02082e3072e 0x6403580730216 0x10cc218842d0afe) (w 0x16405f816b005e 0x3401f80110012 0x64c10d80568033 0x10cc27084930462)))) (q (q (q (w 0x88c0144041805e 0x1ad40ae84270206 0xf341cb808d060e 0x162c19182ef05da) (w 0x16a2014c2e30aaa 0x156312843907e6 0x80418e81c10b41 0xc8c0be81550b4e)) (q (w 0x15e17185550b16 0xf3402b8055060d 0x103a02ac0f105c6 0xc1c2d0815504ce) (w 0x150c09e815d0072 0x125430d82d302fe 0x3c40148055045e 0x11d42c58555008e))) (q (q (w 0x1041b4836705c6 0xbc2198431085a 0xf3401f8011017e 0x2cc0398019001a) (w 0x42c083800900b2 0x12fc1b782cc8053 0x164c171836909c2 0x1ac03980290bf2)) (q (w 0x4405f8431085a 0x4602c8009001a 0xa62cc83990b39 0x44400484e90315) (w 0xfc008800d009a 0x43c0058018805f 0xfc0b580590096 0xb8c00484750022)))))) (q (q (q (q (q (w 0x3ba005c00d005e 0xc33e811f003a 0x4400582df00ba 0xf3400c80c9019e) (w 0x1641a9803f001a 0x35425c400b8012 0xdc40ed400d80da 0x48c05e401185b2)) (q (w 0x1cc02c800b001a 0x5400740098012 0xc02e40098012 0xf2c03982de8007) (w 0xb41a083768017 0xb7a006c6790482 0x1494180400f810e 0x5c00840198876))) (q (q (w 0x1cc31a80bb0caa 0x108a008c0ef086e 0x5e1fb869907ee 0xdca00ec3f50cbd) (w 0xb61f484270546 0xbe004843d0a51 0x14c161846d09f9 0x41405b403f81e6)) (q (w 0x11e136848c8083 0xda41b281e30145 0x78c050829e8097 0x13611d823d091e) (w 0x3e41d4821909f9 0x5d41ec83d50476 0xbfc14b833a80a7 0x5f42898477028a)))) (q (q (q (w 0x3442a7405589c2 0x9bc02340578196 0x17cc039800e808f 0x8ec1cd83d2801f) (w 0x84410340598096 0x144165405d8496 0xc3a028c2e30da6 0x98c14f406d89a2)) (q (w 0x1e617a820480eb 0xcd203fc1f706ed 0x165c31885f10152 0x1b40174085858a) (w 0x153a017c34b064a 0xb62036c0d3019a 0x164c31880850166 0x19d40d081dc810b))) (q (q (w 0x8cc12e860a810f 0x1024014818906d6 0x4c2fc408d8b32 0xc2c12840938172) (w 0x9d40d940958822 0x79c03a4097831e 0x59c2a74075887a 0xd542a7409f82ca)) (q (w 0xeaa04fc3f3013e 0x11ac22840a18426 0x29619f854e8147 0x27e06580d1013d) (w 0x164a054c259054d 0x53409b40ad858e 0x109c1fa80e88167 0xdda05bc2a90846))))) (q (q (q (q (w 0x20405240bd8d7a 0x29610f86a48103 0x17c403c812907de 0x13c42c985970c62) (w 0x12043084079879a 0x67417940d1886a 0xc5206ac2cb059e 0x83c14082850a0e)) (q (w 0xaac142867881af 0x2841c440d98552 0xee401540a1870a 0x9040ea81d3084e) (w 0xa1c06c82a70cf2 0xae09e81430a82 0x14e206dc08b0371 0x242c68263034e))) (q (q (w 0x15f40a2858f04fa 0x16742cd83c909b6 0x8d4027818881bb 0x16642cd858f0a72) (w 0x16740a2800901ba 0x46c29c40dd8afa 0x3762cd80dd01bf 0x127430d8095026d)) (q (w 0x2423b847908de 0x484093854e812b 0x38e1e2839081c3 0x2f2074c6bf01b9) (w 0x11fc1ad85fd0646 0x3840ba8539019a 0x113413e80090222 0x15f42ce81450b1e)))) (q (q (q (w 0x8cc32240bd81ba 0x33406980770a9e 0x1de2be8009017e 0xec408582170729) (w 0x2e4047854f074e 0x1dc05d806301a7 0x3a415b80bd0316 0x136c2c68263035e)) (q (w 0x167413e858f078a 0x18e2b4857d01ba 0x14e203bc009026d 0x163c031804f809e) (w 0xcec36b859480c7 0x153a05ec4790c36 0x62c03780b9011e 0x44405f80250176))) (q (q (w 0x2405e817505fe 0x165c2be8145089a 0x136c2c6826300c6 0x16742c780dd078a) (w 0x962c7804f0ad2 0x18e22686e101a1 0x3540ce80470991 0xabc1a782c10596)) (q (w 0x1cc0df81ee808f 0x334070818b0cfa 0x62a047c0dd078a 0x24407080b5816a) (w 0x23e06e83c5011e 0xf142c980850c69 0x2fc2fd8477058e 0x163c226827d0012))))))) (q (q (q (q (q (q (w 0x3742be859d028a 0x94077859506a6 0x30c00880ac810b 0x24088817508ee) (w 0x5142c7844d04fa 0x9406e857d0b3a 0x11a048c08f0b2a 0x130c0ba806300f6)) (q (w 0x116c29384770a26 0x1e4035834f051e 0x165404280910176 0x16442c48353011e) (w 0x163c226827d0012 0xf342be859d028a 0x942cc80dd078a 0x100406140478ad2))) (q (q (w 0x32c00d801e80c7 0xa7c298854103c2 0x186c2fe807502e6 0x11e423f846f093a) (w 0x444070817508ee 0x514226827d0012 0x942cc80dd0afa 0x6e2ce858f04c6)) (q (w 0x7840ed81bf0315 0x16341e2857d0292 0x16742c780dd00c6 0x103c1a68524803f) (w 0x29c03983970b26 0x6c00f80bf0176 0x24031858d04c6 0x5142c7844d04fa)))) (q (q (q (w 0x15a406e857d0b3a 0x17ca00dc0470b2e 0x116c02a401f85c2 0x163c226827d0012) (w 0x6c2ca834b0afa 0x15602385970b3a 0xba031c0730175 0x1cc0458593055e)) (q (w 0x15405f80bb0172 0x11c2cb801b0b2a 0x167413e857d0ad2 0x13c2bf80250b32) (w 0xba200dc58f0afe 0x166c29c823502b2 0x113422d850108ee 0x42012c27d0b1e))) (q (q (w 0xd3c2c9843907e6 0x199c012802f8b2a 0x72023c57d0012 0x9e15c801d804e) (w 0x9c2ca834f0049 0x2402383cb0b26 0x165c00d857f0afa 0x99400b858c804b)) (q (w 0x11fc2fe829f04ba 0xd8c2a0814302ea 0xddc2f183e303c2 0x384036808106ea) (w 0x15f400481110242 0x1242a04017889a 0xfb412e82890466 0x95c1dc818d05fa))))) (q (q (q (q (w 0xf142be80bf00da 0x97409e8426804f 0xd3c11986950a42 0xee4318836d07da) (w 0x2405f806d04ae 0x16541e28597089a 0x1ac05d40478afa 0xabc29384c30596)) (q (w 0x95c07182e10b32 0xd3c15b857d0012 0x1262ca80630b26 0x92431d82090415) (w 0xf141d68469071e 0xb2c19f86f080ab 0x1ac03784c30a9e 0x16640cf82af0a4e))) (q (q (w 0x15f4004804900aa 0x18c2c9834f056e 0x2d2024c595078a 0xf142c7827d004e) (w 0xfac052854e804f 0xb2c170825702ae 0x166415785270986 0x164c1f9806b00de)) (q (w 0x11c03180490176 0x5c0138595005e 0x242cb8025078a 0x163c226827d0afa) (w 0x5e200bc01b0afe 0x113423b850100a6 0x4fc229804c804b 0x5d41ec80c50182)))) (q (q (q (w 0x12ac270850102f2 0xd34171845b08ee 0xc2433383cb0b26 0x242a685910b12) (w 0x163c226827d0afa 0x9e088859b0812 0x24023c0bf04d1 0x163c226827d0afa)) (q (w 0x28c02840498222 0xabc06280c1027e 0x94261817902ea 0xb8c22d852708ee) (w 0x242a685910b26 0xd2c2be859b089a 0x940248062804b 0x44401385950696))) (q (q (w 0x10242c7827d0afe 0x9e2b480170036 0xc7c0f1811908c9 0xf440a0813f02f2) (w 0x116c290847709c2 0x15342c8844d0012 0x24a024c3090afa 0xd34024804d817e)) (q (w 0xfd421c83cb0b26 0x15a4204858f04fa 0x1ac404f40498b36 0x12c29885990476) (w 0x15040f281e700b2 0x2fc0e8852107a2 0x13842a685910b12 0xd2c004845b0a02)))))) (q (q (q (q (q (w 0xe5c0d44051889a 0xc8c02584210476 0xf4418f813d03ca 0x116c27082e30a42) (w 0x53403b404b889a 0x10d422c856902da 0x15f4004827d0696 0x1662029c58f089a)) (q (w 0x12c0f283f300b2 0x144029852107a2 0x46408a84e10a02 0x164c01282e308b6) (w 0x242a685910b12 0x10242c7844d04fa 0xd2c2be859b0ad2 0x108414582d0804b))) (q (q (w 0x14842a0813d0846 0xe3405f800903a2 0x43c00780ef07e6 0xd4c226857d00c6) (w 0xf2c03985950696 0x9c0248595004a 0x6c2c7827d0afe 0x199a007c569002e)) (q (w 0x17ac0204025878a 0x1092013c3ad056a 0xc3c19183610dda 0x4f427e80a10266) (w 0x5e40ba81130432 0x1adc23b84cd0c92 0x9c2cc82af08b6 0xf34204854d0b22)))) (q (q (q (w 0x44407080470a72 0x15f4004844d0696 0xb240038000804f 0xc441af81b10596) (w 0x2840738133061e 0x31410c805f09fa 0x130c0bc81750226 0x149c23b84cd0c92)) (q (w 0x1634157845b0d6e 0x9c1f983f70b32 0x16442c48593056e 0x102422680090a9a) (w 0x16541a5857d079a 0x38404d85390222 0x18f400f83688003 0x7cc23e81e701de))) (q (q (w 0x2bc05581790a62 0x15f400480bf00ae 0x16541a583c5089a 0x38400080730176) (w 0xfb2000c1110242 0x95c1dc83030356 0x78c3114007878a 0x8cc22985d10d2a)) (q (w 0xe14315815701ca 0xb8417282e70136 0x20c165854f072e 0x16240cf806b00de) (w 0xf141a9854d0b22 0x130c35b86490b32 0x15f400485930a4e 0x7c0328006803f))))) (q (q (q (q (w 0x164c04c8599055e 0xd2c1a9858f04fa 0x942ca800100e2 0x15a400b800f078a) (w 0x15fc2c7844d04fa 0x15fc2c7804f0036 0x1b5c06f808c8003 0x15f40a280010012)) (q (w 0x6a2003c59d0afe 0x1664014801906ba 0x1c2cb834d0dae 0x16740a280010012) (w 0x1e2c9857f0afa 0xd3c007c04d051d 0x16742c980070b2a 0x1e2cd857f0afa))) (q (q (w 0x5e039867d0bf1 0x6617f80bf00c5 0x4ec0f886370ca9 0x1cc000834b0b2e) (w 0x36c31a401b8b2a 0x116a00fc57f0afa 0x6423b80170036 0x16742208009000e)) (q (w 0x2003c57f0afa 0x186c180825d007a 0x15fc2be814508f2 0x9e36b85990b36) (w 0x9c01ec0df02e9 0x15f40a284410012 0x172a013c59b0afe 0x186c2df830106ba)))) (q (q (q (w 0x165c01e847908f6 0x1b5c2cc8029004e 0x51422080010012 0x166c2bf857d0b3a) (w 0x69415d40278b26 0x1061e4843903e2 0x174164819b07a5 0x3940e2832d057a)) (q (w 0xc0420682110042 0x186c2df829b05f2 0x11ec25f84cb09de 0xabc217847708f2) (w 0x1042cc8029007a 0x242a685910b12 0x16740a284410002 0x1c2cd857f0afa))) (q (q (w 0x8601385950b26 0x2e431e80bf063d 0x195c0ba808b08fa 0x110400485390236) (w 0x10bc2bf857d028a 0xf61e484da8053 0x842cb83250051 0x16742c980270b2a)) (q (w 0x862b480070b36 0x14e431a811b0565 0x1c010857f0afa 0x1e2cd859d0ad2) (w 0x5cc30a81c90a81 0x7c40da858d0cf2 0x11bc24e861b08c6 0x2417f847708f2)))))))) (q (q (q (q (q (q (w 0x862cc859d0882 0x7c41bb83130d99 0x1b5c01080bf0872 0x15fc0008007078a) (w 0xd3400740218afa 0x3c00b8592801f 0x15f42ce80210b2e 0x1a4321400f8afe)) (q (w 0xf1400784390802 0x19ac00f400f800e 0x15a42ce800f00e6 0x5e1928596801f) (w 0x165c29880c702f9 0x78433c81f703f2 0x9ac2a080d9054e 0x11f404a863d04ba))) (q (q (w 0x34a00fc1450882 0xadc05d818b00de 0x5d400c80bf0222 0x10e4203801f05fe) (w 0x51422080010012 0xf142bf857d0b3a 0x16340078595000e 0x24163401f8ad2)) (q (w 0xc9403e80ba8043 0x6c2f982e10c62 0x8431e859300e6 0x11042be847708fa) (w 0x1c1e2857f0b3a 0x6e00780ef0b2a 0xe5c2f380170819 0xb840ab83eb0cf2)))) (q (q (q (w 0x149c28984c30596 0xabc1a7802100d6 0x2fc08885930176 0x6c17f81750032) (w 0x242b4803d0b32 0x16740a284410002 0x1c1e2857f0afa 0x5e00f800f0b2a)) (q (w 0xec2078215007d 0x117c30d81350046 0x2423b847908de 0x4c0c5401984d6) (w 0x5d405f81110172 0xdec2a0801905fe 0x163420380d70a72 0x51422080010012))) (q (q (w 0xf342bf857d0b3a 0xf1400b8439001e 0x1e2b4827f000e 0x5e2007c1f1010d) (w 0x5e223800901be 0xae41a6801d0b2d 0x5a00cc3cb0b26 0x116c00bc477009a)) (q (w 0x15fc22380090032 0xfd421c857d0b36 0xbc2cb4019800e 0x2b422d83cb0696) (w 0x5c2ca857d0012 0x15f42cd857f088e 0x5e2b480070032 0xac09b808b0c69))))) (q (q (q (q (w 0x15fc00480210b26 0x942ca857d08de 0x15a40008007002e 0x153c19f83748033) (w 0xb2c170825700da 0x1cc0378593055e 0x198409b401b80d6 0x2742cc801b0056)) (q (w 0x12fc237857f0012 0x1c01285950afa 0x112c2cb85690002 0x5c2bf80190852) (w 0xf1433380068033 0x164c31885f28037 0x761e2834b069e 0x2fc21a84590165))) (q (q (w 0x15fc004802b02ee 0x3bc00e857d0002 0x6c2ca8007013a 0x6e00b801908ee) (w 0x90c0fb86370315 0xf14088862f0cf2 0x182a00ec0010b2e 0x1fa006c0e1001a)) (q (w 0x343178679067a 0x2400e8171017e 0x42be857f0056 0x6423b83c50b2e) (w 0xb2006c007002e 0x105c20a841b05fa 0x112c2cb800d0506 0x42bf84390036)))) (q (q (q (w 0x15a400b83c5000e 0x199c008800e801b 0x3a008c09d0872 0x3e00080110796) (w 0x12fc09b86630595 0x240ba847708de 0x2a433b84268023 0x4f40a18541050e)) (q (w 0xb8c1578010802f 0x4dc04586350b26 0x5c0ba847708de 0xfd42ca85390236) (w 0x42bf857d0012 0x16642cd842f0856 0x340078597013a 0xdfc0084019800e))) (q (q (w 0x11bc2df813507aa 0x46c0ba847708f6 0x15f40048539002e 0x10bc21580010afe) (w 0x164c171809d0b32 0x165c00c84390796 0x166c003800d001e 0x7d41ab400f8ad2)) (q (w 0x105c05b80928023 0x3c21c84190826 0xbda00bc001000e 0x6619b833d03e2) (w 0x31c2e38457063d 0x14c200dc42f0856 0x642cb801b039a 0xc8c00b83cb0b26)))))) (q (q (q (q (q (w 0x3429c811b001e 0x166c2bf8001000e 0x16fc17440178ad2 0xc3426984cf0902) (w 0x8cc0ed81ad0a72 0x165415781f10c16 0x15fc2be8009066e 0x3c191859b085e)) (q (w 0x2742cc800104ee 0x3421c83cb0b26 0x6003801707ee 0x5dc0a180350a81) (w 0x13418f84ed0902 0xf2c2c980010b2e 0x15fc2be80090872 0x166c006842f0856))) (q (q (w 0x5c1fb800f0646 0x1a000c569000e 0x6000800d03ae 0x14e401880430a81) (w 0x6000857f0bf2 0x1e15586ef048d 0x1a006c03900c1 0x5fa003c2ab008a)) (q (w 0x2c001817b023e 0xe03180c9019e 0x9f2005c0370c71 0x8a4130400f8922) (w 0x190a00bc42f044e 0x6e01e8019802a 0x14240ed863d0d89 0x8cc1df85cb035a)))) (q (q (q (w 0xb8c192842f0856 0xc9412f829a803b 0xac200fc42f0856 0x137403380b10aa6) (w 0xd12010c27707ee 0x9dc26e80210376 0x3c1fb827d012e 0x3e1fb80c30036)) (q (w 0x11d425483990039 0x158425c84bb000a 0x784115801e803b 0xabc15280170666) (w 0x12a400e839905c6 0x17e425d800508ea 0x6f413e85610972 0x6c32d800f01fe))) (q (q (w 0xabc00b8504803b 0xe64192840b05c6 0x12ec00284750952 0x10ac2b084b90bf2) (w 0x196c00780ff0072 0x1600e825d0036 0x12007c2550c99 0x3c21c4017841e)) (q (w 0x6400283c5002e 0x7c400885f6800b 0x9f2002c00504fa 0x90c0b74007800e) (w 0x9f415582a9000e 0x3e2388004800f 0x8dc087808905b1 0x7c41e5800d00b6))))) (q (q (q (w 0x10040778405000a 0x9f4153827d000e 0x3600283cb0872 0x7b400682730321) (w 0x3613e800703d2 0x1400986350d0d 0x3412d85f9001a 0x1a1a008c03d001b)) (q (w 0x410780038006 0x1c13e83ff03e2 0x14008825b001a 0x8841a18002802f) (w 0xa8c0f880010a0e 0x96c00783ff002e 0x14003800d0022 0x158a000c03304fa))) (q (w 0x52001c0090016 0x1613d80130c6a 0x1400040038006 0x6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h71 h79 h80 h91 h95 h97 h103 h111 h114 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s1796059 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2065,(R u127 Z3164 127),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z998 82),Z2368,Z3619,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z2693,Z3858,(R u82 Z1332 82)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z2922,Z4070,(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z2160 98),(R Z3225 u128 128),(R u1 Z426 1)⟩,⟨(R u18 Z1089 18),Z2460,Z3737,(R u18 Z1089 18)⟩,⟨(R u91 Z1424 91),(R Z2752 u119 119),Z3880,(R u91 Z1424 91)⟩,⟨(R u98 Z1826 98),Z2972,Z4127,(R u98 Z1826 98)⟩⟩,⟨⟨Z788,Z2261,(R u63 Z3268 63),Z788⟩,⟨Z1197,(R u34 (R u18 Z2560 18) 34),Z3786,Z1197⟩,⟨Z1502,Z2795,(R Z3950 u107 107),Z1502⟩,⟨Z1898,(R u127 Z3045 127),Z1898,Z1898⟩⟩,⟨⟨(R u82 Z903 82),Z2331,Z3458,(R u82 Z903 82)⟩,⟨Z1231,Z2647,Z3826,Z1231⟩,⟨Z1541,Z2875,Z4016,Z1541⟩,⟨Z2011,Z3111,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z146,Z2096,Z3177,Z146⟩,⟨(R u82 Z1011 82),Z2374,Z3635,(R u82 Z1011 82)⟩,⟨(R u91 (R u75 Z1377 75) 91),Z2700,Z3862,(R u91 (R u75 Z1377 75) 91)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),(R Z4081 u107 107),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z2175,(R u63 Z3234 63),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u82 Z1109 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3756,(R u82 Z1109 82)⟩,⟨Z1433,Z2757,Z3884,Z1433⟩,⟨(R u98 Z1837 98),Z2990,Z4155,(R u98 Z1837 98)⟩⟩,⟨⟨Z793,Z2276,(R u63 Z3272 63),Z793⟩,⟨Z1210,(R Z2615 u59 59),Z3799,Z1210⟩,⟨Z1507,(R Z2805 u114 114),(R Z3982 u23 23),Z1507⟩,⟨(R u34 Z1922 34),(R u127 (R u91 Z3057 91) 127),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2337,Z3496,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R Z1259 u27 27),Z2655,Z3830,(R Z1259 u27 27)⟩,⟨Z1551,Z2884,(R (R Z4023 u23 23) u107 107),Z1551⟩,⟨(R u103 Z2039 103),(R Z3118 u128 128),(R u103 Z2039 103),(R u103 Z2039 103)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R u34 Z2122 34),(R Z3201 u61 61),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1053,(R u63 Z2388 63),Z3697,Z1053⟩,⟨Z1394,(R Z2726 u61 61),Z3868,Z1394⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2960,(R Z4116 u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R (R Z2195 u11 11) u59 59),(R u63 Z3245 63),(R u79 (R u77 Z646 77) 79)⟩,⟨(R u82 Z1120 82),Z2511,Z3761,(R u82 Z1120 82)⟩,⟨Z1449,Z2768,(R Z3907 u107 107),Z1449⟩,⟨Z1872,Z2995,Z4167,Z1872⟩⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R Z2300 u13 13) u61 61),Z3325,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1214,Z2624,Z3806,Z1214⟩,⟨Z1516,(R (R Z2829 u23 23) u39 39),Z3998,Z1516⟩,⟨(R u98 Z1942 98),Z3091,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u91 Z952 91),Z2345,Z3591,(R u91 Z952 91)⟩,⟨Z1288,Z2670,Z3835,Z1288⟩,⟨Z1627,Z2904,(R Z4028 u23 23),Z1627⟩,⟨(R u103 Z2045 103),(R Z3123 u128 128),(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩⟩,⟨⟨⟨Z261,(R u98 Z2148 98),Z3212,Z261⟩,⟨Z1074,Z2456,Z3722,Z1074⟩,⟨Z1412,(R Z2747 u119 119),Z3876,Z1412⟩,⟨(R (R (R Z1796 u67 67) u97 97) u107 107),Z2966,(R Z4121 u107 107),(R (R (R Z1796 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),Z2233,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u79 (R u77 Z659 77) 79)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2538 u97 97) u114 114),Z3765,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1472 u13 13) u61 61),Z2782,(R (R Z3929 u76 76) u107 107),(R (R Z1472 u13 13) u61 61)⟩,⟨Z1886,Z3004,Z1886,Z1886⟩⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R u77 Z2320 77),Z3339,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,(R Z2642 u119 119),Z3818,Z1223⟩,⟨Z1536,Z2865,Z4008,Z1536⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z3096 u59 59),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩⟩,⟨⟨(R u18 Z972 18),Z2359,Z3615,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),Z2680,Z3847,(R u18 Z1306 18)⟩,⟨Z1631,(R (R Z2910 u119 119) u128 128),(R Z4032 u23 23),Z1631⟩,⟨Z2052,(R u127 Z3154 127),Z2052,Z2052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2076,(R u127 Z3165 127),(R u65 Z29 65)⟩,⟨(R u82 Z1000 82),Z2369,Z3620,(R u82 Z1000 82)⟩,⟨Z1337,(R Z2696 u114 114),Z3859,Z1337⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z4073,(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z460,(R u98 Z2161 98),(R Z3226 u128 128),Z460⟩,⟨(R u18 Z1094 18),Z2472,Z3738,(R u18 Z1094 18)⟩,⟨(R u91 Z1425 91),Z2753,Z3881,(R u91 Z1425 91)⟩,⟨(R u98 Z1827 98),Z2977,Z4131,(R u98 Z1827 98)⟩⟩,⟨⟨Z789,Z2266,(R u63 Z3269 63),Z789⟩,⟨Z1198,(R u34 (R u18 Z2561 18) 34),Z3787,Z1198⟩,⟨Z1503,(R Z2800 u114 114),Z3955,Z1503⟩,⟨(R Z1903 u97 97),(R u127 Z3049 127),(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩,⟨⟨(R u82 Z906 82),Z2332,Z3488,(R u82 Z906 82)⟩,⟨Z1235,Z2652,Z3827,Z1235⟩,⟨Z1542,Z2880,(R Z4018 u23 23),Z1542⟩,⟨Z2025,Z3112,Z2025,Z2025⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z2112 u73 73) u97 97) u107 107),(R Z3198 u61 61),Z159⟩,⟨Z1023,Z2375,Z3637,Z1023⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2710,Z3863,(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u98 Z1735 98),Z2945,Z4091,(R u98 Z1735 98)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z2181,(R u63 Z3235 63),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u82 Z1113 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3758,(R u82 Z1113 82)⟩,⟨Z1438,Z2761,Z3885,Z1438⟩,⟨(R u98 Z1839 98),Z2991,Z4157,(R u98 Z1839 98)⟩⟩,⟨⟨Z794,Z2277,(R u63 Z3273 63),Z794⟩,⟨Z1211,(R Z2616 u59 59),Z3801,Z1211⟩,⟨Z1508,(R u63 Z2808 63),Z3988,Z1508⟩,⟨(R u98 Z1932 98),(R u127 (R u91 Z3062 91) 127),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z917,Z2339,Z3498,Z917⟩,⟨(R u91 Z1265 91),Z2656,Z3831,(R u91 Z1265 91)⟩,⟨(R u63 Z1557 63),Z2897,(R Z4024 u23 23),(R u63 Z1557 63)⟩,⟨(R u103 Z2040 103),(R Z3119 u128 128),(R u103 Z2040 103),(R u103 Z2040 103)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),(R u34 Z2125 34),Z3208,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1065,(R u63 Z2394 63),Z3716,Z1065⟩,⟨Z1406,Z2734,Z3873,Z1406⟩,⟨Z1746,Z2961,(R Z4118 u107 107),Z1746⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),Z2223,(R u63 Z3246 63),(R u79 (R u77 Z647 77) 79)⟩,⟨Z1156,Z2512,Z3762,Z1156⟩,⟨Z1452,Z2776,(R Z3921 u76 76),Z1452⟩,⟨(R u103 Z1880 103),Z2997,(R u103 Z1880 103),(R u103 Z1880 103)⟩⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R (R Z2302 u13 13) u61 61),Z3328,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1215,Z2628,Z3809,Z1215⟩,⟨Z1527,Z2859,Z4000,Z1527⟩,⟨(R u98 Z1943 98),(R Z3092 u59 59),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u91 Z961 91),Z2356,Z3596,(R u91 Z961 91)⟩,⟨(R u18 Z1297 18),Z2673,Z3837,(R u18 Z1297 18)⟩,⟨Z1628,(R (R Z2906 u119 119) u128 128),(R Z4029 u23 23),Z1628⟩,⟨(R u103 Z2046 103),(R u127 Z3151 127),(R u103 Z2046 103),(R u103 Z2046 103)⟩⟩⟩,⟨⟨⟨Z287,(R u98 Z2151 98),Z3213,Z287⟩,⟨Z1076,Z2457,Z3724,Z1076⟩,⟨Z1413,(R Z2748 u119 119),Z3877,Z1413⟩,⟨(R u34 Z1801 34),Z2968,(R Z4122 u107 107),(R u34 Z1801 34)⟩⟩,⟨⟨(R Z694 u13 13),Z2235,(R u63 Z3265 63),(R Z694 u13 13)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2539 u97 97) u114 114),Z3767,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R Z1495 u95 95),Z2788,(R Z3931 u76 76),(R Z1495 u95 95)⟩,⟨(R u103 Z1892 103),(R Z3015 u114 114),(R u103 Z1892 103),(R u103 Z1892 103)⟩⟩,⟨⟨(R u82 (R u65 Z864 65) 82),(R Z2323 u111 111),Z3341,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1225,Z2644,Z3820,Z1225⟩,⟨Z1538,Z2869,Z4010,Z1538⟩,⟨(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3100,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119)⟩⟩,⟨⟨(R u18 Z981 18),Z2361,Z3616,(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),Z2682,Z3848,(R u82 Z1319 82)⟩,⟨Z1643,Z2912,(R Z4033 u23 23),Z1643⟩,⟨Z2054,(R u127 Z3161 127),Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z2077,(R u127 Z3166 127),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u82 Z1007 82),Z2370,Z3632,(R u82 Z1007 82)⟩,⟨(R u91 Z1369 91),(R Z2697 u114 114),Z3860,(R u91 Z1369 91)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z4076,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z471,(R u98 Z2163 98),(R Z3227 u128 128),Z471⟩,⟨(R u82 Z1103 82),(R (R Z2482 u111 111) u128 128),Z3739,(R u82 Z1103 82)⟩,⟨(R u91 Z1427 91),Z2755,Z3882,(R u91 Z1427 91)⟩,⟨(R u98 Z1828 98),Z2978,Z4139,(R u98 Z1828 98)⟩⟩,⟨⟨Z790,(R (R Z2271 u76 76) u107 107),(R u63 Z3270 63),Z790⟩,⟨Z1200,Z2594,Z3789,Z1200⟩,⟨Z1504,(R Z2802 u114 114),Z3959,Z1504⟩,⟨(R u34 Z1910 34),(R u127 (R u91 Z3051 91) 127),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u82 Z907 82),Z2333,Z3491,(R u82 Z907 82)⟩,⟨Z1242,Z2653,Z3828,Z1242⟩,⟨Z1545,Z2881,(R Z4019 u23 23),Z1545⟩,⟨Z2028,Z3113,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z2114 u73 73) u97 97) u107 107),(R Z3199 u61 61),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z1032,Z2380,Z3639,Z1032⟩,⟨(R u91 (R u75 Z1387 75) 91),(R Z2721 u61 61),Z3864,(R u91 (R u75 Z1387 75) 91)⟩,⟨(R u98 Z1736 98),Z2947,(R Z4114 u107 107),(R u98 Z1736 98)⟩⟩,⟨⟨(R Z588 u11 11),(R Z2191 u59 59),(R u63 Z3236 63),(R Z588 u11 11)⟩,⟨(R u82 Z1114 82),Z2488,Z3759,(R u82 Z1114 82)⟩,⟨Z1447,Z2762,Z3886,Z1447⟩,⟨Z1852,Z2992,Z4164,Z1852⟩⟩,⟨⟨Z795,(R Z2297 u61 61),(R u63 Z3274 63),Z795⟩,⟨Z1212,(R Z2619 u59 59),Z3803,Z1212⟩,⟨Z1509,(R u63 Z2811 63),(R Z3995 u107 107),Z1509⟩,⟨(R u98 Z1936 98),Z3071,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z2341,Z3561,(R (R Z938 u23 23) u27 27)⟩,⟨(R u91 Z1274 91),Z2664,Z3832,(R u91 Z1274 91)⟩,⟨Z1617,Z2898,(R Z4025 u23 23),Z1617⟩,⟨(R u103 Z2042 103),(R Z3120 u128 128),(R u103 Z2042 103),(R u103 Z2042 103)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R u34 Z2137 34),Z3209,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1070,Z2435,Z3718,Z1070⟩,⟨Z1407,Z2736,Z3874,Z1407⟩,⟨Z1754,Z2962,(R Z4119 u107 107),Z1754⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z2229,(R u63 (R (R Z3247 u59 59) u61 61) 63),(R u79 (R u77 Z648 77) 79)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2525,Z3763,(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R Z1470 u13 13) u61 61),Z2778,(R (R Z3922 u23 23) u76 76),(R (R Z1470 u13 13) u61 61)⟩,⟨(R u103 Z1881 103),Z2998,(R u103 Z1881 103),(R u103 Z1881 103)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z2310,Z3333,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,Z2636,Z3810,Z1217⟩,⟨Z1528,Z2860,Z4005,Z1528⟩,⟨(R u98 Z1944 98),(R Z3093 u59 59),(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩,⟨⟨(R Z966 u67 67),Z2357,Z3613,(R Z966 u67 67)⟩,⟨(R u18 Z1299 18),Z2678,Z3840,(R u18 Z1299 18)⟩,⟨Z1629,(R (R Z2907 u119 119) u128 128),(R Z4030 u23 23),Z1629⟩,⟨(R u103 Z2047 103),(R u127 Z3152 127),(R u103 Z2047 103),(R u103 Z2047 103)⟩⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u80 80),(R u98 Z2154 98),Z3222,(R (R Z401 u71 71) u80 80)⟩,⟨(R u18 Z1077 18),Z2458,Z3733,(R u18 Z1077 18)⟩,⟨Z1414,(R Z2749 u119 119),Z3878,Z1414⟩,⟨(R u34 Z1802 34),Z2969,(R Z4123 u107 107),(R u34 Z1802 34)⟩⟩,⟨⟨(R Z695 u13 13),Z2240,(R u63 Z3266 63),(R Z695 u13 13)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3773,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1500,Z2793,(R Z3938 u76 76),Z1500⟩,⟨(R u103 Z1893 103),(R Z3016 u114 114),(R u103 Z1893 103),(R u103 Z1893 103)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z2329,Z3439,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,(R Z2645 u119 119),Z3823,Z1226⟩,⟨Z1539,Z2871,Z4012,Z1539⟩,⟨(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3105,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119)⟩⟩,⟨⟨(R u18 Z985 18),Z2363,Z3617,(R u18 Z985 18)⟩,⟨(R u82 Z1325 82),Z2690,Z3849,(R u82 Z1325 82)⟩,⟨(R (R Z1654 u95 95) u128 128),Z2920,(R Z4054 u107 107),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2055,(R u127 Z3162 127),Z2055,Z2055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z2086,Z3175,(R u1 Z104 1)⟩,⟨(R u82 Z1009 82),Z2371,Z3633,(R u82 Z1009 82)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z2699 u114 114),Z3861,(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z4077,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z472,Z2171,(R Z3229 u128 128),Z472⟩,⟨(R u82 Z1107 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3741,(R u82 Z1107 82)⟩,⟨(R u91 Z1429 91),Z2756,Z3883,(R u91 Z1429 91)⟩,⟨(R u98 Z1836 98),Z2989,Z4153,(R u98 Z1836 98)⟩⟩,⟨⟨Z792,(R (R Z2273 u76 76) u107 107),(R u63 Z3271 63),Z792⟩,⟨Z1202,Z2606,Z3794,Z1202⟩,⟨Z1506,(R Z2804 u114 114),(R Z3981 u23 23),Z1506⟩,⟨(R u34 Z1911 34),(R u127 Z3055 127),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u82 Z910 82),Z2336,Z3495,(R u82 Z910 82)⟩,⟨Z1254,Z2654,Z3829,Z1254⟩,⟨Z1546,Z2883,(R Z4020 u23 23),Z1546⟩,⟨Z2031,Z3117,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z194,Z2117,(R Z3200 u61 61),Z194⟩,⟨Z1052,(R u63 Z2385 63),Z3641,Z1052⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z2722 u61 61),Z3866,(R (R u91 Z1389 91) u95 95)⟩,⟨(R u98 Z1739 98),Z2959,(R Z4115 u107 107),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z590 u11 11),(R (R Z2193 u11 11) u59 59),(R u63 Z3244 63),(R Z590 u11 11)⟩,⟨(R u82 Z1115 82),Z2499,Z3760,(R u82 Z1115 82)⟩,⟨Z1448,Z2767,(R Z3900 u23 23),Z1448⟩,⟨Z1860,Z2994,Z4165,Z1860⟩⟩,⟨⟨Z796,(R (R Z2299 u13 13) u61 61),Z3317,Z796⟩,⟨Z1213,(R Z2620 u59 59),Z3805,Z1213⟩,⟨Z1510,(R u63 Z2817 63),(R Z3996 u107 107),Z1510⟩,⟨(R u98 Z1937 98),Z3086,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u91 Z948 91),Z2343,Z3589,(R u91 Z948 91)⟩,⟨(R Z1286 u73 73),Z2665,Z3833,(R Z1286 u73 73)⟩,⟨Z1618,Z2901,(R Z4026 u23 23),Z1618⟩,⟨(R u103 Z2043 103),(R Z3122 u128 128),(R u103 Z2043 103),(R u103 Z2043 103)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u98 Z2145 98),Z3211,(R u65 Z239 65)⟩,⟨Z1072,Z2450,Z3719,Z1072⟩,⟨Z1410,Z2743,Z3875,Z1410⟩,⟨Z1766,Z2965,(R Z4120 u107 107),Z1766⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),Z2230,(R u127 Z3253 127),(R u79 (R u77 Z658 77) 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2537 u97 97) u114 114),Z3764,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1471 u13 13) u61 61),Z2781,(R Z3925 u76 76),(R (R Z1471 u13 13) u61 61)⟩,⟨(R u103 Z1882 103),Z3003,(R u103 Z1882 103),(R u103 Z1882 103)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R u77 Z2312 77),Z3335,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1222,(R Z2641 u119 119),Z3813,Z1222⟩,⟨Z1529,Z2863,Z4006,Z1529⟩,⟨(R u98 Z1948 98),(R Z3094 u59 59),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z970,Z2358,Z3614,Z970⟩,⟨(R u18 Z1302 18),Z2679,Z3841,(R u18 Z1302 18)⟩,⟨Z1630,(R (R Z2909 u119 119) u128 128),(R Z4031 u23 23),Z1630⟩,⟨Z2051,(R u127 Z3153 127),Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u80 80),(R u98 Z2157 98),(R Z3224 u128 128),(R (R Z403 u71 71) u80 80)⟩,⟨(R u18 Z1083 18),Z2459,Z3735,(R u18 Z1083 18)⟩,⟨(R u91 Z1421 91),(R Z2750 u119 119),Z3879,(R u91 Z1421 91)⟩,⟨(R u34 Z1811 34),Z2971,Z4124,(R u34 Z1811 34)⟩⟩,⟨⟨(R Z723 u80 80),Z2242,(R u63 Z3267 63),(R Z723 u80 80)⟩,⟨Z1182,(R u34 (R u18 Z2557 18) 34),Z3784,Z1182⟩,⟨Z1501,Z2794,(R Z3943 u23 23),Z1501⟩,⟨(R u103 Z1894 103),(R Z3017 u114 114),(R u103 Z1894 103),(R u103 Z1894 103)⟩⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z2330,Z3452,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1228,(R Z2646 u119 119),Z3825,Z1228⟩,⟨Z1540,Z2872,Z4014,Z1540⟩,⟨(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3107,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119)⟩⟩,⟨⟨(R u82 Z997 82),Z2367,Z3618,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z2691,Z3854,(R u82 Z1329 82)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z2921,(R Z4068 u107 107),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2064,(R u127 Z3163 127),Z2064,Z2064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
