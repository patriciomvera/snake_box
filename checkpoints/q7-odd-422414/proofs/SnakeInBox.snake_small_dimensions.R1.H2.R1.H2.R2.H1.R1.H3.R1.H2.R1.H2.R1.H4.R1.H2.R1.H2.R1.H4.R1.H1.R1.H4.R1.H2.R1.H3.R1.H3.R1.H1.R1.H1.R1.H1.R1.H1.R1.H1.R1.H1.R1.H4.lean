import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686285) (lf 1745107) (lf 139104060407996)) (node (lf 26939175854093) (lf 133603213631667) (lf 139103053766813) (lf 3522871)) (node (lf 6107389979) (lf 1414163272303001626) (lf 136904835670185) (lf 3342709)) (node (lf 10847144912192706764806) (lf 7047094345) (lf 1085498367919390896) (lf 138550679928886))) (node (node (lf 11208351879) (lf 131403519221927) (lf 14967038163) (lf 3227907)) (node (lf 10403111059) (lf 12685090997) (lf 1827037) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 8389107771) (lf 131407411765419) (lf 3441023)) (node (lf 3288670247) (lf 128656552321162) (lf 133605831098546) (lf 126458467762266))) (node (node (lf 5033287691) (lf 7583703085) (lf 1646745) (lf 3375389)) (node (lf 47832447000599) (lf 101167352135830) (lf 1892455) (lf 3490139)) (node (lf 1288081172622163982) (lf 139100905971869) (lf 139104396091627) (lf 138548129792016)) (node (lf 1400875) (lf 15906611405) (lf 139104933028053) (lf 136355548954736))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 999920078253867162) (lf 3309863)) (node (lf 10268893333) (lf 8120639513) (lf 66528037642343) (lf 3441003)) (node (lf 88521156264080) (lf 1745097) (lf 16040943847) (lf 126454307012636)) (node (lf 129205167022219) (lf 63227623530515) (lf 16712016057) (lf 129205167022219)))) (node (node (node (lf 9799024774) (lf 15906218125) (lf 1810645) (lf 25636634718)) (node (lf 7674638256168252850316) (lf 1089971177462849682) (lf 14832738461) (lf 3522875)) (node (lf 120407060603027) (lf 103916399648923) (lf 1117024664621220008) (lf 3449251)) (node (lf 100616656707719) (lf 1712329) (lf 64329148555315) (lf 128655343566906))) (node (node (lf 13356032135) (lf 8781442908838841073806) (lf 1761493) (lf 3326211)) (node (lf 14161240211) (lf 1499191) (lf 14966988961) (lf 3342663)) (node (lf 103914386186381) (lf 68723570860061) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 7046832169) (lf 6241755211) (lf 66528306159669) (lf 136354072559706))) (node (node (lf 10403029131) (lf 91882494582086001678942224) (lf 51133398278171) (lf 3440927)) (node (lf 3691175943) (lf 1515577) (lf 1612345848116068390) (lf 3162467)) (node (lf 2214830105) (lf 1135011022027194524) (lf 139104127639725) (lf 1245208)) (node (lf 58827831894059) (lf 62127843418129) (lf 1117027414004367540) (lf 138555109113976))) (node (node (lf 1140973579) (lf 63225610002451) (lf 68725718605909) (lf 3309867)) (node (lf 12416393353) (lf 101717107875993) (lf 66528037642313) (lf 3244397)) (node (lf 1482921) (lf 56630687899719) (lf 1974385) (lf 138548935098396)) (node (lf 1417261) (lf 133605092925651) (lf 68727329366077) (lf 1417261)))) (node (node (node (lf 4764852231) (lf 26941189316623) (lf 14832803989) (lf 8658067569)) (node (lf 3422740499) (lf 4094074931) (lf 9298154428528259072156) (lf 3408193)) (node (lf 120409073868947) (lf 103366643826842) (lf 1630362445917470794) (lf 3219847)) (node (lf 127005875364007) (lf 15638012041) (lf 1666395641519685682) (lf 1753174))) (node (node (lf 110510650499207) (lf 1450033) (lf 2040023) (lf 3514795)) (node (lf 99516339626131) (lf 1396146674501828646) (lf 1859683) (lf 3342673)) (node (lf 8117414157133615939724) (lf 8389107757) (lf 62129722712141) (lf 102264245534736)) (node (lf 11342766217) (lf 7315529805) (lf 13724918087124272185396) (lf 133056342933606))) (node (node (lf 13624270987) (lf 132503030849705) (lf 12765570287405265141786) (lf 3178789)) (node (lf 100615582834835) (lf 3825655833) (lf 131407143526567) (lf 3424615)) (node (lf 270361) (lf 3825606689) (lf 132507057627309) (lf 128653061865496)) (node (lf 102816082665643) (lf 14027432081) (lf 66528306077753) (lf 102816082665643))) (node (node (lf 3154239495) (lf 11289920815357093109778) (lf 14832853205) (lf 3522863)) (node (lf 1946378251) (lf 1116994424628641944) (lf 136905372803303) (lf 3441009)) (node (lf 30239724216359) (lf 127008023060679) (lf 13577380161132188991536) (lf 102266795671606)) (node (lf 4094042157) (lf 133605092909203) (lf 14020102025498824769596) (lf 4094042157)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 1540282755446358086) (lf 1056881)) (node (lf 5570453523) (lf 4094074901) (lf 778327) (lf 3547567)) (node (lf 981886983818403986) (lf 1548349) (lf 130307900334283) (lf 3441021)) (node (lf 1035927981531660455) (lf 129207314784459) (lf 133605898215603) (lf 1966192))) (node (node (lf 900812294652502150) (lf 3288719377) (lf 16711868569) (lf 3162383)) (node (lf 1677910035) (lf 101717107957927) (lf 133606435250403) (lf 3490135)) (node (lf 2214813711) (lf 139100906021045) (lf 68727060930605) (lf 126453501706256)) (node (lf 12416524425) (lf 15906480331) (lf 136905641320661) (lf 133056611369066))) (node (node (lf 42333143965709) (lf 1080961229026328744) (lf 121510733373595) (lf 3309861)) (node (lf 118209782145159) (lf 3825639449) (lf 1044962122311188646) (lf 3309929)) (node (lf 88521223381137) (lf 1441222253529661472) (lf 1135039063399170220) (lf 100066027552796)) (node (lf 129205167038635) (lf 16174948497) (lf 1693423836756508728) (lf 129205167038635))) (node (node (lf 79174434898054) (lf 102816485367955) (lf 139103053766869) (lf 3309875)) (node (lf 3959644179) (lf 33539064487963) (lf 136904835915945) (lf 3391859)) (node (lf 56628540203047) (lf 126457260597382) (lf 132507192074449) (lf 126456051843126)) (node (lf 12684992683) (lf 1089990970819895442) (lf 139104127525053) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 14832804051) (lf 1139544861982818492)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 16980353237) (lf 3211577)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 1117024664621465800) (lf 3252619)) (node (lf 100617059377319) (lf 14027399367) (lf 1085498367650955440) (lf 1523770))) (node (node (lf 13355835527) (lf 131403384971431) (lf 14430134471) (lf 3260675)) (node (lf 12013723795) (lf 16443187381) (lf 14967087313) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 1071986469458690250) (lf 3473791)) (node (lf 3825541159) (lf 128657491845258) (lf 2007157) (lf 128657491050586))) (node (node (lf 2885902347) (lf 3288670225) (lf 2039961) (lf 3490077)) (node (lf 3691175955) (lf 828762948696850582) (lf 57731273482279) (lf 3178845)) (node (lf 1288081172622131214) (lf 139100905906333) (lf 132507057873101) (lf 85772107743256)) (node (lf 32438747504683) (lf 15906480269) (lf 139104933028021) (lf 138554572243056))) (node (node (lf 112711552966797) (lf 63225475784723) (lf 999920078253801626) (lf 3326247)) (node (lf 10268876937) (lf 94300641405253634983526424) (lf 62129454243881) (lf 3457387)) (node (lf 368681) (lf 1745101) (lf 16040943791) (lf 128653330300956)) (node (lf 837765199746654346) (lf 63228026216531) (lf 136905574121656) (lf 837765199746654346)))) (node (node (node (lf 1105927) (lf 1433647) (lf 2007253) (lf 1958111)) (node (lf 7674638256168252850312) (lf 1089973376486105234) (lf 16980353181) (lf 3277117)) (node (lf 102814874558603) (lf 103916399583387) (lf 1925227) (lf 3473785)) (node (lf 127005875314855) (lf 15638077641) (lf 64329148424243) (lf 131953878499386))) (node (node (lf 7305658333200028598407) (lf 1071953480082866318) (lf 16711868629) (lf 3350935)) (node (lf 14161436819) (lf 31339772796967) (lf 1810641) (lf 3342667)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 1071985919098699946) (lf 85771570872336)) (node (lf 7046897705) (lf 7315497035) (lf 68727329415221) (lf 138553095848026))) (node (node (lf 13624254603) (lf 97318524526737) (lf 50033349713947) (lf 3473695)) (node (lf 5838659591) (lf 3825655861) (lf 1612345298024710182) (lf 3309923)) (node (lf 2214830097) (lf 4094107697) (lf 130307900154029) (lf 117657945423896)) (node (lf 58827026554891) (lf 62127843385361) (lf 1135041812513849524) (lf 58827026554891))) (node (node (lf 1140973575) (lf 63225878437907) (lf 68725718605901) (lf 3359023)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 66528037642281) (lf 3342701)) (node (lf 1482925) (lf 56630687883271) (lf 62129722695729) (lf 1425454)) (node (lf 3288703019) (lf 133605361361107) (lf 68727329235005) (lf 3288703019)))) (node (node (node (lf 2617434119) (lf 25841409253391) (lf 16443416725) (lf 1056893)) (node (lf 5570224147) (lf 7852171315) (lf 1826911) (lf 3440961)) (node (lf 120409073868939) (lf 103366643761306) (lf 1630362445917470762) (lf 3375485)) (node (lf 127005338427527) (lf 1663051) (lf 1666395090623021106) (lf 1785946))) (node (node (lf 92919001325703) (lf 3288719405) (lf 1761433) (lf 3547567)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 63229100089443) (lf 3359063)) (node (lf 8117414155484147122316) (lf 8389107741) (lf 62129722712109) (lf 1179664)) (node (lf 15637749927) (lf 7315628109) (lf 13724936101522781667380) (lf 136354877866086))) (node (node (lf 11476885643) (lf 132503030849681) (lf 122610379350227) (lf 3195173)) (node (lf 100615582834823) (lf 8120639543) (lf 1071984270166999238) (lf 3457383)) (node (lf 270353) (lf 1441184869865881632) (lf 139104127393965) (lf 131951596797976)) (node (lf 96218878664843) (lf 132505178579089) (lf 1693423836756607080) (lf 96218878664843))) (node (node (lf 9961448974183116652550) (lf 102816619602099) (lf 14832853197) (lf 3211569)) (node (lf 3959660571) (lf 1116994424494424216) (lf 132506789404873) (lf 3457393)) (node (lf 56628003282983) (lf 127008023044231) (lf 13577380161132188794928) (lf 1490998)) (node (lf 7315267629) (lf 133605361344659) (lf 14020102025498287898684) (lf 7315267629)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 1540282755446358038) (lf 3162371)) (node (lf 10403094675) (lf 12416622771) (lf 1827035) (lf 3178821)) (node (lf 981886983818403978) (lf 4094124085) (lf 130307900334251) (lf 3359103)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 134156727894226) (lf 1982578))) (node (node (lf 1006739467) (lf 7583703087) (lf 2040021) (lf 3244303)) (node (lf 1677910023) (lf 101717107957911) (lf 15705358563) (lf 3539287)) (node (lf 2214780943) (lf 103916399599773) (lf 13429734148749316948012) (lf 128652524994576)) (node (lf 15637881001) (lf 13758980237) (lf 136905641320629) (lf 136355146301546))) (node (node (lf 9887797121270329483274) (lf 1466419) (lf 122610245066955) (lf 3326245)) (node (lf 963853893275631750) (lf 8120639541) (lf 1071984270166769830) (lf 3342697)) (node (lf 10805813401) (lf 1441222253261226016) (lf 16175194347) (lf 102265050841116)) (node (lf 102816082649227) (lf 1728595) (lf 16712114409) (lf 102816082649227))) (node (node (lf 95667176464522) (lf 133603213615283) (lf 121510733455517) (lf 3408183)) (node (lf 6107127827) (lf 33539064422427) (lf 136905372803273) (lf 3424627)) (node (lf 56628003266567) (lf 1646665) (lf 132507057856689) (lf 128655075131446)) (node (lf 11611234445) (lf 6241820755) (lf 139104597410012) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 16443416787) (lf 1139544861982818492)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 14832803997) (lf 3359035)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 1080992019110232232) (lf 3375481)) (node (lf 96218610196615) (lf 1646791) (lf 1085497268139327664) (lf 119859250413626))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 14430134423) (lf 3285391)) (node (lf 14161207443) (lf 16443220149) (lf 1827025) (lf 3162439)) (node (lf 103914654638235) (lf 68723570860085) (lf 1071986469458690218) (lf 3506559)) (node (lf 7046766631) (lf 1679437) (lf 68727597867123) (lf 131956025983066))) (node (node (lf 5033385995) (lf 7583703081) (lf 1117010369560772760) (lf 3359007)) (node (lf 5838659603) (lf 101167352037526) (lf 1612345848116297798) (lf 3318163)) (node (lf 1288081172219478030) (lf 851282596235411612) (lf 132507057873069) (lf 100065759117336)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 139104664330421) (lf 136355683172466))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 999919527894007962) (lf 3162411)) (node (lf 12416393365) (lf 101717107974297) (lf 66527500755017) (lf 3539307)) (node (lf 160532187676712) (lf 14228750536) (lf 16040911023) (lf 131951865233436)) (node (lf 1053937981860438154) (lf 50033618214931) (lf 2072701) (lf 1053937981860438154)))) (node (node (node (lf 1543626759) (lf 26941189349415) (lf 1745045) (lf 1949918)) (node (lf 7674638256168252833928) (lf 1482805) (lf 139103053717661) (lf 3350935)) (node (lf 120407060603019) (lf 102816351084699) (lf 59930564976683) (lf 3539321)) (node (lf 127004935774343) (lf 1908937) (lf 1666395641519816786) (lf 136351925076026))) (node (node (lf 84122371432583) (lf 1071953480082833550) (lf 14430150809) (lf 3449251)) (node (lf 10182981059645284720658) (lf 31339772796951) (lf 1712289) (lf 3178833)) (node (lf 8117288054694580748428) (lf 8389107765) (lf 1941613) (lf 95667175669776)) (node (lf 11879653543) (lf 5167996941) (lf 68727597867093) (lf 128658296356966))) (node (node (lf 10403045515) (lf 132503030849709) (lf 12765570287955625000986) (lf 3490079)) (node (lf 5838921751) (lf 66524279136309) (lf 128108608413863) (lf 3342691)) (node (lf 270365) (lf 4094107681) (lf 139104396091597) (lf 119856968712216)) (node (lf 10994736874783114616842) (lf 1513254010118275088) (lf 1135043461982617780) (lf 10994736874783114616842))) (node (node (lf 3154255887) (lf 11289668611578937106450) (lf 68725718605853) (lf 3408175)) (node (lf 1269787) (lf 136901614297241) (lf 13282196222757367775272) (lf 3285391)) (node (lf 12081004712) (lf 1468220762355195910) (lf 62129454063665) (lf 131953073193006)) (node (lf 4094009387) (lf 133605361377491) (lf 14020102025498824900700) (lf 4094009387)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 1761367) (lf 8658034801)) (node (lf 3422773267) (lf 4094107701) (lf 6376087639) (lf 3473729)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 1630362445917274154) (lf 3391869)) (node (lf 127005875298439) (lf 58829979607051) (lf 134706483716275) (lf 1884262))) (node (node (lf 92919001391241) (lf 3288719401) (lf 16711868617) (lf 3383707)) (node (lf 954862087250813074) (lf 1396146674501730326) (lf 194620672491619) (lf 3408215)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 68726792478765) (lf 117657408552976)) (node (lf 12416589993) (lf 14027432139) (lf 13724936103172250435636) (lf 138553901154406))) (node (node (lf 13624369291) (lf 132503030833297) (lf 121510733439179) (lf 3227941)) (node (lf 118209782161559) (lf 66524279136297) (lf 1071984270166999206) (lf 3178857)) (node (lf 2214830105) (lf 1441222253529727024) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 129204361732267) (lf 16174948553) (lf 13872528070710125199416) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 100617462112403) (lf 16980353243) (lf 3162419)) (node (lf 6107144219) (lf 1531963) (lf 132506789404841) (lf 3482023)) (node (lf 56628540153895) (lf 126458200129735) (lf 13577380161131920359472) (lf 117659958689846)) (node (lf 7315365933) (lf 981902380739747986) (lf 139104664527037) (lf 7315365933)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 1540282755446259734) (lf 3187075)) (node (lf 12013707411) (lf 12685058227) (lf 1827031) (lf 3195205)) (node (lf 981886983751221386) (lf 4094124077) (lf 130307900137643) (lf 3383707)) (node (lf 1035927981128999046) (lf 129207314768011) (lf 134156727894194) (lf 2031736))) (node (node (lf 1812062219) (lf 62125695688721) (lf 1745049) (lf 3178773)) (node (lf 3691192343) (lf 100617327796375) (lf 16242229475) (lf 3359067)) (node (lf 1812127759) (lf 139100906021037) (lf 13429788191944845393964) (lf 131951059927056)) (node (lf 15637749897) (lf 14832771277) (lf 139104664576213) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 122610245066907) (lf 3162407)) (node (lf 963870386017198226) (lf 3825541145) (lf 1071983720075411622) (lf 3359083)) (node (lf 10805813393) (lf 178126521466952) (lf 16175194343) (lf 1277980)) (node (lf 129205167055019) (lf 50033618231379) (lf 136905641238713) (lf 129205167055019))) (node (node (lf 95667176464518) (lf 133602810945683) (lf 139103053766861) (lf 3424567)) (node (lf 3959644171) (lf 11584825526706189451290) (lf 136905372803241) (lf 3277173)) (node (lf 10846928735012546469894) (lf 5436416071) (lf 1085498367919587536) (lf 131953610063926)) (node (lf 15906218155) (lf 7852433491) (lf 139104597409980) (lf 15906218155))))) (node (node (node (node (lf 1204363) (lf 15906349229) (lf 14295916693) (lf 1056863)) (node (lf 7674638247921714299016) (lf 837769598330101906) (lf 16980353229) (lf 3391803)) (node (lf 102814874558611) (lf 103916399648939) (lf 1117020816129196200) (lf 3424633)) (node (lf 127005338443943) (lf 15638012103) (lf 1990771) (lf 126456320278586))) (node (node (lf 13355901063) (lf 1071953480082866342) (lf 999917328870719638) (lf 3293443)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 1826977) (lf 3211591)) (node (lf 103914386186389) (lf 68723570860077) (lf 1071986469458493610) (lf 3539327)) (node (lf 3825606697) (lf 5436448843) (lf 66528306159701) (lf 133055537627226))) (node (node (lf 5033517067) (lf 7583703057) (lf 1794139) (lf 3408159)) (node (lf 47832446984211) (lf 100617260679318) (lf 1612345848116297766) (lf 3514795)) (node (lf 1318945) (lf 1135011022429913260) (lf 139104127639757) (lf 102264782405656)) (node (lf 58827831877675) (lf 1712209) (lf 1135043461982863540) (lf 138554706460786))) (node (node (lf 1171471) (lf 63225878470707) (lf 1810525) (lf 3244331)) (node (lf 12416458905) (lf 136901614297269) (lf 66527500754985) (lf 3178861)) (node (lf 1417385) (lf 1630279) (lf 1080995317913796782) (lf 136349911810076)) (node (lf 1053944578930204810) (lf 120410953392339) (lf 68727329366109) (lf 1053944578930204810)))) (node (node (node (lf 2617368583) (lf 26941189349391) (lf 16443482325) (lf 8658067577)) (node (lf 1812127763) (lf 3825639475) (lf 139103053652125) (lf 3375425)) (node (lf 120409073885339) (lf 103366643826858) (lf 58830516477995) (lf 3187075)) (node (lf 100617059360903) (lf 1646729) (lf 1666395641519816754) (lf 138550948364346))) (node (node (lf 92918464454791) (lf 1071952929991475342) (lf 1761481) (lf 3482023)) (node (lf 86321931657363) (lf 31339772698647) (lf 122060556337312) (lf 3244369)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 68727060930667) (lf 100065222246416)) (node (lf 12416524455) (lf 6241787981) (lf 68727597867061) (lf 131956831289446))) (node (node (lf 11476787339) (lf 97318524493969) (lf 12765570287955624935450) (lf 3522847)) (node (lf 47832446984199) (lf 3825655849) (lf 131407143526599) (lf 3359079)) (node (lf 2214797329) (lf 4094042145) (lf 139104396091565) (lf 126454038577176)) (node (lf 10994736881380184383498) (lf 16174948557) (lf 2039929) (lf 10994736881380184383498))) (node (node (lf 3154239499) (lf 11289920813158069854226) (lf 12839492372788570325020) (lf 3457327)) (node (lf 1946378259) (lf 1116994424628740248) (lf 13282196226605859799080) (lf 3375473)) (node (lf 1368103) (lf 1468229558448218118) (lf 13577380161132188991568) (lf 136351119769646)) (node (lf 7315234859) (lf 120410953375891) (lf 14020102025498824900668) (lf 7315234859)))) (node (node (node (lf 4765048839) (lf 1360113478899417102) (lf 47834326425623) (lf 1056889)) (node (lf 5570256915) (lf 7852204085) (lf 778331) (lf 3522881)) (node (lf 981870491076804746) (lf 102816283967642) (lf 1630361895557480490) (lf 3416479)) (node (lf 819750800968704134) (lf 1486246156249423882) (lf 134706483585203) (lf 1917034))) (node (node (lf 900812294115631238) (lf 62125695688745) (lf 14430052505) (lf 3244301)) (node (lf 1237015) (lf 1396146124410372118) (lf 194621209395299) (lf 3424599)) (node (lf 2214813719) (lf 103916399665309) (lf 68727060930637) (lf 119856431841296)) (node (lf 15637815465) (lf 14832738507) (lf 139104933028083) (lf 131957099724906))) (node (node (lf 13624500363) (lf 132503030800529) (lf 121510733439131) (lf 3260709)) (node (lf 118209782145171) (lf 66524279136281) (lf 8781695141208057757862) (lf 3211625)) (node (lf 2214830097) (lf 1441222253529727008) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 102815948431499) (lf 14027399313) (lf 1693423836756607032) (lf 102815948431499))) (node (node (lf 96216999387271) (lf 133602945179827) (lf 14832853149) (lf 3277107)) (node (lf 50031738724379) (lf 33539064487979) (lf 136904835915977) (lf 3359091)) (node (lf 30239724199943) (lf 117661167575174) (lf 132507192107217) (lf 119858981978166)) (node (lf 11879686315) (lf 1089988771796639890) (lf 139104664395965) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 131403519221931) (lf 12617996332616565440534) (lf 3195139)) (node (lf 14161191059) (lf 16443154611) (lf 14967070935) (lf 3227973)) (node (lf 85837127537679366701088780) (lf 4094124061) (lf 131407411962027) (lf 3408255)) (node (lf 1384489) (lf 119860459298954) (lf 134156727763122) (lf 2064508))) (node (node (lf 2885804043) (lf 3288702993) (lf 2040009) (lf 3227925)) (node (lf 5838675991) (lf 101167352135846) (lf 16242262243) (lf 3391835)) (node (lf 1288081172622163990) (lf 139100906021021) (lf 13429788193594314162220) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 139104664576181) (lf 133057014022256))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 999920078253867210) (lf 3211559)) (node (lf 1253401) (lf 8120639529) (lf 1908841) (lf 3391851)) (node (lf 10805780625) (lf 1679561) (lf 16175194287) (lf 119857237147676)) (node (lf 129204361715851) (lf 63227757764691) (lf 16712114361) (lf 129204361715851))) (node (node (lf 1187857) (lf 102816619585683) (lf 121510733389981) (lf 3473719)) (node (lf 6107127819) (lf 1414163272303001642) (lf 132506789159081) (lf 3309941)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 1085498367919587504) (lf 136351656640566)) (node (lf 12685025453) (lf 7852499029) (lf 139104597278908) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cb6123823b0e59 0x85a3e5c38906c9 0x1c7436747cd80da 0x191638e86448d9f) (w 0x1c7434747cf8d1e 0x1f4e080813e8fa3 0x1a5a3eac0a10621 0x3b418846978c66)) (q (w 0x1f6638487068faf 0x1c2437847db8d26 0x12e426946f18e0e 0x10de21b83648e0f) (w 0x1c14335c71d0cd5 0x1f7e27085d28fbb 0x1f863d081010f0d 0x18c43f1c7250c11))) (q (q (w 0x1f9e0a187e58c9a 0x1fa631a871b0c11 0xb842eb47eb8e0a 0x1a1638e86848fdb) (w 0x59435086c50cb1 0x1fac2eb47ef86ba 0x1b4e31786d28fe3 0x6bc16047f38996)) (q (w 0x1f7a3fbc2c70feb 0xb2416047f98fd6 0x1ff60d985088ff7 0x1f2a3ffc3ed08bd) (w 0x1c743774801876a 0x138430485750e36 0x193e319864e9007 0x14f432a87030dd1)))) (q (q (q (w 0x774117453d82ca 0x201e0bc8214900b 0x2026069818f0589 0xc4a405c66b0ddd) (w 0xa04187480d81da 0x204611d835a901f 0x204e30486330e4d 0x192e33786f50c95)) (q (w 0xb0240ac31f0ec9 0x1c843044817816e 0x206608081408e43 0x2240dc1c9042d) (w 0x1c3c33a481d850a 0x59413786510ceb 0x207e16982b084df 0x1732410c32106a9))) (q (q (w 0x13ac2b848238546 0x7401c4237846e 0x17643788570904b 0x8ac0288526904f) (w 0x20a60ea824d0a8a 0xa1a3ebc3190fad 0x7f42fe482b8536 0x1a14347482d83f2)) (q (w 0x20c62a0857c905f 0x18de31b87030c7d 0x118425784011001 0x1a7a31fc49b08c6) (w 0x150429148338e06 0xd643e78142906b 0x20e619f8310906f 0x3aa31ac6350e25))))) (q (q (q (q (w 0x18b433e483b85d2 0x42408680088c5b 0x1af638e86bc8cfb 0x1e1241ec7170d0d) (w 0x42c004483f8cfa 0x20fe41f8841820e 0x1a8a35ec6bd0e25 0x204c34048438c56)) (q (w 0x121c24183649027 0x10de2168436908b 0x19ba423c191044d 0x1a5410c88498c5e) (w 0x46c00381189097 0x46e24c87908233 0x117a426c7db0bad 0x126c23a84af1002))) (q (q (w 0x1ade38486b6909f 0x1c14359c71d0d65 0x214e316864890a3 0x182433786f50e45) (w 0x19c242ac2190cdf 0x64416346718c66 0x216623e836490af 0x193242dc7170e29)) (q (w 0x1c4432946318c62 0x19da326c1650d06 0x189632b82710c4a 0x196a341c69b06b9) (w 0xc3a315c1650c56 0x2232dc31100a6 0x774293485d83b6 0x21862db859c90bf)))) (q (q (q (w 0x1afa431c3d51089 0x13d426d46bf8e2e 0x159426d4865830e 0x64411748678322) (w 0x1ec41f187a090d3 0xc8418f876890d7 0xd643e8871a90db 0xc7c3b0471b8c12)) (q (w 0x138426447d18f0e 0xb8e32682e290df 0x16042bf838b0a0d 0x1e1c07987608c9b) (w 0x1c96363872490e3 0x21ce068827f0581 0x21d61c4838d0b05 0x1562317c62f0de5))) (q (q (w 0x1c7436e4877877e 0xca40e483028dbb 0xbc40b482ee90f3 0xbc611c835a85df) (w 0x181c11c884b06b5 0x21f6405857090f7 0x1bda37dc7090df5 0xefc2ab471d8e3a)) (q (w 0x6ec43fc5830afe 0x11941db83a09103 0x6bc0cc488388c2 0x1ddc0bc87a08333) (w 0x18d631a86f6910b 0xc4237bc7050bb1 0xc02443c29b0542 0x186a444c357105e)))))) (q (q (q (q (q (w 0x4328888b8e1e 0x7140e5888d82ca 0x1be638b86f8911f 0x86a448c71d0e09) (w 0xe3c01b48938392 0xe3e16987ba806f 0x186e30e861b0001 0x79a30ec5a50b21)) (q (w 0x1c5c336489583ee 0xb4c3aa466d8d0e 0x20bc181489785a2 0x1e340e4876e905f) (w 0x226613383048edf 0x17c2319c6330d11 0x5e426546898b4a 0x14c02a852a9137))) (q (q (w 0x13c028852a913b 0x2286169835a913f 0x176237bc4e10ded 0x150429248a389c2) (w 0x168c18c85fe914b 0x22a62a085fa914f 0x2162455c7dd0bb1 0x216622f847988f2)) (q (w 0x172243ec87d042d 0x44423048ad8816 0x1b8e37a86e2915f 0x22c630082a50bf5) (w 0x22ce0fc81ff0455 0x18042fd82a50b91 0x22de1338300916b 0x19ec36fc7170dbd)))) (q (q (q (w 0x22ee25985169173 0x15f245ec63305fd 0x202c10b48bf89e6 0x230620786009017) (w 0x1762461c5a50f3d 0x8e439e48c589be 0x82c11d876d8eda 0x1db6396876c918f)) (q (w 0x17ca451c6071145 0xe141bc48c98a5e 0xfb42324379884e 0x233629785729197) (w 0x66a368c7090da1 0x11cc23147098fea 0x233e23983648feb 0xd92468c47308bd))) (q (q (w 0xedc23048d38812 0x16040db850691ab 0x102c1b248d78afa 0x10a4217836491b3) (w 0xd160ff834491b7 0x183246ec43f06c9 0x22442eb48df8926 0x238e0b382f291c3)) (q (w 0x16942eb88910b21 0x14a42b084bc91cb 0x233e23888ce91cf 0xb1a474c1af0335) (w 0x222c34d48eb8e12 0x12ea34dc35d0002 0x2232445c5650ac6 0x1732476c25d04ca))))) (q (q (q (q (w 0x23c62fb88ef854a 0xb1a479c3d506c9 0x200425748f58502 0x23e6140831691ef) (w 0x180247dc389095d 0x102c2fd48fd8632 0xf3c2bb836511ff 0x17dc15283488aef)) (q (w 0x24061c283768bef 0x17fa481c40f0b35 0xe14213490588ea 0x18963128164920f) (w 0x242606b80d90011 0x4fa46ac8d508c9 0x1682485c499017e 0x9d4160490d8502))) (q (q (w 0x243e2d287f084eb 0x136a488c6bf0e3d 0xe82489c38b0706 0x2456230845f00aa) (w 0x245e309833306ad 0x246614f85970b91 0x213630b884d06ad 0x160a288c52f0a21)) (q (w 0x20cc357491b89e2 0x23da357c3cd06ba 0xf7434d48338c16 0x1c8c30448f787ca) (w 0xd9237ac6f50e47 0x160a48ec441087a 0xd6c2ec823109be 0x10ec46e491f85c2)))) (q (q (q (w 0x23ce1e788f291bb 0x248614f82a5061d 0xe2491c0f3027d 0xe604680890032) (w 0x1aaa38fc71f0c11 0x41cb86290d1a 0x1aae3f585d8872f 0xaca3f5c2810b39)) (q (w 0x1f9409f48139026 0x249e42982b2924b 0x1352494c1e111f1 0x1c7a495c18b09ea) (w 0x1c5638a87178e2e 0x107430487250d71 0x1f963f287d28e4b 0x17b2496c1fd03c5))) (q (q (w 0xba4162492f8e2a 0x1a8c1ae49318312 0x1bce37a86f28d47 0x1b1c35c46f58ade) (w 0x1c9606687248d73 0x1c9a499c00703c5 0xc1630483050c66 0x1a0249ac697122d)) (q (w 0xb5c40946818d32 0x33415946998182 0x24e6012819a926f 0x24e249dc2bf0582) (w 0x24e615f82c102d2 0x4fa49ec55b0c19 0x1384262493f819a 0x250e0da82c49283))))))) (q (q (q (q (q (q (w 0x13524a2c0a50581 0x9dc2ce49478316 0x158430649498b76 0x1a7e34f835c9297) (w 0x253626a802906ed 0x1ff426e494f89a6 0x1c5c34347fd89a6 0x17ea38bc3030d0f)) (q (w 0xe6446849518b6e 0x254e0d9850491a3 0x25562dd82770b3d 0xd724abc101089d) (w 0xa7c2e646a18d42 0x198a4acc59b0b42 0x13ba331c35d1086 0x69626284cb034a))) (q (q (w 0x235a360c6c70d81 0x1a1c18048438ab6 0x148c02b839e8d0f 0x120c2fd495b8a4a) (w 0x11324afc5bd12bb 0x17ea488c6091222 0x7e40f14961908a 0x137c2e94963860e)) (q (w 0x259e278857c92cb 0xafa4b4c2d106b5 0x20924b5c2c1004a 0x127c46548258362) (w 0x23c620788f09197 0x1f4a3efc6150fbd 0x34c49847d3892e 0x20a62af88289263)))) (q (q (q (w 0x15da11bc615046d 0x189c00045778956 0x18a631480008c4f 0x230fc61f0001) (w 0x188c00046218c42 0x188e32881648003 0x592328c65302c9 0x195c0b246538caa)) (q (w 0x59632c81648cab 0x18221aec69d06b9 0x1b1c32146098e4e 0x195e38786c88c87) (w 0x18e232cc70f0d49 0x1c3c32e46398e1e 0x199638786648cbb 0x194230fc7110c3d))) (q (q (w 0x1c441ae46518e22 0x1886381862086bb 0x1a7a329c7030ca5 0x1bb4000469d8e06) (w 0x195637686548003 0x1a82313c6c50c4d 0x1a34314469f8d8a 0x1a3620289188c53)) (q (w 0x24fa350c6131041 0xf542bb46a58932 0x1b1624c87248aef 0x160a363c1f902d9) (w 0x155c10181670a0e 0x1bb61a585d48d93 0x216c38285710bde 0x1c8c38f87e90c5e))))) (q (q (q (q (w 0x1c3e00e819a8e07 0xd5a388c021058d 0xf042c04725863e 0xfd4055859c8e4f) (w 0x1405288ea9043 0x24fe0fc83489233 0xc5c18881f903c9 0x25be00380a912db)) (q (w 0x11324b8c7e90d1d 0x15ca4b9c5f10fae 0x189c33c46f38de6 0x1f8c318890a8cf3) (w 0xc7c079830092eb 0x25e607a86a492ef 0x240a4bdc54d11ad 0x10142d049038806))) (q (q (w 0x1574306497d8b3a 0x160c101855692ff 0x81c2aa49818afa 0x25744c2c5ff1307) (w 0x32c062862892bb 0xcc431549878286 0x262e4b8835a9313 0x7924c6c0a507e9)) (q (w 0x18a4366498f8cb6 0x264e0ae84ae9323 0xd624cac48907a2 0x1f6c2ec49978462) (w 0x8c426f87db86b6 0x167a4ccc5810afa 0x5bc26d499b87b6 0x267e0e387ee933b)))) (q (q (q (w 0x1bca4d0c0f51215 0xc6442646f38a5e 0x6b415f49a38b46 0x269e1da845e934b) (w 0xd5a4d4c373084d 0x96c2c8497192e2 0x14ac0fe85589357 0x26be0108008935b)) (q (w 0x1b6240bc25b102d 0x15044ad49b18d3e 0x26464c884b49367 0x14de29c85370fdd) (w 0x17ea4dac25b0b1d 0x26de2e08985930a 0x1c6a4dcc5c10bf5 0x11b422649bb8642))) (q (q (w 0x2ac48c49bd81ea 0x26fe15286009233 0x4d4098809b0169 0x270e31586ea9383) (w 0x22d447fc40911fd 0x17b629785ec938b 0x163a29dc6e90a75 0xd7c4ad49c78962)) (q (w 0x16041c5857e9393 0x273619881649397 0x2562383c5610e0d 0x12e429149cf8972) (w 0x176414b85b293a3 0x16fc2ce45b38ba6 0x27560c582c493a7 0x12d24ebc3b90741)))))) (q (q (q (q (q (w 0xe6429146cb8d96 0x156c41849d98a86 0x276e06c89a89063 0x17b24eec62b0db5) (w 0xe7423145ed8b4a 0xd40df49df8226 0x13741c384d493c3 0x1734411893893c7)) (q (w 0x27441db895a9273 0xa7414449e58972 0x27a618b831313cf 0xe261c4838d1061) (w 0xc4a4f5c68f06b5 0x27be0f089ed8216 0x27c623180a907ed 0xd8c239839911a2))) (q (q (w 0x23cc25749f38936 0xfdc055896e93eb 0x127421489f492df 0x1574279898093ef) (w 0xe8423149f986be 0x27f614082be93f7 0x229e3f888a706ad 0x11ee23f847b06c9)) (q (w 0x11fe32986670399 0x17ea4ffc029032d 0x27fc2694a018a9a 0xa6c14549ff89aa) (w 0xd92501c2c7058a 0x253a215c4350856 0x1f2a502c4d3070a 0x15f2503c409077a)))) (q (q (q (w 0x27c422f4a098a86 0x282e190835693e3 0xd62084c10908c1 0xb9c2f14a0d8642) (w 0x29c1444a0f8b86 0x1632508c30f0626 0xc42509c7210df6 0x20c250ac33704e6)) (q (w 0x23cc5044a1791e6 0xa040ec830e9413 0x286e1f985a09433 0x28762a882550b09) (w 0x117a50fc2070bfd 0xc42510c3c10772 0x9ec2cf4a238502 0x153c2fe4a258b76))) (q (q (w 0xd942a68950944f 0x2086410859a9453 0x92612486510ce5 0x19ce2a282550b01) (w 0xd924dbc9b706c9 0x28ae23c89b99372 0x106c20c801506dd 0xd942a388b486df)) (q (w 0x20fe41f8460945b 0x18aa1aec35d0d4d 0x131a517c241048a 0x50a518c4e702ea) (w 0x1bfc2d84a33819a 0x23fc1b246ff8d3e 0x1f4a47fc5410712 0xee43644a35819a))))) (q (q (q (q (w 0xa1418b46c991ae 0x28e633b826c946f 0x1ff2084c3f30211 0x22d251dc4d3071a) (w 0xd9251ec3630a9a 0xefc4c14a3f877e 0x15524c1c5ff0bf6 0xf8c20d4a4186c6)) (q (w 0x29161f184189487 0x28b237bc7e90ded 0x281c2fd4a2d908a 0x292621f8844948f) (w 0x176c2fd4a4b895e 0x172a526c54d0afa 0x293e2f185cb8816 0x29462d785ad0a6d))) (q (q (w 0x73a529c4b90ff9 0x1dfa52ac6230cca 0x77418b4a5785c2 0x296e25c852a94b3) (w 0x8aa52ec3330f01 0x13ac29b4a5f8382 0xcb41ab4a6189d2 0xa5c2f84a6385b6)) (q (w 0x188a532c32d06ae 0x2832533c233046a 0x189a417c321105e 0xd9207dc0fb01fe) (w 0xd5a534c489090a 0x592535c31b05b2 0xd62536c233046a 0xa7418b4a6f829a)))) (q (q (q (w 0x29743ac4a718626 0x166a52ec489090e 0x8b2539c40b0802 0x12c42694a7580ee) (w 0x29e625c8a7294ef 0x17fa53dc40107e9 0x22541174a7d853a 0x282446e4895845a)) (q (w 0x61c26a4a7f8876 0x2636200898c9503 0x14ac29283b9073d 0x2a1614283109507) (w 0x2c60588107025d 0x1f6e11d84e10fb5 0x26e098809b0269 0x2340de83910071))) (q (q (w 0x2a1e0d9819c8723 0x26b64e884b91359 0x16724e8c38d06c9 0x89a544c27b0b76) (w 0x29c1874a8b830e 0x7fc2c04a8d8626 0x2a4611e8216951f 0x50243cc0f710f1)) (q (w 0x1182549c0f5092e 0xa2254ac3650812 0x9343264a97853e 0x7244054a9982ce) (w 0xa741a4480b919a 0x2254ec1ff1537 0xa7c1434a9f8146 0xde2550c5a10b36)))))))) (q (q (q (q (q (q (q (w 0xfb42d04aa387de 0x166c14f85a0954b 0x7b44464aa787da 0x2a9c14385a09553) (w 0x76c4f44aab87da 0x23541c28a94955b 0x6441624a95884e 0x13740d98196955f)) (q (w 0x19b4181419789a6 0x2ac61e085588cdb 0x24b6295892d0a45 0x96c13383170f05) (w 0x6bc14582c09567 0x2ad6501819b02d2 0x5ce0bd81731119 0x1cc255bc4b30b19))) (q (q (w 0x19943114ab9847a 0xd761ae836c9577 0x85255ec6f90b21 0x99c1584abf8ce2) (w 0x25a611d89689583 0x14a2561c20d05fd 0x2b161cc84630782 0xbfa563c2070ab1)) (q (w 0x1802192c25d064a 0x12cc3d14ac98aa6 0x2b36259858e9597 0x178a567c4fb0af9) (w 0x14aa4e8c82b13a2 0x2082568c5250772 0x14841cc860d0842 0x21f2290ca730b36)))) (q (q (q (w 0x1e6443ec6190476 0x1cca569c08700ce 0x1e6443e8ad580da 0x14b41e1876b15a6) (w 0x29cc1b284df0a46 0xe3428281b7037a 0x2b4e218882090fb 0x208256bc4310235)) (q (w 0xe341b284310fea 0xdd40154ad994e6 0xae221843101ba 0x2b6206ec66f0435) (w 0xc34290887d0c16 0x29cc1b281c103ba 0xe342828169050e 0xdd62ce859b0156))) (q (q (w 0x2b443058ac515a5 0x1486539838d06ca 0x106a337ca7315a5 0x18644b4487d819a) (w 0x1a3c43e874b12d3 0x50432486450d6e 0xac03387990ee6 0x243b584430057)) (q (w 0xfb422b89df0236 0x5a414383db0cde 0x182c2ce859b0156 0x14840768ad10ac6) (w 0x14144a981bd06ea 0x6f61c68a7306ca 0x51c3378457095d 0x2b44290860b037a))))) (q (q (q (q (w 0x29cc1c6836506ea 0xe643fa41bd8b36 0x6e401543758936 0x24294854b02da) (w 0x277c076830d028e 0x233c1cc8375095e 0x158c0cc876b11ba 0x10fc24d84430c1a)) (q (w 0x20ac56b829b07b6 0x167405581bd0bc6 0x29cc569859b07da 0x1e0c079875c8057) (w 0x1e2c07987648333 0x108424d8820837b 0x1486539859b1296 0xc34143816b03c5))) (q (q (w 0xefc231852900a6 0x2ac25588dd1002 0x158c539859d0b36 0x148401584a50c1a) (w 0x178a015ca7315a6 0xd942808875036a 0x14ac54481d902da 0x20844ec845b13a2)) (q (w 0xac49e855b0842 0x16742cd80ab14e6 0x156c2a285248057 0x149456383128843) (w 0x22f4304452195a2 0x19a2337c3210c93 0x15940ce47f58c4e 0x26ba415c22b044a)))) (q (q (q (w 0x2a341158227009a 0x100c1fc48bd8626 0x103c2e4445788ae 0xb1a4d7c6010bfa) (w 0x208a4e8c18f01a6 0x89a544c59d12fa 0x7e41884ac58abe 0x278c1bb4ac7862e)) (q (w 0x2b6625c84dc95a7 0x284256dc2a1061d 0x100c1fa4a11867a 0x230646085c895bb) (w 0x7941e0855f0aa9 0x20b641685ff0bfa 0x2a6250fca1f0bf5 0x2b7e2a78a998abe))) (q (q (w 0x158c0ea85490a49 0x74445983128a93 0x13642b084be95c3 0x158c3064ae389b6) (w 0x2b6e14d8ada95cb 0x2b9e0da81af0449 0x16722e3c8c10b8d 0xe3428348c19116)) (q (w 0x2bae479858295d3 0x15fa576c5650c19 0xfc41bc4aef8a82 0x2bce0c782c695e3) (w 0x136a57ac5631505 0x230c3cd4af78ac2 0x156c2ae84ba95f3 0x2bf62db85fc95f7)))))) (q (q (q (q (q (w 0x155257fc4b30ef1 0x77457a4b018782 0x20162b1880495eb 0x12424cdc5a31335) (w 0x17fa581c35f06c2 0xfd2580c5fd1602 0x892582c49b093a 0x2c1e127818500ee)) (q (w 0xf5e1e883d706c9 0x2c2600f80250459 0xb1415f8a9f0c16 0x2c360ea84209617) (w 0x254e2f1838d12a5 0xd9c53b4b0f8b96 0x7f4101822694ef 0x13c0f34b118c16))) (q (q (w 0x13842b84b13845a 0x46a58bc23b162b 0x27e258cc493084e 0x22a258dc36111e6) (w 0x22fa4dfc541137e 0x211430048bf8aba 0x13c42ae857e963b 0x2c8624d8914963f)) (q (w 0x141a591c0550229 0x2c962c085850aba 0x2c9e2e183390bf9 0x1bd2594c33f02c1) (w 0x17fa37ac6110a5e 0xe342844b2b8682 0x144a2f0c5e10376 0xe143834b2d8392)))) (q (q (q (w 0x141fa4b2f871a 0x13cc1b24b3186ee 0x1fcc3914b338a86 0xa7c15f47f38966) (w 0x18d631a85ee966b 0xa2a027c04f044d 0x2cde16282bf0146 0xd8c24185550c09)) (q (w 0x13e027822c8c0b 0x180402483c300c9 0x2472032c12f026a 0xf6456a4b3986be) (w 0x2cf627e887e9677 0x12ec59fc18702d9 0x2d0e23b863e9683 0x233a2e2c5c506c9))) (q (q (w 0x10944c64b45885e 0x115e0548456931b 0x217a4ecc55b13b1 0x15744b3485f8ac6) (w 0x28363098a0c92cf 0x255a50ec3d31439 0x15744324957892e 0x233630888cc90cb)) (q (w 0x1a22058c3370161 0x184446446898c1e 0x21f624c887c9193 0x2a2a521c4951485) (w 0x156c5774a8b8aca 0x2bce06c8af295df 0x20624dec4971379 0x5244d04819892e))))) (q (q (q (q (w 0x26863078a628293 0x2c5a519c4991465 0x156c53f4a638c2a 0x2c5e0b38b3c94ff) (w 0x243a3fcc6150ff1 0x156c504490f8c1e 0x29963098a649413 0x261a59ec55f0c19)) (q (w 0x12644ba49878932 0x1c0e30787028933 0x247a4bac6171331 0xc03e491f8c2e) (w 0x126c468407b80f6 0x125624a8a4480fb 0x20ba2f6c6150bd9 0x15844d6482f8c26))) (q (q (w 0x26660038aac91a3 0x294a4d6c56113c9 0x184c4dd49e58ac2 0x19be309866e9377) (w 0x202a3edc6190fb5 0x7f42aa480b8c22 0x188431d8072948b 0x25f42e6859c8c77)) (q (w 0x2ab60c78a0294a7 0x45600180050229 0x2532434c56510d1 0x131a4a6c7070972) (w 0x13345434b478966 0x7f40f344cd8052 0x155a543c227009e 0xed41cf455786be)))) (q (q (q (w 0x2d2e14e82c09693 0x157c0c881830c99 0x141e2ab8506969b 0x14222abc0a90b41) (w 0x1f225a7c4d513c6 0x78a5a8c7b509c2 0x78e292852300ae 0x13b25a9c65f02f9)) (q (w 0x104c05a49dd93ba 0x2d56268859c8827 0x2d5e2928ad10ab1 0x1ec63d884e10f89) (w 0x1f163d684e10f75 0x2602569cad309b9 0x2b124c0c57d0786 0x1af42f84b5983aa))) (q (q (w 0x126c23146bd937a 0x2d7606a82c096b7 0x18325afc51b0afd 0xa045444b61893a) (w 0x2d962a7860096c7 0x27f4529818b0975 0x127c3064b678502 0x153c2e38a2696d3)) (q (w 0x289e23a86008b8f 0x5b25b5c48911b5 0x16943df4b6d84e6 0x19543454b6f8f86) (w 0xc4c02a81168d17 0x13842ea4b71951a 0x7742b188bc96e7 0x2dd61f6859a917b))))))) (q (q (q (q (q (q (w 0x3c607880ef0c51 0xc4a5bbc10f08c5 0x2de618b8b6d0676 0xb02473c8e70a4d) (w 0x2dee14089fd004a 0x940c48b6d0581 0x1a3422b85fe96fb 0x109c1c288d288af)) (q (w 0x26bc52085c8870b 0x290615188d39602 0x2dfe010801f0589 0x2e06218844301b5) (w 0x2e0e18b804d1165 0xc3a5c2c18f045d 0x28418b4b839706 0x2e262b1852a970f))) (q (q (w 0x2e2e4028563113d 0x21fa5c6c65116a5 0xe4c23245078a0e 0x2e3e06b82c088cb) (w 0x2db25c8c191057d 0x2e4e16082c50316 0x1a225cac18b15a5 0x17c2344c60f0e2a)) (q (w 0x1c4c2f8c44d1336 0x266e3f187e90d82 0x29863078a610ba5 0x163a5cbc2670565) (w 0xbac0b646358c6a 0xce41884b9985ce 0x14c02b88ca9737 0x212e42583549197)))) (q (q (q (w 0x2e7617481830589 0x1dca5cfc1d11519 0x1d7a5d0c79502f2 0x50440c8ba381e6) (w 0x2e9e27889fe974b 0xac25d1c1011745 0x12cc0bc8b2d1172 0xff44d848b984ce)) (q (w 0xdfc0d484ef0756 0x132c28b85930b1e 0x72445c8215098e 0x1b8c36988490966) (w 0xac433d86f90cfe 0x229233dc17904ce 0x2f43a5467f8ab6 0x3d43ad474b819a))) (q (q (w 0x1d1405f8774914b 0x2afc304474b8e96 0x1dfc0bc87b28eeb 0x26c62ae84d49173) (w 0x2a5624f83ed1529 0xad255fc6110e45 0xfc5544ba9819a 0xd625d5c219042a)) (q (w 0x5441ab4bad8476 0x99415b4baf85a2 0x2ece1e185589763 0x9625dac6a10f79) (w 0x185c3e04bb7836a 0x14bc5964bb98c32 0x2ef600382869777 0x1af24c5c2d31315))))) (q (q (q (q (w 0x1af6199846d0c26 0x7925dfc2810b3d 0x238a5e0c88b0a3e 0x119c09848e382d6) (w 0x2f160c2822c9787 0x2f1e080806d0281 0x1c024c4c32d1311 0xfc0e74bc9945e)) (q (w 0x92c127816c9797 0xa5c5e485b0979b 0x8545e582189793 0x65406982c49797) (w 0x85c0078180979f 0x4c0bf4181842a 0x2e0e0ed8b8282ff 0x17ba5e8c1070011))) (q (q (w 0x6025e9c5710ba2 0x8aa5eac6230cba 0x144a5ebc89f03be 0x3f430d4bd98dc6) (w 0x178e27885e297b7 0x160229dc6530a75 0x2f6455f46539666 0x9340b64b338a5e)) (q (w 0x265448e4bdd84a2 0x16844be83f497bf 0x216c35f85f097c3 0x297e0338a5e8be3) (w 0x2a2a5f1c0670459 0x5bc1124be59626 0x2fa6064861a97cf 0x2bba114c1c10451)))) (q (q (q (w 0x23cc2c04beb89ea 0x7040b78ac497db 0x2fc62a688dc97df 0x188a1fec3fd0b69) (w 0x126c23045b58cba 0x2fce21d89f48cbb 0xf5a206c40d0269 0x17fa5fac4af087a)) (q (w 0x99c3434bf78b6e 0x2fee11d89ba97f3 0x131c265837f09dd 0x21d41e083648997) (w 0x4f415b4bfd8b02 0x5c44464bff8436 0x2f6a601c1771803 0x30163118bdb81f2))) (q (q (w 0x2ffc193817702e2 0x19c418282ff064a 0xc9e30486330d02 0x19225f4c0c317d1) (w 0x8f446646498392 0x12bc24488dc980f 0x163c1fe85928913 0x195c38084b507fb)) (q (w 0x189a32bc6230c56 0x852604c07100de 0x2ac1434c0b8386 0x15c41c084ec981b) (w 0x13b60f881f50ae6 0x303e2a0855b0b01 0x18024c9c3d91325 0x10245fe4c118916)))))) (q (q (q (q (q (w 0x304e25c8ad297fb 0x149a60ac1d50a4d 0x2a7a60bc1f70406 0x2abc15f804f1612) (w 0xa7c5874a9f8322 0xa842fe495392a6 0x13c5854b0f8546 0x306625985929617)) (q (w 0x2260dc9cb1639 0x5c3134c1d81a2 0x14161c68504983f 0xa745804a0f941e) (w 0x251a2e1c16b0b86 0x9dc4e949478376 0x270e4e1853e93a7 0x14fa610c23b0e35))) (q (q (w 0x145c31583ab0dd6 0x1b6c26546eb965a 0xafa612c62b1847 0x29b2613c29d0542) (w 0x13fc1b24c299812 0x13843768b1489ff 0x2dc16246ed8c2e 0x2fd60af8bf49857)) (q (w 0x19b60e4866d1035 0x9c23acc2d30eb1 0x28cc3b942718cf2 0x228611c88a08cf3) (w 0x27b2616c18f1615 0x7440b649ed83b6 0xc4449f8316985f 0x30c61ed8bbe927f)))) (q (q (q (w 0x81c619c1fd0625 0x265e4cb8086986b 0x1daa61bc19115a5 0x5bc1088c39845a) (w 0x9c261dc23100ce 0x90c1ad4271812a 0x33449386a4987b 0x30fe19d816c924f)) (q (w 0x20da19ac68b0669 0xccc3ae468b80da 0x310e42e876a9883 0xaa622c2cb0c45) (w 0x2c7a2cbc5970b32 0x24022ccc20703fe 0x8e434549018046 0x311e03880fa8d17))) (q (q (w 0xbc2624c2d30f39 0x1d12625c7e90d1e 0x10823a2c89714ae 0x16dc4104a5783b2) (w 0x313e32d8008989b 0x27fa42ac17910a9 0xb940b64c51835a 0xc3a629c2c105d2)) (q (w 0xcf4619498f931e 0x315619e8b649867 0x315e39f82d30e5d 0x31661ac83570472) (w 0x275e02b851d13ad 0x5b41408c33135d 0x30ce0b3833d0622 0x316e3b283330f85))))) (q (q (q (q (w 0x31763b280f50f49 0x249262fcb6d18a5 0x96c3434c618332 0x2d961a18b6498c7) (w 0x2062632c18b166d 0x26ec38b8631041e 0x319e08083210fc6 0xb12634c31f0eb9)) (q (w 0xbec10b4c6b8592 0xa045bd8c4e85f7 0xad2636c873189f 0x45a637ca6717d2) (w 0x316a638c003000a 0x22639c3571022 0x5b263ac1130222 0xccc3e44c77853e))) (q (q (w 0x1408e4c798ece 0x123c5644c7b8006 0x1dbc3dd448f8686 0x317c1748b928edf) (w 0x314e1408c5298bf 0x262a37fc3810dfd 0x275263ec6170476 0x182c33949d585d2)) (q (w 0x319e3098c668ce7 0x31fe16080d117c1 0x2e52610c6191841 0x2a0a5cac60b0972) (w 0xe2c58e4a838c16 0xe2e5778c0f0a82 0x2bbe3cb852f0f31 0x1d74607c33702d9)))) (q (q (q (w 0x1d663ac87669903 0x1802641cc490ee5 0xf8c2c94c858902 0x6c43874c8784ce) (w 0xd1c102812c8363 0x14940fc81e2868f 0x2b0c560470f8c16 0x24c45ca4ac384ce)) (q (w 0x40c0828626972b 0x4161af89e48207 0x5b2644c54d12cd 0x32360db8c8b83ee) (w 0x1cca647c179168d 0x2dcc3c64bc7978e 0x16725b9c7870f16 0x324e14e8c91854a))) (q (q (w 0x1eda64ac0cd0ee5 0x1cf264bc78b0392 0x1cc439d87411016 0x2ae655c878a9017) (w 0x25ae160896b1839 0x196e188865b022d 0x30763a481991215 0x1e7a64cc0f50eb9)) (q (w 0x309c59b4c9b95de 0x1e7c57785f2966f 0x4c420880b4993b 0x15040f14c9f8256) (w 0x7c47a4ca18ab6 0x329653989589947 0x329e3c781010f55 0x2f1e3c18bc70f25))))))))) (q (q (q (q (q (q (q (q (w 0x32a63e1890f0f7d 0x32ae3c781c90f79 0x1f02632c16918c9 0x4043c94ca99952) (w 0x32be09f8cad8f06 0x17242a984051229 0x1e12202c5ff0c02 0x9d22e4c75b01ea)) (q (w 0x2dbc566427581a2 0x1d7a3dfc7bf0f6e 0x24ba658c9230fa6 0x1745e1492f8a5e) (w 0x32ce46487a49787 0x2a22603c62f180d 0x2eca65ac2c709a2 0x15744954bb38412))) (q (q (w 0x296e2b08a5a9257 0x2532616c60b1859 0x28c3ea494d8ac2 0x204630c88108fab) (w 0x2c5254fc565153d 0x182c5854b158c2a 0x30ce0b58c329617 0x2d2a4aec48312b9)) (q (w 0x5ac2e34b4b8542 0x1a2e0a9868a8b8f 0x2d9a0b1c16309d9 0x16f44ae44ed82d2) (w 0x2d9e2ae8ba692bb 0x262a450c6171141 0x1844379498b8c2e 0x1f043df87ae8de7)))) (q (q (q (w 0x100c1b189fa8f7f 0x5b2201c88307ee 0x7dc0f249fb83fa 0x117c1418b2283ef) (w 0x19b25d3c5a108c2 0x8f439d43298652 0x2d42336c1c9192e 0x103265bc6ab121e)) (q (w 0x20044f8440d890a 0x10f44fa4cb9895e 0x1f8c3188ba49977 0x6041d38662974b) (w 0x14bc0e488cd0a2a 0x32f61038b568cc7 0x32fe3b080f70f41 0x1f7a660c475095d))) (q (q (w 0x22378cb150de2 0x15945a74cc384fe 0x451c4b4f8322 0x1aac65b87b09473) (w 0x141e283864c8f63 0x32a265bc5630a49 0x12cc31a47b18f62 0x169c1ae46358b4a)) (q (w 0x331625987bc9953 0xfb45d3890312b1 0x2e9e23a8ba6998f 0x2e9a4d2c9a51275) (w 0x2c4c1134ba787da 0x15448484269627 0x2e9c230845f099e 0x2e3a267c3ed08ea))))) (q (q (q (q (w 0xa0c5c7490984fe 0x332e11d82149993 0x294c4fe82231241 0xa0444588c116c6) (w 0xa0438488f49243 0xb1c0558a028e13 0x60c57389fc999b 0xce419e804d02da)) (q (w 0xa040ed880f062e 0x333e661831095cf 0x33463c187e50f25 0x3aa669c1590255) (w 0xa0c50d4037806e 0x286e20083f881d7 0x1e6a60cc3e31831 0x286c1bc4cd59486))) (q (q (w 0x30f616f8c3c9437 0x16824bdc97b06c9 0x171a66bc2831232 0x3286650867f03f2) (w 0x229e3f4868f114d 0x1f1c65588bb0f79 0x2ac4a247c78f6a 0x246648c8ab49177)) (q (w 0x9ba4a2c29f14f9 0x29c2ab426f83d6 0x125e24b87928aaf 0x45253ecb6316f5) (w 0x2884300884f024a 0x236c46785cd1106 0x2dd44868429085e 0xc24983ed154e)))) (q (q (q (w 0x1e62427c11b15ae 0x1dac46387950de2 0x115c2d18af30f3a 0x4540ae8125120a) (w 0xefc1dc84af16b6 0xd8c45a852d1442 0x2b5c249847511b6 0x2a9e25d884f0236)) (q (w 0x1e7c297823b0de1 0x1bc63cb879915f2 0x1daa5b1c1510e91 0x2b5c378c79d0de2) (w 0x145538aad0f2a 0x12ec427811b01b2 0x2bcc1848456954f 0x28841dc8b5b0ace))) (q (q (w 0x183446d8363116a 0x46c56b849308ea 0x115e55384bb109e 0x181c5b788e10f7d) (w 0x1bc637887948f7f 0x1e5c3cd8af91599 0x1efc45187050e3a 0x2bcc162825b0592)) (q (w 0x1e7406c86f1031e 0x30ba378c79515ae 0x1efe116822f036a 0x213c08d84570de1) (w 0x7243dc44578976 0x1f1c2eb87830b4a 0x19ac36e87d9042a 0x8c41ad868f0d26)))))) (q (q (q (q (q (w 0x181c1c983b90b0a 0x21ec39946f1879e 0x2d6c08a815d15aa 0x11cc4fa81470de2) (w 0x1e74170849306c6 0x11cc2198749147a 0x2ba40b7845711b6 0x12ec4278a030312)) (q (w 0x46c56b80d9000a 0xccc31a46f18ed6 0x1e5c3cd879f0eba 0x14b41dc8b5b021e) (w 0xbcc0dd81b50b0a 0xb1c162825b04e6 0x11cc51e83cf0c0e 0x43c09946358f3a))) (q (q (w 0x16140b081ff0402 0x9cc2a88a1d016a 0x36400282c116fa 0x79456d40b586c6) (w 0x2ba405a88e305e6 0xc37886350312 0x1e5425d884f15ae 0x11cc4fa8433079e)) (q (w 0x46c06c88db06c6 0x115c59e84570926 0x178416240b58926 0x12fc26e84d90aba) (w 0x6544ed837307da 0x46c06c8493016a 0x115e03e88da816b 0x22ac10c455187da)))) (q (q (q (w 0x2b543a488c705c2 0x1dac0b7843309c2 0x26543ca87990f3a 0x236c1ba81151406) (w 0x2b5c00286070926 0x46c06c80b50aa2 0x152e2a588e6822b 0x3641608b7d061a)) (q (w 0x152e0ec854a8c6b 0xb24473852d104d 0x181c16382c5061a 0x17643ee82148de3) (w 0x5b41648adb0382 0x1bc40b781890c6a 0x1dac270854b0476 0xe643ca87990f3a))) (q (q (w 0x181c08a88db06ea 0x36405a855115ae 0x77456841158236 0x63c2b188db1406) (w 0x154425e8005022a 0x45608d80d9016a 0x2d408a855b11bd 0xb0c5c9828a822b)) (q (w 0x14242f0816902ce 0xdcc57b842f127a 0x2d42a88115032a 0x14249811b01b2) (w 0x258205ac49715ae 0xd9208ac35f0a8e 0x235446d428b886a 0x331a161c3ed0926))))) (q (q (q (q (w 0x2e9c23984710516 0xb0c02a810d08be 0x124c075890d0012 0x12ea075c3ed016a) (w 0x46c1f680eb08ae 0x2d4004428b892e 0xdd606b8aa28587 0x46c05a84930586)) (q (w 0x1f642e942c3892e 0x10d627086070e32 0x109446d8a211389 0x101222bc4750926) (w 0x22d42aa816b040e 0x11d42498b2107ce 0x46c56b8456880b 0x21c0b0454b8516))) (q (q (w 0x24646668221104a 0x11d425780b511be 0x44c026810d0926 0xf0c1df8b5b0866) (w 0x101445a835f0736 0x152c1bc83e708ea 0xa2c16180b50926 0x17b2110cad70236)) (q (w 0xe6c22f4405886a 0x10d6249842511b6 0x1b7428884b30f35 0x181c297856f0dde) (w 0x1c741ed8ab68a97 0x15bc1c986ef08be 0x124c27085a50a96 0x1e6c3cb852f0c0e)))) (q (q (q (w 0xb0c21a811a8a97 0x2adc44887de8bc3 0x18d6218879d0b4a 0x124c2f0837907b6) (w 0x1e7c3cc811b016a 0x1e5c145879b0442 0x169420242218f2a 0x46c5a28220880b)) (q (w 0x2e2421a89188443 0x277c22f8b5b00a6 0xe7425e80b50926 0x46c16182210516) (w 0xa2e12c80868443 0x125c08d8b450441 0x81c45689048443 0xb0e23a89c502d6))) (q (q (w 0xe6e1cd811308c5 0x2421a88db156a 0x157c05a849306ea 0x125c1108afb01d6) (w 0x46c24b8b450236 0x133c65a40eb91be 0x35c08880a71992 0x118422f80550012)) (q (w 0x3ac05a849307da 0xca43c142218236 0x1e5c0cc875d118e 0x22ba0ccc79f15aa) (w 0xe6c004832987de 0x62c0b643758926 0x10941f68ccd1696 0x17ec4828a210aa6))))))) (q (q (q (q (q (q (w 0x124c46d837501d6 0x8821cec0b50236 0x1e6c33183ed107e 0xe743cf85a50b5a) (w 0x17642d184eb09d2 0x1b743ec862f0bae 0x1a3c34986950cd6 0x1d2411d82e106b6)) (q (w 0x124c2578433028e 0x130405a82a90c0e 0x1e743cc84470236 0x15843cb85650ed6) (w 0x12fc3fe422181d6 0x237a1cec3ed0846 0x2d1408d42218442 0x125c08d84310442))) (q (q (w 0x1096249897e8443 0x886110843581d6 0x66624b867d0331 0x662223c4ad0441) (w 0x10a446d83d706ea 0x2bb431f85610ed6 0x88407584930c1a 0x2d424b811b086a)) (q (w 0xefc4e240b5888e 0x2d4075c43111b6 0x236a05ac11b0442 0x2d41f6845f076a) (w 0x125c08d82210926 0x11cc23887ca816b 0x2d61108497016a 0x1dca0ccc94718c9)))) (q (q (q (w 0x2f45cb40b5816a 0x1ff41b983750f06 0x1c3434088db085e 0x10cc3a482d70bae) (w 0x169430380b50236 0x25a43b542218f3a 0x1c3434b82210aca 0x181c3cf85a50bae)) (q (w 0x10cc3a482d7028e 0x1e6405a879d0236 0x1a1434789688443 0x51c05a81c91132) (w 0x7414543738f32 0x137c26c818d0042 0x43c0b0823b104e 0x1dac1b9878306ea))) (q (q (w 0x108c1ce80ed0aca 0xee451083c308c6 0x88416188b50a5a 0x1e5c25f84250f32) (w 0x10a4257879b0c0e 0x1d2416b88db085e 0x10c43ce84930866 0x28ea00ec0b50236)) (q (w 0x1c742c684b113b2 0x108c2d285d70e0a 0x28b403e879f07b6 0x1e6c303801d0ac2) (w 0xb5c46d842f0852 0x10c43ce84330e92 0x1daa00ec0b50236 0x2c28b855f111e))))) (q (q (q (q (w 0x117c1ba83930d92 0x99c13483db0f06 0x28c45668ab704be 0x1c1436786dd0e3a) (w 0x28f43cf85a50bae 0xb5c46d842f0c0e 0x1e7424984330e92 0x12cc05a811b0862)) (q (w 0x1f63ca879b0f2e 0x18d41be83fb06b9 0xe9420a854b080a 0x131c4a0801711b6) (w 0xb5c45187050d9e 0x2d408d84330e92 0x1e6c3cb84b309c2 0x2adc1be8ca8831b))) (q (q (w 0x2c6429683db0ade 0x6343cf8457116a 0x25042638367002e 0x1c2c367871d0c5e) (w 0x1e6427088a30e0a 0x181c3cb84b300fa 0xe9421484150f36 0x10cc3a482d711b6)) (q (w 0x2d408d84310f3a 0x1daa03ec01d0f2a 0x1e6430685630fb6 0x1e5425e807d13b2) (w 0x51c3a482d7003a 0x124c257843311b6 0x46c218879d016a 0xf6c472879e803b)))) (q (q (q (w 0xefc16b845f138a 0x236c3ce87491002 0x124c21884330852 0x2d43cd811b0c0e) (w 0x124c4d38b2080fb 0x1dac603870a831b 0x169416b85650bae 0x1e743a487951476)) (q (w 0x10c421986350846 0xf6c05a811b0c0e 0x1e5c1e3879b0f32 0xf5c39988f3097e) (w 0x7408d818d07ce 0xb0e075879e8443 0x88600e811b0442 0x1dac3388ad51521))) (q (q (w 0x175c0e081dd0e1a 0x1e6439988e70f06 0xefc13385a505ae 0x1e743a488f307ae) (w 0x10a446d807d1002 0x46c30384310866 0x88400e80b50f36 0x88616980b480fb)) (q (w 0x46c00e807d0585 0x15744ba401d892e 0x2dc4d4407d828e 0x96c05382b30012) (w 0x1f642eb85a30b3e 0x124c37286e10d02 0x10cc3a482d70c0e 0x1f44fb42c3816a)))))) (q (q (q (q (q (w 0xb5c16185110f32 0x1541c984330e92 0x741f6846108be 0x12c425d80b50926) (w 0x24541b18a2112b2 0xfb43cb879d0f3e 0xfb40c68493003a 0x268a03ec11b003a)) (q (w 0x17ec30081470442 0x24540c68a21095e 0x741f6807d0f3a 0x1f656b811b0926) (w 0x46c03e85510039 0x125c08d8b45092e 0xd8c1f58914803b 0x2d62788a0480fb))) (q (q (w 0x13c44d881ad162d 0xed41d0411b96ce 0x1d1c0aa875a831b 0xb0e00e87e88443) (w 0xd7630a860f0f85 0x16021b9ccb30f45 0x5343954375950e 0x74668439382a6)) (q (w 0x74080844c873b 0x109600e89ba880b 0x1d0a21ac14d0ebd 0x318c4cd444782a2) (w 0x240c2484457803a 0x118e4d684b90782 0x11ce190810108ad 0x319a22bc32108ad)))) (q (q (q (w 0x5e406e4493803a 0x119c23940dd803a 0x125e1de872688e7 0xef61de83c11085) (w 0x125e1db8c17092d 0x5d616a81750569 0x1e7c3c9861308e5 0x111e0a6844688e7)) (q (w 0x1cca256cae50ed5 0x185c3ce44cf82a6 0xc0c1188a5e89b3 0x152e129822c8a23) (w 0x188a2a8c55b12f5 0x8ec1aa455385b6 0x10be21788448bc3 0x1d141ad447388e6))) (q (q (w 0x18d600e871a8c0f 0x18fe30986170f91 0x198e3f582811271 0x1d1452e8ba10561) (w 0x1134076831104b6 0x1c7c30486bf0d02 0x19f600e831908ce 0x1a5c3a2844706ad)) (q (w 0x1dac331867d0c12 0x235c4ac855f07b6 0xf043c1897f0976 0x102425584330922) (w 0x18fc24e8b0308e6 0x744b844ab803a 0x743a289708cfb 0x31f463c46858c7e))))) (q (q (q (q (w 0x1a1400e8c5b14ba 0x245c2f886908d0b 0x1d943a98c5d05c2 0x327234ac01d0f82) (w 0x8ec1ac869110b6 0x1a463cf863f0d2a 0x240f288e31211 0x203c1888c7100a6)) (q (w 0x1a1414086910632 0x1e0c576876b0922 0x12ac24e846708e6 0x326422644ab888e) (w 0x1a4600e871f0d7e 0x1a5630689210cc5 0x12ec4ac83db0d21 0x12ae233863f0956))) (q (q (w 0x12aa364cc410f3d 0x5343ae44ab8866 0x12ae21484aa8d9f 0x24d21dec3bd11b5) (w 0x1e0a36ec60905a6 0x31c447546e188e6 0x147c2cf88f9131a 0x183414086631272)) (q (w 0xef424e84330d0a 0xedc370885f0ed6 0x118c21484910782 0x1da2255cb030956) (w 0x10cc2234663829a 0x1b743bb44ab8956 0x25fc25d84290d2a 0x1e143d5863f093a)))) (q (q (q (w 0x12ac3af87a908e6 0x10cc3a64685803a 0x12ac3af868502aa 0x1a1438a83728d0b) (w 0x1d7c199863f08ce 0xdce00e84ab0f56 0x217c3b5814d1841 0x1e9424883c1076e)) (q (w 0xdcc23183bd0852 0x1eac3c2875f0666 0x7458184730956 0xef64de875c86e7) (w 0x1e543b982d70ded 0xf0600e879d0e92 0x1cba231c6130f3d 0xdca239c73902f2))) (q (q (w 0x9ec61743738862 0x12ae24e8b3c8923 0x124618984910621 0x2d8231fc19314e9) (w 0x14c5e846858aba 0xdca34ac80f1446 0x2bbc289437396d6 0x30fa36ec79f0f2e)) (q (w 0x210418846e1866e 0x1bc656a82168dcb 0x7435f885b12e5 0x1ebc0bc877c8e17) (w 0x125e2ad84968e2b 0xdca38cc0bd0e91 0x743904373885e 0x1c6e00e898a885f)))))))) (q (q (q (q (q (q (q (w 0x244238ecb2f06c9 0x14c4074721803a 0x1f3c5d647279446 0x1dde00e8799027e) (w 0x223e3caf90f39 0x35e1638af301ae 0xb1c164825b1111 0x4fa3e5c191155e)) (q (w 0x740a1413f803a 0x106600e84188287 0x5120a0c01d0281 0x742274145803a) (w 0x113600e844c889f 0x107a20ec01d0839 0x7420d441f803a 0x114600e84508837))) (q (q (w 0x1f9a3edc01d106d 0x7448747dd803a 0x1fa600e89228fcf 0x1a62400c01d1025) (w 0x743f84699803a 0x1c0e00e87028fe3 0x1c7a304c01d0c11 0x743f1471f803a)) (q (w 0x1c8e00e87228fc7 0x2492182c01d0609 0x741b74813803a 0x19be00e866e86df) (w 0x1fca37ac01d0de9 0x7450947f3803a 0x1fe600e87f8904b 0x1a1a344c01d0d11)))) (q (q (q (w 0x744cd4687803a 0x20de00e8abe904f 0x192241fc01d1665 0x743794649803a) (w 0x213e00e8bfa8de7 0xc9a2f8c01d0be1 0x743ba4327803a 0x215600e88548eeb)) (q (w 0x1a2a38bc01d0e2d 0x7463e468b803a 0x21ee00e8c2090bf 0x1ec2444c01d17f1) (w 0x7437b47b1803a 0x224600e892e8def 0x2e9244cc01d178d 0x7465848a3803a))) (q (q (w 0x1aae00e86aa9157 0x32ba46fc01d18c1 0x7462548e1803a 0x200e00e880291cb) (w 0x229a3f2c01d0fc9 0x2b6c160401d803a 0x2e12453c16d16da 0x293446e4909803e)) (q (w 0x23cc5f88584921f 0x10fc51484629223 0x5bc61c49158876 0x245648a879a922f) (w 0x245648a8a4908c5 0xef20cec0210339 0x1e443cf879307c6 0x4fc3e988a4877b))))) (q (q (q (q (w 0x24660b784ca914b 0x24860ee8b711711 0x1daa491c3cf1911 0xd5c1648231153e) (w 0x502492c359175a 0x1c06d492f81e6 0x25c34d49358006 0x68c10a469b87f6)) (q (w 0x4c0d18aa89273 0x86410b808f0086 0x193c33881430282 0x157448d4013852a) (w 0x251e2a78a8e9237 0x62c27a82e913c1 0x259c101891a92e3 0x25d60d589dc92e7))) (q (q (w 0xd6249cc93917a9 0x4e34b835b0026 0x307a4bdc64f0c11 0x107415a81650132) (w 0x1a0427582930836 0x182435587f10d72 0x262e30a88010fc6 0x1a3a4cdc3bf11cd)) (q (w 0x1c7a4d1c3550586 0xb0c37749a790b6 0x4b4071808c9353 0x72418240e380c2) (w 0x7630b801c825b 0x23aa11ec23d0f99 0x9fc5c347118e22 0x44405288828f9b)))) (q (q (q (w 0x169442885d691d7 0x168c61848519486 0x26ee0c884dc935b 0x148665b85450a41) (w 0x2a6c54e81671055 0x27761f1872093b7 0x126c57a89ed1241 0x1284252890e9243)) (q (w 0x13d42a8490f8c16 0xd7c1b183cf1412 0x277e27f8a168aa3 0x2324f0c3e308a1) (w 0x1e624f6c1ff040a 0x12942be49f78c32 0x1eea502c60b09fa 0x2fc426c4a098966))) (q (q (w 0x1284458816c9427 0xf3c1ea89b8942f 0x281450b89470946 0x251e50984d90c16) (w 0x18042518acf1089 0x13644a38bf10c16 0x184c3cf86190f32 0xede1db839e8947)) (q (w 0x13624a3c6e70a7d 0x15dc30649b991ba 0x26e2502c4630946 0xa8c59a4a1386c6) (w 0xd4e1688352942f 0x1dea50ec74f0ef2 0x2874259875106a6 0x16342c8825b134a)))))) (q (q (q (q (q (w 0x1aec35a86970df2 0xb143b943538462 0x5b43a481ad0182 0xf8c1a98cd5016e) (w 0x1e4a060c7910abe 0x2cdc4b7830911aa 0x7fc4d2816d035a 0x1ad6594846286a7)) (q (w 0xb4435a867b0f05 0x5b43a4877304ae 0x7fc3b585690f2e 0x7fc06085cf06a6) (w 0x168c2ef81470632 0x176c488879b1246 0x1804526855f1402 0x128c525854d1162))) (q (q (w 0x118c4dc8487140a 0x284c26c84310886 0x118c4dc89230f2a 0x211445440c189b2) (w 0x118c06088310bb6 0x30626c843f140a 0x3042c3891509b1 0xb0c4f540c193ee)) (q (w 0x118e036814086a7 0x1f72226c3e30899 0x30416144a38182 0x19ee060867c89b3) (w 0x1ad645588a50f09 0x2c72418c0c106ad 0xed44ad48ab8a82 0x7e430049118a46)))) (q (q (q (w 0x125e2a7867f092e 0xbac48ac1831615 0x27ae26781409373 0x1e7c29688fd0e2d) (w 0x27de5dd8b2d0392 0x1e62502c23b0ae5 0xb843554a138476 0x12dc1b484c4943b)) (q (w 0x1b3437a8a510b4a 0xa5c2fd8a2f0f3e 0x1aac3ef81a70b46 0x1b443ec849d0f22) (w 0x18bc2b7852d085e 0x1ca1b4c4e10e46 0x3ec0a0844f0082 0x5bc31c886f06d6))) (q (q (w 0xb6c585862302ca 0x1e7416483511906 0x1764122876b0462 0x13843c8849b0f26) (w 0x1f8c36086310f3a 0x127421786d10fb2 0x8ec03f846703e6 0x1c8c317856f06d2)) (q (w 0x2ea2039c79d09c2 0x6443b983699906 0x34462f44b782de 0x320c066898a898b) (w 0x28743a484c50ee6 0x144c28b856b072a 0x7440ee80090f2e 0x126c3c981c103b6))))) (q (q (q (q (w 0x90438f86df0f3a 0x18b425b8ad30962 0x18fc24e8791085e 0x182c118823b0ed6) (w 0xc0c1a78818872b 0x7041ca87830202 0x12dc1168067044e 0x1e4c305823b0ed6)) (q (w 0x18c411887910936 0x20f4217862d0fc6 0x1e541cac49d0e3e 0x3a4046407380e6) (w 0xf741b740e980be 0x188c0b2869f0cb2 0x1e7a25bc5330a62 0x14b42d185e90bfa))) (q (q (w 0xd542eb84c58632 0x1f64317868f0ae6 0x1e6421787230586 0x125231ccbb90f3a) (w 0x137c2e8882514ee 0x1c8c35c862f0aea 0x1a7e30583e30fc6 0x1e5c25c89c91299)) (q (w 0x137c274852d096e 0x1ae431785750ae6 0x1a7c3cd87e30e46 0x182c31c82df05b6) (w 0x1e4424d87930f32 0x1e545dc849d0f3a 0x12de5dc879900e6 0xc6419f8a6f0eb9)))) (q (q (q (w 0x1cc40184b68c73 0x1ce5dc879d0f32 0x1f1c1f189ab0e15 0x15c225bc79f0f36) (w 0x21bc2628795072a 0x96c0b787830d0e 0x168c16082c5177e 0x1dcc20e85d3016e)) (q (w 0x1f64368862f0592 0x1c8c35586c50d72 0x1e7422587e3085e 0x1e441f1879b07b6) (w 0xe5624d8793093a 0x17ac18c85ff0f3d 0x1e0c08089570d0e 0x168c1608bbf04b6))) (q (q (w 0x1dcc20e85d3016e 0x1ae436087d90592 0x1f8c21786ab0d8a 0x1e441f1879b07b6) (w 0x112e24d8793093a 0x3343a48c530ee5 0x112a262c0b7017e 0x1e741c0837d072a)) (q (w 0x1dcc12d8698872b 0x1e0c2058bbf0b3e 0xf6c3f186c112ae 0x12743c883e30f36) (w 0x2ea2225c49b0f26 0x1dcc1e082d7133a 0x17321e0c79d0e92 0x2efc5118a15067e))))))) (q (q (q (q (q (q (w 0x3b43c1838d0782 0x113c4ab875d06ce 0x1b043168149083a 0x1f8c21786310d72) (w 0x2fc24d87930c16 0xd9424e87910e92 0xebc48e87490896 0xe5435783a5074e)) (q (w 0xf6c1f183dd0f36 0x1e743c8849b0f26 0x106a1cac07f093a 0xffc39043a7817e) (w 0x186c1b780ff0ff2 0x1abc1e686ad0cb2 0x106406280cb06fa 0x1d2448e83a50836))) (q (q (w 0xe543f186b9074e 0x1e6403f80730942 0x1e743c8849b0f26 0x27aa039cbb9093a) (w 0xffc341861b00d2 0xf2c1e487930e42 0x106c06580c50e66 0x30cc262407f8c62)) (q (w 0x169c2d6879b0f3e 0x3fc3c1861b0d06 0x1e4c03f80ed0202 0x1ccc1e583c90f3a) (w 0x32c062887d0ee6 0x2b5410c407f8836 0xb143b580ff82de 0x1e54164856d155e)))) (q (q (q (w 0x1f643fc87f10ba6 0x1fc3918849085e 0x21f43b9879d0936 0x12743c8841b016e) (w 0x91c31c407f8fc6 0xe9635c87e2872b 0x14b41e5c2470ae5 0x14341e544198c02)) (q (w 0x114402383a9072e 0x1e0c08084050606 0x1e4c20c8319072a 0x20f43f186c10936) (w 0x1a3c391862f0e3e 0x1aa41b743958586 0x13a427584e11312 0x133c12385750c6a))) (q (q (w 0x1c8c31783950f3e 0x106c03f80c50196 0x12743ce8791074a 0xc64511407f8e66) (w 0x1bec25b836f81da 0x10bc38f87210c6a 0xe542458690872b 0x12743c8849b0f26)) (q (w 0x1c6c3b9439588ce 0x40439043978f3a 0xe5a1d2c7930f06 0x119c1d28247072a) (w 0x1fc26787330936 0xb2418c8c6c80ff 0x91c1a98635072e 0xf8c3cd8733099e))))) (q (q (q (q (w 0x1e645dc807300fe 0x126c3c9849d0f22 0x48c14c80ac872b 0x23dc31e8059023e) (w 0xe7400680690c36 0x1d741bd814b1526 0xf941ee848b108a 0x404233849d0f22)) (q (w 0x18c432187930f06 0x1e7a02cc49b0fc6 0x1e0c080805908ae 0x1e6c3998467072a) (w 0x1cc3a4807f07c6 0x12743c887991772 0xe7202cc49b0f26 0x2404434411f899e))) (q (q (w 0x27dc0e0876b10ce 0x27543cb86dd0a12 0x1dcc4a08795139e 0x47c05b80cd082e) (w 0x110421e89590962 0xf8c3cd83db0f3a 0x1e64039874900fe 0x1e0c08080590f22)) (q (w 0x1b7c21786d10f26 0x12745dc849b0e3e 0x106417286c68533 0x1e541e48aaf10d2) (w 0x16cc27484e10d06 0x430d8b9d0dfa 0x1a405b87730ed6 0x28d444c8067001a)))) (q (q (q (w 0x1ccc0a58a93073a 0x1e441f283dd07c6 0x18c43c18793093a 0x18bc21787d90fc6) (w 0x62f2849b0e46 0x25140598341054d 0x3fa153c2e50b7e 0x2e74162876b0e5a)) (q (w 0x1dcc153816d05d2 0x123c08f80b7019a 0xa64000875d123a 0x1e6c3ce87231092) (w 0x1cc3a4807f07c6 0x12743c887991772 0x602c849b0f26 0x2bc6278c830fe1))) (q (q (w 0x17fc03285a301ca 0x56c3ce833f091e 0x91c38d40e5923a 0x1dca07fc733099e) (w 0x91c31a881306de 0x1ccc26284cf01fe 0x2efc07f8772823f 0x39408f816b0b9a)) (q (w 0x1e6c1ed879d087a 0x12743c8807f07c6 0x2e7a072c49b0f26 0x2e0c4e880091166) (w 0x19c56a82810ed6 0x3342628a930ee6 0x182c3f188130c62 0x1d7407a87330296)))))) (q (q (q (q (q (w 0x1e6c02c800101ca 0x1e643a4807f07c6 0x12743c8849b0f26 0x1e52000c0731772) (w 0x24342d184b90fbe 0x3d424c4059977e 0xcfc64e407f8f26 0x1e6451180590632)) (q (w 0x231202ccbb90f3a 0x1643b983c105ae 0xf6c224879b06ce 0x3b41d38a43083a) (w 0x1ae43ec862d10b6 0x1f8c217871f1026 0x2fc1ce807f0eba 0x1ccc00080df029e))) (q (q (w 0x1e4c3cc860b00e6 0x12743ce87910936 0x324c59f40019772 0x24840288b8b1166) (w 0x182c25c8a5b1506 0x290a02cc1dd0936 0x30438f40738d72 0x3960a8881280ff)) (q (w 0x3043f140ff817e 0x2002039c073023f 0xa66133814f8182 0x17c2153c4430e91) (w 0x3fc3c8436f88da 0x1e4c3c18101093a 0xa9c07fc0c10936 0x242a1cac00106f7)))) (q (q (q (w 0x1e44153839d82a2 0x5b2153c64f093a 0x1dac50a89b915c2 0x21ec3b980670462) (w 0x5445d781430c6a 0x1d742218749017e 0x182c15380ed01ea 0x193c34b849b0f26)) (q (w 0xa9e24e87910c12 0x24da1d2c1d10ed5 0xc443b9825b05a2 0x1d241ce80ed1446) (w 0x1a0415383190886 0xe5400086090c9e 0x30424e87910f32 0x290c05f8748854f))) (q (q (w 0x1f8c35c8443072b 0x1e4c153879b0182 0x424e87910936 0xd5c3eb839c8003) (w 0xa9e0a886970c9e 0x17ba1e0c6b9083d 0xcf456443c9934e 0x21144db816d0797)) (q (w 0x20921f2c4f709f2 0x1ae408f44058182 0xcec36783568833 0x8ec1a9441d8632) (w 0x112e55e871e883f 0xa742cf445787c6 0x30431a429d854a 0x1dc016808a891f))))) (q (q (q (q (w 0x2ce45348cba8933 0xcc069883a896f 0x1316318811e8067 0x142605b84eb827e) (w 0x160a286c0130c11 0x2322b6c4f50aba 0x5b21e9c06107a6 0x8c1bb45a7910e)) (q (w 0x17ae37187228b67 0xf2629786110791 0xfd231cc25b12d9 0x16844be80a908ba) (w 0xfd613d8c930622 0x80e10382031179 0x676115819d044d 0x2152113c319091d))) (q (q (w 0x2ac144445d8182 0x2fd422088448c7b 0x107e30c841e8c87 0x1bb2312c2910c49) (w 0x26ba341c5a30a5a 0x13cc5754691961e 0x16ca279c8450906 0x15b411684d70706)) (q (w 0xe0e2af84f5030e 0x132a25bc15b096d 0x172c2f144d78556 0xc3c0ee84ba8b97) (w 0x1a7e06086088d33 0x156c57d8c91131d 0x16ca356c27b02d6 0x2d04432822d1226)))) (q (q (q (w 0x269c2f946af82da 0x1b1e03381408d8b 0x86410d866d1571 0x340e3888c8cdb) (w 0x204c0a08303007e 0x1c7c41e87e30c62 0x1a3c382891e8dbb 0x1bd60da8c8a8ddb)) (q (w 0x1c2e06082470c69 0x1b12390c0c1085d 0x90c2a946c58642 0x90e1ac8357047e) (w 0x11822a9c4b91505 0x1c92396c45f1646 0x5343b247d7829a 0x20ee11883529007))) (q (q (w 0x1d8a28bc5eb0a2d 0xb4c3c645eb829a 0x21960a6876690ab 0x1daa286c0c10a19) (w 0xecc29d486f94b2 0x22ce0608516910f 0x186a45ec0c10c91 0x153c32648c58082)) (q (w 0x99c18248f782ce 0x24061288a8a860b 0x16c2489c0c10ee9 0xc8436285ef07fe) (w 0x5922d8c2c30e26 0x25ec40c491f8636 0xc0418d86229033 0x3112490c13d17d2)))))))))) (q (q (q (q (q (w 0x2484409880117b6 0x304304863311da 0x221e0f9888691db 0x4ca3f2c0bd0fc9) (w 0x56c47d4407880e 0x255e08b83129243 0x2566245815b095d 0x158c11581ad1009)) (q (w 0x1104516422b83ba 0x1414527496d887a 0x2282c2730502 0x30b44848c8b04a2) (w 0xaec3058cc304e6 0x25ee62a80009213 0x1bc2487c90f0001 0x21dc48846f1918e))) (q (q (w 0x129c04548778c16 0x70433886f110ee 0x13f425e8a830c12 0x126c0b381b709f2) (w 0x3041398281149e 0x172c00044f98ed6 0x5b40ec8a83097a 0x126c00d8b7f09f2)) (q (w 0xa046618909121e 0x1e4227cc2730576 0x1e6c3cb87951832 0x1fc37c88778f26) (w 0x126c27c84bf09ba 0x36415e828104b6 0x13e63058cc3004e 0x159a1fbc40107ed)))) (q (q (q (w 0x8ec46649098416 0x262e4ca88dc919b 0x5942c880970c4d 0x17a416e86f9007a) (w 0x1fc40987dd065a 0x1d440a8863506a6 0x30429785390f72 0x1f7606089a88f73)) (q (w 0x1ee606087b90ae1 0x26762b2888310ed 0x3b44ce823b0ed5 0x30403f86f91026) (w 0x51c2448446933b 0x15bc1e3899d134f 0x1f743dc8aef0182 0x21c0fd81e48f73))) (q (q (w 0x1e643dc879e83f7 0x34c00580b704b6 0x330c06c83f709f2 0xa0452784df04fe) (w 0x13e430682730576 0xf961f28ae287ef 0x20321e5c4870795 0x51c0df8813043e)) (q (w 0x18041df8a4b0bb6 0x87e1e584871602 0x111c3dcc2310c69 0xc64183833f044a) (w 0x3041e5816d043e 0x18341f2856711ba 0x2dc139828107ee 0x6c0698b7f057a))))) (q (q (q (q (w 0x330c15d84f9004e 0xeec4cb8160804f 0x239c22383b51066 0xc64183833f0d2e) (w 0x121c2a386010c12 0x87e06088dd06c6 0x239a1f2cad50285 0xf921fbcbb30776)) (q (w 0x1f762578087028e 0x111a1dac3b51335 0x21c3ee83e514d2 0x18d21dac3f7076a) (w 0x262c2238a130d92 0x193c1da81c10de2 0x1dac06086090ce2 0x293c2828501036e))) (q (q (w 0x20144a5860d043e 0x6c27c8027057a 0x2dc6618b7f01a6 0x237413982bb0502) (w 0x21dc0768402804f 0x1fc37c80c11026 0x172c3068579134e 0x9fc140825b149e)) (q (w 0x36406980b704e6 0x9c49e8cc30576 0x95c0b0421f89f2 0x176c0b6833f0b0a) (w 0x28041e58a4b0c02 0x23742bb88450a9a 0x9c10f860d087e 0x9cc66180d309f2)))) (q (w 0x87e2218446804f 0x9fc01380031701 0x1e9c56687a2804f 0xaf656687628577) (w 0xaee2c883e30575 0xd4a1dac0ed0a11 0x3e58182 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1966303),(9,15975456854976208568334),(14,1139531660124422176),(19,1121499123834839191),(21,9187577560622870315190),(25,6752269527285920596103),(27,455612715245090992391564951686),(28,515043509127709532471063355532),(39,1071953480082833547),(44,8966176092743833968815),(50,626464157735231702525732356240),(57,63228026216470),(61,11678122127),(62,8966171584196203208917),(63,416),(77,8117414157133615882380),(88,8117409665079062012051),(90,9187564047074940698838),(96,129),(107,7932924208295196278922),(110,4722830383870988599310),(113,4462645157823652441288706662539409),(114,70370489212950),(116,515038975655908495610130669713),(117,1139543761397407953),(120,224852074258438),(125,222657211752454),(127,14966800409),(129,1824007880823758854),(130,74962367014719950362878150),(132,8966117539901095518355),(138,139104597401805),(140,119859250954395),(141,5111783787106347402141422176354478),(143,428),(150,4722848400468722704410),(159,157232310468630),(160,157232310468622),(161,157232310435854),(162,157231907782670),(164,1288079527045734425),(167,30790016974870),(177,911232676960712175905661231149),(178,222104838832168),(185,31131758528153741401669642),(186,11437526317883373985814),(191,10847144907794660253719),(192,747804643539490373091471999016),(198,128656887865482),(203,71939609680754869359984774),(204,73148793777319922036564137),(206,71939572589096243238879400),(210,891425031574052344718489616454),(216,126455515504777),(222,1080966175620202523),(241,71939794188743396533059756),(251,1053939631262097546),(253,4746598883509989897574609851596936),(257,1067482316853862573),(271,16711385121),(272,837755302798901281),(275,12683968544),(276,8781442908838572441643),(277,1058448728514699406),(283,13577348635934796931113),(286,1360149213027319825),(289,117277610995353480843231249),(292,33851841631294956146851856),(311,282266651374322594358569009170),(312,34456525915544701768908806),(314,828762948898070675),(325,4868293340527363209823885051658376),(332,517946396499173398),(334,133604757184693),(339,130873119857278283789303833),(349,7505090787060335931266263843266610),(350,916146356987535491015058538524),(353,3383424),(369,36269877760486248263516184),(375,136351858475160),(376,11806492698715896414225),(381,91276150149420264703877134),(386,4722884429266077171738),(402,11585118260682304167978),(403,38690238179429178918953002),(404,8191345281056015605907),(410,37478951172067865624117276),(418,851282596235452572),(419,5111711970866114490478215791067284),(425,70372502667296),(430,138554572284025),(436,11438098318468906934310),(439,8458366497383761163933457907425306),(441,133605495619799),(442,596759038655833440422230089894),(444,8486502191235264069766),(445,16711934138),(449,72846304045474636931391657),(450,8191349782456284315798),(452,139104396075209),(453,1139543212648005808),(455,1117021357562339383),(456,70427603630808318149271692),(457,10470162465),(458,1540314643162685527),(459,136351656050720),(461,8191345281055344517259),(462,157236001456153),(466,102815948431406),(467,188022327492633),(474,10403110944),(475,121510666264714),(478,12766281925974237085811),(480,1932092074401251350),(484,563013732679901244),(485,139101979762861),(489,72845344589573134576918664),(491,14228791441),(498,3758489632),(506,8966135555948537143477),(510,921139219441970303187357696050),(513,599233709365912283561411625098),(514,63779392733266),(515,66498779342142890883367052),(518,959370085461631116),(521,1103480874954039442),(524,343),(525,188022327492630),(526,11806767490319634137144),(527,62126165450784),(528,1085496717980573866),(530,68723436552224),(533,16711868620),(535,3440768),(538,119857237147681),(539,14430077081),(547,10470228001),(549,576524531696025650),(550,12765664863547799822362),(551,1558296054712582170),(552,1558295504352788506),(555,4722888963654446407730),(558,463901001410535438),(561,1288055334098911249),(562,999919527893614667),(569,8486322008206566809616),(572,139103053766856),(573,121510733349021),(575,32038452888361113923944458),(580,1121518366965891229),(583,4026925088),(584,8965964399368870363290),(585,562999985160183840),(586,1540294300586926150),(587,9335137998015013953709),(588,62870636662092568835793031),(593,2147663886),(597,16174997679),(598,15772401710),(603,132506050601113),(610,287),(613,891425031574052344718489354278),(614,128106460790951),(615,1179681),(619,59822521210098784730594229708680224808),(620,413),(629,2147696662),(630,623996742166819330510323900585),(633,9335137999664617070768),(639,1085495617529675945),(643,5111781311226268831380319266767016),(644,10133700634),(646,26391433445390),(648,777498282214116557287411892239),(651,576519582752784426),(656,5111756550611651460795689235464346),(667,37783101318056363772248104),(669,33853944816841031007174696),(670,37480722275684918531293224),(676,1139539913509036205),(677,8892402596457726746766),(680,9335169526511544410281),(681,73450914551757489952866442),(683,133605830647955),(694,1085494517749383337),(715,9187573052623585460403),(716,1121528813870096557),(723,842274846687953050),(728,921066079466777105720622407732),(729,117661167575183),(730,162181455118376),(737,9335174029561348661427),(738,1139545409590984885),(739,9335169527061702738093),(740,981886983817609243),(752,11806492730052850417711),(753,1121530463808970936),(757,128653330300961),(758,114852565094406983399596124),(760,8458366497383761163934009743867930),(763,1103503417425625244),(770,76473561182725833286451372),(771,96723215973969597569564704),(772,3539072),(781,213856219643910),(782,13651153631026661179442),(783,216055242899462),(784,218254266155014),(785,213308745809960),(786,34456636623030742931537938),(787,222652312666118),(788,224851335921670),(789,224853617901608),(790,3449143),(791,3481969),(792,3514655),(793,3547451),(794,70372771102752),(795,2269453),(796,8633918495294235951155),(797,1697181528371671154694),(798,1089987120515678387),(799,8781690607368437637255),(801,139103120334993),(802,3383583),(804,4722848401019082522671),(805,2482463),(806,74962293218737005958398120),(807,3547423),(808,216057524879400),(809,596759038692839543301761269936),(810,220455571390504),(811,61479310120983581885907971940762877992),(812,3187015),(813,8043627195683594010770),(814,120960977617050),(817,138548935098401),(818,3186987),(821,3383599),(822,747788327911460538984306098190),(823,68723436568618),(824,3547439),(825,8892389112049942503569),(826,3186995),(828,1288129554824822798),(829,4026990624),(830,70372771168288),(831,1139543212648317098),(832,3547447),(833,931042139757982528365619109949),(834,16175128791),(835,576493741612089370),(836,563016481593065532),(837,576493740806553617),(838,136355885244595),(840,9335169527061367193785),(842,8965964399369407144070),(843,3547457),(844,8486524694388450672815),(845,28110587807869520008265734),(846,218258695880776),(847,432),(848,1441220604195176496),(849,224306009833544),(850,1288077325875019802),(853,70376865202232),(854,8966203118737228734638),(855,328071750991315124192989145659971424608428),(857,3383639),(858,10552519497145680920598),(859,3449175),(860,3514711),(862,563013731203301405),(863,3416411),(864,3514715),(866,576529479028670523),(867,157239759601690),(868,16912711741),(869,222108463186019),(871,1277985),(872,3449191),(873,3481959),(878,2596413366571885129873384928395282),(879,3416427),(880,103916399558813),(881,3481963),(882,846779546229514374),(885,492749472607348385689250130003689879191592),(886,124528251822921401642516505),(888,1360219038525284394),(889,563012083009585200),(890,101716906614955),(891,576527280341049400),(892,3416435),(893,3449203),(895,297140974715045566830726447156),(897,4612231017761558331496),(899,1094503917638443206),(900,73450729886136376067539078),(901,62126433763345),(903,71335294344913888814252206),(904,8486326530506415587471),(906,8855473083357954695207),(907,576493741612023834),(908,10200997911),(909,66524144861216),(910,1094503917571178700),(911,3408000),(912,420),(913,3473536),(914,11806492700365767835677),(915,1094478076094898315),(918,67103500542408130997485714),(930,136351656902713),(933,117659959230487),(940,1116992773615460380),(950,131953073455153),(951,9150639005139001606187),(954,576487143736950822),(955,72540271813602438440763414),(984,623996742129952887596410413112),(988,97315369484320),(991,71937986182618902122774670),(994,9150639029324163661929),(995,138555110080629),(997,4685689757393953524968308997357594),(998,842273747041968275),(999,2629919),(1000,1035930179346415677),(1001,1288079525166710806),(1002,103366643605651),(1003,1441222253462618141),(1004,3449209),(1005,4722636725237714173966),(1007,1693419988130340967),(1008,1035947773545725979),(1009,3506304),(1010,4722776342875020197913),(1011,68727597850680),(1012,1288061931168702486),(1013,1099011914909311159),(1014,1693423836756607001),(1015,3099395317540793450536),(1016,70376865300536),(1017,4722884455657577693222),(1018,164378196393990),(1019,100617260703894),(1020,66528239034471),(1021,100617260548153),(1022,74962256325246109491986630),(1023,8966117539901095993546),(1024,576491542320398358),(1025,131951865233441),(1026,1058448728514674830),(1027,11142297321521979711530),(1028,828762948495417479),(1029,41875550224941885146564326238527291406),(1031,1094478076094898346),(1032,1441214006924009504),(1033,70370891874326),(1034,1080949679992578107),(1035,101167351095319),(1036,576510784042172430),(1037,11142315338119512449038),(1038,1094477525801844870),(1039,1396182408629731366),(1040,9003105606939157643476),(1041,1135043461982617785),(1042,576524531696156754),(1043,601692661014597148005957599258),(1044,1085496714558021771),(1045,55012618834602977764950150),(1046,76473561178222231981219978),(1047,4611951757196500664346),(1048,175925887434784),(1050,9335137999664885547210),(1051,28455182449),(1052,1139513522008596634),(1053,97315369451552),(1054,3416379),(1055,563012083009732650),(1056,102814874558598),(1057,74962293209729256948105416),(1058,16980353224),(1059,8781690611216795689130),(1060,3481903),(1061,38687840089184949303033870),(1062,544999330613231648),(1063,563012079788089376),(1064,316950433453550337364362461206),(1065,2547999),(1066,1116994966062047287),(1067,1040432131183337622),(1068,9335052420824927125704),(1069,3416445),(1070,842269349062525062),(1071,544997681010171936),(1072,1139547611231699122),(1073,139104395960529),(1074,136349911810081),(1075,1044962120432017583),(1076,1040432130981970062),(1077,8929260079443331440723),(1078,138548934582331),(1079,1058448728715903022),(1080,1035930179346415643),(1081,842274297670213779),(1082,132507124703408),(1083,111834567592453645356679218),(1084,94905289007702009469853725),(1085,62126433886240),(1086,188022327492663),(1087,76171219038350535755694252),(1088,623994626362167563072124059817),(1089,8634076146023963771018),(1090,8486484158686758821927),(1091,33853944816850376856051752),(1092,4722884429816101527578),(1093,16040878255),(1094,1918659564040838266886),(1095,32340684347767820887670790),(1096,4722929496602325114972),(1097,11142315338119445266446),(1098,71939720181062681064751242),(1099,136349642858551),(1100,10552519497144875737120),(1101,13208332681418425950255),(1102,1071985919098314891),(1103,1071985919098216587),(1104,11806461172968749006865),(1105,8043483048051938164750),(1106,10552375365460568571926),(1107,6899906536868590977174),(1108,1139544862318485724),(1109,1139543212648104124),(1110,136355885498548),(1111,8191345281055680061587),(1112,139104060407989),(1113,58830449360938),(1114,9335169527061367455956),(1115,11585073225236054728730),(1116,9150620988537844391975),(1117,116010826260627),(1118,481918149437308975),(1119,1085497268072218825),(1120,1099011915781652655),(1121,138546586230899),(1122,1751941487941246982),(1123,131951059410991),(1124,14020088508102268911676),(1125,1094495120404078731),(1126,13577366650333239574575),(1127,14832853192),(1128,76171292834334579537576138),(1129,626472622208523650349258932396),(1130,999919527894032538),(1131,74962293218737005958660296),(1132,16443343048),(1133,1761484),(1134,2040012),(1135,837755301188075542),(1136,1288149352677900310),(1137,136351858401432),(1138,576491541783379985),(1140,1035929630799093894),(1141,70730351788215666627207306),(1142,146093548989188213653976989702),(1143,1135043461982617789),(1144,136355885326525),(1145,16174973137),(1146,1094477526070509718),(1147,76473708761184222754242733),(1148,1094477526070542490),(1149,122060556279968),(1150,139104060407869),(1151,139104396075212),(1152,1085494515534741673),(1153,133605831188693),(1154,139104597270716),(1155,999917328870744214),(1156,1080995317913796655),(1157,1288077324331466777),(1158,1094498968359362743),(1159,16980582623),(1160,8781713157805590659281),(1161,26391433527334),(1162,8228076619823022727337),(1163,1071953477867257895),(1164,891425033308082321392344514600),(1165,1121528813870252208),(1166,1671321),(1167,1819487788522111016),(1168,999920077045473433),(1169,1139547611097522381),(1170,96722588789161495926112288),(1171,3209985700644520198170),(1172,8966176068551893532811),(1173,1085494518957400233),(1174,71939757254709658328088714),(1175,1288061931168702478),(1176,100616656593031),(1177,837765199746654355),(1178,117657945956491),(1179,1396163716999209010),(1180,6125540257300004097690147737665578),(1181,8486331036855090659496),(1182,16175161566),(1183,9298001285247925452954),(1184,13208413754460270772294),(1185,824256049930616982),(1186,139102986346675),(1187,14315231909132372639788),(1188,1121529913046130869),(1189,15772475614),(1190,8966176093294126874824),(1191,8781695141208057888968),(1192,1139547611231781084),(1193,623997044361407791257462661287),(1194,1121529911972389045),(1195,65893393987035604089716874),(1196,1139532765475348633),(1197,8781713157805590659276),(1198,9335147007963584700620),(1199,139104530301141),(1200,139104597409992),(1201,851278747542053002),(1202,1693481561586868340),(1203,1121528814205984976),(1204,11806425144171730042905),(1205,828762948696744074),(1206,1139547061408850073),(1207,73148646126798443791212718),(1208,72846303851798961763590289),(1209,1121528813870252205),(1210,36271648864101102483046444),(1211,172627285393437),(1212,10551947485560401297437),(1213,1139533316036714669),(1214,133605831123122),(1215,16175128798),(1216,76171219038350535755956365),(1217,9335151511563212128465),(1218,9335151511563212128460),(1219,15090724729618744590346),(1220,224858516987944),(1221,136904097112209),(1222,14631461015),(1223,8633923006042299809964),(1224,3911169165215450349574),(1225,1085489570752209041),(1226,122059549286545),(1228,8929066404873044705419),(1231,264944558653512676857186967592),(1232,1441220608355901472),(1233,70372771168304),(1234,8486331036855090684078),(1238,1094477526070108243),(1239,9335169527061367193780),(1240,1085495069049110694),(1241,76473450493254742402875596),(1242,1666430276203339874),(1245,8781690634857772146863),(1246,1558314196654506013),(1247,1139543212648267957),(1248,544757697290793403921059741836),(1249,37480832969660159670714408),(1250,1139547061408858332),(1251,1666456664482406450),(1253,1085498367919333552),(1254,1819522973028483112),(1255,76171477315286115515269330),(1256,824256600088977543),(1257,1139544311555612853),(1259,15906463915),(1260,1085496717980950733),(1261,5111635216467800335646038409986182),(1262,4722884447410435317786),(1263,9335137998014074421417),(1264,12765664862997775466522),(1265,1071983720075436198),(1266,74962367014719950362837190),(1267,1089975025887764626),(1268,8929066404872709161106),(1270,7674696810111240904840),(1271,1058449279075721355),(1272,73148203431966121018425546),(1273,1090000317138518221),(1274,1085489570752659616),(1276,9298244509318174605513),(1277,130304208887976),(1278,1094477526137757862),(1279,71939646596776408078729384),(1280,1139544862318362829),(1281,8929061901822569136274),(1282,13577380161132188794927),(1283,1810641),(1284,9150638968851158327395),(1285,11806492736649853075488),(1286,1441220604195110944),(1287,76473745650164369345388712),(1288,76473487157030168680571050),(1289,16106528815),(1290,842273747780214938),(1291,134702456807590),(1292,8966176069101918019757),(1293,599232500440088165882096926854),(1295,139104597278893),(1296,1067475172176052429),(1297,1094478076094898330),(1298,1121529911972421813),(1299,139104060399804),(1301,9335174027361318961352),(1303,224857711607857),(1304,13208413748962376736809),(1305,1288077325875019790),(1307,1094477525197996179),(1308,17531416866987303042629638),(1310,9335169527061703000269),(1311,130306356682952),(1312,5132063722038993922395282962063532),(1313,1540294300586926102),(1314,1080994218401956011),(1315,139104597410001),(1316,16980582621),(1317,1139547609822265504),(1321,9298276039463032750258),(1322,32038674276311596202786826),(1323,1085496717980688557),(1324,1058448728716075162),(1327,1071953480081825807),(1328,930968692939103469410059976756),(1329,13577348635934797389871),(1330,14020966716625668972576),(1331,213308745850927),(1332,14832697501),(1333,11806492700365566509081),(1334,222104838873135),(1336,102816485294234),(1337,16309305557),(1340,133606435250389),(1341,119861130453138),(1342,76171477315281164759916679),(1343,136905372819688),(1344,8781695141208057569449),(1345,8670987650769452613770),(1346,1094478076094660755),(1347,71939831077705953421156518),(1348,9298276039463032791218),(1350,103366643761299),(1353,1288079523354746894),(1354,1094495120403939478),(1355,1103514961828012178),(1356,9150670557827942441133),(1360,8966135548799832473746),(1362,1094498968963571890),(1365,73450582456316567458594962),(1367,1040432681274695830),(1368,1135039063399309484),(1369,765696606766293043),(1373,164380478373928),(1376,11437499272096421175334),(1377,6369444173129812637842476311650351),(1378,1085464278964977830),(1379,102816283992218),(1381,8634058074443668545626),(1384,1071985919098724522),(1385,8781690634858845749382),(1386,9664061455),(1388,8966189605742276296870),(1389,102816753819818),(1390,995415378779332754),(1391,9335169526511208620205),(1392,8781492448434943377550),(1394,15772401839),(1395,9335146978823103701131),(1396,136355080093864),(1397,1085498367650988208),(1398,15503966383),(1399,131957099831405),(1400,73450730043779953600913542),(1401,968374537145409671),(1402,8670987648018593210506),(1405,16175194339),(1406,1139547611231781052),(1407,8486321992267675230262),(1408,9335151511563211866284),(1410,122609775304850),(1411,788223404620783751),(1412,1071953480082710663),(1413,8228076619823022727334),(1414,1085496717980590253),(1416,1067475718978773158),(1417,71939720181063231424790694),(1418,13577348635934797389872),(1419,76171514199768713148104873),(1421,1135039612953878729),(1423,1121528814205984944),(1424,1053963273782313164),(1426,74962293209714411527602344),(1427,1139547610761617589),(1429,1139544860908757149),(1432,8043744303020015943879),(1436,1646745),(1437,132505177284623),(1438,16175055023),(1440,8634098642579275219111),(1441,120407261946010),(1442,14832853207),(1443,13208386729564038815782),(1444,119860794843274),(1446,74962293209700666021634215),(1447,74962256293718160435437736),(1448,9298276032309361516649),(1449,14462490573459618586630),(1450,9003105614086855344295),(1451,76171182144862937689718954),(1452,8892389086209204658342),(1453,120960977551514),(1454,968375087236792473),(1455,72846562340433964538658987),(1456,1949911),(1457,1245217),(1458,1139543211641249949),(1459,75264524642109965081100456),(1460,15973703895),(1462,842273747646120104),(1465,7626800101776549144912080545464376),(1467,8191345281055143190685),(1468,6899906535768945041562),(1469,1094477526137757831),(1470,6899911046515666509959),(1471,101167351849095),(1472,136899332292742),(1476,1058470170803429546),(1478,16322417233370934451429382),(1479,968375087236792467),(1480,1040432681274720431),(1482,601709892007997355495731306649),(1483,11437499272096421175318),(1484,136901614297260),(1485,1139513522210095258),(1486,824254950418882710),(1488,126456051392551),(1489,119857236893723),(1492,1396163716999208998),(1493,6125438744705404038538038238920710),(1494,11806492730052850343968),(1495,1441222253529718809),(1496,11437247068317056942099),(1497,138554573168781),(1498,96723363782084074471358512),(1499,1080965627274182828),(1502,837769598330101899),(1504,1076485117055426698),(1505,56825417187140971892138077),(1506,8781442908838773768327),(1508,36272091640024608841080881),(1509,747805852612901954708832616486),(1510,98967926202513),(1511,1040432681274515591),(1513,63145794043468081231188187460934246448),(1515,8781708649254805168267),(1516,1914089222441812010),(1517,213858971246598),(1518,132503232192687),(1519,122056328028305),(1520,8966135553199758000274),(1521,1071953480082833423),(1522,4827792911429812183138106617438374),(1523,792729753094307879),(1524,213858702778378),(1525,9335137998015349260457),(1526,1085498367919423664),(1527,1085464278963937319),(1529,1121528813266370720),(1530,122060555886737),(1531,1139547611231649980),(1534,1085498366912757936),(1535,767614100285683728870908674075),(1536,136189122091238943172161781766),(1537,16624648692778191305195530),(1538,2176950012070290743302),(1540,222654258888719),(1541,11142099159290017587238),(1542,950361788171845811),(1543,851283145454321821),(1544,139104060145821),(1545,73451025250240728497700998),(1546,8781713157803979694253),(1547,1071985917487882413),(1549,9335137999664952344752),(1550,10552375365464662663200),(1553,1010267275345448851108805279782),(1554,7261399777570449922909246547361830),(1555,103916131229862),(1556,234214121812410383),(1557,101167352037399),(1562,130304678666394),(1563,71939609680763665520124038),(1564,1071953479478657070),(1565,130845172359183),(1566,11806492734449621663761),(1569,842267148361449518),(1571,1824007880018452495),(1572,16643465271),(1574,76473745663672971553325268),(1576,589329584920792334981152489639),(1578,1139543211641364653),(1579,1116992772810154000),(1580,792356585258722914493660520480),(1582,1080983767806246939),(1588,10469482555),(1589,100616455241785),(1591,767539751347786437475766157322),(1593,792357796324418884868403224608),(1594,120409073868934),(1595,134702188298408),(1597,119859250946183),(1599,601707171445247327774319198361),(1600,851283145454321692),(1601,16644489273),(1602,1139540462795194525),(1603,111829881506892948957519927),(1605,98967926169768),(1606,128105185681579),(1607,108203104088588605979025455),(1610,12214525975),(1611,8855491099955487432747),(1613,138554573144173),(1615,465519862336850895076083253388),(1616,626472622208528154501192302766),(1617,8965959893569615552647),(1618,1135043461848514770),(1619,1135026965348057115),(1621,9298212957725321977899),(1622,14631256091),(1627,1062978719843737770),(1628,73148203431966121018425504),(1629,1085489570752233625),(1630,623994324130726197704858771626),(1631,8486484144393913065499),(1632,1139532766213963936),(1633,842273747645841542),(1634,9298212923639857995875),(1637,1360149213027319846),(1639,6936818045460759527558),(1641,56825306493165181198278796),(1643,8966153571994233585811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca1fbc1dd196d 0x208227cc60b16d2 0x114e481859b08a6 0x14063c7892f0ed1) (w 0x1dac161868f18e5 0x27f2282c0c1088e 0xe044ba45778316 0x16460ae808a8af3)) (q (w 0x23ca2d3c1af0b4d 0x172e2f1891b0816 0x178e0b681831625 0x1e9e40988170d0d) (w 0x335c3eec475022d 0x7f434886011446 0x9c16241d783ae 0x294c0ad81d68d23))) (q (q (w 0x322c2c285dd11c6 0x24ec2ce880f03fa 0x294a0ebc28102ce 0xcf40ff85850bba) (w 0x59c49d81d7040e 0x16120ebc2810b3a 0xbac0dd8a530bea 0x13b22eec59d036a)) (q (w 0x6cc2c285f51702 0x2dec4fe82c1134a 0x75c4c7816d0bba 0x25fc66b86ad127a) (w 0x25f4479859d167a 0x75e306828115f6 0x263c2fb848911e1 0x294c1e5891c8bbb)))) (q (q (q (w 0x59c49d85df11c6 0x23cc0eb89f50bba 0x2bec356859d12fa 0x183449e8b3d12fe) (w 0x3044d141d78502 0x17de0108ca28bbb 0x1ab63e681f90fa9 0x4fc46580fb0f25)) (q (w 0x169a406c0b7126a 0x2240bc8f903f2 0x2f0448648338faa 0x1c3e680a50d5a) (w 0xb1c40b8a228d5b 0x1c223e6c2810582 0x1f342ab888b09a2 0xa0400286ad058e))) (q (q (w 0x2e407387488d5b 0x2b540a6813f0106 0x2f2c01f86670c42 0x1d74322866b1996) (w 0xcec10281ff0d1e 0x5b4425835503d2 0x203c56d823b0632 0x2c285851f0f32)) (q (w 0x23a425d81b10e22 0x30444584d10ed6 0x5bc30681d705ea 0xb1c16081af0592) (w 0x39e3e680ed0502 0x29f2268c5290acd 0xa8c0b6833d0bbe 0xb1c16081af0b3a))))) (q (q (q (q (w 0x28642b3451f8502 0x18340ca816d0a3e 0x167415182c7035e 0x1d7228fc2810582) (w 0xcf43c9879f0d7a 0x1c9c08581130a53 0x75c28f800902da 0x6bc3e6860d0d5a)) (q (w 0x168c48683db058e 0xb04073859d0546 0x31d4294451f8502 0x63c407816d1082) (w 0x168c151851f0446 0x39c486859d07b6 0xb1c16087cd035e 0x2dea073c60d0502))) (q (q (w 0x1e4c20e8c750592 0x191c322836f0d1e 0x1d743cf814d027e 0x24fc07683190182) (w 0x5ac19e82810676 0x2d540cd436f816e 0x5a41528c271182 0xa9635680088337)) (q (w 0x1dac34586430e65 0x44c1a48be11116 0x30406d82a50216 0xdbc18c80b70d5a) (w 0xa04306819b01ce 0x222c3bb876a81b7 0x2b9c26842a58182 0x111c152859d0bea)))) (q (q (q (w 0x2dc08580550692 0x66c0eb836f0632 0xc2c07682810c1a 0x2407380db01aa) (w 0x159a06dc60d0d5a 0x23e4004892903b6 0x18340eb86ad01b6 0x2034330818081b7)) (q (w 0x1c407688f90382 0x191433587db027e 0xd543a4868f02a2 0x62c4fe82c905d2) (w 0x5b4004823b033e 0x13042b2876b0f32 0x304154819b01b6 0xc6405b86ad0502))) (q (q (w 0x75c30680e706de 0x21344d683a681b7 0xd543ce868f0d66 0x1e4411d82eb02a2) (w 0x3043cc816d0e92 0x6065bd876b0592 0xbac0a8884d0f39 0x23040b687490b46)) (q (w 0x36416482a10302 0xdbc06d8b7b01a6 0x18340eb82810632 0x3943a440db81ce) (w 0x288c07680b70182 0x36c393883301a6 0x5ac50840db81ce 0x39e27f8aea81cb)))))) (q (q (q (q (q (w 0xafa0c0c87506c9 0x624175819b8d22 0x102c0758cb883af 0x8ec64b40eb9982) (w 0xa9624f87fe8543 0xca21a4c5b70b35 0x13e42294329893e 0x10761b1895c86df)) (q (w 0x28f213ac2e504e9 0x184c505445388fa 0x134630c8bac893f 0x25c227cc5650c7d) (w 0x126c66044ff84ae 0x14a62b28a808a3f 0x30f22b3c00711d5 0x80c1fb45df8c2e))) (q (q (w 0x183e30788508407 0x25b2279c55d09e5 0x184444846178886 0xdd62af83748c23) (w 0x38a30cc6191249 0x9441c140e382b2 0x14862b185208707 0xd621aec35d0f61)) (q (w 0x185437b463f8182 0x19162ad89b28c2b 0x46a309c6130d89 0x774290411b8aba) (w 0x3a60ac80e88a43 0x2ea21aec5cf06b9 0x8c45f146619876 0x100447f8b208cd7)))) (q (q (q (w 0x147c24d89f5079e 0x60e0c1876a879f 0x1602345c1d91505 0x2382254c60b0952) (w 0xaec43546918c62 0x8aa15dc44b0df2 0x14a2359caf5113e 0x14a6586816d09ea)) (q (w 0x15242a98bbd14a5 0x5b45a781d50406 0x149a294c4b90a52 0x20a412685811692) (w 0x256a293c54503aa 0x32342be45598ab2 0x2b442a189110b02 0x2a0c44e83128d7b))) (q (q (w 0x12409a46c58c16 0x4ba024c11d0232 0xb843c64347868e 0xe8c1e246f78e8e) (w 0x7560ea85528747 0x148a2a9c86d0f05 0xeee30583c30776 0x1682384c1d702d9)) (q (w 0x250a142c3f1050a 0x124c3cf43f1835a 0x472388c7830f26 0x74c117404d809a) (w 0x1e208ec60b112a 0x9c20e9c005000e 0xadc15a8271851e 0x1a46348811e8eef))))) (q (q (q (q (w 0x1f023d8c8550ee1 0x17323edc77d05a6 0x81c4a847ff8816 0xb4c24f420797ee) (w 0x1e0c3f28748901b 0x1f9606087930ee6 0x182c2c081b70af9 0x12ec5a08be48afb)) (q (w 0x2caa40bc1670c16 0x12409748338b7e 0x196632c86d48093 0x148e29189fb0a55) (w 0x215a182c0c10609 0x12c425e859304b6 0x2024004452b8b0e 0x1de2404c2e504ea))) (q (q (w 0x158c3b5484b819a 0x16ec4a4802a90a3 0x215643e87728b77 0x10c435c1eb08fd) (w 0x203a436c30105fe 0x1a5243ac72703ca 0x245243ec33f16f6 0xcfc223489184a2)) (q (w 0x23860878b429197 0xe8e1e880610745 0xf4624588fb11b1 0x247246cc99511b5) (w 0x1fa1e9c03507a6 0x3044ee485b90b6 0x23a6060872291cf 0x23a2475cafd0f35)))) (q (q (q (w 0x1f5432d48f18da6 0x1f5612680008cb7 0xd622e4cba30b91 0x53418f88a30a22) (w 0xd6630486330d2e 0xc0c3b581c90f2d 0x463483590a82 0x182431987830eba)) (q (w 0x126c2e480c10c16 0x1446250860106b3 0x1f5c3b982c90f4d 0x1d743cd8ab3029a) (w 0x1e0c38b86870382 0x30408c86090d2e 0x144418c849b0b92 0x144664a88128233))) (q (q (w 0x22c44af834517d9 0x46400083590c02 0x1c5a08cc4a10c16 0x23cc2be43458392) (w 0x3fe07f874886b3 0x22becb650001 0x257c4ef45518aa2 0x228e00085c98a82)) (q (w 0x194458c0611239 0x3fc0ad84a1026a 0x2bac00049118232 0x16f430581b50376) (w 0x5b248ac4a10bfe 0x46445689150afa 0x46248ac4a10bfe 0x136a2bec4a10afa))))))) (q (q (q (q (q (q (w 0x1bc40b7876f12ca 0x10bc33887d90432 0x4c463d83770c12 0x1554463835f0786) (w 0x56c24d849d0c16 0x2b5410585a30182 0x10bc2a6891c885f 0x128407f85ff0c02)) (q (w 0x31ec098442f8232 0x155422083770786 0x2a1c0db825109b6 0x182c217876b030e) (w 0x3fc0ad849b093a 0xdde25086010232 0xddc25c8b951541 0x1940578b05093a))) (q (q (w 0x16f408c80ff02b6 0x2e721bbc4a10bfe 0x5bc336442f81c2 0x2474070854d058a) (w 0x10bc3b58ad501fe 0x2bc58284bb1542 0x182433885bd00ca 0x15f40b680c106ee)) (q (w 0x18042ff88ad122a 0x128408c80ff02b6 0x2be2a0800080cb 0x196250860100ca) (w 0x214098809b0099 0xd448e83bf0786 0x18042be816d00ca 0x3fc0ad84a10936)))) (q (q (q (w 0x16cc26d404d8232 0x23425d81b7035a 0xefc1e18821010a 0x17d448e835f06c6) (w 0x56c24d849d0c16 0x19607f80350232 0xe8c04280510789 0x257c48e83d700c2)) (q (w 0x56c250849b00ca 0xd607f80350232 0xd601a85511145 0x133c28882e90f4d) (w 0x5b401a8783195a 0x3fc24e87910936 0x1341a183190182 0x54c39b40358232))) (q (q (w 0x28f448e80fe809b 0x1dca01ac0350942 0x14605b80cd0fee 0x244201ac0350001) (w 0x3fc0b583410166 0xdec01a40658232 0x144409403580ca 0x128451e891c80a3)) (q (w 0x1e6a032c90f0002 0x26e3c8879308ae 0x3043d487ed0e99 0x1e441ca879a81c3) (w 0x1c1435c806501c2 0x168c06082c30fc6 0x243c24d84a10bfe 0x24ac43b4065893a))))) (q (q (q (q (w 0x25e4028877304b6 0x1e4c3ae80f5029a 0x14606084bf0f22 0x142070c91d088d) (w 0x1be406087e30c62 0x5b424e849b00fe 0xd40328339067e 0x1ee45f540518002)) (q (w 0x12f418c833f01c2 0x26fc060860102da 0x28f402885410c8a 0xd4250849b0002) (w 0x1fac6414051921e 0x8c41ab80e70b7a 0xc6430486350d2e 0x5b430580e10182))) (q (q (w 0xcfc48780510672 0x15dc62c4065806a 0xb241ec86af0ed6 0x1a5c11883570ada) (w 0x19425d86090c6a 0x127430585c901c2 0xcfc18c8051121e 0xd4060833902da)) (q (w 0xd8c2a6835880cb 0xd419c816d00ca 0x196c3fb40658002 0x2bc30040e18502) (w 0x1b12057c4a100ca 0xe5a07fc30f0b2a 0x39c1188257099e 0x16f430080010a9a)))) (q (q (q (w 0x1942ff85bf02da 0x243c028860b0942 0x1a540da8b088233 0x1fdc43a80e110fa) (w 0x5b405781190502 0x14403285ff0b7e 0xd4250849b0c16 0xd6250803512f6)) (q (w 0x22b4028c3cb11b9 0x26ba032ca1f02d6 0x14619e816b00a2 0x204c3c880b70709) (w 0x1e4c3cd814d13ba 0xc4c1fc80ed0eba 0xd402881fd151a 0x119c19e83cb0182))) (q (q (w 0x19423a84830916 0x180424587dc80a3 0x1c9c51186ad03fa 0xcf4028860d101e) (w 0xbb45e74051806a 0x1d54321873e80cb 0x2bc2057c15502ae 0x1d0a070c005093a)) (q (w 0x302c311411985c2 0x55e16582cf14ce 0x131a1abc0c71761 0x1af21acc1ab0346) (w 0xaac350437793b2 0xb0c32487750d1e 0x1e1a1bdc3210392 0x1dea1c2c7890966)))))) (q (q (q (q (q (w 0x724403439595fe 0xf1622988fe8747 0x2b621e5c6db09dd 0x19a40e743f98ac2) (w 0x114e22088ce885f 0x1cf222bc4c50289 0x12dc394448382a6 0x13be0a88153098b)) (q (w 0x8b22a8ca790e39 0x4a2b6c55f169a 0x7ea2bbc23900da 0xaec38f41fb83ee) (w 0xb1c0dd8b6c8577 0x5443aa457d858a 0x15de2bb86088b2b 0x1f4a2d9c6b90835))) (q (q (w 0x1f322dfc49f0f9e 0x24345f080a9014a 0x93456240a58502 0x190a054c18f03a2) (w 0x12cc41f45c9806a 0x190e12383528beb 0x262435185ad0fe1 0x13a4161868f06aa)) (q (w 0x16b616186ef0ae2 0x19261aa856b0bdd 0x2d5a292ccbd0a49 0x91c39d42038406) (w 0x19b62b289ba8cb7 0x16c2357c27717c1 0x28bc2c485b18e02 0x14bc19285130cde)))) (q (q (q (w 0x182431988370dc6 0x16c235ec3210792 0x1bfc2b845b1945e 0x144c33786bd0b12) (w 0x20dc371862f064a 0xf241ff86090c66 0x14bc30983af0642 0xc941c0899e864b)) (q (w 0x1bcc2b882cf075e 0x1a5c41b862f0d42 0xc841e483ff0c12 0x2f6a192c52f0c26) (w 0x1ae0a1813f00d6 0xe0606081530c85 0xf44206805f0c09 0xd4257899507ae))) (q (q (w 0x29ac60243d18916 0x7742b18202881b 0x52e0a584628407 0xd4a231c48116ed) (w 0x239216ec23505ba 0x2ff425743538182 0x15de06085768b13 0x18021d8c3b10a79)) (q (w 0xbe4159453d93ae 0x182434080bd1026 0x152e2af854a8c0b 0x392309c0c10e2d) (w 0x2d7a072c1d100a2 0x182c1c1890109ea 0xa6c42b464384a2 0x19f417c88008d7b))))) (q (q (q (q (w 0x248233ec0c11026 0x30435546c58916 0x2406888e28d57 0x158460941e783ce) (w 0x98c1f085928dc7 0x1b9c374861b0d3a 0x6a42b5853f1386 0xdfc020801103e6)) (q (w 0x19c45a3821b0eea 0x1be439186d30c12 0x12cc28b83ab0e3e 0xf862d283c884c7) (w 0x2e4228bc55f0ed5 0x54c212453f84b6 0x2fbc17f4609848e 0x99c34086331582))) (q (q (w 0xfe61fc879a8d3b 0x1e6a193c1c9064d 0x290458046e7954a 0x121447984888dd3) (w 0xf3e23a83ce890b 0x1bce59c88451975 0x1e6a37fc4750cb9 0x314426a45a18b42)) (q (w 0x1c7601a860c8e2f 0xc020a5c64b0295 0x16ca191c32304c2 0x3cc3b345b387b6) (w 0x1c8e5ef873e8c97 0x1e6a393ca370f35 0x200c31a40e181c2 0x1cf6060878b102a)))) (q (q (q (w 0xb6c16f853717a5 0x1a8c51780c106aa 0x2b431b805a8a6f 0xf740f9803b0102) (w 0x48c09085f314ca 0xccc23689bd0c6a 0xb0c38986410d1e 0x524549871f0d7e)) (q (w 0x204c06287e30c62 0x113a01dc0c101ea 0x190435f8123075a 0xccc161871f0076) (w 0x1d74060846d01ea 0x1b3c3c8879f0f26 0xee24d8035093a 0x1ff44ad857b1055))) (q (q (w 0xd841b181df113e 0xa7c13e88210012 0x61c25c860b0a52 0x16e24e86e3099a) (w 0x12e430581050ab1 0x295c27a816c8103 0x2b625c849d07ea 0x211a082c0750ed5)) (q (w 0x3042f041218c16 0x52619d803a8247 0x3fe24d81d901fe 0xb0e0a981510e51) (w 0x175a199c6090f09 0x1aec38683a7135a 0x183c3cd8281054e 0xa9e06080bf05c2)))))))) (q (q (q (q (q (q (q (w 0x20921d6c7c50f6d 0xf7606083e30b4a 0x113e08083210601 0x11b63c589410f0d) (w 0x69c13382cb10d9 0x14a61268b58899b 0x16ea2acc2e91121 0xfb43cd45bb8972)) (q (w 0x9de13b879a87db 0x1e6a13dc27b0f35 0x16743cd427d84fa 0x166e2cd879a8b3b) (w 0x1e6a2cfc59f0f35 0x20743cd44b98972 0x12fe2c384be8bc3 0xd521adc0c106b5))) (q (q (w 0x161c14443558182 0x16de2db879a8513 0x175a2dec5bd0f35 0x3042ec45d78182) (w 0x174e06085d28bb3 0x1e6a2eac0c10ba9 0xfac3cd43e987d2 0xfce1f9879a87d7)) (q (w 0x15ba2b9c0c10ae5 0x3042b8456f8182 0x17be06085ee8ae3 0x1e6a140c2810f35) (w 0xa0c3cd45b98b72 0x15d606085748507 0x22b225ec5870979 0x23d43cd45f38b0e)))) (q (q (q (w 0x18d64aa879a8c1f 0x1e6a31bc95f0f35 0x273c3cd441d883a 0x1a8e2c388b48c83) (w 0x1fc235dc7070f35 0x240c3cd46bf8182 0x1c1e4be879a8dc7 0x1e6a386c58713e1)) (q (w 0x161c4f9471f9042 0x1ee62c389c48eeb 0x1e6a3e2c9e50f35 0x30453547cd94e6) (w 0x426084879a8f9f 0x280a3eecaab0f35 0xac3cd47e38b0e 0x1fae468879a8057))) (q (q (w 0x1fca3f6c5871331 0x2a143cd47f18182 0x1fde544879a8fe7 0x1e6a3fec8610f35) (w 0x294c3cd48019182 0x20764a6879a9027 0x1e6a2e3c5870b8d 0x203c3cd482196f6)) (q (w 0x20964fe879a901f 0x26ba276c4ed0f35 0x161c469482b8b0e 0x20fe512879a906f) (w 0x1a1a423caa10f35 0x209c3cd46878182 0x3045d748278182 0x21d654a879a90c3))))) (q (q (q (q (w 0x1e6a43ecbf70f35 0x2f843cd489193a6 0x3042f8879a9147 0x22b62c389528be3) (w 0xbc20b1c0c102c5 0x3045b942f18182 0x230663f879a916b 0xd72444c0c11111)) (q (w 0x30446f435d8b0e 0x23462c38ca0919f 0x1e6a469c5871435 0x161c0cc48df94fa) (w 0x155e2ab879a8333 0x1e6a3e5c0c10f95 0x30406e437386e6 0x181e060860681bb))) (q (q (w 0x1e6a03ec07d0f35 0x1a543cd42a5854a 0x1246248879a8d2b 0x1e6a472c58713cd) (w 0x161c3e345978b2e 0x23d62c3896e8f8f 0x1e6a009c0c10025 0x161c20148f991f2)) (q (w 0x2406626879a8807 0x2a5a1a4c3490f35 0x3043eb49038b0e 0xfd61fa879a8faf) (w 0x1b7202cc0590f35 0x30439246dd8182 0x90e06082428e4b 0x1e6a486ca230f35)))) (q (q (q (w 0x36c3cd429d853a 0xdbe1b7879a81b7 0x21da3d3c0c10f4d 0x161c4f448778b0e) (w 0x3ae2c380ea921f 0x1e6a30bc5870c2d 0x30422546ad8d5a 0x17de2fb879a8897)) (q (w 0x1e6a103c2070f35 0x30428841d583aa 0x20ce419879a8a23 0x2062096c0c10259) (w 0x161c04d48198182 0xa143cd409b8182 0x20ee060883a850b 0x1e6a16ec0c105b9))) (q (q (w 0x3041a246af8d5e 0x15462a8879a868b 0xaea192c0c10649 0x192215dc5870182) (w 0x30450246498182 0x16b606085ac9223 0x18f2206c0c10819 0x32943cd463d8b0e)) (q (w 0xdee060837a922b 0x1e6a2d8c0c10b61 0x161c1e240a5814a 0x18160608604878b) (w 0x98a072c58701c9 0x30419342638182 0xc9e2c386e88183 0x1e6a02dc05b0f35)))))) (q (q (q (q (q (w 0x2b43cd40818102 0x3fe07f879a815b 0x2fd22c3c5bb0f35 0x7ac31f445388a6) (w 0xab4311831d05fa 0x18cc34b82cf0596 0x16ee40a878a85fb 0x2202017c02f037d)) (q (w 0x217418941bf82ce 0x16942ea46e98fe6 0x1fce168867a8f37 0x171240ac2d30cf5) (w 0x171630085ff0a9a 0x217647484b317b1 0x1e1a440c7950f2e 0x2d1a490c7890fe2))) (q (q (w 0x15e42b8492589c2 0x5a450745738ae6 0x1e1c64787708af3 0x1bf41fe49298f12) (w 0x24ee133812c9257 0x117e22f84010e19 0x167a386c4430e95 0xc8433d493f84b6)) (q (w 0x25261cc82a49287 0x1afa43ec22710f9 0x287c2d1879d05a6 0x291c2c2494d88ea) (w 0x11f40ff8a2b09f6 0x253410385b711d6 0x176c50f447d8a9e 0x23cc2c244fb88ea)))) (q (q (q (w 0x287c0ff85c109f6 0x13ee2a784750c02 0x1ec433d8147079d 0xb4c56183548b83) (w 0x1a0434b876b0ede 0xd56133863305fe 0x171c18c81ff0d39 0x1a7623e869f09f6)) (q (w 0xd5434e80f30eb1 0xc64154869f1112 0x13ec2e38343067a 0xc6415485c108fa) (w 0x11f427d85c7067a 0xd5623e84fb078a 0x171a057c0af0ecd 0xd941c6858503fe))) (q (q (w 0x153c5038409090e 0xf160b585f3143e 0x10260b5833d1055 0xe36592838d0b09) (w 0x168c24586bf015d 0xd42a786010bfa 0xe36479838c815f 0x7fc2a781670c6e)) (q (w 0x1bca057c3c5015e 0x2bc0a38897006a 0x2fcc4318a4a815f 0x2be0578035028e) (w 0xf161a1854f1821 0x59c58f824d16cd 0x13ee1f1844a88fb 0xff22e0c31f1111))))) (q (q (q (q (w 0x18ac37e86db09ae 0x135e16582cf0caa 0x5e42f9c2351849 0x157c0e8819c8d3b) (w 0x1a743b5419d82ce 0x15a41f2883b033a 0x1c8436881e90552 0x168c2c7825f09ae)) (q (w 0x15a43c1833d0bfa 0x2bc2a781e90bca 0x67639086fb0da2 0x1e5a0e8c4970c89) (w 0x7442e7819d0966 0x19ea0cec355097a 0x171c20487b10632 0x6743ca433d8a9e))) (q (q (w 0x67605782a9067a 0xcf665f85c10ec1 0x70433f8acb09ad 0x22dc17f82d301ee) (w 0x17942b4831f0e4a 0x99c25e80af03d2 0x1b4434f86330d2e 0x67419e87210df6)) (q (w 0x1d8a07bc355078a 0x74415e44978966 0x7462a785fd0b46 0x19fc169849709ad) (w 0x74418c81f90cf6 0x1b4437d833d01ee 0x12f40ce82670e42 0x2bc0f485e50ad2)))) (q (q (q (w 0x11f207bc355078a 0x17f42e385a3138e 0x2054325419d8a9e 0x67418c8599116e) (w 0xf1405782a904ce 0x1bec34f863301ee 0xf54455419d8e42 0x11f44b38599097e)) (q (w 0x13cc2fd41d18a9e 0x1a4c3ec85d50b46 0x137c3c687b11062 0x7fc0ce855d0afe) (w 0x7442e384090632 0x2bc2a782a901ee 0xd141c7867a81ef 0x2b7c47b876b0ab6))) (q (q (w 0x8c4247419d815e 0x7a6524820683a3 0xd542798ba30339 0x67607b81e9078a) (w 0x67411880af091d 0x18040ff838c833b 0x153c31b8167033a 0x21320cec0f703d2)) (q (w 0x17ec3c687b10b46 0x7e60f4854f18aa 0x225c2e4857718ad 0x2b7c3b5867b0552) (w 0x18dc42288f3117e 0x6740fc81e90a9e 0x67615480af01ee 0x175426f883b0b09))))))) (q (q (q (q (q (q (w 0x2bc39087d90f3a 0x17f420788f30b46 0x67418c88eb0c02 0x52a057c0f70a9e) (w 0x1ea445c821901ea 0xaa4169834b0eb2 0x225c2e48c5700da 0x22fc56f876b015e)) (q (w 0xd54154884511e6 0x103c07b88eb078a 0x67418c86010bfa 0x5fc158406d8a9e) (w 0x17c04640af8566 0xd3c56140f584aa 0x27e04f85a081ef 0x1b9c2ab80a310e9))) (q (q (w 0x168c49f40a38fba 0xf7c1ff84048297 0x22402e800882ff 0xe0a0cec2530932) (w 0x12fa0f4c643097e 0x77e0048ad303be 0x47a0fcc2d31061 0x216c46442078782)) (q (w 0xcf61fb876a857b 0x15ba1aac1ef039d 0xb243d34383878e 0xf0620f878a871b) (w 0x8f21e2c2d30cf9 0xafa11ec7c31956 0x115456e43d58592 0x4ae059812a87bf)))) (q (q (q (w 0x141a1bbc55b06ed 0xffc5e441bf837e 0xf2415e867b091e 0xb9c5be819a857b) (w 0xabc1f242e782d6 0x127c2668a0c87ef 0xc641c543ff8642 0xb4c1ad81f90462)) (q (w 0x10260f68a548717 0x8b2207c5451829 0x1f3438f445584a2 0x125e4f78cce88fb) (w 0x193c1ad866b0285 0xb9c38444998d2e 0x31dc07f828685cf 0x2b449640ff853e))) (q (q (w 0xd841b187c5073e 0x127445180ff0e3e 0x6cc25c85610c1a 0xfe40c981950d76) (w 0xaa056c003000a 0x1aec25c80ad0bb6 0x252a015c3f9032a 0x2bb40cb40ad806a)) (q (w 0x3fe01585610972 0x165c02d4193893a 0x16e25c88471146 0x161c38386530101) (w 0x2a0c0b6821d04fa 0x16402d800703aa 0x64c07f84a5006a 0x6cc25c8561032e))))) (q (q (q (q (w 0x16601583f90d76 0xa0c2ab809f0265 0x147400483bb0e1e 0x24b4541839f076e) (w 0x101a02dc49d014a 0x104a040cb0507be 0x27e098813302b6 0x1b8c53484f70b99)) (q (w 0x1494040859b013e 0x5b402580570842 0x1c44e86af0a46 0x127401a803b00b6) (w 0x1aec0d984b90ac2 0xfe402c81910056 0x2b442a840079296 0x2cc2015c4b90ac2))) (q (q (w 0x176c40e404b8846 0x12c2cd86410862 0x12e05680070972 0x12e42b0895b06be) (w 0x15c1b1895a80af 0x1f3202bc4b90ac2 0x12e02580598972 0x27fc45180a51265)) (q (w 0x1c7c0d6821d18ee 0xe1c1b887eb15d6 0x12e42b0835f13c6 0x7f428e80ad000e) (w 0x12c02c802b00ae 0x15940c38454800f 0x12e60784908057 0xe601c81ff04b1)))) (q (q (q (w 0x180a02bc49d11b1 0x19ea02cc40b091a 0x6d40dc80830586 0x20840b682c905d2) (w 0xcdc19d88410bee 0x203c18c81250252 0x1d241ce879080b7 0x20e08f86310103)) (q (w 0x5b2056c9450511 0x7741158ae114e2 0xf413840ff8ac6 0x1a9451982b71752) (w 0x29fa092c64f0d02 0x110c5b1412989fa 0x61e589876a8267 0xd43058b170001))) (q (q (w 0xec11389c08327 0x128421d80011302 0x64c11881b7094e 0x110c09981690c16) (w 0x20c9c4a5006a 0x11f2094c1930252 0xb444a14193893a 0x8ec11a89c2832f)) (q (w 0x320c20f41ad83e6 0x84409241b78f32 0x128c34f83e500e2 0x311c09f4125819a) (w 0x13942e941d58286 0x8ae0f0867e843b 0x1a5212cc9d70d45 0x182c29342718dc2)))))) (q (q (q (q (q (w 0xd942dc859e84fb 0x19344e584bd0506 0x116c0c8818f0012 0x14a4126827d0732) (w 0x59c414840f161a 0x19ea13ec60b0a8a 0x3b407f429f871a 0xdc651986a500ce)) (q (w 0xe1e1598853027d 0x18c41cec20f125d 0x1e2c08f873d0c26 0xe7e40185bb0eca) (w 0x244a070c0a101c1 0x23a442488931852 0xfe625987b687bf 0x183207bc35101ed))) (q (q (w 0x142416044078d5a 0x236c24384ae8583 0x16c47c440b806a 0x1afc0a5814e80b7) (w 0xfd624e83f48297 0x23ea207c03512b1 0xd45254413806a 0x108e24d84528843)) (q (w 0x205a229c0350d89 0x12145f9445582d2 0x11f624e88c088b7 0x1aca242c5490a41) (w 0x15dc39544878ac6 0x50417d863e891b 0x1a7c31886970ce2 0x13bc1c944b9823e)))) (q (q (q (w 0x13960798612899b 0x123c418824718ad 0x1e2440687ba89df 0xada279c7bd0ef6) (w 0x1b743de44f784d2 0x14761f6846089fb 0x2d1a290c8bb14f5 0x162c159452391e2)) (q (w 0xdd2292c2d30bae 0x407a807b049a 0x6425282f302b6 0xec5bf82c70536) (w 0x3d60b3801f0042 0x136c07a84f10001 0x84011860b0976 0x5744f68c9e81eb))) (q (q (w 0xdd4000424d80be 0x1ec16183e50462 0xdba1bac4a5049a 0x334c09884111046) (w 0x21b7c05f13da 0xdbc03d8b111532 0x13741ba815b05da 0xd4252860b01ea)) (q (w 0x64011849b18f6 0x2dfc163829b0592 0x7c01087e30076 0xedc60b4023800a) (w 0x17c07489ed0262 0x129424d860b0006 0x9f400040e982b6 0xbcc074807b80f6))))) (q (q (q (q (w 0xb1c14d801918f6 0x126c0b3803b16fe 0x3a600f80210046 0x3a4176824d00f5) (w 0x126c63d84a50046 0x2dfc163829b0032 0x1400f80210076 0x6ec2c180008033)) (q (w 0xa6c00c816d036a 0x8400f8b7f058e 0x21200cc4a50c16 0x133c016815d1162) (w 0x127425280810d9e 0x643c981010e22 0xd424d811f0c62 0xb0c417879e8047))) (q (q (w 0x8c41288c8b1012 0x8bc116854b0382 0x404011876b031e 0x126c30580030f26) (w 0x660008019006a 0xf9419882df0c45 0x136434789a1091e 0x6600c87828047)) (q (w 0x17c0188039193d 0x5ac002815d049a 0x1e7446184fa805b 0x34c163825b006a) (w 0xb9a018c19500ca 0x1d24153879d12e6 0xd4018879f0002 0x12743c88019094a)))) (q (q (q (w 0x167a018c49b0f26 0x182c3df8a17131a 0x209430785f70502 0xc400c849b032a) (w 0x1db416183e48073 0x7dc0fd88e31236 0x34c164803903ca 0xec003805b0036)) (q (w 0xc430788250bee 0x129424d8003032a 0x18e443b40318032 0x1bec5b184eb01da) (w 0x82c25d80a50e42 0x1d24153879c8073 0xb9c3cf87910f26 0xe425e8a8303b2))) (q (q (w 0x17e00180b701a6 0x285c1b08b050b3d 0x2edc0da8c8b1086 0xb0c2514065894a) (w 0xb9c032859115aa 0xec02d81d90a36 0x17c4128281014a 0x9400f80d30072)) (q (w 0x1400180b70036 0x1274252849b006a 0x6e018820b0032 0x8c466585810f31) (w 0x146c34f89130ce2 0x16c0b784bb0382 0x182c30780a50076 0x6424e84a50936))))))))) (q (q (q (q (q (q (q (q (w 0xa2a012c01b0062 0x17e0d881890042 0x24c4046815d0a09 0xb245db8b6d0372) (w 0x1bc402f82c5058e 0x256c1af83bb11ae 0x6425280350c16 0x1a7c338801b0416)) (q (w 0x9425e8a830382 0x17e001849b0062 0x1bc45d9815d193d 0xfc449885830a0a) (w 0x9cc5b68963061a 0xb14163857d0592 0xd430580050006 0x6c1058019094a))) (q (q (w 0x1960e0869f0ce2 0x45c118859115a9 0x842d382150436 0x1940b781b116fa) (w 0xc54181c100be 0x82c00c84a5000a 0x9434f8671097a 0xd6a02fc0310936)) (q (w 0xb240df8a1316c6 0xfc44988189058a 0xc02f81e5114e 0x82c00c80350c16) (w 0xc426c868f0036 0x19612d887680bf 0x1c8437d801b058e 0xc424d849d004a)))) (q (q (q (w 0x45c0ae808480f7 0x80410c831315aa 0xc11881f703fe 0x82c00c84a5000a) (w 0x21624d869f0ce2 0x21c2c8820512ad 0x8640e08ad5011b 0x12940028003042a)) (q (w 0x126c34f86710032 0x284c10484a881d3 0x129456a80870116 0x14001808c810f) (w 0x22e00c84a50936 0x22c4638ae90b05 0x3a4043821b0382 0x5bc0d88021010a))) (q (q (w 0x82c252860b00f6 0x59c018869f0ce2 0xc02f868b00be 0x9425e80190936) (w 0x840fd405f8062 0x141203dc0030362 0xb24176830d005a 0x1bc403d82c5058e)) (q (w 0x7040fb81fd0b02 0x82c25280350c16 0x75c34f86710036 0x12f402f82e70d16) (w 0x126c00c8031004a 0x57408b402d8006 0x160c61a82090722 0x1400182550b02))))) (q (q (q (q (w 0x1ee252849b0c16 0x14145bc80ed0105 0x2fc39a40838416 0x1ec16183530e52) (w 0xb2417680390106 0x127400d8035058a 0x17c173868b03ae 0x640188025097a)) (q (w 0x6e01680030936 0x160c26f85230f2d 0x214074808b118e 0x6c0b781b10042) (w 0xb9c3458795005a 0x82c01284bd00be 0x129424d860b0006 0x200dc0310032))) (q (q (w 0x6400d876b0152 0x9603b854a8043 0xb1c18882c30769 0x5b45b68c271012) (w 0x182c001822d04a2 0x2f72012c18f004a 0x2dfc16381bf04e6 0xb9c0008025003e)) (q (w 0x6401a860b0042 0x6c3b5818f0062 0x201425e85f6803f 0x1dac0c7801f15ea) (w 0x126c00c80310036 0x24bc3ae40198006 0x7e0de839e8037 0x8617f80430601)))) (q (q (q (w 0x120c0a88bdf0ea5 0xab427540259006 0xfc23f402d8d0e 0xe624d84ae8063) (w 0xbfa02fc25b0be1 0x18b43198b97069a 0x1ee13387210d3e 0x2f5a041c26310b9)) (q (w 0x2f41c340858c16 0x1af4557408785ae 0x236641835a8117 0x1d72043c267010d) (w 0x672054cc810dca 0x3a60ac800900ea 0x3d6151829b0b3d 0x252208bc61f0d4d))) (q (q (w 0x1bd4117413188f6 0x108c1c94159845a 0x241c1b24167888e 0x2e8c444416b893a) (w 0x6560a6875a8313 0xa620cec0570d9d 0x133a0d8c889069a 0x54c39d419d833a)) (q (w 0x6e6112876a836b 0x17520ddc2530ed5 0x17241c941bd8c92 0x75e21c8748837f) (w 0xb443f986050781 0x79611d850c83b3 0x3e00780110fe1 0x7de02180451165)))))) (q (q (q (q (q (w 0xa7a0fdc49d0f21 0x32b448541fd8642 0x7fe24d811f0c62 0xd43cf420183f6) (w 0x82624d8690840b 0x24e210aca430f51 0x16cc0a54225863a 0x3fc3b5414b823e)) (q (w 0x12c19d849081ff 0x136437680008097 0x5443ce84a50c16 0x149420d422f8e92) (w 0x9363ec862d0d6e 0x7ec05f80730f25 0x148431a42518936 0x4a424e816d1732))) (q (q (w 0x129c0588a7a84ab 0xec0ff883f0942 0x7ec128822f093a 0x270403188dc8163) (w 0x52425084a70876 0x2c40b6803b0402 0x2d8c24d822f0252 0x3440ef40638e92)) (q (w 0xb244348bcf155e 0x182c0a1849900ce 0x2c60c88063093a 0x4a635b824d0429) (w 0x5b20a4c199169d 0x66603188090ab2 0x77e2d1825b0575 0x47c34f86310161)))) (q (q (q (w 0x9f40b6808b016e 0x1cda058c49d03d2 0x20f4c7ab0666 0x15dc39940b18162) (w 0x27ba0fdc0b10ed6 0x242498783066e 0x9d41de87930f3e 0x7ec33984ff02da)) (q (w 0x6401a84a500c6 0x47c36080b10ed6 0x2c6000849d0936 0x121c5b6889d14b1) (w 0x7ee24d860b15ea 0x1e0c65681fd0f3d 0x126c01a8b0d03f6 0xf4a058c0b1097a))) (q (q (w 0x28540b681fb84ae 0x1ccc3c186731082 0x1e7c2bb815b0926 0x2c43b583bd0f26) (w 0x6401a84a500c6 0x127424d811f0d82 0x174c3ce40b18002 0x1c140ffc0350f8e)) (q (w 0x2d44a784df09b2 0xd424e860b1636 0x1f1a100c0b1097e 0xf8c259858d0886) (w 0x12743c887930f2e 0x85624d803500c6 0x8043ca807f0df2 0xffa058c0010162))))) (q (q (q (q (w 0x1fc41e84d90d1e 0x8be06680728403 0x2c43c887730f26 0x1252058c49b093a) (w 0x1cfa126c11f0d72 0xf74068876701d2 0x12c429584f102a6 0x1be4031866d10ce)) (q (w 0xf8c4de801900fe 0x9341b3811f0d82 0x346252849d0f22 0x227c0f1857b0111) (w 0x96c25880a909a6 0x1f1c02e809b080a 0x5b413a84430012 0x18c30584ff01a2))) (q (q (w 0xd41de8019028e 0xf8c339811f0d82 0x1e443c9824d06ce 0x226252849b093a) (w 0x21612980850331 0x182c0f185431239 0x26e252867300c6 0x210424b81fb1901)) (q (w 0x22425e80850136 0x133c1de814d0ce6 0x6408f86c1028e 0xd4058849d0f3e) (w 0x4031849b094a 0x2d426f81fe810b 0x182c10a879509a6 0x1fc37c84d90e0a)))) (q (q (q (w 0x9341b38085097e 0x1e4c000849d0f22 0x8bc3b940858936 0x1e4c24e8791010a) (w 0x6461b40858936 0x1dca044c49d0c16 0x9dc15f409b8d4a 0x214031819105ca)) (q (w 0x2c62ac80628153 0xaf205ac159155d 0x5a402540d18642 0xcdc34c404b810a) (w 0x3a604283f504f6 0x215a0cccc830cf5 0x13e400481e70506 0x92c0278b0b0242))) (q (q (w 0x214305819102da 0x78e2d883248243 0x2057c5b5015d 0x2c6054816d0162) (w 0x47403c87d5009d 0x126c003860b0162 0x13e0c88019010a 0x13c090824f08a9)) (q (w 0x126c00380890152 0x32b414f404f810a 0x11f2044c49b0642 0x126c04280630fee) (w 0x2243c140a9806a 0x3341044089840a 0x2243b9849d0f22 0x2e4417482708113))))))) (q (q (q (q (q (q (w 0x21403180190502 0x5b401580008163 0x19c0768ae10096 0x1dcc06684a309d6) (w 0x127430580b10f22 0x13b2015c03b0112 0x2b1c138825505d2 0x18c00c82811082)) (q (w 0x21424d8007006a 0x4942218c828097 0x1dac02587910ee6 0xbd4031849d0056) (w 0xae042803b0112 0x78413882e912d5 0x294140805b0976 0x214031849d0032))) (q (q (w 0x320c0a740198936 0xdc425d881304b6 0x1dcc066811f0c62 0x3a424e80190f22) (w 0xd401580890076 0x2c60318443010a 0x1dcc17a8c830249 0xec01580190f22)) (q (w 0x1dac24e8089010a 0xae03184430162 0x13a00cc04b0031 0xda025c0630886) (w 0x4d463d80a100c2 0xa7407a812f0092 0x21448e841b07b6 0xac3c881470936)))) (q (q (q (w 0x18c0598169093a 0x2740538346806f 0x106c1ed859f050e 0x51c01a80370ffe) (w 0xac3c880850076 0x27e4000402b893a 0xec252802b14d2 0x47c35c80cd000e)) (q (w 0x12743c880850ee6 0x18c22180350936 0x86c15082188057 0x1e5c1908344806f) (w 0xd43c18cad0f3e 0x1dac042849b000e 0x235a015c02b0096 0x2474252860b0a86))) (q (q (w 0x64a024c0630882 0x21405482770ffe 0x2025c0350936 0xac02584bb0092) (w 0x115c33086a08003 0x1e0c656879f1906 0x1a7c34086970c16 0x1dcc06680350936)) (q (w 0x110c24e87910002 0x320c0a5400180c6 0x643b980cd0f3a 0x12743c8803b0002) (w 0x60318443010a 0x660c8808b0169 0x62015c00112fd 0x13ac0a080b700ce))))) (q (q (q (q (w 0x2b9201ac11f0c62 0x459e403b8002 0x12e02b87908093 0x1622027c0b70f95) (w 0x1daa030c3d902ba 0xb2429f40498092 0x191c41e85bf089e 0x404190804f0fa6)) (q (w 0x18e000893c809f 0x1cc2042c0011295 0x20343cf40898b92 0x22e3c1879d0ee6) (w 0x90c2ef831d123d 0x1daa04ec61b0c4e 0x1b3a027c493009e 0x2860008b63096e))) (q (q (w 0x89201ac5650069 0x252c1e840a785b6 0x15c04040a982ba 0xd43b58ad50b92) (w 0x18c434b861918d2 0x40408f869f1032 0x1e0c3cc804f0f3e 0x12c45240578056)) (q (w 0x12e2e487191486 0x1d24058c4330f21 0x320c1338087124e 0x1e0c080879d0ee6) (w 0x2a202bc79300ae 0xac01240878002 0x6c2054c00100ae 0x5fc23740b3819a)))) (q (q (q (w 0x1b0c36684b507ba 0x165205ac61b0c52 0x3a6000886517be 0x51436180111189) (w 0x2dc237826b040e 0x14ac1ee817f0b26 0x193c2b281490962 0x1b0422883a90d3e)) (q (w 0x40447383e3023e 0x206c02380b481eb 0x4ec06580c5042e 0x3d43b5823b00e6) (w 0x11441d484cf01d2 0x239c33886c10df2 0xac34f811f00fe 0x1e0c08083e3029a))) (q (q (w 0x15c0ce87910152 0x2f7c3a640738982 0x1cc21a804d809a 0x1ce000805702a2) (w 0x3343c181010361 0xa62054c19d0f22 0x2a43c287a905a6 0x1e440398773019a)) (q (w 0x1e6202bc057033a 0x159400c40738056 0xee01d876a8033 0x1e7c3b5808715a9) (w 0x13c01a831918d2 0x1e0c65686191032 0xac039869f0d2e 0x172439940358f26)))))) (q (q (q (q (q (w 0x1f940458381009f 0xd434f86971906 0x2f7c3a3403580e6 0x5440a986cf0e62) (w 0x92039c001006a 0x1c8c2ca40878002 0x6d45ef87508153 0x24d4613812a816b)) (q (w 0x645e6805300ba 0x1594116889510d2 0xa0c16340198322 0x1dc0a28009016e) (w 0x133c00c806700ea 0x193c0ce81470322 0x1cc08080070d3e 0x6601a80570d9e))) (q (q (w 0x133c19085c90f3d 0x1dac3cb834516c6 0x1cc08080070032 0x1b3c026803500ae) (w 0x66000803502a2 0x1b3a003c057000d 0x14e0008151016a 0x122c02ec3d7095d)) (q (w 0x8a203ac001083a 0xc8435086130462 0x1a7c34b85650f3e 0x1e7a03bc0670202) (w 0x1dc3b5823b06f6 0x1e741698ba902de 0x21c02984cf00ea 0x51c039810108ae)))) (q (q (q (w 0x1dcc06680570d9e 0x67434f86810f22 0xac01a8019000e 0xd40a886cf009a) (w 0x1fd40e640078002 0xd6000860c8033 0xc7418d8245015d 0x14e2e4872a809b)) (q (w 0xe202bc0cd0789 0x40a384cd07b2 0x1ce1308a608073 0x22a03acc69091d) (w 0x7e203bc4d90d1e 0x4576404d809a 0xc7c01687d68117 0x2d626c868f01e6))) (q (q (w 0x8ec43d80a7083d 0x1e5c3cc86710392 0x1304045876b0d3e 0x1e0c154879d010a) (w 0x22c3b540a78056 0x2cec2b6876a81d3 0x213c3cf40f580ce 0x260c28f411d8f32)) (q (w 0x423a83cf01d6 0x117c086818c81d7 0x423b84af1686 0x51c0ce814d0eba) (w 0x4860538085000e 0xd0c093803302d9 0x4341df80090c02 0x20cc5a18365088a))))) (q (q (q (q (w 0x6740a3851f0826 0x436784770212 0xf5c56a880a8213 0x94257823b078e) (w 0x22c3b58001028e 0x1f4084803902a6 0x29c09086cf08ee 0x960008085000e)) (q (w 0x1e0201cc2990f05 0x1c62045c1f907c2 0x42606680a78162 0x1dcc3ce82d30072) (w 0x24436e4039804a 0x3cc4bb87e9051e 0x19ec2478759034e 0x18cc08f86310aa6))) (q (q (w 0x29c33e410d8d3e 0x1dcc3ce82d300ae 0x133a012c0250f06 0x1b3c23b807d00ba) (w 0x1c01281470072 0x2342003c001010a 0x400384bd15ca 0xe618f84e4804b)) (q (w 0x1daa02bc231072d 0x217c026405d97ce 0x1de4133871b05a6 0x18b426c868f0f5e) (w 0x5cc1ef404d8e42 0x3f407c826100fb 0x1dac3b78345117a 0xfec3f740a78f76)))) (q (q (q (w 0x71c0f985128243 0x4be0d085228257 0x22cc00680410c4d 0xbe417b84eb0282) (w 0x59438083fd04d6 0x18c418d831d0c56 0x4d639086fb023e 0x43b084b70e9d)) (q (w 0x189c03481408277 0x1ac05d80b9081a 0x1ae0b286230492 0x1d0205cc4e70d55) (w 0x2e4035857700c2 0x1d5c17083e50462 0x154c18d831d096e 0x1364347878f0ad2))) (q (q (w 0x186000811f0c62 0xe4107803f10d5 0x1d5c25b87690a02 0x123c16d82e105be) (w 0x47c31880610cf6 0x2e5a05cc0010f1e 0x2e43da40bb8e32 0x1c285855b004a)) (q (w 0x12dc3ae40258f3a 0xb8400087490173 0x139c0974145863e 0x1d8c3b0874300d6) (w 0x6041b085c4825f 0x2d342a6848b0abe 0x1dcc2f18b130293 0x1a3c2b480bb025e)))))))) (q (q (q (q (q (q (q (w 0x18b408f863109b2 0x82c1f282310e42 0x405c8adf0abe 0x12cc0e486ea8173) (w 0x4be3b187610177 0x1ce20a5c0011325 0x122c0a5873b0176 0x1dac11c8235025e)) (q (w 0xc740a283e50172 0x1e7418c831f0636 0x1fc36f80250ad2 0x1b7205cc783000e) (w 0x297c49740bb84d6 0x18c42af875d0072 0xe20a2c231023e 0x1dac119812f073a))) (q (q (w 0x47c3188569028a 0x19ec16f82db091e 0x2c4c1a08148825f 0x1c2af8adf0bc6) (w 0x13120a2c7730462 0x52c0a2876b0472 0x7e4170812f0916 0x1e0c05c867b091e)) (q (w 0x136403f868f0dbe 0x4012879d000e 0x32ac16e86ea8173 0x12dc2af87570ed6) (w 0x154c18d831d00c2 0x1b7c3de878f0ad2 0x13f2030c00100fe 0x1da4079897704d6)))) (q (q (q (w 0xb8416f8757096e 0x18cc030867b05b6 0x1ed43de84b30d3e 0x1c01280b90f1e) (w 0xec2012c0010f3a 0xd2c58a857503ea 0x18627082db05be 0x1e2c26c86ef0c2a)) (q (w 0x1c3c3879d004a 0x91c04440b98a16 0x22633d848f0dee 0x1cc429985771719) (w 0xb7c1a585c9162a 0x1bbc37b82d305b6 0x5f2097c08909b2 0x241432f87850096))) (q (q (w 0x168c2d487310ca2 0x22d41c08241048a 0x5c09783c107ca 0x1e241c2892508da) (w 0x1e2c04483190172 0x1c14012879d0f0e 0x47c35c863109b2 0x12e00387210da2)) (q (w 0xb843a980610e9d 0x12b2044c50b0c2e 0x2e600085bb1022 0x1a3c05c848b0039) (w 0x1364377808909b2 0xe4018892e8113 0xe0a018c11f0c62 0x5743dc84af0a5a))))) (q (q (q (q (w 0x1ca401881190916 0x1384123823b0482 0x136437787530e9e 0x416f82e105b6) (w 0x1d9412380528063 0x34135801880a7 0x25dc10781eb007e 0x18c401c87e9125e)) (q (w 0x6634f8633023e 0x19ec24786170061 0x943ce850b0112 0x5f2018c04b000e) (w 0x5c395865f0aee 0x24942e486511282 0x16ec3e887630966 0x1d2416987210da2))) (q (q (w 0x15d201cc2e105be 0xf1c3ca879909c2 0xd2c3a48039081e 0xc7c26c86ef05c2) (w 0x2d4a01cc31d0636 0x18543cc4089802e 0x250201cc0390f2a 0x4ac11d86510112)) (q (w 0x1d4c3a784b3124a 0x2ec00c40898ea2 0x18cc02980f312ee 0x19ec16f82db0d3e) (w 0x28fc3dc40b9891e 0x122c229840f087a 0xb8416f80890172 0x19ec24781f905b6)))) (q (q (q (w 0x1e7402580310072 0x1b4426c868f004a 0x1c03f86df0e42 0x1bbc030835c8063) (w 0x142c3e187b509b2 0x1d045ef875c8073 0xb8412380190eae 0x142c01c867b091e)) (q (w 0x1f0c3c780070f3a 0xe600080250062 0xdf40be823d0799 0x15d4358865f0a62) (w 0xd2c3158651162a 0x136437782d305be 0x1ef43e1869f0ce2 0x1e3c18e831b002e))) (q (q (w 0x12cc4a0892506ba 0x1c8436887b50f7a 0x9045c6404b8f86 0x7e443d82db05be) (w 0x5c025867b091e 0x1ef425989251282 0x1ed43e18b510072 0x1c8434786d10062)) (q (w 0x943ce800709b2 0x1a4c3ec85d8802f 0x1aa012c4e11062 0x404249830303d6) (w 0x1a7c319811f0c62 0x127c21281a70642 0xc626c868f0f9e 0x1cfc2bb823f00d5)))))) (q (q (q (q (q (w 0xc43d484770296 0x1d9c25b87550f9e 0x109424f81a70032 0x136434785690f1a) (w 0x66000811f0c62 0x1a242f781a7110d 0x1e0c1908425093e 0x1c4c00c85a51342)) (q (w 0x15a400b84d90d1e 0x425b40198a16 0x69c16c806a8063 0x3cc19182e28073) (w 0x12dc08687670552 0x29c10580390eaa 0x1a3c31986df0256 0x1fc33d81a70c62))) (q (q (w 0x47c26c84b30d3e 0x1e343dd8321084a 0x5c2f280070f66 0xe600080190ad2) (w 0x19dc2f785350ca9 0xb7c25b826d0aa6 0x42f286f705a6 0x26842c780990fce)) (q (w 0x101434787130df6 0x1e241c284d90e42 0x137c2e9404b8b4a 0x3d400d406b8b0a) (w 0x12dc08f8631021a 0x7cc3a4853b00d6 0xb842f7852d0766 0x1c4c11881a705b6)))) (q (q (q (w 0x109433d86890e0a 0x16942b485e509b2 0x6401c804b0642 0x660008017000e) (w 0x16943c387f90f15 0x1ebc2b585d28037 0xe43ef853a8073 0x19ec16d81a70e0a)) (q (w 0x17bc0f986890766 0x169419084d90e26 0x48201cc4250f3a 0x1ebc2598405043a) (w 0xecc0f980390a5e 0x1c4c0d382db0bde 0x109433d86890e0a 0x6c19085a509b2))) (q (q (w 0x5c00380190f3a 0x180434185fe802f 0xe2c25d40198632 0x123200dc7730146) (w 0x1ca201cc7430b92 0xe40a584b70aee 0xe9c23a80490002 0x1bfc1ed83ed0f22)) (q (w 0x1ae407980ed002e 0x32b43c1879f023e 0x1d0c02980748073 0x56c3a4406b81e6) (w 0x1e441d3806b1686 0x1bfc1ed801707da 0x1e0c08f86b901da 0xe63cf8039195a))))) (q (q (q (q (w 0x562035c3b91309 0x63c57982c504ee 0xbf203ac0d90ac6 0x1a7c1c0806917d2) (w 0x23cc46b408989d6 0x150445483890b7a 0x1f2053c3730ab6 0x1bc18d831d0122)) (q (w 0x5040e48345025a 0x13ac31887950f2e 0x1724040407d823e 0x47c31888990173) (w 0x2cf43b5807d014e 0x172439c407d8002 0x14443c840a78e9e 0x1c00b807c8177))) (q (q (w 0x1a6034809c80fb 0x134440880610f29 0x1364377868f0f32 0x641c68024813b) (w 0x1bbc38287990f2a 0x1f4003837309b2 0x5c01c87830f3a 0x204034804e804b)) (q (w 0x32c062804f8282 0x47c275868f0c62 0x1e74012879109b2 0x1e52012c0390f06) (w 0x1dcc0fc87990032 0x1c14377868f06e6 0x26c3c8401989b2 0x9408f86310032)))) (q (q (q (w 0x1e7403e8017000e 0x29a00cc0390f06 0x13ac3bc80bd0112 0x9608f86310282) (w 0x1e7a03ec5c90e89 0x31ac00e40198032 0xde421384790052 0x2e400083ed120e)) (q (w 0x2dc3ce814115aa 0x1dac08f84eb0c62 0x1daa00ec001167a 0x142c03a879d013a) (w 0x47c318814100ce 0x13ac05b83ed06f2 0x23f434340298002 0xe843738a2104b6))) (q (q (w 0x15423c80290976 0x21d41f6890710b2 0xa600084eb016e 0x1364347804f0f39) (w 0x47c3188141001a 0x740148791018a 0x1c3c1879f09d6 0x7600c8039002e)) (q (w 0x1e4400d86150f15 0x1e1c3b887b1019a 0x6e00b80070f1a 0xa940b583990975) (w 0x120421683ed0146 0x2f43b387910eaa 0x2dc3bf80b5019a 0x146402c816a8053))))))) (w 0x216418c872d0732 0x3840fc84bb08f2 0x1dcc0518875120e 0x27c00107da))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(3,16644890810),(7,517972787932028935),(9,1950085030084870158),(11,136351925035040),(12,1117012566838575136),(13,6490997545789894265863103125389335),(14,1116994974451204128),(15,1080966175620202543),(16,1414163272303001611),(17,1747465383017054240),(18,626467179828154065943724818458),(19,1121499123834839191),(20,344406966057355540215852082225810040422423),(21,1974503),(22,2213875032562933694490),(23,70124486732194071538966663),(24,16174522521),(25,6752269527285920596103),(26,238),(27,91282754872004453815599118),(28,1116994970491027483),(29,1925166),(36,1974318),(37,41210956509472330595527811888132341792),(38,594280738806770214743078035488),(39,435603471159664422761317087298560057032736),(40,139100771770541),(41,9335133450979777060892),(43,136351657107488),(45,842273747042017394),(46,792727002435403815),(47,1032479775902142136430881038362),(48,911161350079068966706804662329),(49,1974507),(50,111834272426527470155882611),(52,792318197325546644250522935302),(53,76473561182727483963441355),(54,139104395567159),(57,62476251402708055084372879651352567859),(59,1135043458022948896),(61,4243016879570600337430),(62,1139547057381580857),(63,416),(64,157244525314074),(65,307043890308155370335036063782),(66,1925351),(67,16107044897),(69,6490995049958923789829221466472480),(70,1441288232414609440),(77,1288129554824822810),(79,606657117106701645274896547980),(80,1974305),(81,8338914727845095194738),(82,8338910223695779127410),(83,1139537156407230480),(84,9150584945996929966096),(86,9335043393282626437235),(87,6287799533827022899667315317899304),(88,1253462),(89,4243142982560062382106),(90,32439284269085),(93,117659958247450),(96,4612167936026800963631),(104,37783359595007339110293536),(107,7932924208295196278922),(109,122058341539954),(110,463901001343385614),(113,544756488992145071750031548561),(114,1139513521807401075),(115,8892402616801242251433),(116,1892398),(117,1139539363283337331),(120,224852074258438),(123,777520040665255825968759955489),(125,222657211752454),(127,1058448727105191982),(129,1824007880823758854),(130,79724190720046),(132,450583),(138,139104597401805),(139,179771359182854),(141,623997044324487282064853745838),(142,1135039051452506144),(143,428),(145,1441214007192518703),(146,34457595853725325345546272),(148,127248593081348227099713558),(152,71032472544650382047158386),(153,2039841),(154,2515315931222800982374100112834592),(157,1085493960878817304),(159,157232310468630),(160,157232310468622),(161,157232310435854),(165,132505916383377),(167,30790016974870),(171,117276946601783268303298598),(177,111234457600773039487164461),(178,222104838832168),(179,14698119201),(185,31131758528153741401669642),(186,11437526317883373985814),(193,100616656707630),(195,71939720181063231223414830),(196,8043483040905179914295),(202,102265050841121),(203,562982392705581081),(204,136351656149024),(205,1121499123901980838),(206,1761313),(210,891425031574052344718489616454),(214,4575283464424284102703),(216,4243016879569996300310),(219,1117024661197414432),(220,792727004046802990),(221,132503030603822),(222,7708246677015855167254775164534840),(223,139098691149857),(232,11878760480),(233,9866182799),(234,14943150779229098213398),(235,16711868440),(236,8855274855150999830553),(239,74055340563570306096980055),(241,2535598340524442603884559626330164),(242,62125561348110),(244,9298140900132626767962),(251,58830448975883),(252,1441218405239021600),(254,824227455245221914),(256,37783175091508114692096032),(257,9298240006267967332527),(270,1693419988130259017),(271,16711385121),(272,837755302798901281),(274,50180425797706665224329715836525076522),(275,12683968544),(277,9335137998015013806219),(283,13577348635934796931113),(300,76473708666594335116320883),(311,282266651374322594358569009170),(317,102816485367922),(320,102816619585650),(322,1017931725836279922),(324,819754100241612915),(335,824191721117319194),(352,828762948695752730),(353,10201727009),(366,25841274978329),(369,36269877760486248263516184),(371,1121499123834781831),(375,136351858475160),(376,1441182670238515217),(381,91276150149420264703877134),(386,517946396431958042),(403,626472622134709627167687671923),(404,990912328974688403),(410,37478951172067865624117276),(414,1062978719843835950),(420,1139547610090717298),(426,10994750418568285085706),(427,11437373171306787553299),(428,1612345298024603689),(429,175925618933792),(436,11438098318468906934310),(441,121510666362994),(443,1085496717980836020),(445,4612167936026800947247),(448,7583760401),(450,8634112156672665083962),(455,1117021357562339383),(458,8634112154473641828406),(459,136351656050720),(461,8191345281055344517259),(465,91277847448039477437923375),(466,102815948431406),(470,9150666053128802877545),(475,121510666264714),(478,12766281925974237085811),(480,8855274856800871374880),(484,563013732679901244),(485,15053083657681976754216),(490,100617260679225),(491,14228791441),(496,4612231017211802509372),(498,3758489632),(500,118211795902578),(501,120410819158130),(502,120410953375858),(505,120410684416114),(507,247724370401951767),(508,8855491060922825105507),(513,579423041849184339849221587059),(514,63779392733266),(515,999901933895573618),(516,32038784983802034270830602),(517,139102651023520),(524,343),(525,188022327492630),(526,1139542662825287794),(527,62126165450784),(528,139104932724896),(529,14698094737),(530,68723436552224),(533,16711868620),(535,14905446625006609326090),(539,14430077081),(549,63779392602162),(550,12765664863547799822362),(551,1414199008578461746),(557,1121528813265879197),(558,463901001410535438),(561,9335052420824390131869),(562,999919527893614667),(569,8486322008206566809616),(578,8670987630975357657242),(580,1121518366965891229),(583,4026925088),(591,1441220604195176480),(593,2147663886),(597,16174997679),(603,132506050601113),(604,265738769448304654),(606,15436898419),(607,15705333875),(613,891425031574052344718489354278),(615,1179681),(616,1441214007192444960),(619,503677388511116232134092336718140674596908),(620,413),(629,2147696662),(631,96723215973965198516518944),(633,792357796619918102712984354848),(635,11437499269896189689875),(643,5111781311226268831380319266767016),(644,10133700634),(651,16175194158),(654,8191345281056015335538),(657,517972787999858726),(667,517290348698313165347014245000251636678708),(670,1139531665628430507),(681,138550948626493),(683,124255217016946),(691,8634076146022420242579),(696,1657386792527921200),(697,7464223873909382567510261274902572),(698,1657386792259289136),(699,3154378769),(700,9335174029561080242357),(708,8892402622299068825760),(718,134155586650226),(720,124258908258418),(723,842274846687944858),(726,309521583996839002460630941736),(728,309521281802300122541280624689),(731,139104933027954),(737,9335174029561348661427),(739,9335169526508390031475),(740,16979796113),(741,1121528813870055600),(745,206716307144808),(746,1693419988130267192),(747,206716307144760),(750,4026990640),(752,842271545871089778),(757,128653330300961),(758,114852565094406983399596124),(759,1711436585663037500),(761,59485386977857125768472550465236992038),(762,4612203994514123972650),(770,2250768520160596983833),(771,11807033199947459985440),(772,68727060520977),(775,842273746773524594),(776,563013732679901276),(777,32989308600346),(778,66528037625912),(781,213856219643910),(782,13651153631026661179442),(784,218254266155014),(785,213308745809960),(786,34456636623030742931537938),(787,222652312666118),(788,224851335921670),(790,3449143),(791,3481969),(792,3514655),(793,3547451),(797,1697181528371671154694),(798,950359589014364275),(799,175925887369248),(807,3547423),(808,216057524879400),(810,220455571390504),(811,61479310120983581885907971940762877992),(812,2957639),(813,1053921485226065969),(814,120960977617050),(817,138548935098401),(818,3186987),(823,68723436568618),(824,3547439),(826,3186995),(828,1288129554824822798),(829,4026990624),(831,1139543212648317098),(832,3547447),(834,16175128791),(835,32989308665882),(836,563016481593065532),(838,136355885244595),(843,3547457),(845,28110587807869520008265734),(847,432),(848,1441220604195176496),(850,1288077325875019802),(853,8121024568),(858,10552519497145680920598),(860,3514711),(864,3514715),(867,157239759601690),(868,16912711741),(869,222108463186019),(871,1277985),(872,3449191),(873,3481959),(879,3416427),(884,6936818041062712983666),(893,3449203),(895,139102919475354),(897,4612231017761558331496),(899,124259109585010),(901,62126433763345),(902,136903560445975),(906,8855473083357954695207),(907,71939646596776408078753966),(908,10200997911),(909,66524144861216),(910,2072814),(911,9003029041347177382002),(912,420),(915,842266599142613106),(930,136351656902713),(933,117659959230487),(954,1058466323318284403),(955,6287829244992428595538186706436102),(973,13872514559911175979064),(984,1116994974383554617),(988,1139547061006073971),(995,138555109056627),(1000,1035930179346415677),(1005,1117024661197946937),(1007,1693419988130340967),(1008,1035947773545725979),(1011,68727597850680),(1014,6899902034917157068915),(1016,517972787932479526),(1017,32989040082969),(1018,164378196393990),(1021,100617260548153),(1022,1139547610090455154),(1024,1099009712664731762),(1027,11142297321521979711530),(1030,11806479223651947700256),(1032,1441214006924009504),(1037,11142315338119512449038),(1039,1396182408629731366),(1043,53801811172330366824841242),(1045,9335169523759611019379),(1046,76473561178222231981219978),(1048,175925887434784),(1050,9335137999664885547210),(1051,626472622134709627167352127603),(1052,1139513522008596634),(1056,102814874558598),(1058,16980353224),(1060,3481903),(1061,1035927976699158551),(1063,563012079788089376),(1064,16040943662),(1066,188028702875730),(1070,517973337956999210),(1071,544997681010171936),(1072,175925887426585),(1078,6368939076971017257972522568499240),(1079,1058448728715903022),(1080,1035930179346415643),(1081,842274297670213779),(1083,111834272426527470155358258),(1084,94905289007702009469853725),(1085,62126433886240),(1086,9335174018558178230304),(1087,76171219038350535755694252),(1088,1053968764360294442),(1089,8634076146023963771018),(1090,8486484158686758821927),(1092,517946946456313882),(1093,16040878255),(1094,1918659564040838266886),(1095,32340684347767820887670790),(1096,1139534962821079154),(1101,13208332681418425950255),(1102,1071985919098314891),(1104,11806461172968749006865),(1105,8338910223695174844530),(1110,623997044287575753677247668339),(1111,8191345281055680061587),(1113,58830449360938),(1116,9150620988537844391975),(1117,116010826260627),(1118,481918149437308975),(1121,138546586230899),(1123,131951059410991),(1125,1139514622124163105),(1126,13577366650333239574575),(1127,102265050628118),(1129,569519521498012310903213572211),(1130,999919527894032538),(1134,2040012),(1135,76171477238698530349047922),(1136,120409073909917),(1138,851280397144834163),(1139,517964540790104090),(1140,424),(1141,1139547610761625714),(1142,146093548989188213653976989702),(1143,1135043461982617789),(1146,70730056608798486438461555),(1148,842273747041992818),(1151,139104396075212),(1152,76473745587107379573063794),(1153,1103481976277581939),(1155,999917328870744214),(1156,1080995317913796655),(1158,846779546565034098),(1159,6899902032168378056819),(1160,1657386792527724591),(1161,26391433527334),(1162,1135043460707532914),(1163,1071953477867257895),(1164,891425033308082321392344514600),(1166,1671321),(1168,70730646787462470421659686),(1169,1139547611097522381),(1172,7261682063565781206096727329161263),(1173,990463861641951598581708652594),(1179,1396163716999209010),(1181,4243233054552609906714),(1186,139102986346675),(1187,14315231909132372639788),(1200,139104597409992),(1204,11806425144171730042905),(1212,10551947485560401297437),(1218,9335151511563212128460),(1219,15090724729618744590346),(1221,136904097112209),(1223,8633923006042299809964),(1224,3911169165215450349574),(1232,1441220608355901472),(1240,1085495069049110694),(1242,1666430276203339874),(1249,37480832969660159670714408),(1254,1819522973028483112),(1256,824256600088977543),(1259,15906463915),(1261,5111635216467800335646038409986182),(1264,12765664862997775466522),(1280,1139544862318362829),(1284,9150638968851158327395),(1289,16106528815),(1296,1067475172176052429),(1299,139104060399804),(1304,13208413748962376736809),(1305,1288077325875019790),(1308,17531416866987303042629638),(1314,1080994218401956011),(1316,16980582621),(1329,13577348635934797389871),(1331,213308745850927),(1334,222104838873135),(1336,102816485294234),(1350,103366643761299),(1368,1135039063399309484),(1373,164380478373928),(1376,11437499272096421175334),(1377,6369444173129812637842476311650351),(1384,1071985919098724522),(1386,9664061455),(1399,131957099831405),(1401,968374537145409671),(1402,8670987648018593210506),(1408,9335151511563211866284),(1411,788223404620783751),(1418,13577348635934797389872),(1427,1139547610761617589),(1442,14832853207),(1443,13208386729564038815782),(1453,120960977551514),(1454,968375087236792473),(1456,1949911),(1457,1245217),(1459,75264524642109965081100456),(1462,842273747646120104),(1476,1058470170803429546),(1479,968375087236792467),(1485,1139513522210095258),(1488,126456051392551),(1489,119857236893723),(1492,1396163716999208998),(1493,6125438744705404038538038238920710),(1498,96723363782084074471358512),(1505,56825417187140971892138077),(1506,8781442908838773768327),(1509,747805852612901954708832616486),(1511,1040432681274515591),(1519,122056328028305),(1524,213858702778378),(1535,767614100285683728870908674075),(1536,136189122091238943172161781766),(1537,16624648692778191305195530),(1540,222654258888719),(1542,950361788171845811),(1549,9335137999664952344752),(1550,10552375365464662663200),(1553,1010267275345448851108805279782),(1554,7261399777570449922909246547361830),(1556,234214121812410383),(1557,101167352037399),(1564,1071953479478657070),(1569,842267148361449518),(1572,16643465271),(1582,1080983767806246939),(1588,10469482555),(1591,767539751347786437475766157322),(1601,16644489273),(1602,1139540462795194525),(1603,111829881506892948957519927),(1607,108203104088588605979025455),(1611,8855491099955487432747),(1613,138554573144173),(1619,1135026965348057115),(1622,14631256091),(1633,842273747645841542),(1634,9298212923639857995875),(1637,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31403485c90e5d 0x13c3c8874b0d4a 0x5c00c801b0052 0x3405b84d90d1e) (w 0x13ac08f86310282 0x6e01c8007003a 0x241c25d8131086d 0x1e443ab83ed0146)) (q (w 0x2d406680bd0ed2 0x2dc00d878f0f02 0x5c003801d09d6 0x6600080190072) (w 0x6465681fd0f05 0x6e00c85e500ee 0x302430d8a6d0045 0x136434789a100de))) (q (q (w 0xf5c071891c803b 0x1e641f586090e66 0x1d2423b84b70cba 0xb84011c0010eba) (w 0x109433d82310f3a 0x6c00b80ed01e6 0x6e00c87830642 0x69c16d809104dd)) (q (w 0x19ec27586870c26 0xc84154879d084a 0x6400b87830036 0x2540ba8624802f) (w 0x19ec0a7862d0662 0x20343b9401b8e42 0x1e0c26c868f0f3a 0x1c0a00bc019002e)))) (q (q (q (w 0x187423484e100e6 0x239c3cc88c30f3e 0x1e5405085c907c6 0x2d8c26787830f26) (w 0x1c143c88cad0f3a 0x67439086fb09b2 0x2c5200cc007002e 0x1f7c30a85e706a2)) (q (w 0xb6c2d781bc8053 0xd442f385708073 0x14dc27486ab0ba6 0x209c23584690072) (w 0x18cc190844f04b6 0x1a3c37787050e26 0x136434f87b50f5e 0x1e84053813b0fc2))) (q (q (w 0x54c00387870f66 0x5c00c8151029a 0x1b3c0a980a88073 0x1e3a027c001002e) (w 0x15639887470b92 0xf1c30a83510ae9 0x13840a3848b095e 0x1b3c043879f0002)) (q (w 0x113a02cc4d90dde 0x1e6202fc32100be 0x1e0a034c0170142 0x1a7c319807f00be) (w 0x13c65680a100b2 0xa400b80190072 0x16426c87050dde 0xe402780690142))))) (q (q (q (q (w 0x106a00cc793002e 0x3b409b846107b6 0x423b819d0f22 0x133c5ef80808053) (w 0x47c35c86310052 0x6400b8167033a 0x9141ad40178002 0x3443cf4019859e)) (q (w 0x1b6c48c82c48053 0x18c42518987016e 0xe639086d1023e 0x23b2027c66f0f69) (w 0x21ec07e8071063a 0x1a3c00c893b03ca 0x28842fd405989b2 0x164c2d183db130a))) (q (q (w 0x262c56a405f8b1e 0xbea034c001119e 0x2e8415b40738272 0x30c08b836c80eb) (w 0x20a03bc0cd0192 0xdac44740898bea 0x138c134825f0112 0x5e449482b71242)) (q (w 0x18b43c487710f0e 0x1dda044c7210da2 0x27601e817900e2 0x10c0f58627085d) (w 0x32409e80dd08ba 0x2740a140a38186 0x2763278681027e 0x2a60678991190d)))) (q (q (q (w 0x2e664381030d95 0xd2202fc00100bd 0x22ca065c7fd181a 0x1bec2c983db08ca) (w 0x235206cc0010e42 0x445740e18002 0x3ce000888281c7 0x2f7a07ac0010911)) (q (w 0x4469410d8002 0x466000839a822f 0x159a090c0010805 0x406d412b8002) (w 0x4b6000898a81b7 0x116a097c0010b11 0x423141318002 0x4e60008406826f))) (q (q (w 0x1daa000c0010a39 0x7743b5413f9712 0x5160c7876a8287 0x1daa0a4c1850ed5) (w 0x93c3b5415183b6 0x576111876a82b3 0x1daa0b5c88b0ed5 0x2c1c3b541758fda)) (q (w 0x5fe57a876a82fb 0x1daa0c0c9d10ed5 0x2bcc3b541859002 0x63e5e2876a831b) (w 0x46a0c8c20b16cd 0x12ac3b5411b8416 0x35e06b876a8327 0x1daa0dac20b11e9)))))) (q (q (q (q (q (w 0x12143b541bd93b6 0x736105898e838f 0x1daa0edc2030ed5 0x82c38b40e581ca) (w 0x786374876a83bb 0x2eaa0f3c19d0f21 0x5e415b8357019e 0x10220f9c2f703d7)) (q (w 0x1e1c22e8807007e 0xc740f5865683eb 0x107c14a81f504ce 0x1a3c11d887b0032) (w 0x1a7c340867109b2 0x1e440f5c7210df6 0x17942e7896903ae 0x186a0ebc4d90d1e))) (q (q (w 0x75c3cc41fb819e 0xc642a388ea83af 0x75c3cc887b11ba 0x75e00b803b0a16) (w 0x7b40e780910fe9 0xac415a803f001a 0x5e422e88071582 0xc6c0b8865683fb)) (q (w 0x1e1c133831d1582 0x5c611d812303fa 0x7fe17f81c30cad 0x48e11d81fd0245) (w 0x70c15b81fb0c45 0xb2c3c1826706ae 0x201c01f8123059e 0x8ec285817908ba)))) (q (q (q (w 0xb3c16581fe83f7 0x1e1c1338171069a 0x5c2e7850b03f6 0x1a3c3cc81e70bca) (w 0x18cc340867109b2 0xec39086fb0d3e 0x15dc02a41d783ae 0xb2c0fa405583b2)) (q (w 0xf0411d887b0032 0x19c426c868f0f16 0x3430d41d98d3e 0x5e422e8357056e) (w 0xbfc0e186570c46 0xd3416782cb0042 0x99c0f3823b02e2 0x16dc08a88dc82e3))) (q (q (w 0x1e4208ac01703ae 0x7ac3ab81c38872 0x1a3c2e7884f12d2 0x8043cf41d789b2) (w 0x7d608a850b0f06 0x6540a9812d0e61 0x79c65380b2832b 0x6743ba88dc8167)) (q (w 0x4b408081e883f7 0x2cc19088890312 0x454043819503f6 0x6260fa80b3802e) (w 0x76408a81d70f31 0x62628580170312 0xd5c06780210c35 0x6220cac157056e))))) (q (q (q (q (w 0x4426440b38166 0x16c431d856b0f2a 0x109439086d10c12 0xb407e84a30596) (w 0xc8426c868f093e 0x99415682ab0f32 0x1a7c31982cb10da 0x1a3c24f8425034e)) (q (w 0x142c3cf832109b2 0x2cc00b81150b9e 0x1a425140118f06 0x5c00880698212) (w 0x7ca008c0170266 0xf944038295059e 0x1a7c3408671091e 0x4603180108167))) (q (q (w 0x1d5c168860510c1 0x42084c4d90d1e 0x6840574011810a 0xf94560831d0636) (w 0x99c34f86810cf6 0x18cc56186a0815f 0x45619086970d02 0x6260678177056d)) (q (w 0x1d3a0d0c3f30b41 0x9443882d102b6 0xaa43cb84b3015e 0xfe43d740258022) (w 0x11d402f8025015f 0x4439086fb01d6 0x1d22012c78304ce 0x5c2218109032e)))) (q (q (q (w 0x21da012c0250f06 0x10c439086fb04ce 0x440128783002e 0x17e0998016804b) (w 0x4b439d4025804a 0x24aa0d3c5eb02a6 0x3c447865504d2 0xb2c01b8ccb03da)) (q (w 0x5e427084e309a2 0x24a43c4878b0782 0x1a3c1548787070a 0x1b4434f867109b2) (w 0x9400887210df6 0x1d440f581c2806f 0x173c00880250f6e 0x1edc42f89690f76))) (q (q (w 0x4401284d90d1e 0xe8c1a58ac08387 0x76613388bd02f2 0x14b40818c851109) (w 0x332c2b9816502ee 0x1f4411d841f0032 0xc740ec87af009a 0x24ec45e83190636)) (q (w 0xdc13381c30392 0x1364377868f0552 0x9434f86810ce2 0xa4c20240378bca) (w 0x332c20b888f0b26 0x226c27180cf018e 0x1e243c5808902f2 0xaa43c383851252))))))) (q (q (q (q (q (q (w 0x1bec368869f0ce2 0x13601280110e42 0x1eb40b882d30245 0x19c426c868f0f6e) (w 0x1bec34f86330d02 0x179401280110e42 0x22601b81e7009a 0x7240ec884b00f5)) (q (w 0xdc0f3804d0112 0x1a7c34086710552 0x75c2794037804a 0x136434782a90f6e) (w 0x1e0c01b80250022 0x7240ec804e809b 0x6540f3404f84ce 0x13408a832102f2))) (q (q (w 0x99c02787bd0f5a 0x18cc01280370f06 0x4434f86710d02 0x2a201bc0e9004b) (w 0x278402380c70a1e 0x47c36083050362 0x1c8437d81e7190e 0x54c0968740808f)) (q (w 0x1643de404d8cc6 0x3043db4089909e 0x22613380890f86 0x195a02ac055006d) (w 0x21ec165831d00b2 0x136434780191022 0x1bec13385e50b9e 0xc7460140598e42)))) (q (q (q (w 0x2ffc07e80f90636 0x1edc64b893b117a 0x179402a826700b2 0x9400386810982) (w 0xdc008869f0ce2 0x1c0448782800f 0x15ca003c011006e 0x300202ac52f0662)) (q (w 0x332c18d831d018e 0x11a01ec03d00f6 0x1c8437d87a30172 0xf440d404783ce) (w 0x11c0e4893b117a 0x51c338823b01d6 0x1a7c34082670312 0x1ca01ec1e70022))) (q (q (w 0x1edc49d88bd069e 0x13043c18267007a 0xdc34f8671004a 0x882012c0070022) (w 0xf60a380f50886 0x17b411b83af0b59 0xf1c01e878d0f62 0x1e3c11d88cd0a5e)) (q (w 0x1bbc15487890f16 0x9400384d90e26 0x312201ec0370022 0x13643478bb5034e) (w 0xf401280070022 0x24ec03988bc804b 0x1a7c3388007004a 0x3dc01b803d04ce))))) (q (q (q (q (w 0x1a043198007007a 0x32a003c0370d3e 0x4415487fd0b86 0x5ac01a4025800e) (w 0x15ca012c017004a 0x136416583310dde 0x217c11d841f10f6 0xf62218016806f)) (q (w 0x65c3a880d10ea5 0x5c2e7803d0212 0x440038783004a 0x53a023c01700d2) (w 0x78c14b825d0e1a 0x69c190852f0792 0x5c2e78087009a 0x6743c180070552))) (q (q (w 0x960088025008e 0x244421f852d12c1 0x5c2db8421078e 0x13643778147000e) (w 0x11c0438025008e 0x1341bd81a6800f 0x11c00387830476 0x13600b80250022)) (q (w 0x21e43a984230f49 0x231c096876502aa 0x1343e187b706f6 0x1c34f8633002e) (w 0x443c18047004a 0x5bc1188186800f 0x11e0248006804b 0xcd2026c48b0295)))) (q (q (q (w 0xac40f8823504be 0x1a7c340867b07ca 0x714119880680b3 0x16419585f280d3) (w 0xe1426b867b07ca 0x173c2f280070ad2 0x1c8437d86d102f2 0x5c34f867100d2)) (q (w 0x16600887890f0e 0x6440ee81af0b95 0x1ce278855d09aa 0x44560802507c9) (w 0x145c34f868100da 0xd2c0104025800e 0x33c1ab80b30c36 0x1d440ab84390f22))) (q (q (w 0x19c40bc81d9056e 0x99c34f86330d02 0x164023407b85a2 0x1f42012c02500b3) (w 0x5e433d8739009a 0x1c560802505e2 0x1a7c34084d90d1e 0xc7c45e402580b2)) (q (w 0x11c03d87ad0276 0x164133802505a2 0x9600b80070022 0x29243fe89450195) (w 0x4415484bb004a 0x248c46e4025802e 0x17c00b8007004a 0xf9419685f2804b)))))) (q (q (q (q (q (w 0x1b4426c868f1062 0xb3c612404d8e42 0x5e4034804d0596 0x1e241c287870f1e) (w 0x1a7c33880070ad2 0x4401287210da2 0x1eb403d8114809b 0x1342e7804a80b3)) (q (w 0x4401280070f1e 0x164279404b808e 0xaa4025804f0f7a 0x1a0433884d90d1e) (w 0x11c00880250d3e 0x841ab861a8097 0x454190817902ae 0x62402787bd0f5a))) (q (q (w 0x12c0f3878304ce 0x19c43408633008e 0x4600880250d3e 0x8608480310ed1) (w 0x65c05a80110045 0xb407684250462 0x1364347849f0642 0xc43a640118f06)) (q (w 0xb408080110ebe 0x841908197093e 0x13643478007016a 0x5a008c783004a) (w 0x440a386cf0262 0x6ec0974011800e 0x42010c51707b2 0x4d2003c0070056)))) (q (q (q (w 0x196c212401186b2 0xc6c11240238f7a 0x1a7c43d841f0ce2 0xa5402a40258476) (w 0xc60038772805b 0x1f1c3cf8aef0e05 0x10c400b404789c2 0x4b42118c1c8097)) (q (w 0x13e34f864f009b 0xe042598011091d 0x1ccc3cb8609048e 0x13c008c8e90da6) (w 0x12c3c885cf0f06 0x13e3ca80170076 0x154c18f85c90e85 0x1ad45d180bf053e))) (q (q (w 0x15634f864f025a 0x5c02587910062 0xec008404f809e 0x5c3c1804f0b9e) (w 0x1c2a008c7990f2a 0x1e42027c73318d2 0x13634f864f009a 0x91c23b887d0f3d)) (q (w 0x1ccc027879701a2 0x10c402687830b9e 0x1e6400880170076 0xc60188055009b) (w 0x1e0a027c41d1201 0x5c21887910062 0x1e0c01480228063 0x134218804f0062))))) (q (q (q (q (w 0x5c01d84bb0b9e 0x1e0a008c7990022 0x4b44638ad50972 0x21ea011c0170022) (w 0x8c00f878318d2 0x10ec1eb40118022 0x4b443d85530842 0x8e0748010803f)) (q (w 0x4b400f815f0e85 0xb740d1821915aa 0x107c11d88e91092 0x195c475811c803f) (w 0xbdc2b9852d003e 0xc6c18f831d0392 0x107c21280250632 0x1c11d878310f6))) (q (q (w 0x18bc2e780110982 0x5c39086fb11d2 0xb12003c7990046 0x87a008c0d3028a) (w 0x7e0038017025a 0x1c00b84430585 0x7e0248007803e 0x30742bb812d0e65)) (q (w 0x1e4400b811f0c62 0x28401e801f0096 0xb6c0d64007800e 0x7e17a8006802f) (w 0x1c48784590159 0x2ac2fc80e28047 0x8e0038023151a 0x22cc1d5832b1385)))) (q (q (q (w 0x28c442e81f9065e 0x1f043b287b7015e 0x1364347877d0f5e 0x662012c8e90da6) (w 0x17d43e440298632 0xe3c3cd40318f66 0x1dec3dd87bd075a 0x1f0201ec4d90e0a)) (q (w 0x18f407940318062 0x1c538831702ea 0x13625987b48097 0x1a02ac273000d) (w 0x9ec003405984f2 0x1ee19c800680bf 0x1a044c337000d 0x178400340a98286))) (q (q (w 0x2b608980068157 0x1a057c111000d 0xc3400340b3821e 0x2e61848006816b) (w 0x1a060c10b000d 0xc3c00340c7820e 0x33e18980068197 0x1a068c315000d)) (q (w 0xcfc00340d38622 0x3ae18b800681c7 0x9b207ac01f039d 0xa0400340f7803e) (w 0x3f61d2800681f3 0x1a080c151000d 0xc1c003410384fe 0x42619d8006820f)))))))) (q (q (q (q (q (q (q (w 0x1a085c30b000d 0x183c003410f90e6 0x44e39380068223 0x1a08ac175000d) (w 0x2c9c003411d82fe 0x4c65b68006825f 0x1a09ac01f1795 0x237c003413b9736)) (q (w 0x46608c80068287 0x1a0a5c841000d 0x23e40034151836a 0x55e437800682ab) (w 0x1a0b8c1c7000d 0x734003412b8256 0x5de19e800682eb 0x1a0bfc90d000d))) (q (q (w 0x36c00341878652 0x6260cd800681b7 0x1a013c027000d 0x243c00341918b4e) (w 0x1460288006832b 0x1a0cbc8e1000d 0xa1400341999196 0x68e00f8a388337)) (q (w 0x1a0d3c1db000d 0x39400340a5814a 0x6b6538800681cb 0xd520d7cc43000d) (w 0x78400341b1803e 0x6ee6618006836b 0x1a0e1c2e7000d 0x4dc003405b80b6)))) (q (q (q (w 0x3fe07f8006826f 0x1a092c01f0249 0x4e400341c78456 0x1e41c80068273) (w 0x28a00dc01f0035 0x7c04e40a3803e 0x4dc240853c803f 0x1c2c397409d81c6)) (q (w 0xe542c941378efa 0x72606180910126 0x6860d780ab0341 0x1f6c35280cd0035) (w 0x1df43d787c10f86 0x17200dc69f0c9e 0x33451982b700ce 0x1b1a02ec6810c9e))) (q (q (w 0xd6a0e6c69f0c9e 0x1a3c0e681b90462 0x60c0c441b989b2 0x22b40c441cd85d6) (w 0x75e50487b2839f 0x75c2d28cc50f69 0x76e18c80ca83b3 0x1660838059106d)) (q (w 0x1df2046c2310119 0x33a045c08b03f2 0x78604581dd8632 0x61608388ef0309) (w 0x472014c029019d 0x2c020f1c851113a 0x7b431f41e99206 0x128c066813683d7))))) (q (q (q (q (w 0x78c08a811c826f 0x1dc36a81a4823b 0x326c44041a597d2 0x47625e811c83c7) (w 0x6ba078c0f10db5 0x3aa0e1c0fd0386 0x2dc01384eb01da 0x6bc1f780f2804f)) (q (w 0x56407341f18152 0x1e437f84711562 0x5c41f7818702da 0x214407f8ad102ee) (w 0x7c40258195035a 0x1ae442a4079822a 0x39e079811f07b6 0x1e43c881150152))) (q (q (w 0xec0254079897a 0x9645ad404b80f2 0x1874026407988ea 0xc64069825b01b2) (w 0x1a3c01e80310116 0x64c39086fb09b2 0x4841ed83e700f2 0x6540e080a901e6)) (q (w 0xc608a804b000a 0x682000cb450001 0x145c4c2404b8202 0x1bfc38e81190d1a) (w 0x1d2c0a7404d88ea 0x1dcc0cb815b0e8a 0x13412d8001037a 0x12c07581130012)))) (q (q (q (w 0xc40da803b0976 0x19c0828136809b 0x1e4401a8517009a 0x240da83190002) (w 0xec25d804b0226 0x23bc2ce404d8062 0x1dcc16989368117 0x1e743c8869f0d02)) (q (w 0x39c3c840d984b6 0xec02680030002 0x1ac5ad40038062 0xc623a80490bf6) (w 0x20c2026c107106d 0xc64035c4ef00fa 0x1f626c868f01a6 0x6bc024879900b2))) (q (q (w 0x9202cc0fd023a 0x962f2800700fa 0x12401288e503d1 0xc08e8059000a) (w 0x78a012c0fd0382 0x47401280598382 0x6cc61c407d8006 0x39e28b887f0a0e)) (q (w 0x840af87450d55 0x39c26f879d03a6 0x1f4046851710fe 0x1a3c01280fd035e) (w 0x86001811d09b2 0x1dca02cc11d00b1 0xa24069831903f2 0x8c428381690f3a)))))) (q (q (q (q (q (w 0x1402c8517072e 0x9426c868f0042 0x86001811d01fa 0x1aa012c1e10079) (w 0xf618c84d90d1e 0x8406780598f32 0x47426c868f004a 0x124010879d0006)) (q (w 0x9602c81b48043 0x19e202cc05f0275 0x2d840c7879100ce 0x58202fc11f0c62) (w 0x102c04f82ef005e 0xefc1e184330a06 0x20b43008a4506be 0x141b98799007a))) (q (q (w 0xf606c88a2805f 0x14080805f005e 0x2a425d80250292 0x8402c816d0006) (w 0xda2012c05701fa 0x1c1c0c2402f8d02 0xbc033891680af 0x1e4402b87731466)) (q (w 0x6d405581af0336 0x41c045402f8202 0x1d1438c814e80af 0x34c12d87730866) (w 0x9448a83e900ae 0x16601080a90976 0x1405484bb0079 0x12ec010802f00b2)))) (q (q (q (w 0x9408f86310d3e 0x6d2017c0a90006 0x10cc303403d844e 0xb2c4e640598462) (w 0x3ec00c863f07ca 0x6c35287930f3e 0xf400580590f22 0x18c401782310ee6)) (q (w 0x9426c811f0d1e 0xa402480210006 0x18c404d80b08007 0x13ac3b98719023e) (w 0x2ea001c00301da 0x22c065400b81da 0x860df81988037 0x2d8a012c0b302cd))) (q (q (w 0x1b3c014c4cf021a 0x69a001c003005f 0x55c09f81770046 0x21543c840238152) (w 0x3cc1ed803d8862 0x8c08a811f0d72 0x8e0248003097a 0x8c005c4310015)) (q (w 0x2c00140238006 0x34c0ef8b0080b3 0x17244bc873680bf 0x31743a48053048e) (w 0xc6407187f3091e 0x10c43c880bb00be 0x47c31880030ee6 0x8e07280230076))))) (q (q (q (q (w 0x96c18c81d100b9 0x70434f80eb019e 0x10c43c8877303c6 0x16401d80030046) (w 0x106401e40238092 0xc46e80e107b6 0x33a005c0030016 0xb443a840538382)) (q (w 0x96c22482b30c22 0x168405d87730f26 0xf41ed87990f3e 0x1a7c2d186b90d02) (w 0x13c38f874b023e 0x2c218843b0886 0x12401a885102d6 0x1b3a005c0030046))) (q (q (w 0x2a011c147032e 0x1012001c0030266 0x1e4c3cb84b307c6 0x2d743a4400b8f2a) (w 0xc6433d82c905c2 0x4c4075403d81a2 0x164c0ec844a809f 0x3cc0c683db04b6)) (q (w 0x10a408081f100f2 0xc00087210df6 0xb8421987488003 0x33c18c867b00b3) (w 0x60ce80010f3a 0x12c02ec1810889 0x18043dc835f020e 0x2d6c4eb83a10802)))) (q (q (q (w 0x425d800308ea 0x1cea025c10101e6 0x108c171874107c2 0x644163405f81be) (w 0x6bc0dd812b1176 0x40407980fd0006 0x4840a140678076 0x4040258067000a)) (q (w 0xec00084bb0006 0x1bfc34680308003 0x1d5c1f08750800b 0xb6c120824700be) (w 0x19ec24782df05c2 0x3ac18c80050046 0x40aa879d019e 0xc3cc803b0552))) (q (q (w 0x15402680f88003 0x8e1ea867a800b 0xc640b681830042 0x14069813b000e) (w 0x1607e803b0006 0x1e0e0803b03c5 0x1c1c02b4031800a 0xc01880f902fe)) (q (w 0x16002803b0976 0x45a010c0e30041 0xb843a4801101aa 0x77433d40118592) (w 0xf408180110063 0x460aa879d033a 0x1bec008806501d5 0x400281550e42))))))) (q (q (q (q (q (q (w 0x78a000c0030076 0x70c0b681390af2 0x73401d81c101fa 0x14402740058006) (w 0x73c16480308023 0x554008813301d6 0xc00081cd000a 0xd8c02e40018092)) (q (w 0x6bc2aa818d06be 0xec00180af144e 0x408580b501fa 0x6345c780088023) (w 0x119c22687908063 0x220201ec11f0d82 0x34275404b8a5a 0x3608f86310282))) (q (q (w 0x1e4c025803d0c01 0x70407683270062 0xec00180b50202 0x44000810b01fa) (w 0x1c740ae80d68063 0xc0088031014a 0x2d4080803b0976 0x1e00380118002)) (q (w 0x1c0a185570011 0xec25d80030022 0x1e02480010202 0x4602a80b9106d) (w 0x5b40c180210045 0x44065831900f6 0x14401d80070002 0x142408840118006)))) (q (q (q (w 0x840c1816c8043 0x4402d88910d9e 0x407684bb00a2 0x4601d8003000e) (w 0x1a5c41882c90581 0x407681db0d3e 0xb0a010c003000e 0x5b4004817d0066)) (q (w 0xc09380890212 0x406080c7028e 0x840a6875d0196 0x30ac2754021800e) (w 0x514011c1b90592 0x30408b83bc8063 0x2dc01881bb015a 0x1b0400380ed09d6))) (q (q (w 0x840008103023e 0x21da018c0030022 0x96c018819d004a 0x439086fb0042) (w 0x1c1c00d40218076 0xc008802101f2 0x1e003803b0976 0x1a008c07b02d9)) (q (w 0x1600280078092 0xc6433d80270ff5 0x32c0018007000a 0x6e0038133000a) (w 0x73c15c81330045 0x6c07c813100a2 0x73400080ed000a 0x3a40248003000e))))) (q (q (q (q (w 0x2ea2001c1b70003 0x332a002c7150fb6 0x21243cc80079742 0x704000801b91d2) (w 0x128c05181408043 0x1bfc31e80ea8047 0x79c0668128804b 0xc3b980250e42)) (q (w 0x320c09140258042 0xc6412d80d0804f 0x1ecc16985dd029e 0x136434780cd004e) (w 0x1c8431688e91092 0x142c11d877303ce 0x1e54023879c804f 0x79c3b98005004e))) (q (q (w 0x94390862d0006 0x2001c0010042 0x21ec18c8053000e 0x1600088e91092) (w 0x860f68abb0269 0x960f78abb0361 0x1e62013cbab091d 0x21240034005800a)) (q (w 0xb2c158400791d2 0x704075403184be 0x11cc09687608067 0xca01dc00102f2) (w 0xec15b8ccb04b6 0x79c066814d02a6 0x18b447488490ee6 0x1404380010e42)))) (q (q (q (w 0x1603180038006 0x84425180bd014d 0x22e40bc88a10e36 0xce00084d90d1e) (w 0x29b440f82691811 0x20c3f8403b8f76 0x374403803b007b 0x18b401888e91092)) (q (w 0x8d4447403b8e42 0x117401181c90192 0x1bec08f86310946 0x11e390862d0062) (w 0x1c6c0f681d709ad 0x11c10783e5091e 0x23a436985690076 0x86a01dc7210df6))) (q (q (w 0x29b4064888f1812 0x1c6c0cf82b504d2 0x1eb40b682d3103e 0xcc018803b0f66) (w 0x23a442485e500da 0xce00087210c5a 0xc6424780171061 0x22cc29683ab1056)) (q (w 0x136434785e510ba 0x84c1068012802f 0x1401987728093 0xddc47f40058006) (w 0x5e401e87968067 0x12cc03484d68097 0x11c107879707ca 0x173c2b481790096)))))) (q (q (q (q (q (w 0x1bec47486d31092 0x11e2f287950e42 0x5ec1d5861b128d 0x212410d885d1166) (w 0x11c3b9404b91d2 0x12f400080050066 0x18c401140058006 0x31bc38d4023823e)) (q (w 0x1c843168c830062 0x8c0bc803380de 0x11e3ce80010a16 0x1ecc3da82d30fcd) (w 0x175a023c005008e 0x1dca026c2d30e0a 0xb341584047808e 0x28c40b2404f84be))) (q (q (w 0x72c0e284b30c4e 0x37401181c90192 0x1bec47486d30946 0x1c843168179009e) (w 0x72c3148c2280a7 0x3740e480c90352 0x1c8437d84a308ba 0x23a43698179098e)) (q (w 0x16e15787e680af 0x223c16a81a90ba9 0x16c02782190436 0x5e40198052809f) (w 0x169402640538f3a 0x136402987b30f6a 0x104446404d8002 0x2174459800f0a6a)))) (q (q (q (w 0xecc34d400f81ba 0x68c14886890bde 0x543f840418132 0x5040fb804102f6) (w 0x1c4c08f86310946 0x87439086fb0b1e 0x1dca020c4d90e0a 0x11e0028047009a)) (q (w 0x14e066842b0f21 0x1c843168179056e 0x6ac5d4405b8002 0x131c265837f06da) (w 0x9a02ec1791136 0x1c430d82cf14ce 0x142c011884900de 0xad402d825f04d2))) (q (q (w 0x1c8431688e900a6 0xddc3ca800102f2 0x9e25e8003008e 0x14e01184b300ad) (w 0xa3c1ac888f001d 0x13ac15a82b7012a 0x323c3f8837f034a 0x1bc3cb879f0966)) (q (w 0x15a40bc805300e2 0x18b447486d30b9e 0x9c3ca80010e42 0x160018047000a) (w 0xdfc0d486290795 0x1fc42918219002a 0x2840028772801f 0x70400d40038006))))) (q (q (q (q (w 0x160008003035a 0x204416780211995 0x1da00dc23b10f6 0x5e4489402186fe) (w 0x34418c863e804f 0x704568805b04b6 0x136434784bd004e 0x9a403a40478002)) (q (w 0x29b45338c0917d2 0x156c001828d008e 0x1bc390862d000a 0x428587950046) (w 0x15e06184f6808f 0x8c02380330f39 0x43ca81790a16 0x7ac07a40238ee6))) (q (q (w 0x1aa436d805d0966 0x1c431086290cce 0x173c0bc856900ae 0x9c22e803f807e) (w 0x23a436984d90d1e 0x43ca87210c5a 0x11e0028023009a 0xa3402b8c2900a5)) (q (w 0x5e4390862d0ad2 0xc02685cf008e 0x43ca8023000a 0x117401f803a808f) (w 0x1b4c26c868f004e 0x5e4390862d11d2 0x83c44040278bca 0x173c09780530a5a)))) (q (q (q (w 0x9c01d85690002 0x1e540bc80470bca 0x401180050006 0xe00280a10ee6) (w 0x1c00c832d0049 0x1ed43d7887b006e 0x1626c868f0a16 0x134411d80191755)) (q (w 0x140bc87990062 0x340a080c300de 0x18c400180ed09d6 0x212426c868f023e) (w 0x18c390862d11d2 0xeda002c7730002 0x20d4085860108b2 0x156c33f8541038e))) (q (q (w 0xabc5d54007897a 0x3d2006c0190596 0x19a466584d103da 0x1bc5d087991812) (w 0x1a3c42480c30282 0x136447484eb0c62 0x3b40008007023e 0x1dcc002850b0006)) (q (w 0x323c01087f0800b 0x1bc3ca81790f2e 0x193c07684eb0282 0x439086d10d3e) (w 0xe3b980050006 0x284c408800d10f5 0x1c427580c30f32 0x1a7c33884d90d1e))))))))) (q (q (q (q (q (q (w 0x1b640b18164800b 0x33c04e875c800f 0x30240ea80ef0f26 0x641658319000e) (w 0x1e64408885f10f6 0x193c26c86ef0d1e 0x1409e80ed0d3e 0x1e00080030982)) (q (w 0x1e7401982110e35 0x6610882b4801b 0x400380730019 0x4a003c4bf0006) (w 0x86000869f1426 0x5b2011c3f70431 0x1454022888d051a 0x13d418c8c1b0a5a))) (q (q (w 0xabc10689b11062 0x8c42ae806d02de 0x9600082350466 0x9410d8031111d) (w 0x12fc0108023046a 0x1b7c34084d90d1e 0x19c406480c300fe 0x1a7c32781410002)) (q (w 0xc00387970946 0x1e00180850ee6 0x128c3388a130045 0x8603180010d3e) (w 0x302415580970895 0xb2c2f481650036 0x1a5c3388539059e 0x1401b841f10f6)))) (q (q (q (w 0x18c26087990d3e 0x142c01080070f3e 0xda002c0030002 0x13043cc879f1936) (w 0x1400080070006 0x1f1c027879c8037 0x30c06487970f3e 0x1a7c34086710946)) (q (w 0x12fc08d84d90e0a 0x6c08d800d0002 0x425f80070006 0x622001c773000a) (w 0x1e72002c2eb0316 0x21ec377879500c2 0x17943cc84d9083e 0x1e72003c50b0002))) (q (q (w 0x1a7c34b881100b2 0x3600084310f32 0x3b431080c509d5 0x7b407a80cf0cce) (w 0x1bc03889130382 0x6243c881e502de 0x21ec11d82c90632 0x43cc850b083e)) (q (w 0x1a006c00d0006 0x1f7a003c00d010a 0x1e543cc879d0f8e 0x3400384d90e0a) (w 0x1bbc0164007810a 0x1e5c26c841f10f6 0x5d2006c79f1426 0x3402881310022))))) (q (q (q (q (w 0x1c00084c1000a 0xd2002c0030b9e 0x1c00080051212 0x18440a58bc2800b) (w 0x230c3cf86c90012 0x1724087815f179e 0xb2417083190e92 0x15dc20f887b0e66)) (q (w 0x4001879d0f2e 0x1d22004c005000e 0xb843998c9b0b92 0x1e543ce857714c6) (w 0x2426c86ef083e 0x160038001000a 0x1e62003c0410809 0x260158005800a))) (q (q (w 0x3b437f85a30015 0x2040a888451402 0x110c21d88dd0f22 0x47c3188431087e) (w 0x24000800500c6 0xdfc32c836c8017 0x8443f88b470996 0x26d2006c4b300e2)) (q (w 0x5bc0b982c70b56 0x2dc04781f7001e 0x8d400684a30282 0x47c31884b30466) (w 0x1bec368869f0ce2 0x1b5c48c400d8e42 0xb241ac86510312 0x123c1f28331065a)))) (q (q (q (w 0x3e39086d10b9e 0x7dc3a482ed0071 0x173c2518141017e 0x202008c11f0c62) (w 0x84421184cb01e2 0x105400883bd00e2 0x4b411a800d0eba 0x1b043688733001e)) (q (w 0x1c842bb84b30c62 0x1e543cb879f023e 0x173c03180090016 0x142b480030002) (w 0x3607a821a8017 0x1872007c0630009 0x1c400e8097012a 0x1c8437d84eb0946))) (q (q (w 0x244049844a8023 0x76038801c8037 0x542c785a9111d 0x83407587f104b6) (w 0x8cc11a804b0382 0x4c076808f03ee 0x18c434f84a30282 0x12cc39086fb023e)) (q (w 0x83c108803c802b 0x17440248b468043 0x96c02a858f002e 0xf9418c85c702ea) (w 0x12cc00a8021091e 0x1e543ce879f0f2e 0x1a7c39086d10df6 0x142b48003001e)))))) (q (q (q (w 0x1600580090002 0x299c0b986650019 0x3633880130466 0x3dc2c784c30ba5) (w 0x299c02186750436 0x18c40a08013001a 0x13643828671023e 0x1a5c4d087210df6)) (q (w 0x36008801b0d3e 0x169400684b3000d 0x4400d801c800f 0x1e543ce87c7000e) (w 0x2c00480050bca 0xe00182a90002 0xe00180290d9e 0xb443b9400581b6))) (q (q (w 0x7c34f40078e92 0xc09287728013 0x2e3c880070002 0x1e6434280090f29) (w 0x1dcc0038719083e 0x2d8c00580010006 0x1e2198003800a 0x1e7464180190e35)) (q (w 0x26390862d0946 0x22001c4430005 0x1c3c88001019a 0x1401787730006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h108 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u32 := (R (R (R Z4067 u39 39) u96 96) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1114 82),(R u108 (R u98 Z2145 98) 108),(R (R Z3227 u125 125) u128 128)⟩,⟨Z356,Z1274,Z2365,Z3579⟩,⟨(R u15 Z634 15),(R (R Z1470 u31 31) u61 61),Z2693,Z3849⟩,⟨(R Z941 u17 17),(R u34 Z1811 34),(R Z2909 u128 128),Z4049⟩⟩,⟨⟨(R u65 Z126 65),Z1162,(R u108 Z2197 108),Z3321⟩,⟨(R u65 Z443 65),(R u82 Z1325 82),(R u112 (R u108 Z2462 108) 112),Z3639⟩,⟨Z694,(R u32 Z1504 32),Z2742,Z3883⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4127⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1197 32),(R u112 (R u108 Z2267 108) 112),Z3451⟩,⟨Z522,(R (R Z1390 u95 95) u123 123),Z2594,Z3739⟩,⟨(R (R u15 Z748 15) u31 31),Z1545,Z2781,Z3917⟩,⟨Z1023,(R u98 Z1948 98),Z3003,Z4163⟩⟩,⟨⟨Z288,Z1242,(R Z2325 u125 125),Z3505⟩,⟨(R u108 Z595 108),(R u32 Z1413 32),Z2652,Z3805⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1736 98),(R u127 Z2843 127),Z3955⟩,⟨Z1069,Z2074,(R u108 Z3117 108),Z1069⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1121 82),(R u108 (R u98 Z2154 98) 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z403,(R Z1285 u81 81),(R u112 Z2370 112),Z3596⟩,⟨Z651,Z1479,(R Z2699 u114 114),Z3861⟩,⟨Z951,(R u108 (R u98 Z1836 98) 108),Z2921,Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1178,(R u112 (R u108 Z2250 108) 112),Z3327⟩,⟨(R u65 Z450 65),Z1341,(R u112 Z2470 112),Z3651⟩,⟨Z705,Z1510,(R Z2751 u125 125),Z3895⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2969,Z4131⟩⟩,⟨⟨(R u65 Z225 65),Z1205,Z2283,Z3463⟩,⟨(R u15 Z529 15),Z1394,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u15 Z778 15),(R Z1552 u96 96),Z2788,(R (R Z3928 u39 39) u103 103)⟩,⟨Z1038,Z2027,(R Z3015 u114 114),Z4167⟩⟩,⟨⟨(R u15 Z302 15),Z1251,Z2335,Z3524⟩,⟨(R u108 Z611 108),Z1428,Z2664,Z3813⟩,⟨(R u82 Z907 82),Z1754,Z2859,Z3960⟩,⟨Z1076,Z2093,Z3195,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1135,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2380,Z3615⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨Z174,Z1182,(R u112 (R u108 Z2255 108) 112),Z3337⟩,⟨Z491,(R (R Z1363 u31 31) u59 59),Z2488,Z3696⟩,⟨Z721,(R u32 Z1515 32),Z2756,Z3902⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R Z2989 u50 50),Z4155⟩⟩,⟨⟨(R u65 Z233 65),Z1215,(R Z2302 u61 61),Z3488⟩,⟨Z541,(R u32 Z1400 32),Z2633,Z3787⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1623 32),Z2795,Z3935⟩,⟨Z1051,(R u112 Z2052 112),Z3086,Z1051⟩⟩,⟨⟨(R u15 Z317 15),(R Z1260 u17 17),(R u112 Z2356 112),Z3543⟩,⟨(R u15 Z620 15),(R Z1445 u96 96),Z2678,Z3828⟩,⟨Z922,Z1780,(R Z2881 u55 55),Z4034⟩,⟨(R u18 Z1087 18),Z2106,(R Z3200 u61 61),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),(R (R Z2191 u44 44) u59 59),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R u63 (R u15 Z2401 15) 63),Z3620⟩,⟨(R Z667 u79 79),Z1500,Z2732,Z3876⟩,⟨(R Z965 u81 81),Z1886,Z2958,(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1190 32),(R u108 Z2259 108),Z3382⟩,⟨(R u15 Z513 15),Z1369,Z2525,Z3722⟩,⟨(R u15 Z726 15),Z1533,Z2768,Z3912⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z2994,Z4159⟩⟩,⟨⟨Z262,(R Z1230 u96 96),Z2311,Z3495⟩,⟨Z558,(R u32 Z1406 32),(R Z2644 u123 123),Z3799⟩,⟨Z814,(R u32 (R Z1630 u31 31) 32),(R Z2805 u114 114),Z3944⟩,⟨Z1058,(R u112 Z2057 112),(R (R Z3096 u44 44) u59 59),Z1058⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1267,Z2361,Z3560⟩,⟨(R u15 Z630 15),Z1453,Z2682,Z3835⟩,⟨Z935,(R (R Z1795 u97 97) u103 103),Z2891,Z4044⟩,⟨(R u82 Z1107 82),(R Z2115 u97 97),Z3223,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),(R u98 Z2148 98),(R Z3228 u125 125)⟩,⟨Z400,Z1277,(R u112 Z2367 112),Z3582⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R Z2694 u114 114),Z3854⟩,⟨Z948,(R u98 Z1826 98),(R Z2910 u128 128),(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1168,(R u108 Z2198 108),Z3323⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R u112 Z2463 112),Z3641⟩,⟨Z695,Z1506,(R Z2747 u125 125),Z3884⟩,⟨(R u18 Z972 18),(R (R Z1904 u97 97) u103 103),Z2965,Z4128⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1199 32),(R u112 (R u108 Z2268 108) 112),Z3456⟩,⟨(R u15 Z524 15),(R Z1391 u123 123),Z2598,Z3742⟩,⟨(R (R u15 Z749 15) u31 31),Z1546,Z2782,Z3918⟩,⟨Z1025,(R u98 Z1950 98),Z3004,Z4164⟩⟩,⟨⟨Z293,Z1245,(R Z2326 u125 125),Z3506⟩,⟨(R u108 Z606 108),Z1418,Z2654,Z3806⟩,⟨(R u18 Z890 18),(R u98 Z1739 98),(R u127 Z2847 127),Z3956⟩,⟨(R Z1070 u81 81),Z2076,(R (R Z3119 u123 123) u128 128),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1129,(R u108 (R u98 Z2157 98) 108),(R u127 Z3260 127)⟩,⟨Z404,(R Z1286 u81 81),(R u112 Z2371 112),Z3602⟩,⟨Z652,Z1481,Z2700,Z3862⟩,⟨Z952,(R u98 Z1837 98),Z2922,Z4061⟩⟩,⟨⟨Z139,(R Z1179 u95 95),(R u108 Z2252 108),Z3328⟩,⟨(R u65 Z452 65),Z1343,(R u112 (R u108 Z2472 108) 112),Z3670⟩,⟨Z718,(R u32 Z1512 32),(R Z2752 u125 125),Z3896⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2972,Z4132⟩⟩,⟨⟨(R u65 Z227 65),Z1211,Z2294,Z3464⟩,⟨(R u15 Z530 15),(R u32 Z1395 32),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R u15 Z779 15),(R u32 Z1617 32),Z2789,Z3929⟩,⟨Z1039,Z2030,(R Z3016 u114 114),Z1039⟩⟩,⟨⟨(R u15 Z305 15),Z1254,Z2337,Z3536⟩,⟨Z612,Z1429,Z2665,Z3817⟩,⟨(R u82 Z910 82),Z1766,Z2872,(R (R Z4022 u39 39) u103 103)⟩,⟨(R u18 Z1077 18),Z2096,Z3196,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1141,(R u98 Z2163 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2382,Z3616⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨Z962,Z1852,(R (R Z2938 u59 59) u61 61),(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨Z175,(R u32 Z1184 32),(R u112 (R u108 Z2256 108) 112),Z3339⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),Z2499,Z3716⟩,⟨Z722,(R u32 Z1516 32),Z2757,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R Z2990 u50 50),Z4156⟩⟩,⟨⟨(R u65 Z237 65),Z1218,Z2303,Z3489⟩,⟨Z546,(R u32 Z1401 32),(R Z2641 u123 123),Z3789⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 (R Z1627 u31 31) 32),Z2799,Z3936⟩,⟨Z1052,Z2053,(R (R Z3092 u44 44) u59 59),Z1052⟩⟩,⟨⟨(R Z323 u39 39),Z1262,(R u112 Z2357 112),Z3546⟩,⟨(R u15 Z621 15),(R Z1446 u96 96),Z2679,Z3829⟩,⟨Z924,Z1792,(R Z2883 u55 55),(R (R Z4038 u39 39) u103 103)⟩,⟨(R u18 Z1089 18),Z2109,(R Z3201 u61 61),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R u127 (R u112 Z2411 112) 127),Z3632⟩,⟨(R Z668 u79 79),(R u32 Z1501 32),Z2733,Z3880⟩,⟨(R Z966 u81 81),Z1887,(R (R Z2959 u123 123) u125 125),(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z195 1),(R u32 Z1191 32),(R u112 (R u108 Z2261 108) 112),Z3385⟩,⟨(R u15 Z517 15),Z1370,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u15 Z729 15),Z1534,(R Z2776 u50 50),Z3913⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z2995,Z4160⟩⟩,⟨⟨(R Z270 u2 2),Z1235,Z2313,Z3496⟩,⟨(R Z560 u79 79),(R u32 Z1407 32),(R Z2645 u123 123),Z3800⟩,⟨(R u112 Z816 112),(R u32 (R Z1631 u31 31) 32),(R u127 Z2834 127),Z3945⟩,⟨Z1063,Z2064,(R u108 Z3111 108),Z1063⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1268,Z2362,Z3574⟩,⟨(R u15 Z631 15),Z1455,Z2690,Z3837⟩,⟨Z936,Z1799,Z2898,Z4045⟩,⟨(R u82 Z1108 82),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨Z401,Z1280,(R u112 Z2368 112),Z3589⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),(R Z2696 u114 114),Z3858⟩,⟨Z949,(R u108 (R u98 Z1827 98) 108),(R Z2911 u128 128),Z4055⟩⟩,⟨⟨(R u65 Z128 65),(R Z1176 u95 95),(R u108 Z2200 108),Z3324⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R u112 (R u108 Z2466 108) 112),Z3642⟩,⟨Z700,Z1507,(R Z2748 u125 125),Z3885⟩,⟨(R u18 Z974 18),Z1905,Z2966,Z4129⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1200 32),(R u108 Z2273 108),Z3460⟩,⟨(R u15 Z525 15),(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1547 u96 96),Z2783,Z3923⟩,⟨Z1027,Z1955,Z3010,Z4165⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R Z2328 u125 125),Z3517⟩,⟨(R u108 Z607 108),Z1423,Z2655,Z3809⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2850 127),Z3957⟩,⟨(R Z1072 u81 81),Z2077,Z3177,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1130,(R u108 (R u98 Z2158 98) 108),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z405,Z1288,Z2374,Z3613⟩,⟨Z653,Z1490,Z2710,Z3864⟩,⟨Z953,(R u108 (R u98 Z1839 98) 108),(R (R Z2933 u59 59) u61 61),Z4063⟩⟩,⟨⟨Z172,(R Z1180 u95 95),(R u108 Z2253 108),Z3333⟩,⟨(R Z483 u2 2),Z1344,(R u112 (R u108 Z2479 108) 112),Z3689⟩,⟨Z719,(R u32 Z1513 32),Z2753,Z3900⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),Z2977,Z4153⟩⟩,⟨⟨(R u65 Z231 65),Z1212,(R Z2299 u61 61),Z3465⟩,⟨(R u15 Z531 15),Z1398,Z2630,Z3774⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 Z1618 32),Z2793,Z3930⟩,⟨(R Z1046 u17 17),(R (R Z2033 u39 39) u48 48),(R Z3017 u114 114),(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1256 u17 17),Z2339,Z3538⟩,⟨Z618,Z1430,(R Z2671 u50 50),Z3823⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1768 u33 33) u39 39),Z2878,Z4030⟩,⟨(R u18 Z1081 18),Z2102,(R Z3198 u61 61),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),Z2170,(R u63 Z3269 63)⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R u63 Z2394 63),Z3617⟩,⟨(R Z665 u79 79),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨Z963,Z1872,Z2947,(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨Z184,(R u32 Z1187 32),(R u108 Z2257 108),Z3341⟩,⟨(R Z509 u66 66),(R (R Z1366 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3718⟩,⟨Z723,Z1525,Z2762,Z3907⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),(R Z2991 u50 50),Z4157⟩⟩,⟨⟨(R u65 Z238 65),Z1224,Z2307,Z3491⟩,⟨Z548,Z1403,(R Z2642 u123 123),Z3793⟩,⟨(R u32 Z789 32),(R u32 (R Z1628 u31 31) 32),(R Z2802 u114 114),Z3938⟩,⟨Z1053,(R u112 Z2054 112),(R Z3093 u59 59),Z1053⟩⟩,⟨⟨Z329,Z1264,(R u112 Z2358 112),Z3553⟩,⟨(R u15 Z622 15),Z1447,Z2680,Z3830⟩,⟨Z926,(R (R Z1793 u97 97) u103 103),(R Z2884 u55 55),Z4039⟩,⟨(R u18 Z1094 18),(R Z2112 u97 97),Z3221,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R u127 (R u112 Z2414 112) 127),Z3633⟩,⟨(R Z670 u79 79),(R u32 Z1502 32),Z2736,Z3881⟩,⟨(R Z967 u81 81),Z1898,(R (R Z2960 u123 123) u125 125),(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z205 1),Z1192,(R u112 (R u108 Z2262 108) 112),Z3412⟩,⟨(R u15 Z518 15),Z1381,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3733⟩,⟨(R u15 Z735 15),Z1535,(R Z2778 u50 50),Z3914⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2997,Z4161⟩⟩,⟨⟨Z275,Z1236,Z2315,Z3498⟩,⟨(R Z561 u79 79),(R u32 Z1411 32),(R Z2646 u123 123),Z3801⟩,⟨(R u112 Z818 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2837 127),(R (R Z3949 u39 39) u103 103)⟩,⟨Z1064,Z2065,Z3112,Z1064⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1271,Z2363,Z3575⟩,⟨(R u15 Z632 15),(R Z1468 u31 31),Z2691,Z3847⟩,⟨(R Z938 u17 17),(R u34 Z1800 34),(R Z2906 u128 128),Z4046⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨Z402,(R Z1282 u81 81),(R u112 Z2369 112),Z3591⟩,⟨Z650,Z1478,(R Z2697 u114 114),Z3860⟩,⟨Z950,(R u98 Z1828 98),Z2912,Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R Z1177 u95 95),(R Z2222 u123 123),Z3325⟩,⟨(R u65 Z449 65),Z1337,(R u112 (R u108 Z2468 108) 112),Z3644⟩,⟨Z703,Z1509,(R Z2750 u125 125),Z3886⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2968,Z4130⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1202 32),Z2276,Z3462⟩,⟨Z528,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z777,(R Z1548 u96 96),Z2787,Z3924⟩,⟨Z1032,Z2011,(R Z3013 u114 114),Z4166⟩⟩,⟨⟨Z300,Z1248,Z2329,Z3521⟩,⟨(R u108 Z610 108),Z1424,Z2656,Z3810⟩,⟨(R u82 Z906 82),Z1746,(R Z2855 u103 103),Z3959⟩,⟨(R Z1074 u81 81),Z2091,Z3194,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1132,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2375,Z3614⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),Z2719,Z3866⟩,⟨Z960,(R u108 (R u98 Z1840 98) 108),(R (R Z2934 u59 59) u61 61),Z4064⟩⟩,⟨⟨Z173,(R Z1181 u95 95),(R u112 (R u108 Z2254 108) 112),Z3335⟩,⟨Z486,Z1349,(R (R u112 Z2485 112) u128 128),Z3691⟩,⟨Z720,(R u32 Z1514 32),Z2755,Z3901⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2978,Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1214,(R Z2300 u61 61),Z3467⟩,⟨Z532,(R u32 Z1399 32),Z2632,Z3784⟩,⟨(R u15 Z782 15),(R u32 Z1620 32),Z2794,Z3934⟩,⟨(R Z1048 u17 17),(R u112 Z2051 112),Z3071,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1259 u17 17),(R Z2355 u48 48),Z3540⟩,⟨(R u15 Z619 15),(R Z1443 u96 96),(R Z2673 u50 50),Z3826⟩,⟨Z917,(R (R Z1769 u33 33) u39 39),(R Z2880 u55 55),Z4032⟩,⟨(R u18 Z1083 18),Z2103,(R Z3199 u61 61),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1153 u31 31) u55 55),Z2185,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R u63 (R u15 Z2398 15) 63),Z3619⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R Z964 u81 81),(R (R Z1875 u33 33) u39 39),Z2948,(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨(R Z190 u66 66),Z1189,(R u108 Z2258 108),Z3375⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨(R u15 Z725 15),Z1532,Z2767,Z3908⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2992,Z4158⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2309,Z3493⟩,⟨Z554,Z1404,Z2643,Z3794⟩,⟨(R u32 Z791 32),(R u32 (R Z1629 u31 31) 32),(R Z2804 u114 114),Z3939⟩,⟨Z1057,(R u112 Z2055 112),(R (R Z3094 u44 44) u59 59),Z1057⟩⟩,⟨⟨Z332,Z1265,(R u112 Z2359 112),Z3559⟩,⟨Z628,Z1452,Z2681,Z3833⟩,⟨Z934,(R (R Z1794 u97 97) u103 103),Z2888,Z4040⟩,⟨(R u82 Z1103 82),(R Z2114 u97 97),Z3222,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1159,(R Z2196 u59 59),Z3319⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),(R u127 Z2420 127),Z3635⟩,⟨Z693,(R u32 Z1503 32),Z2739,Z3882⟩,⟨Z970,(R (R Z1900 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),(R (R Z4113 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1196 32),(R u112 (R u108 Z2266 108) 112),Z3415⟩,⟨(R u15 Z519 15),(R (R Z1389 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3735⟩,⟨(R (R u15 Z747 15) u31 31),Z1536,(R Z2779 u50 50),Z3916⟩,⟨Z1021,(R u98 Z1943 98),Z2998,Z4162⟩⟩,⟨⟨Z287,Z1239,(R Z2323 u125 125),Z3500⟩,⟨Z565,(R u32 Z1412 32),Z2647,Z3803⟩,⟨(R u112 Z821 112),(R u98 Z1735 98),(R u127 Z2841 127),Z3951⟩,⟨Z1065,Z2067,(R u108 Z3113 108),Z1065⟩⟩,⟨⟨Z353,Z1273,Z2364,Z3577⟩,⟨(R u15 Z633 15),(R (R Z1469 u31 31) u61 61),Z2692,Z3848⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),(R Z2907 u128 128),Z4048⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128),(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
