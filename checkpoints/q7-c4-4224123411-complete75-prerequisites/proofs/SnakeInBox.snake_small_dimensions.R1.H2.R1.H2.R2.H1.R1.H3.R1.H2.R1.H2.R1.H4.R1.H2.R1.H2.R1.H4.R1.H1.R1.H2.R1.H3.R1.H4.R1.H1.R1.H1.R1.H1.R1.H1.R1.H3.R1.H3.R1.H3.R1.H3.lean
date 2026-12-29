import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2082677 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315267629) (lf 133605361377491) (lf 3326245)) (node (lf 11879424137) (lf 6863008549520194945170) (lf 50583642390554) (lf 117658213859356)) (node (lf 50029859676187) (lf 102816351084699) (lf 127558852821158) (lf 131953610063926)) (node (lf 1368103) (lf 15638077641) (lf 132506990543024) (lf 1368103))) (node (node (lf 11208302727) (lf 26391433527310) (lf 14832803989) (lf 3293509)) (node (lf 10403111059) (lf 16443220149) (lf 761941) (lf 14630469662)) (node (lf 837755303000948874) (lf 12685058205) (lf 132506789404841) (lf 15435874371)) (node (lf 127005875364007) (lf 128657491845258) (lf 133605831098546) (lf 127005875364007))) (node (node (lf 2885902347) (lf 11879702701) (lf 14430134471) (lf 3309929)) (node (lf 47830836387863) (lf 100617260679318) (lf 6174736416) (lf 14630469667)) (node (lf 17594266632214) (lf 1679561) (lf 130307900334283) (lf 128657491050586)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 66528306077753) (lf 12416524455))) (node (node (lf 13758734477) (lf 32439284441139) (lf 103972048106303450790821912) (lf 117657945423896)) (node (lf 31338296188951) (lf 16711622837) (lf 958565) (lf 119858445107246)) (node (lf 811043) (lf 127007083520135) (lf 132507057873101) (lf 136354877866086)) (node (lf 102816082665643) (lf 16174948553) (lf 7785513052) (lf 102816082665643)))) (node (node (node (lf 1204363) (lf 11611234445) (lf 1744981) (lf 3244331)) (node (lf 936845489046913160) (lf 4094074931) (lf 14832853147) (lf 126454307012636)) (node (lf 32437673615371) (lf 102816283967642) (lf 66528037642343) (lf 117660227125306)) (node (lf 30239724199943) (lf 1663051) (lf 64329148424243) (lf 30239724199943))) (node (node (lf 13355835527) (lf 97318524477583) (lf 48934106587207) (lf 3244363)) (node (lf 14161240211) (lf 31339772698647) (lf 121510733455517) (lf 15704342558)) (node (lf 51131384569883) (lf 12416589985) (lf 136905372803241) (lf 16643981379)) (node (lf 8486322024707362447522) (lf 6241787981) (lf 7852679221) (lf 8486322024707362447522))) (node (node (lf 13624254603) (lf 132503030849705) (lf 972895731106496662) (lf 3309941)) (node (lf 30238650327047) (lf 66524279136297) (lf 63229100089443) (lf 15704342563)) (node (lf 1318945) (lf 1876173) (lf 129758144512202) (lf 15436914790)) (node (lf 15637815465) (lf 5033746447) (lf 66528238960696) (lf 15637815465))) (node (node (lf 25840603750411) (lf 63225878470707) (lf 119311441666201) (lf 126454038577176)) (node (lf 101715631349911) (lf 16711622809) (lf 2007269) (lf 128654538260526)) (node (lf 1859747) (lf 1646665) (lf 1080994218402152620) (lf 133057014022256)) (node (lf 129205167038635) (lf 63227757764691) (lf 3162371) (lf 129205167038635)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 6241853525) (lf 3309873)) (node (lf 1204243) (lf 12416622771) (lf 120410684874907) (lf 136349911810076)) (node (lf 50031738707979) (lf 4094124061) (lf 66527500754985) (lf 126456320278586)) (node (lf 88859811084653856798556166) (lf 6107521035) (lf 63228495937586) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 96768768688270) (lf 48384350765126) (lf 3342675)) (node (lf 117110136316053) (lf 30790016876566) (lf 121510666272924) (lf 11677319203)) (node (lf 8117288054694580748428) (lf 12617908384) (lf 9150634525732254580904) (lf 126458199326806)) (node (lf 3288670247) (lf 15906480331) (lf 136905641320661) (lf 3288670247))) (node (node (lf 11476885643) (lf 1450157) (lf 8120901719) (lf 85772107743256)) (node (lf 100615582834823) (lf 136901614297269) (lf 133606435250403) (lf 16241279011)) (node (lf 2214830105) (lf 5839069255) (lf 129207784521898) (lf 16108003440)) (node (lf 1400875) (lf 4966629390) (lf 136905641238713) (lf 1400875))) (node (node (lf 2080497671) (lf 133602945179827) (lf 977398781112287384) (lf 136349643374616)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 57181517660198) (lf 102266795671606)) (node (lf 1482915) (lf 5973352521) (lf 62129722695729) (lf 1482915)) (node (lf 129204361715851) (lf 63227757748243) (lf 3293443) (lf 129204361715851)))) (node (node (node (lf 4764852231) (lf 8707709976289488486540) (lf 16443416787) (lf 3178821)) (node (lf 5570256915) (lf 12685090997) (lf 6241869901) (lf 12214255646)) (node (lf 102814874558603) (lf 12685107373) (lf 108807751456828358694338600) (lf 136351925076026)) (node (lf 100616656707719) (lf 129206375243915) (lf 134156727894226) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 62125695688749) (lf 14564384979) (lf 3309923)) (node (lf 1237015) (lf 100617327796375) (lf 6241853473) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 614467) (lf 59380809351242) (lf 136353804124246)) (node (lf 3825606697) (lf 14027432077) (lf 1103514964915290292) (lf 3825606697))) (node (node (lf 10537246859) (lf 16174686377) (lf 5973385241) (lf 95667712540696)) (node (lf 118209782145159) (lf 101717107875993) (lf 1876069) (lf 100067235512366)) (node (lf 1319065) (lf 6912794631) (lf 7315742765) (lf 16644874360)) (node (lf 58827831894059) (lf 925777) (lf 136905573990584) (lf 58827831894059))) (node (node (lf 11745222791) (lf 102816619585683) (lf 51133398212635) (lf 95667980976156)) (node (lf 1269787) (lf 32989308665882) (lf 128108608643239) (lf 12214640694)) (node (lf 1482925) (lf 14564270279) (lf 62129386946608) (lf 1482925)) (node (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 3178789) (lf 8633913990596238000266))))) (node (node (node (node (lf 1138823) (lf 7315365933) (lf 133605092909203) (lf 3211559)) (node (lf 14027202701) (lf 8929043885775664726162) (lf 50033282596890) (lf 119857237147676)) (node (lf 50031738724379) (lf 103366643826858) (lf 127558852591782) (lf 133053121708086)) (node (lf 30239724216359) (lf 15638143177) (lf 132506722107568) (lf 30239724216359))) (node (node (lf 13355786375) (lf 26391433494542) (lf 16443416725) (lf 3342661)) (node (lf 12013723795) (lf 16443154581) (lf 6241820701) (lf 827422)) (node (lf 981870491076804746) (lf 12684992669) (lf 136904835915977) (lf 15704342595)) (node (lf 127005338427527) (lf 1679437) (lf 2007157) (lf 127005338427527))) (node (node (lf 5033385995) (lf 132503030849709) (lf 14430134423) (lf 3342697)) (node (lf 47832447000599) (lf 1515577) (lf 6174670880) (lf 14631067738)) (node (lf 17594266632206) (lf 1745097) (lf 130307900334251) (lf 131956025983066)) (node (lf 11342766217) (lf 5436432455) (lf 66528305946681) (lf 11342766217))) (node (node (lf 112711552966797) (lf 63225610018867) (lf 136903762043093) (lf 119856968712216)) (node (lf 48932092846103) (lf 136901614280857) (lf 1876195) (lf 11677769774)) (node (lf 1368227) (lf 127008023044231) (lf 132507057873069) (lf 131957099724906)) (node (lf 96218878664843) (lf 131955422757064) (lf 7785513020) (lf 96218878664843)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 5973385299) (lf 3326251)) (node (lf 936845490254889100) (lf 4094107701) (lf 14698569931) (lf 128653330300956)) (node (lf 50029859659787) (lf 1548349) (lf 62129454243913) (lf 119859250413626)) (node (lf 56628540203047) (lf 6107537483) (lf 63779392733266) (lf 56628540203047))) (node (node (lf 11208417415) (lf 96218744414351) (lf 48934106587159) (lf 3342667)) (node (lf 14161436819) (lf 30239992635415) (lf 121510733389981) (lf 16107044894)) (node (lf 121506840682651) (lf 103366442483872) (lf 132506789159081) (lf 119861129461846)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 8121131093) (lf 8486285992611741450374))) (node (node (lf 10403045515) (lf 1450159) (lf 1777753) (lf 3252619)) (node (lf 47830836371463) (lf 66524279136281) (lf 106993846205060452603936802) (lf 15704809578)) (node (lf 18144022470681) (lf 1876181) (lf 129758144512170) (lf 15704342629)) (node (lf 12416524425) (lf 5369315398) (lf 66528238829624) (lf 12416524425))) (node (node (lf 2080497675) (lf 63225610002451) (lf 136903762043033) (lf 128653061865496)) (node (lf 101715631349897) (lf 136901614182553) (lf 1892455) (lf 131953073193006)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 1067481769849749676) (lf 136355548954736)) (node (lf 129204227498123) (lf 63228026200147) (lf 3187075) (lf 129204227498123)))) (node (node (node (lf 1006706695) (lf 12684992653) (lf 7852466261) (lf 3326257)) (node (lf 1812127763) (lf 12685058227) (lf 990912328639266970) (lf 286750)) (node (lf 85231410240267290920763402) (lf 4094074909) (lf 66528037642313) (lf 128655343566906)) (node (lf 100617059377319) (lf 7181262859) (lf 134706483716307) (lf 100617059377319))) (node (node (lf 10268778631) (lf 96768768655502) (lf 48384350765078) (lf 3211609)) (node (lf 810733705035423890) (lf 30239925518358) (lf 1794263) (lf 11678277678)) (node (lf 8117414157133615939732) (lf 12349472928) (lf 9150666052578913616040) (lf 128657222615126)) (node (lf 3825541159) (lf 13758980237) (lf 136905641320629) (lf 3825541159))) (node (node (lf 13624369291) (lf 16174686381) (lf 5973401625) (lf 10200793112)) (node (lf 118207768879239) (lf 12416639145) (lf 1053968771944571042) (lf 16241680498)) (node (lf 10805813401) (lf 6912811079) (lf 1941613) (lf 16241279077)) (node (lf 32438747504683) (lf 1712209) (lf 136905641107641) (lf 32438747504683))) (node (node (lf 3154239495) (lf 102816485367955) (lf 1117012018828214424) (lf 10469228572)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 57181517430822) (lf 12214362166)) (node (lf 1417385) (lf 7047159881) (lf 62129655578704) (lf 1417385)) (node (lf 129205167022219) (lf 63228026183699) (lf 3326211) (lf 129205167022219)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 14832836821) (lf 3195205)) (node (lf 5570453523) (lf 12416622741) (lf 761947) (lf 12482723870)) (node (lf 120407060603019) (lf 12685107357) (lf 108807751488355205353373736) (lf 14362001475)) (node (lf 127005875314855) (lf 129207314768011) (lf 134156727894194) (lf 127005875314855))) (node (node (lf 1138699) (lf 1369121227842879528) (lf 119311441748167) (lf 3342691)) (node (lf 17044108140563) (lf 101167352135846) (lf 6241787937) (lf 12483584058)) (node (lf 18144022454287) (lf 680003) (lf 59380809351210) (lf 14630559834)) (node (lf 7046832169) (lf 15906611405) (lf 1117027413064843444) (lf 7046832169))) (node (node (lf 112711552835723) (lf 16174686377) (lf 8120901705) (lf 100065759117336)) (node (lf 819738705199775878) (lf 136901614297257) (lf 827491) (lf 102266258800686)) (node (lf 319523) (lf 98531217821732469624815622) (lf 7584194637) (lf 128658296356966)) (node (lf 58827026554891) (lf 7583965261) (lf 136904768684216) (lf 58827026554891))) (node (node (lf 95667109314694) (lf 133603213631667) (lf 50033349713947) (lf 100066027552796)) (node (lf 17044376608787) (lf 32989308600346) (lf 128108608413863) (lf 15369420854)) (node (lf 1876141) (lf 15638012103) (lf 132507057856689) (lf 1876141)) (node (lf 3288703019) (lf 133605092925651) (lf 3195173) (lf 3288703019))))) (node (node (node (node (lf 1204359) (lf 11879686315) (lf 133605361344659) (lf 3260711)) (node (lf 14027202697) (lf 1482805) (lf 14832853203) (lf 10469810204)) (node (lf 32437673615379) (lf 103366643826842) (lf 127008761233574) (lf 136351656640566)) (node (lf 56628003282983) (lf 15638012041) (lf 1085497268139327664) (lf 56628003282983))) (node (node (lf 10134610055) (lf 25841342136334) (lf 9003002018649834406036) (lf 3211591)) (node (lf 14161207443) (lf 1499191) (lf 761933) (lf 1875998)) (node (lf 981886983751221386) (lf 851282596235411612) (lf 136904835915945) (lf 16107044931)) (node (lf 127005875298439) (lf 5436448843) (lf 8121131123) (lf 127005875298439))) (node (node (lf 5033517067) (lf 11879702697) (lf 118211661586583) (lf 3309933)) (node (lf 30238650327059) (lf 31339772813337) (lf 5906235424) (lf 1876003)) (node (lf 17594266599438) (lf 1876169) (lf 130307900137643) (lf 133055537627226)) (node (lf 15637749927) (lf 5436432399) (lf 66527500640313) (lf 15637749927))) (node (node (lf 918828892453707914) (lf 63225878454323) (lf 119311441764505) (lf 10201374744)) (node (lf 3246879176145877778440) (lf 12416524441) (lf 1908965) (lf 15369355310)) (node (lf 1400995) (lf 117661167575174) (lf 130307900154029) (lf 133056611369066)) (node (lf 129204361732267) (lf 1728595) (lf 7785381948) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 6241820755) (lf 3211569)) (node (lf 936845490254889096) (lf 7852204085) (lf 14698569883) (lf 131951865233436)) (node (lf 50031738740763) (lf 4094124085) (lf 62129454243881) (lf 12483076154)) (node (lf 56628003266567) (lf 7181279307) (lf 63779392733234) (lf 56628003266567))) (node (node (lf 13355901063) (lf 792729753094504590) (lf 48934106488855) (lf 3162451)) (node (lf 86321931657363) (lf 30790016974886) (lf 121510666338508) (lf 16241279006)) (node (lf 121508719763613) (lf 12617973936) (lf 136904835670185) (lf 14362124374)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 8121131061) (lf 8486322021408760414342))) (node (node (lf 11476787339) (lf 16174686383) (lf 5973401685) (lf 3187075)) (node (lf 47832447049751) (lf 12416639157) (lf 106994141352965631956762658) (lf 16107044899)) (node (lf 2214846493) (lf 125358554317000) (lf 129758144315562) (lf 15705350250)) (node (lf 15637881001) (lf 5369315342) (lf 66527433523256) (lf 15637881001))) (node (node (lf 3154239499) (lf 63225878437907) (lf 136903762026649) (lf 131951596797976)) (node (lf 119309428072601) (lf 9150418326558640242840) (lf 57731273482279) (lf 133052584837166)) (node (lf 1384611) (lf 5973286983) (lf 1080994217999302828) (lf 136355683172466)) (node (lf 102816082649227) (lf 63228026216531) (lf 3195139) (lf 102816082649227)))) (node (node (node (lf 1543626759) (lf 15906349229) (lf 14564368595) (lf 3244349)) (node (lf 5570224147) (lf 12148170901) (lf 1810525) (lf 1335326)) (node (lf 102814874558611) (lf 11658617006051033448476) (lf 66528037642281) (lf 131953878499386)) (node (lf 96218610196615) (lf 99740291233316286277107722) (lf 134706483716275) (lf 96218610196615))) (node (node (lf 13490135177) (lf 96218677297294) (lf 48384350666774) (lf 3318163)) (node (lf 954862087250813074) (lf 101717107957927) (lf 1786070) (lf 12214255651)) (node (lf 8117414157133615939724) (lf 103366442483872) (lf 1925227) (lf 131955757547606)) (node (lf 2751782921) (lf 14832771277) (lf 134706483601589) (lf 2751782921))) (node (node (lf 13624500363) (lf 16174686381) (lf 66526426882073) (lf 10200834072)) (node (lf 118209782161559) (lf 12416639129) (lf 1089997568963535010) (lf 16643981347)) (node (lf 10805813401) (lf 6912925767) (lf 7584194667) (lf 16242221170)) (node (lf 58827026571307) (lf 663629) (lf 136905574121688) (lf 58827026571307))) (node (node (lf 3154370575) (lf 133603213615283) (lf 1794139) (lf 10469269532)) (node (lf 7969822190145161576584) (lf 32439015923739) (lf 56631426072614) (lf 117659958689846)) (node (lf 1482921) (lf 3837319128084159971336) (lf 62129655578672) (lf 1482921)) (node (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 3350935) (lf 6862972516324592599178)))) (node (node (node (lf 4764917767) (lf 26941189316623) (lf 16443449557) (lf 3227973)) (node (lf 12013707411) (lf 16443187381) (lf 6241869853) (lf 548894)) (node (lf 120409073885339) (lf 103916399665309) (lf 136905372803303) (lf 14630469699)) (node (lf 127004935774343) (lf 119860459298954) (lf 134156727763122) (lf 127004935774343))) (node (node (lf 1812062219) (lf 1369155862660481064) (lf 14564384967) (lf 3178857)) (node (lf 17044108140551) (lf 101167352135830) (lf 5973352481) (lf 14362001443)) (node (lf 18144022421519) (lf 811075) (lf 59380809154602) (lf 15369715802)) (node (lf 7046897705) (lf 14832738445) (lf 2039929) (lf 7046897705))) (node (node (lf 11611119757) (lf 1974449) (lf 5973286937) (lf 102264782405656)) (node (lf 963853893275631750) (lf 136901614297241) (lf 860261) (lf 11677491246)) (node (lf 352291) (lf 127008023060679) (lf 7584194605) (lf 131956831289446)) (node (lf 90067113590792198824411146) (lf 7583965257) (lf 7852630109) (lf 90067113590792198824411146))) (node (node (lf 10805698701) (lf 133602945163411) (lf 50583642456138) (lf 102265050841116)) (node (lf 17044376608779) (lf 32438948806682) (lf 127008828350631) (lf 126456051843126)) (node (lf 1876149) (lf 13490512009) (lf 132506990739664) (lf 1876149)) (node (lf 4094009387) (lf 118211795902611) (lf 3227941) (lf 4094009387))))) (node (node (node (node (lf 1335431) (lf 12684992683) (lf 981902380739747986) (lf 3309863)) (node (lf 792721504878035080) (lf 3825639475) (lf 14832853195) (lf 15369207836)) (node (lf 50029859659795) (lf 103366643761306) (lf 1908841) (lf 12482797626)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 1990771) (lf 56628540153895))) (node (node (lf 11208351879) (lf 97318524510375) (lf 1761367) (lf 3162443)) (node (lf 12013756563) (lf 31339772796951) (lf 761885) (lf 15435874334)) (node (lf 1286173) (lf 12685090993) (lf 136905372803273) (lf 16241279043)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 7852679253) (lf 6715398561535624495238))) (node (node (lf 11476770955) (lf 11879702697) (lf 14430036119) (lf 3285391)) (node (lf 47830836371475) (lf 66524279136309) (lf 1859683) (lf 15436374118)) (node (lf 17044175241230) (lf 1745101) (lf 129207851638955) (lf 136354072559706)) (node (lf 12416589993) (lf 5436399631) (lf 66528238960728) (lf 12416589993))) (node (node (lf 1171471) (lf 32439284424723) (lf 136903762043081) (lf 15369175064)) (node (lf 88520954929289) (lf 16711622825) (lf 1941733) (lf 126455514972206)) (node (lf 1466531) (lf 126457260597382) (lf 132507057627309) (lf 136355146301546)) (node (lf 102815948431499) (lf 50033618231379) (lf 7248511036) (lf 102815948431499)))) (node (node (node (lf 89070240874630) (lf 11879686285) (lf 7852433491) (lf 3244337)) (node (lf 936845490254872712) (lf 7852236853) (lf 14698504347) (lf 133051376877596)) (node (lf 50031738707987) (lf 4094124077) (lf 66527500755017) (lf 15369453626)) (node (lf 88858040197222780681601030) (lf 7181393995) (lf 63779392602162) (lf 88858040197222780681601030))) (node (node (lf 13356032135) (lf 96768768688294) (lf 47834326425623) (lf 3277139)) (node (lf 117108525703317) (lf 30790016974870) (lf 121510666338460) (lf 16643981342)) (node (lf 6936696433977169445004) (lf 12617973920) (lf 8855486620552901755048) (lf 15369683030)) (node (lf 1384489) (lf 14832738507) (lf 112434528969722038816768052) (lf 1384489))) (node (node (lf 13624270987) (lf 16174686383) (lf 5973401673) (lf 3219847)) (node (lf 118207768879251) (lf 101717107974297) (lf 106994141370980030466244642) (lf 16107462768)) (node (lf 2214846489) (lf 1630279) (lf 1062978719843958954) (lf 16107044965)) (node (lf 15637749897) (lf 5369282574) (lf 136905641238745) (lf 15637749897))) (node (node (lf 25840603750407) (lf 102816619602099) (lf 136903761928345) (lf 133051108442136)) (node (lf 6789122479188201341064) (lf 1531963) (lf 57181517660230) (lf 136351119769646)) (node (lf 1417379) (lf 7047028807) (lf 1974385) (lf 1417379)) (node (lf 129205167055019) (lf 50033618214931) (lf 3227907) (lf 129205167055019)))) (node (node (node (lf 2617368583) (lf 15906218125) (lf 14832804051) (lf 3350935)) (node (lf 3422773267) (lf 16443154611) (lf 6241869909) (lf 11677319198)) (node (lf 120407060603027) (lf 12685107381) (lf 108807456308923179341512744) (lf 133053390143546)) (node (lf 127005338443943) (lf 129207314784459) (lf 133605898215603) (lf 127005338443943))) (node (node (lf 13490266249) (lf 1450033) (lf 47834259308566) (lf 3162467)) (node (lf 954862087519248530) (lf 101717107957911) (lf 6241853521) (lf 12215148598)) (node (lf 8117414155484147122316) (lf 581699) (lf 59930565173323) (lf 133055269191766)) (node (lf 7046766631) (lf 15906513101) (lf 136905641074869) (lf 7046766631))) (node (node (lf 7453250302387237781643) (lf 1450153) (lf 8120901717) (lf 10939990040)) (node (lf 118209782145171) (lf 16711622839) (lf 1089999767986790562) (lf 16644333688)) (node (lf 1319069) (lf 5839052807) (lf 7315742797) (lf 16643981413)) (node (lf 32438747488267) (lf 663625) (lf 136905574121656) (lf 32438747488267))) (node (node (lf 11745222795) (lf 133602810945683) (lf 51133398278219) (lf 10940022812)) (node (lf 7969822190145161560200) (lf 32989308665898) (lf 128108608643271) (lf 119858981978166)) (node (lf 1876137) (lf 14027399367) (lf 62129655382064) (lf 1876137)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 3244315) (lf 8633859947400709554314)))) (node (node (node (lf 9597689991) (lf 26391433527334) (lf 16443482325) (lf 3260741)) (node (lf 14161191059) (lf 12685058197) (lf 6241869853) (lf 14362001438)) (node (lf 120409073868947) (lf 103916399599773) (lf 132506789404873) (lf 1876035)) (node (lf 100617059360903) (lf 128656552321162) (lf 1099011914909499570) (lf 100617059360903))) (node (node (lf 5033287691) (lf 11879702701) (lf 14564384919) (lf 3211625)) (node (lf 30238650343447) (lf 101167352037526) (lf 6174736464) (lf 14362632278)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 58830449360938) (lf 126458467762266)) (node (lf 11879653543) (lf 15906480269) (lf 66528306077785) (lf 11879653543))) (node (node (lf 13758603405) (lf 1466419) (lf 8120901657) (lf 10201096216)) (node (lf 1253401) (lf 12416622745) (lf 893029) (lf 117659421818926)) (node (lf 417827) (lf 118210990497927) (lf 110016382146554406048989228) (lf 133056342933606)) (node (lf 90068884478223274941366282) (lf 16174948557) (lf 7852499005) (lf 90068884478223274941366282))) (node (node (lf 14027071631) (lf 133603213598867) (lf 50583642456090) (lf 10469531676)) (node (lf 32437673631771) (lf 103916399648939) (lf 127558852821190) (lf 128655075131446)) (node (lf 1026919682631073954) (lf 14564335817) (lf 132506990739632) (lf 1026919682631073954)) (node (lf 4094042157) (lf 133605361361107) (lf 3309861) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd323b7c3d90795 0x117c336477186fe 0x4340a047738ed6 0x1dde26884fe8eeb) (w 0x171a234c4690699 0x71429947798a12 0x1df61e0834c8ef7 0x10c23bfc1ef0469)) (q (w 0x2e415e4781869e 0x1e1608681428f07 0x3a3c3c1d90441 0x16ea3c4c16704fe) (w 0xc342f1478b853a 0x14242e6478d8b5a 0x1e461bb83668f1f 0x1e4e118804f0a99))) (q (q (w 0x53c3cac0bf0289 0x1e6614882808f2f 0x176a3cdc1a10a01 0xb7c0bf479d88d6) (w 0x1e8635f800e8f3f 0x3a3d1c2590665 0x3a08dc1170236 0x1aec00746c38d86)) (q (w 0xccc10683248d77 0x17d431147a5865e 0xcc23d3c601067e 0xb943cf47a98422) (w 0x11a623284688f3f 0x3a3d5c25f05f1 0x78c11847ad8d6e 0x1ec611f83308f5f)))) (q (q (q (w 0x5fa3d9c46b0bb1 0xc643cf47b5838a 0x1ade37886fb0d6e 0x1afe39786bf02fd) (w 0x18023dbc619067d 0x8d22fac16b0bea 0x81418146018096 0x1ed23dcc319065a)) (q (w 0x17642ed84e90b66 0x13a42cd47b582c6 0x14418147bb89c6 0x7bc11747bd860a) (w 0x1f060f7854c8f7f 0x152a3e1c24d0659 0x147439847c589a2 0x7240bf47c78e6a))) (q (q (w 0x8342ec85db0542 0x1f2e12983308f93 0xc1a3e6c1a10469 0x3a300c1ed0c02) (w 0x132435447cf8d66 0xa5405b47d18d5a 0x138c27485988fa7 0x1e463c885828fab)) (q (w 0x14c20d5c1630355 0x1f5e2c0857f0702 0x1f6618b826f0605 0x1f6e27284e90bad) (w 0x1f761bf83830b05 0x1f7e36f84510ddd 0x1f8610382150a99 0x1f8e27383b70ad9))))) (q (q (q (q (w 0x1f9618881d905f5 0x1f9e0b9817905d9 0xc923f4c5530afd 0x16043b447eb8532) (w 0x1fbe273856a8fdb 0x1fc614882990609 0x17e43f9c64d0bd1 0x76c3fac16b0002)) (q (w 0x141c2e441d583aa 0x1fe622f85ca8fef 0x8923fdc5a50d5d 0x60427a47fd83b2) (w 0x200618585e28fff 0x17a62f585e90001 0x163a2f5c5a30bc5 0x8140fc48038b4a))) (q (q (w 0x6a60b181a8900b 0x892403c2cb0ca5 0x154c2f348098316 0x203616587f89017) (w 0x1352407c18b09e9 0x178226ac16909c6 0x14c2a84811894e 0x154c2a5481380a2)) (q (w 0x205e2a985e2902b 0x2066026804f0aa1 0x8c240dc5090ec5 0xbe240ec207041a) (w 0x76429e481f84d2 0x208e2a9857c9043 0x1864316c64d0c59 0x209e3268626904b)))) (q (q (q (w 0x15da414c5550bcd 0x724298482b8aaa 0xd32416c57d0b02 0xa742dc482f882e) (w 0x14ba418c5d50bb6 0x20ce2ea85d9039a 0x3a41ac1c90bb5 0x8dc19946578cae)) (q (w 0xccc14c8330906f 0x43f986189073 0x99c3fa47f3867e 0x5b4007483b84c2) (w 0xcbc0e382ec82db 0x9ec160483d8662 0x210613d8308907f 0x5aa421c319060d))) (q (q (w 0x138c26947a78f4e 0x5dc01b834c89a7 0x21161bc8364806f 0x12be25783470961) (w 0xa640f481c102fd 0xc1418482bd0582 0x107c2cc44b184f6 0x17540e685d8908f)) (q (w 0x35c06c800e9093 0x213607c81409097 0x1682427c0c10281 0x16942e5485184f6) (w 0x215624d847c90a7 0x215e1c583910fe5 0x15aa42cc4d10b31 0x168c2e3456b8776)))))) (q (q (q (q (q (w 0x216e27f85990a0e 0xf3242ec2590afd 0x155429c485f87b2 0x218e28e858290c3) (w 0x1202432c155065d 0xf9c3f94867821a 0x404240486987de 0x8442b5486b871e)) (q (w 0x14fa436c5830afa 0x78c0bf486f871e 0x21c60d18197001e 0x1f742bf85670699) (w 0xa5c150830290e7 0x21de07f814090eb 0x21e6284845f0b99 0x23c045801f0071))) (q (q (w 0x21f624d848090f7 0x166a43fc0750285 0xf742b9488184f6 0xf6426143dd8a16) (w 0x6fc2c1856c9107 0x16ea442c1a702e6 0xa5c44282b50bb6 0x101c28085990b42)) (q (w 0x21141a1837b06ee 0x2216268854b06ca 0x5fc443c5630a65 0x221a444c5b50b62) (w 0x9c415a817f0bb2 0x22242cc859b082a 0x15ca443c1c5069a 0xa5c2dd488b87b2)))) (q (q (q (w 0x1baa446c5990b42 0x69c443851f1116 0x13fc2828507038a 0x154c26886e50d66) (w 0x223e24d85e0910f 0x11042cc88918b46 0x154c3708887110a 0x15442a5839b0732)) (q (w 0x2426886e50d66 0x7cc2da82808733 0x13441cc85990b42 0x1962442c0090d66) (w 0x2e405f844908ca 0x117c16580e4910f 0x1b6434b88870cb2 0x1f8412e856c81cb))) (q (q (w 0xaba449c32f0666 0x1b94449489584be 0x119422480e7068e 0x22141b3803101ca) (w 0xc40a488928063 0xc61a386e5096a 0x3963cf87e10f51 0x39e14e82910b39)) (q (w 0x72c01c80eb01c9 0xc637286b30062 0x112420e88950b39 0x115421a40eb817e) (w 0x2fc07586df06aa 0x1b9c004869701b6 0x1b6432c82cb110a 0x19e4080814081d7))))) (q (q (q (q (w 0x19e23d4c0af0397 0x5240a680f7015e 0x3dc0a981ca912b 0x39207bc8950f52) (w 0x1b9435980f701d2 0x1b6444384650892 0x3ac0188697096a 0xc644283670dc2)) (q (w 0xa44075c56302fd 0x3de2ec88491066 0x10d423680c30cb1 0x118c36f81cb86aa) (w 0x16c42ce80f70896 0x1b9c36c86e50d66 0x225e06684348f53 0x1a5c44cc3550fbe))) (q (q (w 0x1bbc01884b30dbe 0x1b6444286e70f52 0x1ea618486da8063 0x16c423180f70b39) (w 0x226e0618434910b 0x1a5a44ec0cd0281 0x46c33c489f829e 0x2286359814d096a)) (q (w 0x216444248a38d2e 0x16402b48598b62 0x50c24e80670cf2 0x166408685430982) (w 0x1124258841d0db6 0x1b8434b86e50d66 0x7cc42044b18966 0x112422584b09083)))) (q (q (q (w 0x1b6c08681410172 0x12cc37088410d2e 0x35423284488963 0x12c40a788858cb2) (w 0x12c634b803106ce 0x66c452c5210a01 0x7ac2da817f0ada 0x1acc26883990b32)) (q (w 0x1312453c3470dca 0x188c19f88a987ae 0x17cc26086170932 0x196405e80bb0002) (w 0x2e4224844b08ca 0x102437186b10dba 0x22ae25986e10d2e 0x502456c45f0981))) (q (q (w 0x22ae07c86971156 0x12c4455889f1109 0xc4453803b06ce 0x221612b83328963) (w 0x12d2455c49b0981 0x167407b841b0926 0x12c437286b30b62 0x12d2457c031114e)) (q (w 0x125426048b188ea 0x22c4459c6e10926 0x53433c48b58fbe 0x1b8424986970952) (w 0x22bc45ac8b51162 0x213c34b48af8962 0x3dc2368659113e 0x1b9435985b10b3a))))))) (q (q (q (q (q (q (w 0x10c244fc8a701f2 0x17cc30b863107f2 0x1b7406580c70002 0x12d423a81410d62) (w 0xd5407c803b0d2e 0x10242c387df0dbe 0x227c45188a70dce 0xc425886df115e)) (q (w 0xa0440083068063 0x53c32c44b18d66 0x2e406a810d0282 0x22c436d84490d2e) (w 0x16d420e84b11082 0x16642d083670b46 0x14c2a086e10732 0x24018839b00aa))) (q (q (w 0xd5421a40318aa6 0x1b9c22581ca8733 0x167436f84d101ee 0x1b942d888590b32) (w 0x150c18441cb8d66 0x1122258c7890b42 0x12c2420c465019e 0x1dd40a086db01f2)) (q (w 0x221c4208659029e 0x12cc34b83670dc2 0x12c63598031001e 0x1302420c8ab1165) (w 0x1a5c0a68887894e 0x22c4370811b0cf2 0x12c445a86b30fbe 0x82c0fa411b8396)))) (q (q (q (w 0x72e2d085510f12 0x212c44fc3670891 0x19e445088869147 0x1b8424981170d2e) (w 0x107c45187df111e 0x16742d1841d0b62 0x134408d86d904fa 0xc400785530396)) (q (w 0x226436f41178d66 0x9f436c86e70962 0x16c434b86b3001e 0x45c2a085990b42) (w 0x714444411b8062 0x12cc1b284ff0a0a 0x15042cc839d0236 0x1b943598031022e))) (q (q (w 0xb5c4494031868e 0x213a08bc6e50292 0x1b84249869701f2 0x45e36f81171162) (w 0xd5408b889b0db1 0x112c236841b0cb2 0x21642ce86df01ee 0xd1c37286b30b62)) (q (w 0xb6415f40f78dce 0xb5444941178332 0x46e0a4814f0cb2 0x46a0e5c31b10c9) (w 0x1b82258c6970dca 0xf8c04448599156 0x5fc2b18211042e 0xa408b82c104e2))))) (q (q (q (q (w 0x112432c8023005e 0x12c442c844b08be 0xd1c37286b31096 0x12c625980310006) (w 0x119401980e51129 0x1acc0a4814f0cb2 0x192072c6970dca 0x96c044808d02a6)) (q (w 0xf64375856302fe 0x126c13a84c307a6 0x3ca425c6e50d66 0x212c14087990162) (w 0x8c01488910b3a 0x117c32c80d30892 0x12c407288ab0896 0x154c35984b30dc2))) (q (q (w 0xc40028003068e 0x16d43f0817e8163 0x150c2ce81990606 0x396428827b107e) (w 0x5fa258c623067d 0x16d415d87e105a6 0x150c2ce802b0606 0x396428827b01ca)) (q (w 0xafc2b1819902fd 0x10d416186eb0172 0x168c2da85cb0ef2 0x4e2425c6e50d66) (w 0x54c0bf87e1042e 0x19640688117015e 0x3e40908489109e 0xc37286b31082)))) (q (q (q (w 0x9c408d8697000a 0x1a5c072884b0b3a 0x1b9435986d9096a 0x34636f8355068e) (w 0x1f7c06888970d2d 0x2c436f83550dde 0x1b9c01880f70dde 0x3461a3839c8163)) (q (w 0x16642d8884b0ddd 0x39444b86d881cb 0x1b7c34b83550fbe 0x16642d880d10966) (w 0xc37380b10a82 0x67445240b18062 0x1402072c17f0ada 0x5cc44484ff005e))) (q (q (w 0x13442cc85b501ca 0x1acc01880b1068e 0x142427740318dca 0x20ca07bc6eb0163) (w 0xaba075c84901d6 0x19c0a24117817e 0x4861e984c28237 0x210634b814f1155)) (q (w 0x20ca425c49b1105 0x142444548518896 0x22260f9878890b3 0x224e140800903e9) (w 0xcca44ac3d30795 0xc4417c479f8f3e 0x22860ac83329133 0x1722420c8410cb1)))))) (q (q (q (q (q (w 0xa442ec48a38586 0x229e0e68332914b 0x223a457c30103e9 0x1782459c5a30aa6) (w 0x22de2cc88b58b46 0x21463728851097d 0x214445cc8590ddd 0x165437386eb07b2)) (q (w 0x22d42ce48518936 0x15842a988b710a2 0x1b94018834d0936 0x22de22584be90a3) (w 0x22ee37785090ae5 0xaf40d5c02b0355 0x43417e48bd8576 0xb6c3ff82ba917f))) (q (q (w 0x6aa3ffc5b302fe 0x6ae15d82bd02ea 0x16842a88051115d 0x230628384ee915f) (w 0x225c36c82dd0bae 0x1654419844b08e2 0x1b9c36f86970dca 0x141c2b948c3898e)) (q (w 0x231e17585db118b 0x225c22584530cb2 0x16cc3ff817f0db2 0x216437788c30b3a) (w 0xd541ec88af098e 0x124c25986df0d2e 0x154c35988510dc2 0x1bac2b283bb0762)))) (q (q (q (w 0xc41a685610dce 0x222444947ff8dca 0x13fc280802f0336 0xa5c0bf85bb0a4a) (w 0x13442cc85a10aa2 0xd341d885650ffe 0xc637286b30062 0x3ae2ec82e101d5)) (q (w 0x21523ffc3550861 0x231c0bf485187ca 0x114c41986590b66 0x168c41988ba9127) (w 0x1b841ec849b0bc2 0x154c37284b30872 0x22be37586e70062 0x5240a681310cf1))) (q (q (w 0x112c44987de9177 0x15941ec83550862 0xf942a986e50d66 0x1b7c37586e70062) (w 0x5241984893915e 0x106441988b8915f 0x1b94449834d082a 0x1bac37380310aa6)) (q (w 0x22e60e382be9127 0x106420a86b301d5 0x1b944498561069a 0x9743cf40eb8062) (w 0x1acc0a4814f0cb2 0x1a5c260879f8dca 0x158c24d80eb0fbe 0xd341fd83ff0dc2))))) (q (q (q (q (w 0xc437288930ac2 0x14040e085da81d7 0x15940bf48938a4a 0x176420c85b3069a) (w 0x1542463c4d11126 0x141c44548c983ea 0x1402465c44109fe 0xcfa466c5250336)) (q (w 0xe2423e461d8c3a 0x15b41058551119f 0x2ac4658407068e 0xf942a988b30b36) (w 0x11d437580eb09a2 0x22ce37280310936 0x10c41a788c509fd 0x3ac26883e50aa6))) (q (q (w 0x5fa462c3d90062 0x224c463865905c6 0x1594462844b08a6 0x10041ff86df069a) (w 0x1b9435988b30dc2 0x1bac07584d10062 0x231e1ec84be918b 0xbc1b248cb8936)) (q (w 0x234e27f88d18a02 0x1dee27f877b0a09 0x100436f87df0861 0xc41f288b30dc2) (w 0x1344462877b069e 0x1752459c6e501d6 0xe7446448c58a3a 0xd940d385049193)))) (q (q (q (w 0x9c413a88c90006 0x1344469852102fe 0xffc1fd84190b36 0x22cc2b18561069a) (w 0x134401886e50d66 0xe242a6403181d6 0x21943e4833281d7 0x53432c867905d2)) (q (w 0x130c2258149029e 0x1b94359849b097e 0x1b84459c3d90f93 0x232637584b30d2e) (w 0x13ba46ac1c50a5d 0x232445848d7898e 0x189c01f839491b3 0x1864326876f079e))) (q (q (w 0x225c227844d067e 0x14d437186dd07b2 0x186637383550dd6 0x604313c2d70575) (w 0x186436c84f51186 0x152434b84c706aa 0xe8c46c86e1072e 0x232436f86e5069a)) (q (w 0xcfa30cc6e70062 0x131c2cc48c38c42 0x1bac3ef88ca9193 0x15740d8823a91b7) (w 0x23762b9857909e2 0xcfc31086350c22 0x231c263845b08ae 0x1b8c36e849b111a)))))))) (q (q (q (q (q (q (q (w 0xf6437785090dca 0x1bac1d184b30dc2 0x186446d86118dce 0x13ba46dc6e5069a) (w 0xe5c2a484c706aa 0x184436f88db0dc2 0x1bac30c86ef0a12 0x1b941a686e70062)) (q (w 0x13d40db851a8c23 0x9540bf461989de 0x15f42c0852911b7 0x5e446fc6e50d66) (w 0x13043e4879f07a6 0x1a5c01886110936 0x16cc452859c91c3 0x112c3e483d311be))) (q (q (w 0xc4308869711c2 0x22941ef882c914b 0x1844372834d0062 0xf7c460857c914b) (w 0x131c25986df06aa 0xcfa470c3970a92 0x23843704825904a 0x1b941a68611114a)) (q (w 0x1a5a308c6e70062 0xd543b748a58182 0x237c1e987c891c3 0x1a5c37288330062) (w 0x167423185d90522 0x237e45886110b62 0x11b432c80c10869 0x33415748e38896)))) (q (q (q (w 0x238c46085d491cb 0x12cc36f869706aa 0x166426388df0dc2 0x237e30886e70b62) (w 0x15ca07bc0f70dcd 0x1541ce48e38ab6 0x1792473c54b0a92 0x18d4322855f0406)) (q (w 0x18861ea833f0c42 0x1b7446584bf07ae 0x224424d85350dc6 0x238e1ec88e29197) (w 0x231c42c85dd0ef1 0x216637386eb0ef3 0x230637388c10afd 0x10d413880cd0db1))) (q (q (w 0x230412d825502fe 0xd543ef88590d2e 0x1bbc37386e50d66 0x1664263859d0dbe) (w 0x232a42cc03111be 0x1e7a465c5a30812 0x123c26288bb0412 0x22ee34b854b0a92)) (q (w 0x131c460825b11b5 0xf4c46586e11176 0xd543bc86eb105a 0x1f7c37386e50d66) (w 0x21642da8423083e 0xc430886ef0dbe 0x156c19f485991be 0x184c30b85730c46))))) (q (q (q (q (w 0x3dc46388dd06da 0x142437186dd0936 0x102437583d90dce 0x9740b987d68c27) (w 0x130a311c6e50f3e 0xf4c31188bb8936 0x1bbc3728613105a 0x1b8447384c70d2e)) (q (w 0xd1c46f88590966 0xc12308c0310c22 0xd541e546138636 0xbfc10381f48c47) (w 0x1f7c28385c690b3 0x1dba460c6ef11a6 0x12cc46048cb8712 0xd1c2d88055073a))) (q (q (w 0x15243e285990b46 0x236e308803109a2 0xcb246ec34f0edd 0x14942e8817f040a) (w 0x237e14b86e50d66 0x3c449827d034d 0x1404469802f087a 0x166444688df09fe)) (q (w 0x1f142d0805510b2 0x152437288db0d66 0x1846308803109a2 0xaea359c51d0af9) (w 0xe7246dc2bd0056 0xb5c2ec48df80a6 0x1f4e04e87d291d3 0x69a269c16909a5)))) (q (q (q (w 0x13a42dc41a782c6 0x135e0b484d68b73 0x7d2141c1670505 0x5940fc41f582ca) (w 0x7de0b281f683f3 0xa020d6c1630359 0x13a43c5428182ce 0x16ee27485ba8f17)) (q (w 0x14ca297c4e50a5d 0x139c2b6453389ca 0x15a627385688adb 0x1e62298c4e50a61) (w 0x594402479982ce 0x21660b38858900b 0x145a0efc15d03bd 0xcdc1ad451789ba))) (q (q (w 0xe5619c839486b7 0x146a28cc4dd0a31 0x13842d7451b89ba 0x63e0ad818e8b5f) (w 0xfe22afc4df0abd 0xcec1fa43f98676 0xfde19d83f687eb 0x6420eec15d03b9)) (q (w 0x584266419182b6 0x132e0b084ca899b 0x1ada267c161099d 0x59443846b785aa) (w 0x7560ae81d490e3 0x21a242bc33910ad 0x114c44d48698676 0x39600380e49137)))))) (q (q (q (q (q (w 0x22f8c5f10001 0x17b400045f38be6 0x62f780008bdb 0x5aa2f7c5f902d5) (w 0x17f40b545f98bf6 0x5ae2ff816a8bf7 0xcfa2fec61b067d 0x193431b433f8c3e)) (q (w 0x17b632785ec8bff 0x17f22fcc64f0bf1 0x192c00045fd8c9e 0x17ee32585fa8003) (w 0x181230dc64b0c39 0x191c19f46058c8e 0x17c631a85f0867f 0x182a30ec6351185))) (q (q (w 0x185c2f9460b8c2e 0x58e0b1800e8be7 0x3a0b8c171001d 0x594007416982d2) (w 0x59e0b3800e82cb 0x3a0b7c16f001d 0x1b1c00746178d2a 0x18d6369800e8c3f)) (q (w 0x3a31bc6cf001d 0x1b5c00746478cee 0x3e365800e8c97 0x5fa003c00702fd) (w 0x340bf400b8016 0x5fe19e84cc801b 0x133a265c33d0995 0x136c0bf44cd867a)))) (q (q (q (w 0x132e26d84ca82ff 0x135a266c4db0999 0x53c42744cf89c6 0x39627380e489af) (w 0x101a326c1a50501 0x193e055816706c6 0x160a311c38f0c45 0x1fbc10881730a62)) (q (w 0x40c44c4677905a 0x2c00381668d2b 0x1b2e08186788d8f 0x7da367c3bb0b01) (w 0x81c0fb46d380a2 0x2a436bc309060a 0xf4434484f8012 0x211e20b88469133))) (q (q (w 0x230e2cd84190b41 0x15f42c182110fdd 0x1ba443086ea91d7 0x32c06385f291db) (w 0x127c2f340cb828a 0x16c446248ef8622 0x23ce191833091e3 0x232247ac49f10d5)) (q (w 0x2ac20348c987ca 0x23e62dd859c91ef 0x1f3a3c0c3e50f01 0x23ee005800d000e) (w 0xcc417282df04a6 0x167247ec6e5065e 0x147443648ff87ca 0x24061f9885690db))))) (q (q (q (q (w 0x1782481c47f0902 0xe3c23e49058aa6 0xb8417388fa920f 0x162423f49098dca) (w 0x1602485c5e50d2a 0x20c198490d8ac6 0x15b2041c31b026a 0x24462a8890f8416)) (q (w 0x144c28a81ff0f4d 0x15cc2bb85e30f1a 0x245601381629227 0x190248bc2cb0b95) (w 0x17cc32149198c3a 0x157c30e86449237 0x17e431f8516923b 0x247e2aa85e28bf3))) (q (q (w 0x24862ae855b0f4d 0x170419982370af1 0x248e2e385cd0586 0x249612983190661) (w 0x1762493c5550ae5 0x40c48549298b46 0x127c23f490b893e 0xb54432492b8202)) (q (w 0x24be11b8330925b 0x23ea1adc62506b5 0x20941fb46258dca 0x11f41e184be91f7) (w 0x60428049318862 0x24d603887f29267 0x145e2e381bd0a2d 0x9742c049378b96)))) (q (q (q (w 0x12fc49dc3d31273 0x24fe1f68930927b 0xf34261813b0d2d 0x152209dc38f0902) (w 0x13441f288cf919e 0x1b9441689418c22 0x251612a86249287 0x1bb44a3c5a50bc1)) (q (w 0x17224a4c5530062 0x252e28a85790372 0x16342e485090995 0x252c0b582890516) (w 0x15742ad861d0c72 0x116c22b85e10bca 0xa261ec85a5118e 0x24c04b82c7055d))) (q (q (w 0x6c40c7885702d6 0x3dc278855d06b2 0x142426685730af2 0x187437386030c72) (w 0xe2c4a0847f0bfa 0x231c42a845b08ae 0x18441f2894907b2 0x126c37582890dda)) (q (w 0x1ba437186dd0d62 0x15542f049498dde 0x126c2d28289129b 0x1bbc35886dd0dc6) (w 0xcd428388a28513 0x154c185825d0afe 0x1bbc2d285e10bca 0x1794101855e9147))))))) (q (q (q (q (q (q (w 0x228c375455f8bc2 0x50c00a89029147 0x1a5c08081411207 0x1b8c0a481530cf2) (w 0x147c27f494f8d62 0x253c451495186ba 0x116c22b845f0cb2 0x208a451c6ef0512)) (q (w 0x16942e385e10a0e 0x228c4a7c4bf07a6 0xa2614486eb0dde 0x1a5a451c2970609) (w 0xf9423f49538f3e 0x434481877492ab 0x255e12e83309207 0xa224acc4cb0b19))) (q (q (w 0xd7427f42898936 0x142437384d112b7 0x4ec37485730a0e 0xb1c2e4495d87b2) (w 0x6c40c7816b0b5a 0x14241ac84f10af2 0x1ac437186e701ee 0x134447340f78dd6)) (q (w 0x180c31c84cd01ee 0x15742ad85fd0c3a 0x25241a0895d0aa6 0x1b74371813b0dd2) (w 0x1f7c22b845b08ea 0xf6437782890dda 0xd0447340f78dd6 0x41c31783f68c07)))) (q (q (q (w 0xf54240833f0d2e 0x1b8c1c789070276 0x13444a8413b8dba 0xb9416f86249293) (w 0x25460a4825d066a 0x21f41fbc09907ed 0x133427783c310aa 0xcfc30e862f0c72)) (q (w 0xc2c4a884c307aa 0x1b8c2f085e70b7e 0x1b9c2b185530dba 0x4ec37480311292) (w 0x114422b845f0cb2 0xd324a8c6ed08b6 0x18444a183fb07be 0xe042bf495d8dca))) (q (q (w 0x258612e895f8b02 0x4ec37486ed12ba 0x254422d845108ae 0x1bbc14487df01ee) (w 0x4ee4a4803081ef 0xfde43e83f708f9 0x11d426886031281 0x250607b88c68c07)) (q (w 0x141c4a4c25d0b05 0xfdc26683c309de 0xcfc30e862f0c72 0x12fc2d583d307aa) (w 0xc437383690bc2 0x1b7437185350276 0x4ee2a984270dda 0xfde2a9840f0bc1))))) (q (q (q (q (w 0x2641eb83d511f6 0xe3c4838481097e 0x1b74371813b0dd2 0xf4c4a1413b884e) (w 0x1bbc07b813b097e 0x250437582890dda 0x2504375813b12c2 0x250e377828901ee)) (q (w 0x141c4a8c25d0b09 0xf5447d840f0b8e 0x12fc04c83d307ae 0x1ba41c789070902) (w 0x1b8c213813b1286 0x3dc14486ef0dba 0x223209dc9410dd6 0xf41e8440f89a2))) (q (q (w 0x6c42b85e90902 0x18e4266843509ea 0x12fc1ea861d0f6e 0xd5449883e707de) (w 0x103c4a1c6e71283 0x14d4018834306d2 0x1ac436e86e30dca 0x24c41f282890dda)) (q (w 0x257607b813b0dbe 0xd5c21a801507a1 0xf5c1ea886912c3 0x120429e84bf0082) (w 0x154c4ae86e9071e 0x1b7c49886b10dc6 0x1b9a4aec0f70276 0xda4473894109a2)))) (q (q (q (w 0x1b8c29a86110682 0x1bb423a86b10dba 0x5fa4a0c93107ca 0x258e1e8853f06aa) (w 0x25842f4803d0082 0xf5430e87b70c72 0xe3c24084bf07ae 0xf9c4ae89410dd2)) (q (w 0x4ec36f893107de 0xa2435886dd0dc6 0x13442a440f781ee 0x3de24d80f68277) (w 0x6d400982a9031d 0xdd41e784f30b9a 0x181419f83d70a1e 0x1962009c6dd0dc6))) (q (q (w 0xc2c432818f914a 0x169442985e30586 0x19e4009862f07f2 0x10342a984a7094a) (w 0xd542188435012a 0xea41d383ca836b 0xaa61f0857c8513 0x13ac37283d31059)) (q (w 0xfc00a85f286eb 0xdd2302c3cf0796 0x10c404a86050552 0x1b7c1aa87df086a) (w 0x143c25886dd0d62 0xfe42d285c70a0e 0x6d414480130c5e 0x10c421a840d012a)))))) (q (q (q (q (q (w 0x1bbc36e86e306aa 0x4e3ef86df01ee 0x23ac20787810eed 0x6d61a083430a3e) (w 0x10c421a809507f1 0x1ba429c83c30553 0x1bb40bf81b50062 0xf4c2a986e70dca)) (q (w 0x169428b8852836b 0x18fc31c862d036a 0x12842fe861d0f6e 0x1b7437183d707aa) (w 0x1f7c36f80f70dde 0x1a5a0dac0130ade 0x4f434b4375818e 0xfe43028630827b))) (q (q (w 0x103e2188435012a 0x14e41e481470d2d 0x216c04c84d10dd2 0x1bb41f2842f07f2) (w 0x147c3bb442f869e 0xe4c29c450f8062 0xdd42f9850f0dd2 0x18b40bf842f0866)) (q (w 0x187425887b70c72 0x103c1a7835106ae 0x1ac436e86e30dda 0xcd228bc5530dce) (w 0x1e06161830b04ba 0x145c2d288530bc6 0x13140a484a50942 0x1b7c07b86ef036a)))) (q (q (q (w 0x6d62a980130fbe 0xf0c28785390dd1 0x18b40bf82a9069e 0xf5c30e87b70c72) (w 0x154c37386dd0dc6 0xd4420745178dda 0xdd42f9485b87ae 0xe2409d86e90726)) (q (w 0x10bc219813d079a 0x24ec26289370bba 0x18b40bf82a906ae 0x12c43db863f0c72) (w 0x15bc37185fd0c3a 0x1ac442d86ed0dce 0x24da1bac4a50dba 0xf3a217c5fd0c7e))) (q (q (w 0xd442628435027a 0x12942d2842f07ae 0x1bbc36e86e306ea 0x15bc3ef86df01ee) (w 0x4e25081b50026 0xcfa09ec8250551 0xf94317861106d2 0x1b7437184310552)) (q (w 0xffc30841b58dda 0x22ba1bac6e5069a 0x254c103854d040a 0x9742bf442f8a9a) (w 0x15dc0ff85e28c7f 0xa1c0b5855d104b 0x187431c84cb0b1a 0x214c4a585c70a26))))) (q (q (q (q (w 0x17742e348a58b4a 0xd3c3bb493b8ae6 0x14d445286ed036a 0x1b9c35886dd0dc6) (w 0xa2c0ff8314914b 0x169442985e31226 0x5ac3c681dc83ff 0x23b429d839303f6)) (q (w 0x15542bb81ff02fe 0x1b7437188a50dd2 0x142431c86eb0d62 0x186c30e86090c2a) (w 0x24ec28385150a26 0x1b8c25384a50942 0x7fe37583d90dba 0x7fa18ac2570c49))) (q (q (w 0x1bbc36f87df0026 0x26c1fa401381ee 0x15220ffc58d0b16 0xcca304c561072e) (w 0x1e360ab861584ba 0xf3c1e5803f0729 0x1b842598012914b 0x12cc370401381ee)) (q (w 0x1bac4a786ee9227 0x17e249dc013118e 0x80c14581bd06d2 0x17942e385cb1182) (w 0x1bbc35886e30bc2 0xe5c1ba42038dce 0x143c28f813b0bf3 0x16ac0da450f8eee)))) (q (q (q (w 0x13442878203069e 0x1bb436f86e10dde 0x17d2101c6eb0dce 0x6f432185590516) (w 0x24dc2f085e50b8e 0x145c49c450f8b96 0x80c374850f0b56 0x3dc37786b10dc6)) (q (w 0x24ec46386eb0dbe 0x12fc1ea83d707a6 0x1e042f242038026 0x4f2287c1490b96) (w 0x80c1aa850f0b56 0x3dc37786dd0dc6 0x24ec46386eb0dbe 0x12fc1ea83d70982))) (q (q (w 0x3dc37084b30026 0x1874322855e8027 0x143e2d2894c8407 0x3dc37084b30fbd) (w 0xd042b640138026 0x4ec2a880310416 0xdec28040f789a2 0x1e2c0d5455f8a0a)) (q (w 0x1ac3f941ab8b76 0x4ec1d788e68c87 0xa4c141464589a2 0xc1a377c309060e) (w 0x1f7e0f987818232 0x23061ce8009080d 0x213a49bc3e50861 0x1ddc373484f8156))))))))) (q (q (q (q (q (q (q (q (w 0x15240f4856c9277 0x7a418349418aa2 0x9ec15d494f8632 0x15dc0dd851892bb) (w 0x1fa611b87e892cb 0x12ae25584a90699 0x15242a883bb121d 0x229441387b6921f)) (q (w 0x113c1aa83a712cf 0x25a620883d911c2 0x129428cc9190a31 0x13140dd83730942) (w 0xdce2b985770986 0x14e248cc2d70659 0x129c261496b8bba 0x13fc01781a692db))) (q (q (w 0xba432c496f8a02 0x25160e3894492e3 0x9ac36c49738afe 0xfc43e78591034a) (w 0x17fc2f484cb0122 0x31c21b49758f6e 0x149c1a6497787e2 0xf5c1ea864292f3)) (q (w 0x10c41e583d107d2 0x190e1aa896112ee 0x118e23384630699 0x1962233c52312b5) (w 0xbac26bc0f909ae 0x158c2a086250926 0xd0c20c88d312e6 0x231441885db0b6e)))) (q (q (q (w 0x256e36f86e50a3a 0x238c1a6840912e9 0x13fc28285070a46 0x1ac436e86e30dca) (w 0x9b43d4497589d6 0xfc61f8859104be 0x1ea62ad896511c5 0x2596250844d097d)) (q (w 0x17a432087a90f6d 0x131c2a383f10be2 0x1c41a7835112ea 0xe6c1e6876f00d6) (w 0x1b8c1c4848f072e 0x14d42de86b10dba 0xf6425986df09d6 0x24240a4883687e3))) (q (q (w 0x154c10583730aee 0x1b7437185490aa2 0x10ac2c545478b7a 0x131426181410bba) (w 0x17764b883328857 0x8dc2158149029e 0x2272215c5730af2 0xba436c8659029e)) (q (w 0x10ac28385db05ae 0x253c13486da8857 0x24a416b89090db2 0x124c1f2858b0b22) (w 0x151c263842b01f2 0x1bac1ec896507e2 0x4c275869712b6 0x1bb437084b30dbe))))) (q (q (q (q (w 0x13fc1bc88d287e3 0x15062a0863e8857 0x151e237846d0699 0x105423684d70925) (w 0xaf414b85b889af 0x196436c82dd0bae 0x18fe05c80c1019a 0x5043cf8563085d)) (q (w 0x10ca217c49301f2 0x18fc21787a987ca 0x112c25986df09ae 0x147421585410a3a) (w 0xc52217c4b30026 0x219419983230642 0x5240a7865905d2 0x231c2538679098a))) (q (q (w 0x112c21786eb07b2 0x1a5c370801307e2 0xfc61748332862b 0xf44226806b1269) (w 0xf5c1aa89770c86 0x18ac1ca442f87aa 0x254c0a180430196 0xe241e285490ac6)) (q (w 0x1b7437183d5085e 0x12cc36f85350d62 0x1294261442f8dc2 0x158c3148953114a) (w 0x1ac03885490002 0x10bc1e583cf0712 0x25dc29a86b10dba 0x1b8425986df06aa)))) (q (q (q (w 0x15b41d188a4885f 0x1544000820b0c52 0xe2403580710a92 0x1bac1ec88e1079e) (w 0x1b7c1aa8977085e 0xc5437384d50966 0x1a5c37686b10dba 0x252218ac6e10a6a)) (q (w 0x135e009851d07a6 0x1474462841f1061 0x106c1da87708a83 0x135c45b85408c57) (w 0x135e00984950dca 0x15061a185271061 0x12a425585231061 0x130c372814d0cf2))) (q (q (w 0x1bac1ec88c70896 0x12a624a801309ae 0x1b9c26a842f121d 0x1bb418a84870952) (w 0x176a18ac6e10d2e 0x25144af442f85d2 0x150425988d2890f 0x141c21744a98a3a)) (q (w 0xdcc0a785730cb2 0x13ac2de86dd0dc6 0x135e0ab832e8957 0x12aa0ddc1bb0a31) (w 0x12a437583d90aaa 0x10aa254c0130dca 0x12a4009851d0966 0x15da254c6e9099e)))))) (q (q (q (q (q (w 0x53c32c82e9106e 0xdcc1ec80130292 0x12a437583d90aaa 0x16f436e86e309d6) (w 0x1b6a1b9c6e90026 0x178c10a830305e2 0x154c3f7820b0a76 0x168c2c6897304be)) (q (w 0x17542ed83470b6e 0x1b9437486ed1062 0xd5425986de8953 0x4c254850709de) (w 0x1bb41b986e70992 0x9942c644a98dd2 0x182c2fa81dd0b52 0x1782132c6b10dc6))) (q (q (w 0x99425884a10b4e 0x15cc2bb81fb0a1a 0xe4c1c683dd0a76 0x1bac47683d90aaa) (w 0x1ba426486dd0dc6 0xf0c4b581fe83f7 0x1904316861906aa 0xf54250861d0f6e)) (q (w 0x132426284c107ae 0x53c12e85dc83ff 0x12a422581ff0292 0xdcc37381fb0ade) (w 0x4c2de86dd0dc6 0x1ba434b86e10dda 0x29c14141ff862a 0xc561818265860e)))) (q (q (q (w 0x168c2db890512e5 0x147446288310bb6 0x22cc37543738dca 0xf6430284368953) (w 0x231442b86eb06ae 0x162c2c885a3012e 0xfb435884eb0996 0xe2c30e86390962)) (q (w 0x13ca1abc6dd0dc6 0x168c00d85d50a0e 0x154c04985e110ae 0x13541aa8549086e) (w 0xe2423f83570dce 0x24fc227844d10aa 0x4c35886e307da 0x7fc24d85350dda))) (q (q (w 0x7fc24d83728037 0xa842dc43578026 0x1a5c1ab84a886e7 0x21321abc01303fe) (w 0xa4436c8305017e 0x1184185862505a2 0x1b6c2f385d91092 0x154c2b185a30c66)) (q (w 0x239c10185fd1206 0x1b7437183470812 0x11d400985bd0d62 0x1bac37681ff0a6a) (w 0xfb62b089388407 0x1b944558203069a 0xf541eb83d30936 0x4c3e483d90dd6))))) (q (q (q (q (w 0x24343cf420383fe 0x1bac2a0820304ba 0x13543e483d307b2 0x1b9400d869706ae) (w 0x1a5a00dc1ff0026 0x81407542038f92 0xd5e16d85da81d7 0x1bac230c3d9124d)) (q (w 0x155c3f944a98dd2 0xd641a980410957 0x1324277853f0a72 0x21f4254851d0dce) (w 0x1b8c48383eb07e6 0x1bb400986b10dba 0x7fc24d86e9071e 0x25cc37543538a0e))) (q (q (w 0x16dc2f085530aaa 0x20c42ea85db0b46 0x126c37480130dca 0x6e00d835303fe) (w 0x2522254c3eb1201 0x1b7c28e846307be 0x1b94463893f0dd6 0x6c22586ed0026)) (q (w 0x2112286c1ff0936 0x10f427f4519805a 0xf4c1f684628a83 0x24fc25f86eb0dbe) (w 0x4c372849b118e 0x1bb40ff801b0896 0x25421a9c35307db 0x126c0fd84bf07a6)))) (q (q (q (w 0x154c1a9801b0896 0x1b9c37684c90a72 0xfb4374838f0a1a 0x10ec308401b83fe) (w 0x1ddc26883790856 0x7fe12a858083f7 0x224c4b7435387a6 0x148c2fc80f687db)) (q (w 0x10ee05f814081ef 0x2102286c27b0609 0x162e225801308d6 0xf441eb83d51131) (w 0xe3c25f896110fa 0x184437386e906aa 0x1ac437183830a3a 0x231c375801b0026))) (q (q (w 0x162c36f893107ca 0x250a2d3c44b0936 0x14d430881fb06d2 0x161c35886dd0dc6) (w 0x112c49883e50036 0xf431c896286d3 0xf54434861d0082 0x12fc4b0887d07ae)) (q (w 0x169c1b486e9071e 0x162c36f893107ce 0x1ac436e86e30936 0x106225801b0b0e) (w 0x1ffc37343699226 0xdd41f283970276 0x162e37086110062 0x134c1aa89370b31))))))) (q (q (q (q (q (q (w 0x1184375851d0dce 0xe0c2e7858b0dd2 0x10422580130a0e 0x162e1b486df0036) (w 0xd5446384a1081d 0x11bc0c745a787b2 0x10c421a83e50c22 0x9d42ce418f8896)) (q (w 0xd540c7446f8b66 0x6c00981fb0dce 0x63e2c583690dbe 0x15dc252885b0375) (w 0x11842d388c712ca 0x22ba0ddc3d90aaa 0x7ee4a9825d0646 0x12fc26284a70cf2))) (q (q (w 0xfdc21845b78896 0x145c29c84a10786 0xf4c1ea857d0aa6 0x1b9c21584c70b6e) (w 0x1ba436f844b0b0e 0x103e4b2840e87ef 0x16de1e988230bc1 0xf542db84a10279)) (q (w 0x16642d1840f07ae 0xd54269843107ca 0x6ec37583f709d6 0x1b7c2c5818f0dd2) (w 0x1b74371804106d2 0x6c2c385bd0d62 0x12fa020c44b0026 0x168c0c7c49b0b6e)))) (q (q (q (w 0x231c375851d118a 0xda624d80410026 0x15cc37485530c05 0x147437583d908c2) (w 0x126c00d80130a0e 0xf5c1b683ca87ef 0x21f4205809911f6 0x1ba41c789070aae)) (q (w 0x168c2f085530c06 0x161c36e86e30baa 0x126c02080130036 0x24f21b4c3f706d2) (w 0x1662207c01b0062 0x1ba4269890707ca 0xda400d840f0b17 0x103e24d88c70dd6))) (q (q (w 0x18412a88fd10f5 0x17941a686250616 0x103c2d185b10b66 0x5241e985290a4e) (w 0x231c45584bf0dd6 0x126c00d80130dca 0x1b6c09a86ca881f 0x15343f081e90412)) (q (w 0x236400945b781f2 0x8141da85808bbb 0x130c0a489090b6e 0x153426384ef0786) (w 0x11f41a683890a92 0xc41f283fb08fe 0x149c2c586e50c22 0x4c00d85d90bba))))) (q (q (q (q (w 0x1b9c36f849b0082 0xcd21b4c50706d2 0x15e426182370292 0x233a19ac30b07b2) (w 0xf0e30883e50b26 0x26447d83d70405 0xe3c483887d0816 0xd341d183c30dd2)) (q (w 0x154c19a86eb0a4e 0x16c42e885e10bca 0x1b8c37283690b46 0x4c00d85870dba) (w 0xda620785070936 0x80e1ec82030025 0x16cc24d84870785 0x23ea207c01b0026))) (q (q (w 0x12fc1e5840b06da 0xf4c4a28584890f 0x21f404c84870b17 0x1ba41c789070aae) (w 0x154c10186eb081e 0x176c2d185b30bc2 0x1b7437183690baa 0x104009801b0b0e)) (q (w 0xe2c30e42038936 0x10c423e844f089a 0x13342cc863907ca 0xda626385870a6a) (w 0xf5401e80170fe5 0xf441f383ef07ae 0xe3c483862310fa 0xf0a00bc3550936)))) (q (q (q (w 0xcd437543c38a4e 0x17842f285530786 0x1ba41b485a30ba2 0xd5427784f3002e) (w 0x1b8c28383f70dce 0x4c00d86b10dba 0x175400940178936 0x114c4b843358082)) (q (w 0x103c37588c706d3 0x154c02080130bb6 0x5c19a85a30bc2 0x10a444a43c38936) (w 0x17842a9818f0afa 0x241c2aa86eb0936 0x17841e186e9071e 0x5c24d83350b46))) (q (q (w 0x63e48980178406 0xdd41aa88d70c11 0x141c28e85270dce 0xd5407b86e68407) (w 0x113c30d8629114a 0xf6446388e312ca 0x1b8c29a82030dd6 0x5c37080130dba)) (q (w 0x141c0c786df0036 0xf941b48430866b 0x10400985d90b32 0xf2a1bac3550036) (w 0x18942a9853706a6 0xdd42d185b30bc2 0x1b9c269835509de 0x1184375851d0a52)))))) (q (q (q (q (q (w 0x4c28383350dd2 0xcd60c786df0036 0xd4e1a783551275 0x168c2f0855b12cd) (w 0x231c4b2844f0baa 0x4c36e86e307b2 0xd4c29a80170082 0x6c0c786df066a)) (q (w 0xf2c07589088787 0x154c2be857f07a6 0x17542ed85a30bc2 0x4c1a983c30dd6) (w 0x63c36f801b0082 0x168c2ea40eb866a 0x10400985550bc2 0x3ae07586e9066a))) (q (q (w 0x154c2c58369097d 0x176c2d185b30bc2 0xcd407586eb0baa 0x4c00d818f0dbe) (w 0x25a42d340eb8082 0x118437480f70dce 0x1ac436e86e30ade 0x3ac25986df0b0e)) (q (w 0x6c00b86e10026 0xf7c1e040f78a0e 0x19e403183cb0712 0x16cc3128567094e) (w 0xd541ba85b1069a 0x1474373820309a6 0x125425986df0a52 0x6c00b86e101d6)))) (q (q (q (w 0x4c07b86eb0a4e 0x12dc09e40638dca 0x1b9c1aa806307ae 0x1b8c07b86eb0a3a) (w 0x129425085870dba 0x4c07584b30dbe 0x18e00d80170dc2 0x6d4314844f0c35)) (q (w 0x1b8c29a8353114a 0x196207bc5870dba 0x1ba40dd8453085e 0x1b7437183d901ee) (w 0x12842c385bd0d62 0x3ac25986df094a 0x6c00b86e10026 0x131207bc0630082))) (q (q (w 0x129c33c836903f6 0x18c07b86eb0bb6 0x1b8407584b30dbe 0x4e00b80130082) (w 0xaa41aa85170af9 0xf5c25b833f0c5e 0x3dc375801307a6 0x129425986df00c6)) (q (w 0x1b7437180eb0942 0x6c00b86e10b0e 0x166447b859a8027 0x6e18c832c802f) (w 0xd32020c3111215 0x82c0fa40638ac2 0x3de2b181fe81d7 0x4f60a180fd0195))))) (q (q (q (q (w 0x13c20c7c5a50bc9 0x5120c3c511030e 0x8dc2ba41b5819a 0xcba0ddc32d0a0e) (w 0x19242d741fb85ae 0xa3c20981ff8c3a 0xfec2d885988407 0x179c10185e0851f)) (q (w 0xaa61d7882e8407 0xcd627f83830ef5 0xc1219fc1bf034d 0x97c15d43538f12) (w 0xdd601580da86d3 0x8ea1e1c2e70bb5 0x10742dc423b8c1a 0xcc21f7c5d707cf))) (q (q (w 0x74429d43f784a2 0x16b42d58920881f 0x11f6081847e8853 0x15b2243c4d10ef5) (w 0x58a28bc5bb02f2 0xc22052c02b014a 0x117c455453783de 0x169e26885508b17)) (q (w 0x8c22d5c24b0465 0x145449045af83a2 0x4242f945b78a26 0x2c3d645dd820a) (w 0xcfa2fcc6fb001a 0x17e2114c0270452 0x93c2c1433f800e 0x180e12785808bf3)))) (q (q (q (w 0x183620e84150b31 0x8c2308c0790465 0x1344306461b849e 0x8cc40282348c47) (w 0x18b606081448c53 0xe72317c1970a01 0x18ce2a8854b0762 0x1a6219fc6fb067d)) (q (w 0xb94199463f829e 0xcba324c2570c87 0x944479465985be 0x1ac613f83048cf3) (w 0x21ea365c321065d 0x1b8e04781cf070a 0x2442373c1c50359 0xd32374c13b09a2))) (q (q (w 0x188c21586eb8706 0x16cc2cd477189a2 0x16fc2f0477b84ea 0x1f2646488608f3f) (w 0xc0a3ffc197045d 0x1f92402c307014e 0xb9419f482f8206 0x4040a1483185be)) (q (w 0x25e04b81d4906f 0x1632420c3110ce5 0x90c3eb484584d2 0x28c0b3485782e6) (w 0x166414b828090b7 0x7b437748698b42 0x5940b1823490f7 0x14140e281a6912b)))))))) (q (q (q (q (q (q (q (w 0x3ac2a4489989fe 0x6143fa40eb8aa2 0x1f6c3ac4185831a 0x22be13482ac914b) (w 0x136e19e84db0fe9 0x15b2459c2530035 0xa428248b7842a 0x6041b448c5804e)) (q (w 0x14021b4c21f05ee 0x16943fc48c98a3a 0x98418682f6919f 0x18e3ee806291af) (w 0x175a46cc4c90b19 0xa043cc817d0dd6 0x152c1d885508dd7 0x23ce21c801691db))) (q (q (w 0x23de3068599072e 0x222c38088090eb9 0xefc018808900ce 0xd3428385490aa6) (w 0x7240e784e50c1a 0xf3a018c3830a5e 0x52426048fd86aa 0x7bc47b80309203)) (q (w 0x1394306834d03a2 0xe0c29781750502 0xc62cd85990156 0x131247bc0750289) (w 0x23b41a6490387b2 0x2416272860d0706 0x2412484c0cd0865 0x7a42a740318062)))) (q (q (q (w 0x11c417586c70aca 0xa441a08349072e 0x153e03a83ce85d7 0x2502482c14f0d3d) (w 0x183420082eb0916 0x2ac01885d70f32 0x1a82018c59b0b32 0x23ca175c663029e)) (q (w 0xc630685990062 0x1c5435580ff0d19 0x1f1c48486aa91e7 0x1c02485c5071116) (w 0x154c283890b1116 0x5c245813b0856 0x16641f284eb0872 0xf8a485c60d0896))) (q (q (w 0x5c2458549076e 0xdfc30685990872 0x175a018c90b0062 0xd3429687dd038e) (w 0x1dec0f484e70d8e 0x122c37585490aa2 0xc421c80170c12 0x166c2cc80ab0c1a)) (q (w 0x14b62b1854a8063 0x1544375c8df060d 0xd341ff854b042a 0xa4436381e911da) (w 0x2ac2ec87991092 0xc42ea84e50b36 0xd9444c490b8b32 0x5a486c39d0006))))) (q (q (q (q (w 0x1baa488c5990916 0x242c1a189110802 0x23b42a8854b042a 0xa44363879903d2) (w 0x175427288490bb2 0x166c2cc80ab0062 0x154424888de8063 0xc1a248c30111da)) (q (w 0x1bae476854b116e 0x12462cd85990922 0x18d245bc8cb0aa1 0x18d63aa800b000e) (w 0x232e122823f000d 0x237e122823f0d8d 0x1c3c00580070d75 0x5940b1822e9217))) (q (q (w 0x2a488c00b000e 0x1a9400349138d4a 0x24a448986169253 0x24a61c7885e9227) (w 0x8c4117804b1229 0x24c60ac8330922b 0x2452485c00d1215 0x344884935900a)) (q (w 0x24d649a83069223 0x1a94488893783c2 0x1a9400689129277 0x24f612089149227) (w 0x24fe2cd88c30f15 0x15fc2c183b70fdd 0xc2410383049283 0x25162af83649287)))) (q (q (q (w 0xc0a4a8c4d10a01 0x70411749538532 0x794314495b838e 0x20741834961846a) (w 0xa444a9496383c2 0x1a4422f865092a7 0x1d1c22f866292cf 0x25ae24e867c92d3)) (q (w 0xf324b8c38f0795 0xb9c0034973871e 0x129c341497585c2 0x1dc118497b8936) (w 0x8ca4bfc1ed12fb 0x7bc31949818382 0x23fe2d188fe9307 0xc6418b895b1221))) (q (q (w 0x261e1738332930b 0x262635880a90b39 0x59448981950c21 0x58a4c5c1e103da) (w 0x8c4117807900ee 0xac119498b9316 0x82c489498d804a 0xaec4c6885a931f)) (q (w 0x5e449d485b857e 0x24ee10a821102e6 0x23524c6c1e50a59 0x26462eb85d90706) (w 0x10741a188d50bb5 0xc124c9c9910b72 0xa5c150887500a2 0x82c108822e90eb)))))) (q (q (q (q (q (w 0x8cc02681f8932b 0x7040b9895b132f 0x14242ba4999838e 0x95412d89128aeb) (w 0x26762ca84d49337 0x194a4cfc51d0afd 0xe3c240489b9136 0x268e1f0834c9343)) (q (w 0x1a824d2c1d90a75 0x1a9444649a78936 0x3aa311c4d10c46 0x66c0cb82810012) (w 0x16cc44489131353 0x26ae26885990b42 0x26b6339830b026d 0x244c29089a90a01))) (q (q (w 0x1544374820b1112 0x17224d4c4d10276 0x168c31180f3100e 0x73c35784d10b32) (w 0x65c2808507039a 0x154268891303ea 0xe741a3888c8c47 0x25bc1bd83650966)) (q (w 0x1a64311817303ca 0x9dc13e809d0146 0x134435280050156 0x73415f462380aa) (w 0xd1c327888c900f 0x154352864f873a 0x4dc42049af89a2 0xbf407c82f71083)))) (q (q (q (w 0x201c4898209040e 0x16642da84230502 0xe5c1a6884707fe 0xbc01688d3135e) (w 0x188c30b836306c2 0x74426886a50d36 0x226a311c25f00aa 0xffc2cc842301e6)) (q (w 0x1a941cb834d0ee2 0x193c34f834f09a2 0xb448988d3039a 0x1a641b183610046) (w 0x9d413d878903d2 0x15426886a50c46 0xd9400284068c47 0xd8c20186168c9f))) (q (q (w 0xd341cb864e8ee3 0x239c2028616900f 0x1dc4403834106c2 0x15431185a11186) (w 0x188e26886a50a8a 0x226e202839b0c2d 0xd8444688c19182 0x23b4352834306ba)) (q (w 0xd924d7c4d10c46 0x26ce00289b18966 0x234c0b9852d0a65 0x26cc30b836301ca) (w 0xe6c1ff85990b6a 0x23b44d7834d0a96 0xe6e26886a50c46 0x17842f1849f1359))))) (q (q (q (q (w 0xfec2cc85a30846 0xc024805306ca 0x211c1cd86a1073a 0x23b42a989af069a) (w 0x134435286230a96 0x16642da89a88737 0x13441a388c307f6 0x9c449f82bc8c47)) (q (w 0x26a60ba853312de 0x14040e481cf0111 0x244c2cd82810336 0x223422289a90b76) (w 0x188c1a68561076e 0x7c40f9804706ca 0x1a9400180091032 0xe6c2a8813b0416))) (q (q (w 0x188c446444589a2 0x134435283630ee2 0x193c44646238736 0x8cc0fa464f89a2) (w 0x1ba4072857b04ea 0x23142a8813b0416 0x193c26888c3068e 0x188c469836509f6)) (q (w 0xe6c26886a5088a 0x16642da80e4888b 0x222072c34707fe 0xefc1db85330392) (w 0x8c072834d0c12 0x1a944698365118a 0xe6c2a8813b0416 0x1114259844509a2)))) (q (q (q (w 0x87c11b808881cb 0x7c40238697076f 0xe6c2a881d11032 0x157c0c0837d06ee) (w 0x22321cdc4d101ca 0xaf434c4445880a 0x3cc3298455122e 0x1e2c05580a5013e)) (q (w 0x111400b85a3111a 0x157c34f839b0c2e 0xde41ae836106fa 0x1a9435780e50686) (w 0x224c489401789a2 0x4ec2a8820b013f 0xd041bc83611182 0x5c2d985b109a2))) (q (q (w 0x4ec292898e81cb 0xd3440388d311da 0x1344352877101ca 0x39600b85b30b62) (w 0x1494280802f1355 0x134409d820b1226 0x9f430b437d802e 0xe6e280896f005e)) (q (w 0xec435988dd0d55 0x23b41be8389075a 0x16cc2d886a5069a 0x21021bec4d1002e) (w 0x8542f085e3092a 0x7942a58553042e 0x27c26881730736 0x1e24053809d0d36))))))) (q (q (w 0xde429183610c2e 0x16cc07285a106fa 0x27e00b84d10b46 0x13442cd82710061) (w 0x201c24580d081cb 0x13442cc896101d6 0x3440f4849081a3 0x149428e80e51226)) (q (w 0xd84462802f11a6 0x166c3b880ab0c2e 0x1344352809f0b32 0xd3c45b409f802e) (w 0x27c0f5852d0d56 0x9c4466891309a2 0x68c4d1002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,1425454),(11,9150679564477508673566),(13,102816686669997),(24,9187577560622870315190),(27,116561924137097),(32,63228025987101),(49,72846525446943617425506480),(65,8117508747569399046298),(75,17780452848007418070235588965379039238),(79,8966176092742222954526),(82,116009685147786),(88,544997684231815238),(101,1012661248707141040763291418634),(104,73450914551744293464596510),(115,133604757151925),(117,8670987639222433071242),(123,132506923434157),(139,252231819058208793),(141,78617229123606),(144,14026506272),(157,1094504467595583690),(158,1012661248707141040763291541518),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,194621209362531),(194,17115838850114959986196219847254360074),(195,544992186337779753),(199,66528171753532),(200,10847144907794660253702),(211,819750800968704134),(212,1035927981531660455),(213,74962440756647601322213550),(214,1035927981128999046),(218,391843406298734606),(221,1049442079619293292),(229,102816686514329),(234,2170465435547780508135207559380998),(238,10994520702001000833034),(239,10994736874783114616842),(250,837765199746654346),(251,1053937981860438154),(252,1053944578930204810),(253,136901815623840),(255,2434178864865468816033824912195636),(257,2434171435411844410366175868420162),(276,100067437764751),(285,1765437995051483176),(306,73146948904729977818603690),(320,837769598330101906),(321,1089971177462849682),(324,6241755206),(327,1121529913046393045),(340,1026942225236975816),(373,119856968712225),(394,8929070911221921120426),(410,74962256293719262833090758),(415,819754099772031030),(425,8965964399367460831366),(427,1121523865061089449),(429,14462706768234112671750),(436,55617339480852336189235242),(441,134706416484541),(442,819746951604134034),(458,12175328519691929477130),(460,56630755123222),(475,62869382125856368374399014),(481,136904768684201),(494,62129655570505),(499,134706416525492),(502,75264192600716640590938286),(503,9187568547375093317812),(504,136901010129049),(506,12470404365078758055954),(507,12617883808),(508,12470512453668838203410),(519,94015492808802),(532,2454461274167221145002836253540386),(533,1044962122311344342),(535,136904768684185),(541,247715573772009497),(560,7584178280),(561,1121521666105204940),(563,1121523315976626377),(564,1026940026482163865),(567,1121529911972421813),(574,414381199000559645),(579,614091710584585833374241325254),(596,284756435538809090376894529542),(597,18112901908010467452966098627188572166),(599,14832844956),(600,15052993570294320398402),(613,194620672491619),(614,194621209395299),(615,16242262243),(617,15705358563),(618,16242229475),(619,12617973917),(621,245127845437653925773738852358),(646,1094478076094898330),(647,544998784414605404),(651,9150688574425945243852),(652,119311374540951),(653,13282196226605859799080),(662,1085496717980573866),(663,1080992019110232232),(664,1117020816129196200),(665,1117024664621220008),(667,1058448728716075162),(672,1044962122311344343),(675,1121521666105114777),(679,43985163116575),(687,127008761258150),(692,131957302050988),(693,1067481769849888940),(694,131957301805228),(698,544997684567400496),(709,66526560649241),(723,1094503917571096746),(725,11745411214),(727,96768768458795),(731,2454451369437833468400015279292450),(732,134706416484532),(733,136355885252788),(750,123615100291544634567647238),(756,14351864145614343323654),(757,16442556476),(758,14499438098204019736582),(759,14315123789751604543522),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(764,132506722107567),(765,14647165183078376472610),(766,14499591248083033849922),(767,3187043),(768,846779546028261515),(769,132506990543023),(770,123615616849935886723506194),(773,3350827),(774,133605831155925),(776,96768768655495),(777,102816283861146),(778,16174743712),(779,80273610948638),(780,891353100192596835057327996998),(781,132502896590990),(782,14942313105852063088706),(783,1035908187906162790),(784,19276077838659857932388564159901007938),(786,810743601982406702),(787,136901480038566),(788,8633913992245169733770),(789,125359158403281),(790,391830761847857166),(791,1044962122311000233),(793,1058470171877130378),(794,8929034874177625145458),(795,1080944184179867760),(799,100059182276633),(801,96768365953177),(802,8966180598543021744346),(803,702641815480746012),(804,11342708889),(805,1116972981198831736),(806,69822329082286605218234503),(811,684627416971264024),(812,103366241026201),(827,614091105900292577526392914120),(828,11611144349),(842,50031738896413),(856,1094478076094660755),(857,1121528814205984976),(859,851282044666724406),(861,837749804301860922),(863,963869287847886934),(865,981864992377716826),(867,8412526043962317013138),(869,101167217770653),(871,1085489020191482032),(873,1053937981860438171),(875,8633918497494601515146),(881,8597119583838906024076),(883,1049465169229701254),(884,8966198612941531087050),(885,8855495625550381531290),(887,8929066404872709161106),(951,7583907910),(953,1117024659184681049),(954,409860003831472150),(955,1094503917638443206),(956,66528037625944),(957,1121529913046163637),(958,584376615431939793531317059724),(959,1058448728514674830),(960,846779545692643467),(961,101167352135703),(962,409860003831472142),(963,481917598943272974),(964,1094477525801844870),(965,136355885252793),(966,16174743709),(967,544997684231733304),(968,8892375605098747134086),(969,8707921645472109117579),(970,247715573772001294),(971,30238650343438),(972,837771247731761298),(973,1044962122311065775),(974,1121523864993988761),(975,544994935586914393),(976,963850593868234838),(977,132503500562592),(978,837770697841574044),(979,2028448957264014187371642338213922),(980,116004383023126),(981,98410317701146),(982,819735405792378934),(983,792729753295634571),(984,103365838479520),(985,1121530462063755417),(986,9187573042176412975271),(987,14315123807345938333762),(988,102816686686381),(989,16309330098),(990,103366643826827),(991,1058448728581857446),(992,1062978718233223343),(993,132503769120943),(994,1094504467595583658),(995,9187528005075795230806),(996,9003105544809300516938),(997,132503769030816),(998,1040432130981970062),(999,783706608773414958),(1000,1089999759597133854),(1001,116560246309013),(1002,16309330130),(1003,74962293209726508034556072),(1004,102816619602090),(1005,16711983288),(1006,132505715417264),(1007,1058449279075721355),(1008,129206173802669),(1009,131957301846188),(1010,481917598876016666),(1011,1116994424628682904),(1012,132506721296433),(1013,851282596570955932),(1014,8929287095548503801968),(1015,130307833036972),(1016,102816753819802),(1017,2028448957264014187361744988487686),(1018,2028404384168011861222355525255174),(1019,128101225758776),(1020,66528238567449),(1021,136347294523422),(1022,481917598876090382),(1023,1040428282691272873),(1024,12684525676),(1025,66528171671602),(1026,103366643761299),(1028,463901001343385614),(1029,15905554492),(1030,66528238559257),(1031,463924642386993199),(1032,7785512989),(1033,129207784136843),(1034,129207784259693),(1035,15905751100),(1036,129207784038539),(1037,8855491064220957352039),(1038,103915594293390),(1039,517946946456313882),(1040,486447588594638895),(1041,132506722107501),(1042,522479686430359597),(1043,3187019),(1044,62129588371516),(1045,62129588273200),(1046,74962293209726508034818248),(1047,481935191867514909),(1048,833265998165647414),(1049,75264635363109006095352008),(1050,1121515066820534441),(1051,409845160357371918),(1052,12148146336),(1053,16616688732438838669006218255830958086),(1054,9150431837357522288792),(1055,1094477526070509718),(1057,102815948423322),(1058,522480785270726711),(1059,133605831188693),(1060,136905573990569),(1061,7584047136),(1062,85214298890262),(1063,1053958323832209555),(1064,14160715850),(1065,66528171720760),(1066,6107578442),(1067,74962293209726508034547885),(1068,851278747542053002),(1069,6789226074625692450954),(1070,132506990739625),(1071,7583907854),(1072,62129588420682),(1073,1121528813870252208),(1074,103366442328217),(1075,414381198463688735),(1076,8966135548799832473746),(1077,481935743770681373),(1078,75264524655623515829674192),(1079,58830449500202),(1080,69823878608786598065922194),(1081,72846340947971635288604845),(1082,134702725243019),(1083,265729972281516054),(1084,544997684231471129),(1085,73146911988719982226849931),(1086,6107512858),(1087,25840670990362),(1088,1099011914909311159),(1089,7584055328),(1090,12349415584),(1091,5905842205),(1092,8966176068551625236614),(1093,7584186472),(1094,9150679560628882538706),(1095,7785513051),(1096,16442556507),(1097,1121523315976634537),(1098,788210208669253766),(1099,396364600662482975),(1100,8523413684433464967302),(1101,73450914497707696347725854),(1102,391843406298734618),(1103,69521204589670402100478086),(1104,12349472921),(1105,1103485275349622938),(1106,15369437304),(1107,128104917180576),(1108,5906178080),(1109,6107627552),(1110,66526627758105),(1111,517946396499173414),(1112,1753179),(1113,132503702012077),(1114,16442556508),(1116,824256049930616982),(1117,6107562016),(1118,8486331036855090659496),(1119,409860005039521823),(1120,4929207430191173760989983532957726),(1121,133605831123122),(1122,127008760782983),(1123,7584055384),(1124,1121528813870399654),(1125,1026919682966675591),(1127,66528171458585),(1128,8560329705974331408583),(1129,1044962122311319752),(1130,8855486620552901755047),(1131,32439284441130),(1132,522480785875066930),(1133,101167352135815),(1135,8412526043962652614802),(1136,62129319895114),(1137,7584153677),(1138,391843957598208031),(1139,1062978719844090060),(1140,136905573990583),(1141,1085496168627699916),(1142,129207784546474),(1143,59379735289885),(1144,9187573055923462799573),(1145,1080966175620202523),(1146,58829979246621),(1147,25840670990358),(1148,9150679551831715512498),(1149,2312442308819152052944432278290450),(1150,56630687957006),(1151,133602609111123),(1152,10805280856),(1153,7584022560),(1154,117653515804697),(1155,58830046847058),(1156,396364601467789343),(1157,8412553066109837049914),(1158,4685796233235646154122844997861550),(1159,1080993118353596618),(1160,8412526042313250930856),(1161,98967590600734),(1162,792729753094414482),(1163,544999332492271641),(1164,136901815623856),(1165,13318846477486608433158),(1166,2271899778577775247328590166507564),(1167,63779258589244),(1168,2292182186367447838471540521107490),(1169,5903503101271355359312),(1170,132503701921952),(1171,62129588469840),(1172,62129588363278),(1173,50033282244637),(1174,103366375219353),(1175,12617777201),(1176,12617908377),(1177,127558852821031),(1178,846779546095444138),(1179,846779546095444141),(1180,16175169744),(1181,1067455927769473054),(1182,788225053955416210),(1183,1117026313418776754),(1184,1085496168627437740),(1185,102816283992218),(1186,8523413693230698774662),(1187,66528171884636),(1188,16175136976),(1189,544999334170198057),(1190,63779258589276),(1191,129205167038618),(1192,1094503917638443174),(1193,102816753819818),(1194,116004651491354),(1195,16174776480),(1196,13060817284972170494002),(1197,101716571013289),(1198,1094477526137757862),(1199,132506990485680),(1201,842269349196808334),(1202,5839167568),(1203,1116978479696125980),(1204,1117012564556595289),(1205,837755298839748666),(1206,5368971293),(1207,8560329705972183711912),(1208,58829979648070),(1209,58829979648014),(1210,1121521663957368967),(1211,517961790601289747),(1212,9187564044325960188108),(1213,14631010397),(1214,96768768688267),(1215,102816149790859),(1216,833262699832221838),(1217,8670987648018593210506),(1218,68915745429568572125208746),(1219,136901010202784),(1220,9003105586046356045971),(1221,6899893028269067485214),(1222,1085496717980590253),(1224,75264635363109006095089831),(1225,616567288431679170616388649127),(1226,130303873360038),(1227,70729023428980979902275750),(1228,1053944579802652841),(1229,132503232192542),(1230,134705611301043),(1231,1121528814205984944),(1232,58830046847002),(1233,1085492868750647500),(1234,486447590205251631),(1235,14630494238),(1240,120409946644614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c1f6893b1225 0x23b41a683790a46 0x16cc14088890a96 0xc26886a50b62) (w 0x34400b809f0012 0x5c26880d10062 0x6fc0e1808881a3 0x82c02389130fc6)) (q (w 0xd341ae88c081cb 0xc352855111da 0x34446185a1013e 0x206407241c389a2) (w 0x149428080550276 0x27c0e181eb1226 0x5c068859b0b66 0x1f7444940e589a2))) (q (q (w 0x6fc0728561069a 0x4ec48985250a02 0x16cc0e1805503d6 0x27c068859b1186) (w 0x5e26886a5002e 0x27e2b0851f0699 0x27c29983410dd1 0x166c46185b301a3)) (q (w 0x4ec44c891304e2 0xc02a81f103d6 0x134428281c50d4a 0x185a072c0170eee) (w 0x166c0fa80ab0346 0x70e2d9877b0b32 0x9d430b81a303e9 0xd862cc859b0156)))) (q (q (q (w 0x70c1b085b501a1 0x1a9410585451226 0x1ddc2688505038a 0x1722068c0e5002e) (w 0x1abc0d286990596 0xeb41d983b686f3 0xdf6352851f069a 0xcd41bc80f30ca5)) (q (w 0x2264462802106fa 0x6043bb85070d2e 0x168c068813b03a2 0x223405282bd0546) (w 0xa5c14e86a50b6a 0x3940bc81c306c2 0x29626880170a0a 0x226c151c8550d41))) (q (q (w 0x22341f280a50346 0x5e40e183610b6a 0x5c26885050d4a 0x34409d838901ca) (w 0x70e3268616814b 0xe5c15143358156 0x230c2dd8523069a 0x1a941f283350b36)) (q (w 0x34409d838901ca 0x714052891303d2 0x5c3bb84d10a0a 0x1413e889881a3) (w 0x168209dc5050386 0x7940f4813b01a2 0x71407280a51226 0x5c3bb84d10a0a))))) (q (q (q (q (w 0x68449d8280814b 0x206404440d182f2 0x39626880170276 0x9ec44c88c50111) (w 0x16ec2cd80d101ca 0x14cc1a18381070a 0x5c3bb8505038a 0x15b410b821102f2)) (q (w 0x1344052854b11da 0x15441c4885481a3 0x16641ff86a107ca 0x1ddc291834d0b62) (w 0x134405288ed002e 0x4da068c0d10d4a 0x68c30b804900a6 0x1a844778673121a))) (q (q (w 0x166434d83fb07fe 0x9c413a8293052a 0x244c42388c30b6a 0x34428f852d013e) (w 0x1ddc28281c50d4a 0x154c2a888ed002e 0x34626880a50a96 0x27c48982771185)) (q (w 0x14140e286a50a5a 0x2942a580170eee 0x121a072c0d109a2 0xd3209dc3430b62) (w 0x166409d888d0a46 0x5c3bb86a50156 0x34426880a511da 0x148c28b40d181ca)))) (q (q (q (w 0x3442cd88c3069a 0x2942a588ed01ca 0x1a9426880170eee 0x29616b801a802f) (w 0x1202068c4c909e9 0xe0429940e58206 0x70e16b85da8277 0x9c622884530ce1)) (q (w 0x194a13bc45f0cc1 0xb4c19942a388be 0x9dc39c4335848a 0x117c357427184e2) (w 0xde6229866a86c3 0xcb21bec4530cdd 0x13411743978496 0xe6e1258332809b))) (q (q (w 0xec619183211225 0x8ca1dbc1f10f25 0xb84489404d809a 0x107403143ed85ce) (w 0x18e2ed89410bae 0x11160e481c50465 0x10ea22ac5291281 0x176c138414b8296)) (q (w 0x65c488443b8896 0x1752243c4e309a6 0x13a41a584e508e2 0x1141104491868a) (w 0x1edc24d8827072a 0x156c19c8965097e 0xd442bc857709ba 0x1161ec83cd079e)))))) (q (q (q (q (q (w 0xd46174831b065d 0xe561ec882b0089 0x145e25880690be5 0x23522a2c4e70ad5) (w 0xb54418455b89ca 0x9de22882768ad7 0x1b1a1a8c15506a1 0x58426d45b5801a)) (q (w 0x27e273809e89b7 0x23ea304c7d51119 0x13840ff46238676 0x19363ed899083ff) (w 0x21ca22ac17308a9 0x137c490464f82f6 0x16de26e85b68d2f 0x612214c4df0851))) (q (q (w 0x9fc4c4418582b6 0x1b1e0bd885689bf 0x20a3b8c00910f5 0x1c3c485408382ae) (w 0x230c2dd859a8f27 0x1a6c43f86da900f 0x1ddc26888d08db7 0x20c626484f0904f)) (q (w 0x210601784fb0dcd 0x244442bc2cd0659 0xb4c166891090e7 0x1fbe1a087ee90f7) (w 0x239a446c35509e5 0x22de1a4889b89ce 0xb3431248c189c6 0x139c2bf462585a6)))) (q (q (q (w 0x64c3eb48cd89ca 0x9415f48d18342 0x1fbe3f78530804b 0x14ca028c0511229) (w 0x59246ac5010abe 0x1540fa48dd80f2 0x15b202ac54b0a92 0x1db2477c54b11da)) (q (w 0x225247dc75f0a12 0x232c005890b801a 0x187a486c23f048a 0x8fc465800b001a) (w 0x343254921848a 0x24ee3ac80070016 0x120a4a2c9450a09 0x169439b4483871e))) (q (q (w 0x26260f7893492c3 0xe24c7c0a10245 0x23d437b4991870a 0xc6418b89109353) (w 0x29612980a49357 0x70c2eb841d06e5 0x26b612c85291232 0xc124d7c0a10609)) (q (w 0x5e43ec86d38da6 0x97419649b3862e 0x26de06a82bc936b 0x21ea4dcc27b127d) (w 0x16943aa487b89c6 0x169431a49bb8eb2 0x1c005800d0c96 0x340b4464b9376))))) (q (q (q (q (w 0x26f627180070016 0x58a4dfc26f0b69 0x8fc00d49c1801a 0x2716122832c9387) (w 0x14c09149c785ce 0x1722029c805060e 0x92c49a49c98a12 0x100620085989397)) (q (w 0x273607e80fb0be5 0x244a4e7c0bd0be5 0xccc18c831704ae 0x274e0a489d1865e) (w 0x26fa4eac159065d 0x275e1848307063e 0x27661288257137d 0xcb24edc1570661))) (q (q (w 0x90411849dd84ae 0x96013802493bf 0x16e613d826f0b71 0x2786184804b1039) (w 0xc0a4bec24f12f9 0x28415e49e193c2 0x8442a549e38612 0x93c11949e591de)) (q (w 0x1fbe3f7894093cf 0xaea06bc0d70579 0x66c4df49e98342 0x17924f5c2bd057e) (w 0x70a47fc47f11fe 0x9143ff49ed87de 0x274c172865293df 0x244c18d867302a2)))) (q (q (q (w 0x24524e9c319062e 0x129c090411f823e 0x24564e9831b0ce6 0xc2c48a880b0b01) (w 0x96418d8673094e 0x245618c83171226 0x19cc25389d31105 0x245648a86ab0636)) (q (w 0x176a4e9c0170d51 0x27ce2eb89f187ce 0x27ba4fac2e70a4a 0x9a415749ef83de) (w 0x2c006865693ef 0x27e633380070cce 0x3a427c84f0b39 0x1d34006800b000e))) (q (q (w 0xb640c982be801f 0x27f60f0880493f7 0x27fe006800702c9 0x1a0a500c9bd100d) (w 0x50c3c28a0381fe 0x281e264873e940b 0x219a501c10d1405 0x23344884a09871e)) (q (w 0x28360d6804c9417 0x283e06680bf0cc1 0x19ca508c8ad0cdd 0x19f2509c103021a) (w 0x3043844a158202 0x1bd250bc65d0d36 0x283e507865b0182 0x2c00680070c3d))))))) (q (q (q (q (q (q (w 0x62c4574a198e92 0x18d600686349437 0xd5450ec07507a1 0x288606682b0943f) (w 0x288e04982670565 0x5aa512c3bf0ad9 0x289e27081b3051a 0x28a606780d302c9)) (q (w 0x58a515c5250785 0xac1508875135e 0xa5c14e82bb057a 0x28b603a822290eb) (w 0x22ba517c1830445 0x1752276c5c909da 0x26922eac4e909ca 0x241404a318aaa))) (q (q (w 0x28d612583309467 0x28de18182b5045d 0x12c251cc27b0b39 0x85449a43db87b6) (w 0x28f60e8853c9477 0x28fe12082470d7d 0x12c2415c3d91055 0x22a2520c4a50942)) (q (w 0x148431748a988b6 0x9ce13983049487 0x17d23cfc79f097d 0xb1c2fa4a45861e) (w 0x25842e44a478592 0x27860f689e09493 0x21123d0c1150f41 0xd92422c73712c2)))) (q (q (q (w 0x157e2af8505118a 0x68442dc04d10b5 0x293641587329497 0x20a4527c4a70d01) (w 0x8ca528c30b0636 0x13020cfc025033e 0x4242f44a5388ae 0x295e28e85d694ab)) (q (w 0xc252cc0ff0d01 0x1f1426885530bd6 0x296e2d1891e8bd7 0x1afa52ec1bf0359) (w 0x19c2d74a5f8646 0x1afa2d7c14305f6 0xccc1918a6185ca 0xb7c4324a638662))) (q (q (w 0x5545318a658642 0xc8c0e086be94c7 0x55c19883331072 0x1ffa533c0670466) (w 0x299c0a24997932e 0x1a041258a63141e 0x16ba533c70901fe 0x1c2434f8a670496)) (q (w 0x299e12589da8b5f 0x1c24188830b0d02 0x299451f45af8b5e 0xc8452f4a6994c6) (w 0x1a04534866094bf 0x1a7c2d7814d029e 0x16cc17085d88b5f 0x29ae06485e894d3))))) (q (q (q (q (w 0x29b618880ff05f1 0x29be14982910f85 0x1b9a4aac9550b39 0x19c11846e7804e) (w 0x29ce090858094e3 0x18c2ed841d0c9d 0x1cd43e3899f14ae 0x146a327c7310e5e)) (q (w 0x29d627884f506de 0xbe61338a2305f1 0x17bc31c84cd030d 0xd32511c5e90be2) (w 0x29de2c087dd0776 0x5ac26585a90b19 0x24c2f985f10c76 0x22bc4fb81890306))) (q (q (w 0x3fc17d409384d2 0x1fd20b5c1550d02 0xa8419545a98592 0x13442cd893f100e) (w 0x97c11b818b0e62 0xbdc110822502d6 0x51c0648a2282d7 0x16a23fac26105ea)) (q (w 0xacc15680c9058e 0x75c0c582f90fea 0x442ee45a983a6 0x12ec52088990286) (w 0xf442f3836b069e 0x1f141c48553079a 0x16a439884d10b4e 0x1e5c330816b03a2)))) (q (q (q (w 0x1af4396871b00ea 0x161c39c86df0dea 0x8dc53140118a6a 0x16bc36f822102d7) (w 0xb240c182ac8b4f 0x31406485e90bde 0x75c17982f1028e 0x1d43cb86610b4e)) (q (w 0xc44187830d0d02 0x1af4396871b0022 0x1ce42d786df0dea 0xb0c19940118e12) (w 0x8dc09f82b102ae 0x1cc40c5821f044a 0x5fc10089a485e3 0x17742f4863b0bde))) (q (q (w 0x1e1c11281890306 0x1a0417884eb00ea 0xbec08280ff0212 0x161c35e872d0e36) (w 0x80639981d911ae 0x62c10f823713b5 0x28c411e42f18e62 0x17ec31d860f02fe)) (q (w 0x1e1c11281830bea 0x76446b86bd0e5a 0x24bc10f423d861e 0xbf210fc30b03b2) (w 0x87a133c10504ce 0x17a42f781570306 0x99c11e806900de 0xc3c34082f109d6)))))) (q (q (q (q (q (w 0x235c100830b0622 0x161c008873303b2 0x1bd435e872d0e36 0x4638485af0dbe) (w 0x806112813f0565 0x8040c4818309b5 0xbf417b8109061e 0x178a10fc8d704ce)) (q (w 0x32426d423d902a 0x13b415982c9018a 0x22ba164c2690316 0x18ec52385f50306) (w 0x8f418682c90996 0x131c35e872d0a6a 0x87c0e981d703a2 0x1cca11ec69f04d2))) (q (q (w 0x9a410f823d03b2 0x4439b8961108a 0x16bc36f86f50e72 0x193a008c69f0e12) (w 0xba42f485ef0472 0x8dc0c581890306 0x1e5c11082250cc2 0x1cb438d810900ea)) (q (w 0xaac0a3421f8d7a 0x87c17e8075044a 0x235c13385af0dbe 0x295210fc7090dea) (w 0x6bc52f4239820a 0x53441d832b0d02 0x51c0a180c90292 0x1af4396871b05ea)))) (q (q (q (w 0x13c42b88a74847b 0x18e414684cd0bc6 0x17a42f8863d0bde 0xacc15680c90372) (w 0x198411b82e9047a 0x1cb438d87970446 0x75c0ec85bd0d7a 0x1d40c582f903a6)) (q (w 0x161c37a85eb0e62 0x6e60ec873303a2 0xcac2f78237145d 0x3240a482e90bd2) (w 0x51c0a18661018a 0x1af4396871b0f2e 0xc2c18682f300ea 0x75c37a81b9047b))) (q (q (w 0x1b7c384821f03a6 0x8e42f741b98b5e 0x80418781890306 0x80617e82f711ae) (w 0x3fc340816b0445 0x25620b5c69f103e 0x17742f8863b144e 0x5ac0c581890126)) (q (w 0x41403a87970cc2 0x7640e981d7103e 0x1af434f82690402 0x74c11e871b0e5a) (w 0x1cdc134820103ae 0x1cb438d80110372 0x16bc36f86f50d7a 0x29aa008c69f0e12))))) (q (q (q (q (w 0x116c25f4093818a 0x626170832e82d7 0xbda0dcc49b0bc9 0x80612f81d783b2) (w 0x23210fc2370445 0x2ac140423d82b2 0xa36507869e84cf 0x23fa155c41b14ed)) (q (w 0x4343d5849b021a 0x814108854c8593 0x160c2b3897885e3 0xf7c4d142f58b02) (w 0x264a1efc2f505f3 0x160a265c64d052e 0x1f1226dc51f07c2 0xa6415d44ed840e))) (q (q (w 0x1d43c242998526 0x159e1c788208a3f 0x1afa031c0630afd 0xb341698a5f07ee) (w 0x95c52f45718022 0x15c62b8832f0666 0x25022d3c49b0e8d 0x7b43c045a983c2)) (q (w 0x2c0b182c08b5f 0x178e4df800d000e 0xc1a2f5c0f910fd 0x1c022f7c2150416) (w 0x10da2fdc33f0a52 0x160a307c3370676 0x1344476463d8a52 0x15962b2854c8c9f)))) (q (q (q (w 0x18a3c0c355101d 0x129c33940638a52 0x15960f485648feb 0x18a407c97b0bc9) (w 0x814421406384b2 0x10b41e748158036 0x2172410c4c5028a 0x1494281483b9016)) (q (w 0x256647b8012908b 0x25e6096812b0609 0x175c20d838308e1 0x7844ef49a38bb2) (w 0x276e50788f6934b 0x194a511c4530989 0x289e2138a0f0186 0x8ca517c0c111ed))) (q (q (w 0x27fa45cc1931172 0x21244de49ff8016 0x34005812294ab 0x298e0c5822294bf) (w 0xe9403480930f6d 0x11fc24088370816 0x50426184c106e2 0x145a034c101093a)) (q (w 0xfcc20583a500de 0xdc423f8481106e 0x40424e84c30982 0x1a2c3a587230d92) (w 0xb3c2f143f38eca 0x1d52167c2bd05b2 0x82c13242d98faa 0xd54068426582f2)))))))) (q (q (q (q (q (q (q (w 0x1b4c18145178316 0x18d63aa86348da7 0x29ae4de89ff0a95 0xf54251813d0961) (w 0xaea09ec4c50982 0x1c00584a382c6 0x29de1c7887c94eb 0x1f4a53cc075106d)) (q (w 0x12c09147d38846 0xc74451404b8112 0x27fc52f83089147 0x1c74483872294bf) (w 0x26fc1674a7b8676 0x29f607f8142859f 0x11342584a7f80ea 0xf5c1ea80cb027a))) (q (q (w 0x1ae436d882101fa 0x1a6c03a870d0e0e 0x1e0c43b40cb8026 0x14742ed40fd84be) (w 0x188631085e0827b 0x1b6e2ed85070af1 0x1b4a3c1c8a30bb1 0xe9424048a384ea)) (q (w 0x22f21d2c4990986 0x4643d04a81937e 0xc00281228f43 0x297e2da8a5e9507) (w 0x2082542c45110a5 0x2a1e346858107a6 0x492544c44b01e9 0x12b2545c003000a)))) (q (q (q (w 0x16d453a4a8d883e 0x128e0b384a294eb 0x14022dcc5b90bb1 0x44a547c1cd0382) (w 0x264000c0010bee 0x5ae1eb816a8227 0x12a624084a908fd 0x22322fbc5b30bb1)) (q (w 0x994181488d8316 0x9962bf89410416 0x191a548c4510b99 0x191e0058007001a) (w 0xf64463844b0db5 0x2a4e0ec886e8db7 0x2c003800d0c6d 0x1b0438e87a6952b))) (q (q (w 0x126c3a047a78e76 0x152c1038054952f 0x166c05587989533 0x99c2cd4a9b8b32) (w 0x4442f84a9d8b32 0x87c0464a9f821e 0x141446280210302 0xd3c1e9821f9132)) (q (w 0x23b2462c3d1079a 0x246c28d48899112 0xe4c1eb818d036e 0x23f44bb80d109de) (w 0x6de2648355143e 0xf5c0c683e90fe5 0x3442188393071a 0x114450f88fd12ee))))) (q (q (q (q (w 0x1694447418d86aa 0xfa60ec88be871b 0x27fa218c2c310a5 0x22fe0e4851b840a) (w 0x1ff248dc26907d1 0x1d7c3b280750316 0x1ff638b86ad0e06 0x284c28f881f0d31)) (q (w 0x1c4c47a867c92ef 0x55418589770d36 0x25de199832d0292 0x1d6a50fc14d0cf9) (w 0x286e38986ff1436 0x14441c781d50a7d 0x98c3868719003a 0xac4278833704d6))) (q (q (w 0x62c06882ad115e 0x2a4c378401d8992 0x1bf200ec4c9003a 0x7438886a71236) (w 0x4200ec7fd1436 0x246e06682638966 0x22bc158870b0d36 0x6340084a938316)) (q (w 0x1bcc38280750966 0x1a6437b86f90d6a 0x334008418d9526 0x1cfc48d89f69527) (w 0x63438886a70dfa 0x7600e87fd1436 0x13c453180750fa1 0x1e744bb8507046e)))) (q (q (q (w 0x6360c58475096a 0x9a42598a930565 0x1f4638986a90e82 0x141c3ce87810021) (w 0x6343e884c909e2 0x6dc008418d8316 0x1a6437b80750966 0x1324518853f071e)) (q (w 0x1ad437986ff03b2 0x1ff42de818d0de2 0xc444328688831b 0x1d7c13481d70616) (w 0x6de38886fd0eb6 0x6e4345830b10c9 0x1d9c2d287d10082 0x11ec2c847818e26))) (q (q (w 0x76413482fd0a7e 0x14fc04b858c88f7 0xb1c2e0849b0952 0x1ae438c8359071e) (w 0x3441b7833708f6 0x132427881bd09ba 0x4fc3fd40978316 0x89417e82b30b1a)) (q (w 0x98a0dec1d904d2 0x25c0de870b0a2e 0x25e0c587810992 0x1a640c280750449) (w 0x15641c9828704da 0x169429d853f0b1a 0x1bfc38281d90992 0x25c37886f90de6)))))) (q (q (q (q (q (w 0x6dc0c6801d0ffa 0x1aa40a683f2812f 0x53447b41858d16 0x1ccc354818d819a) (w 0x1a2c0c287410966 0x5e414b86d2830b 0x175c23683e706e6 0x20c40c241b7885e)) (q (w 0x26a434c41bd8316 0x13bc1aa86f50966 0x6f437f867b0992 0x98e47a86a6837b) (w 0x12cc398818d0d4d 0x1d6c34482630e7e 0x1d120dec1bd0dfa 0x1cdc25986ad11ea))) (q (q (w 0x1d7c3b2868f111a 0x6dc28381bd0e06 0x1bfa0dbc01306a2 0x76c2554185830a) (w 0x14e404c83eb02ba 0xe3c48384810a7e 0x126c19b84c906b2 0x9b60c580d104c7)) (q (w 0x204439a87e914c5 0x1a044b0850900ea 0xa1e28387390d3e 0xc4c112826b03a9) (w 0x16942f280750b1a 0x1a0c4bd86a10a22 0xd6414384b30e8e 0xcdc26484dd0a2e)))) (q (q (q (w 0x9b40eac18b01a2 0x72c0c580d106de 0x1ee4369426d89ba 0x16342f2825f0616) (w 0x1c1433d85a5094e 0x6f40db84c904da 0x4c04b81cb030a 0x9b618589d4837b)) (q (w 0x1a242d284a70bca 0x72c0db81bd0ec2 0x1ab20dec013012e 0x72c347828791ea) (w 0x11441aa88968627 0x1d1425987370d5a 0x1db43af87650626 0x25c0db81bd0e06))) (q (q (w 0x206c2e440978026 0x3c2d28155124a 0x6163b3875b030a 0xcc418a82050da5) (w 0x98a0dbc31b02aa 0x13c426e80d106de 0x6dc0ea84c90316 0x62c15684f104be)) (q (w 0xb7c00e81850992 0x25c16182e905ca 0x99438040d18026 0x172410285070a12) (w 0x15ac35b85a5062a 0xbbc16f80d10e0a 0x25c16182e9003a 0x208c3ae40d18026))))) (q (q (q (q (w 0x25cc42f85e107a6 0x1cfc03a838f0936 0x141c39884b30d4e 0x169442985c908a2) (w 0xb940c280d10ec2 0xb0c174801d05be 0x27fa068c013012e 0x61618283090632)) (q (w 0x12cc39b80cd0d59 0x61407c89a10e8a 0x97c0db868f094e 0x1d940c582ad0562) (w 0x344381875f0eaa 0xba417282df003a 0x7600980970586 0x19cc34d849d01c9))) (q (q (w 0x9a413681d6812f 0x12cc065801081a3 0x19f434d870b029a 0x6de0a68a7c8197) (w 0xcc412b8251001d 0x1aa4086881f0616 0x1043458a6502aa 0x25ba020c7130dfe)) (q (w 0xb9435787fb0fee 0x3441f482c305d2 0x87a0dec01304d2 0x19f41a783d302aa) (w 0x1d447a83d1079a 0x6f434d8013071e 0x126c4338698837b 0x1040de86f1071e)))) (q (q (q (w 0x10d2020c01d099e 0xd3c01680231512 0x14144a281490586 0x3340c088f713ee) (w 0x12cc00886a90fa2 0xb638986ff0e82 0x6f635787fb0b91 0x12cc19881550d05)) (q (w 0x3343c38011046e 0x141c0de807501fe 0xb9418589f712de 0xbdc17e82c305d2) (w 0x4c0ec826901a2 0x83412b879281a3 0x55453288650666 0xba45428718837b))) (q (q (w 0x12cc00881bd0586 0xb4068870b0196 0x4c267801d0082 0xf3c1e9823c81a3) (w 0x25142af834f0046 0x89411b81810a0a 0x76403a84b30442 0x34437886990dee)) (q (w 0x742678013005a 0xfcc354402d8082 0x3c4fa87668083 0xc2c18b8319031e) (w 0x8840e8831481a3 0xcc4197823705be 0x5240aa804083ab 0x344354807503aa))))))) (q (q (q (q (q (q (w 0xc6c34540418936 0x1d447b81d5029a 0x1ccc3548159019a 0x1bfc02087410966) (w 0xc54272851a8083 0xcbc17282df12de 0x1d446240d18662 0xe3c00980d1122a)) (q (w 0x74016804102b2 0x342020c013099e 0x1a0eac31b02aa 0x14044a284e50392) (w 0x75e11b82230302 0xb9435f8a851275 0x75c19983f10586 0x1d1a0ebc319062e))) (q (q (w 0x25ec52f818f13ea 0x1d40eb84b30e7a 0xc2c18b8319122a 0x5640ea801301a2) (w 0x74267802d0082 0x60c0398224805b 0x21f42ac85f5153e 0x5fc31c863b11ae)) (q (w 0x13ac1c785670a7e 0x1b4439387530e06 0x4c3b2871703b2 0xc8c17280068083) (w 0xcc41998839128a 0x53411b81810d1e 0x23dc3c382250292 0x4435680cd00ea)))) (q (q (q (w 0x133c02087450966 0x7643aa8703003a 0x4c01687650e2e 0x1a3c14387648083) (w 0x1ab2068c4cf03aa 0x1d142598737031a 0x1a3c381801301a2 0xb402084cf03aa)) (q (w 0x1d40db401d803a 0xb638986a90d16 0x1a0c03a814d1409 0x1a32020c70b0d42) (w 0x25c03a88f510be 0x5340344097871e 0x3340a6814080d3 0x60e201844881a3))) (q (q (w 0x1c0d3418d819e 0x16d436941b791aa 0x94c451825904a6 0x75e12e83f083ab) (w 0x80640382010f25 0x87e14982a10b35 0xc2c10f8201001d 0x1a4441787468403)) (q (w 0x16d2110c7190ece 0x26f449f8a9b09d2 0x8862e48220844b 0x168c00288991362) (w 0x4c49f8a9b0f32 0x33c3cc423d8586 0x241a131c59d0892 0x112c131826587ca))))) (q (q (q (q (w 0x168c25f8041005a 0x12d44bd82c30442 0x1abc07f87e48443 0xb454887190d22) (w 0x13dc11084b30022 0x257c1e98507047a 0x8543eb85810afe 0x5ec12983310646)) (q (w 0xb0c17282df044a 0x7400981d70c2a 0x20ac31b422182b2 0x3c00680070016) (w 0x83411b87db0c92 0x884174832f07e2 0x2041e0423d94ca 0x2e42194081810a))) (q (q (w 0x122c242808101de 0x112c1f28547096a 0x1ecc2ec859d0022 0xc942d98293053e) (w 0x15a43ed801d047a 0xba419783f1041a 0x26f410040818442 0xb7c11240858646)) (q (w 0xc8c172822481df 0x80653283310666 0x299419782570109 0x122409c40858402) (w 0x121409a423d825e 0x2b414088f9091a 0xc9c107823d015e 0x80404282e5044a)))) (q (q (q (w 0x23ca056c4b514ca 0x32c0ec82fb1462 0x2be2638013005a 0x134c43440cb9536) (w 0xd9403d85030012 0x22c047801f034e 0xd0c1a3853307c6 0x11d4065878b0832)) (q (w 0xc2c1928213096a 0x32e19883331072 0xc2c19280af043d 0x2bc077832e815f) (w 0x2b432480cb04a2 0x7400984b508ea 0x892056c2210102 0x80404282e504a2))) (q (q (w 0x25c020408594ca 0x2b42598085005a 0x88400e80130102 0xc5c0ea402d82b2) (w 0x2802040c83902fa 0xccc17280858b6a 0x2040eb825d119a 0xb400e8159124a)) (q (w 0x25e18b86588103 0x20a2056c82b0ea1 0x2be3438751094e 0xc64172800f010a) (w 0xcc4199830b0636 0xc22065c09707e2 0x27fc2da85a1091a 0x25c25a8257137a)))))) (q (q (q (q (q (w 0xcbc18c87db0196 0x72452f40ef85d2 0xc6407784b30f3a 0xba43ed8351065e) (w 0x212077c0cb012e 0x8dc12b800f015a 0x20407780cb012e 0x32c128801d005a)) (q (w 0x564040802d003a 0xb618c83f6803b 0x1852040c00d14e9 0x32e16a80ad82b2) (w 0x7641b440ef803a 0x29940de800f03ab 0xcbc106830b0c92 0xb540ac8333046e))) (q (q (w 0x75e51686a8837b 0x7540ecc0750d35 0xa640c081d70446 0x83411b81bd064a) (w 0x56419783330616 0x6f600e82d50026 0xc6404080af001d 0x192404b832f0616)) (q (w 0x2be16a81cb02b2 0x2ba0eac4a71105 0x7600e81bd01de 0x1a42057c4e71531) (w 0x1a3436d88c708a2 0x23bc27389fe81df 0x1aba0dec9bd1532 0x179c2bc86db0b6e)))) (q (q (q (w 0x1a7435587f512ca 0x12e41ca41d78d26 0x20840a6868d01de 0xa1418581d700ea) (w 0x1aac47980d081df 0x3bc1ec87010d1a 0x129c0a6888281a3 0x4453280d081df)) (q (w 0x88632481bc81a3 0xcbc106801d01a2 0x2b40098333046e 0xe24405854c81a3) (w 0x284c17d848103a2 0x19f4034869a8447 0x1bc435c87070e1a 0x29944bd80410446))) (q (q (w 0x884259832f0616 0xcbc106801d01a2 0x56405680130666 0x29ac325881680d3) (w 0xb9417483230402 0x346198830b05be 0x1abc35684a7031d 0x1d41e6418f8ce6)) (q (w 0xf4c1c484d1031e 0x81c3f0852d0fae 0x3443f5856301ee 0xc2c46682e505d2) (w 0x4c0ac825d0662 0xf8a068c01d00d2 0x22c04383ad006a 0x122c1a188f8806b))))) (q (q (q (q (w 0x140c1ce83e309aa 0xa04047813b075a 0x14013801f0052 0x2a6401a804f00f6) (w 0x6f410a82130fc2 0xb9400e81590662 0x1a417480d105be 0x12cc4708010803f)) (q (w 0x187c31b86330712 0x3400581b70aa2 0x15427389ff000e 0x34400f8251137a) (w 0x1a417482e505be 0x123c0c2401f803a 0x27fc2da8a5f0aa2 0xcc446689bd0636))) (q (q (w 0x9743248097124a 0x554198403582b2 0x22dc52f40698636 0x22dc4ff408f937a) (w 0x72068c9bd0c66 0x1a1a01ac01f006a 0x23bc4ff875101de 0xc5c18c8915137a)) (q (w 0x740e589d501df 0x3ba09dc035003e 0x114402240ef8636 0x12cc4ff86bf0ea2) (w 0x244c06888ef00ea 0xba429a893b137a 0x8dc128804585be 0x4ec07787df00d2)))) (q (q (q (w 0x74009801f006a 0x1140ac892e830b 0x3bc4de88ef03e6 0xbc4498404585be) (w 0x14e0f48053031f 0x253c029848f031d 0x4ec0778185008a 0xd400f8013003a)) (q (w 0xd60ac8648803f 0x2bc2da401f803e 0x32c00f4045937a 0x1a7c1ec81d680a7) (w 0x7c16a8a2d0d56 0xa640c082370026 0x7c0de828514ca 0x834029830b003a))) (q (q (w 0x26dc149804480a7 0xb5400e820d00a6 0x7c16a88a1003e 0x14e52c8708808b) (w 0x7c16a804513a9 0x152c17f88bc808b 0x139427384b311a6 0x2044de808f068a)) (q (w 0x185a047c3170632 0x1ef40c087cf145a 0x2752057c2bb11b6 0x7402281cb011e) (w 0x7601a801f05aa 0x7e18287bd0245 0x29b2022c3b1065d 0x1a3438a808f81fa))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c047868281df 0x3f62a08892811f 0x94412b82cd1275 0x4ee0ab8331065e) (w 0x3400580070d85 0x53c12889f8830b 0x1ef44c782bc831f 0x6de19689d9060a)) (q (w 0x6f60a7814d0ca1 0x6f432981510ce5 0x75e3a88a94837b 0x8063288a7f0cb9) (w 0x2ba109c05310fd 0x8dc4ec82bd135e 0x55c1fb40af865a 0x61639e81848443))) (q (q (w 0x244a111c45f0e31 0x8844fc42258442 0x4ec22f89f8847b 0x4ee16b82cd0442) (w 0x98e10d801d1156 0x11d4136c97b0981 0x88e111865c850f 0x104c0e9891d0bcd)) (q (w 0xf6419c838f09c2 0xe940dc82fb06e2 0x284c18884c301ca 0x86c00e89670446) (w 0xa1c072c47512f6 0x98e16b826303a7 0x1afa143c2210309 0x88614384b30442)))) (q (q (q (w 0x8841128a2f0479 0x7416682630443 0x12cc4b4423d8436 0x84c34f428784e2) (w 0x293a020c0410966 0x1304109c97b0966 0x1fd45178650853f 0xbde10d801d094e)) (q (w 0x8f4189c29f0982 0x86c00e8263050e 0x894339423d85ae 0xcc40c7865302a2) (w 0x74166823d0292 0x8f626b82258436 0x802131c4a70d19 0x86c00e8201945e))) (q (q (w 0x1aac3fa888286cb 0xda41b2804086d3 0x60451683688083 0x23a404082970576) (w 0x130422580e50baa 0x26d412880410936 0xcb40a48237047a 0x2772020c225065e)) (q (w 0x10602080e585a6 0x131405783d90ea1 0x2ba112c32d04ba 0x89422582870baa) (w 0x2be020821b003a 0x6dc112c8830ea1 0x11d40ab825d0936 0xcb41978041015e))))) (q (q (q (q (w 0x6de12e81d6815f 0x88610d801d0441 0x84a0dbc251036d 0xa1c260822105ee) (w 0xb5c166821b003a 0x26440254221815e 0x82c10b8a83100a 0x23342c08a5f0bde)) (q (w 0x1dcc0db83d31292 0x4ec24d88830986 0x7411084751156 0xb5c16680410436) (w 0x28bc35f4041815e 0x61448989f90966 0x2be2c586ae8097 0x244a020c0e50081))) (q (q (w 0xb34169818f04a2 0x1040a4832f0662 0xe7a020c21b003a 0x2842b6849300aa) (w 0x268c1a384150012 0x10fc23884b501ba 0x175c27c8a570a46 0xaf445e88db11d2)) (q (w 0x5e414982a10532 0x74100829e80ab 0x75433640e58436 0x84c441413b8ca2) (w 0x4ee09d84530e6a 0x130c10984a7150d 0x4ec2b7858107a6 0x86c00e84b300ea)))) (q (q (q (w 0x29ca047c0e5011e 0x23c072c3690fea 0x10410a820d0646 0xda444180ee811f) (w 0x126c26183d30b02 0xc8c1068215011e 0x743ed80550102 0xc4a02ac0410436)) (q (w 0x74c10d801d050e 0x3be0208321011f 0x1e4c03a87850095 0x23a0dbc9130097) (w 0x15407781b70646 0x156020821b003a 0x1a1c45284a71159 0xc6c18c808113f2))) (q (q (w 0x86c00e8055062e 0x12c1d840558082 0x23c10d801d0646 0x26e446786348097) (w 0xc644fc89bd1276 0xb0c16682d70096 0x10410d801d00aa 0xc8c0a789f88097)) (q (w 0x12c0de83210762 0x12e020821b003a 0x261a02ac2590c79 0xcca047c25702ae) (w 0x6de12b80ef82ae 0x27b20e9c04b05a6 0x5d40df81c912ba 0x15413141d585a6)))))) (q (q (q (q (q (w 0x130426283d907a6 0x4ea02ac04b03a6 0x12cc02a843b0a52 0x74c169821b003a) (w 0x220c3a140558096 0x5dc02a897b00c6 0x12c0b981d305a6 0xafc05c88f680ab)) (q (w 0x130422581c3038a 0x5d4192891505a6 0x74c24d804102e6 0xc4a02ac04b00aa) (w 0x29e44b3413b83a6 0x86c00e813b050e 0x5cc0ba8325122a 0x74c02a80410096))) (q (q (w 0x130c1ec87728083 0x6dc0de40558982 0x12c16980410277 0x1e8a020c21b003a) (w 0x114c334404b85a6 0x4d421080b483a7 0x14744a4412f825e 0x80645285b4826b)) (q (w 0x8862bc85b70aed 0x61211ec8c70d55 0x255a131c3230642 0x55c2b8429782ae) (w 0x9b60ab826c8533 0x4da14fc84b03ad 0x83e191832d041e 0x11fa17bc97b00a9)))) (q (q (q (w 0xed42564313821a 0xd960ab8678864b 0x1da21b4c0530281 0x294540436f90a6) (w 0xc1a052c2d70fb6 0x9bc4d943738bd6 0xe5648187508727 0x26b21b7c36f0ed5)) (q (w 0x1c4e043cf85a6 0x6fc19643e38016 0x1c2a1f3c2bb117a 0xb4c1d843e992d6) (w 0x1aaa1f5c78d12ae 0x14844a043f39106 0x104e0b9825907ef 0x189a052c3cf0149))) (q (q (w 0x1c2a1e7c00d02c6 0x1a0a20ac67d0202 0x210a20cc8770eea 0x1402210c1e70232) (w 0x564442446d8392 0x1216343864688f7 0xcae18d81550655 0x122633684530e69)) (q (w 0x122e32e84530e11 0x123e32884530d01 0x2892255c3230f95 0xa9451344d7842e) (w 0x13863a4892089bb 0x26ba07ec52501f9 0x5d44fa44f78146 0x145e46687d68a23))))) (q (q (q (q (w 0xbd2291c27f109d 0x5ec1ef42f582f6 0x14b63ed899287bf 0xaaa265c7db0995) (w 0x9541ef42ab919a 0x18e0bb806284ab 0x7da1efc20b13fd 0xd543534541840a)) (q (w 0x153606088768a8f 0x156618c83170c69 0x804003800b079d 0x1f6c2de831703aa) (w 0x15d20eac20d05ae 0x9e40b343cf8aaa 0x1041cb80128abf 0x15a60d088d48acf))) (q (q (w 0x13822b8c4510e11 0x214c47d43cf879e 0x7bc47744e18b9a 0x16463f785168aeb) (w 0x282a1b7c4e106dd 0x12c009824d1072 0xc841e7800e8097 0xcbc11b8245047e)) (q (w 0xc8c3d843cf8666 0x170616a839a89c3 0x23622e6c0410025 0x79411845e18b4a) (w 0x17d611f832c8bd7 0x20bc35046158646 0x187e34d86a90ce6 0x1b2a31bc24b045d)))) (q (q (q (w 0xb541994639859a 0x1afc228893a8c8f 0x1dac22887348c93 0x15c62b887188cb3) (w 0x220a33cc2450665 0x280c35046b7893a 0x21dc34446b99426 0x89c18146898d4e)) (q (w 0x7844ff46c38576 0x1b6e4df86c28d97 0x35a37ec1930099 0x92c52540d784fa) (w 0x1d760b288ee8e13 0x25c23b0c49b1051 0x9e4184476d87b2 0x241c354478183de))) (q (q (w 0x1bf612486fc8f0f 0x9243c9c193045d 0x1b1e2b186c68f47 0x1ec62958037070d) (w 0x29e05380a90b41 0x269c3e5c9a10d51 0x211c25647cf8d42 0x8d40e386ca8fa3)) (q (w 0x1ebc00546cb8466 0x100c2d047af921a 0x19da3efc27d0faf 0x160233bc8eb09ca) (w 0x137414645458a8a 0x1824154890e851b 0x5bc3ae42a9908e 0x1d441a644dd82d2))))))) (q (q (q (q (q (q (w 0x1f864ba832e8ebb 0x1f9637d80bf0ccd 0x15123c3c7870d41 0x298a2a2c4ab04ba) (w 0x1aa437f875b00ea 0x1fae19081888fd3 0x14f44d082f31051 0x282435542f38aaa)) (q (w 0x1eac47f47ef8e86 0x1fde271889a8f57 0x1ff61a083430959 0x191426883bb0fa1) (w 0x14a42b189128c8b 0x219a3e8c5830b02 0x204645d8785078a 0xed43674817892a))) (q (q (w 0x206e03a80128d9f 0xf543e7810f0c45 0x22ac261840b08b6 0x161c24a86a30f0e) (w 0xec44ab48218d5e 0x208e0a484af0826 0x1e1c42383e50c11 0x1254410882309a6)) (q (w 0x21b447883249043 0x266c1f685f6864b 0x12b4367882384a6 0x208419284d3108e) (w 0x255a410c4270d4a 0x52424a87ab0616 0x205e410810d102e 0x179c34c81871489)))) (q (q (q (w 0x5542a983eb099a 0x194c41685ff0b5a 0xf5425887b70c42 0x130c22b845f07a6) (w 0x1a8c29a856f1156 0x1a9c35286930d3a 0x20b21f5c6af02d6 0x255a2d6c3b50776)) (q (w 0x229c2bf46218292 0x179c12c85531043 0x524310830b0762 0x12bc2c3849507d6) (w 0xec640b86450ffa 0x107c2ec836507d9 0xec441186cf095a 0x21ec3e143b1895e))) (q (q (w 0x12c256812d108e 0x4c12686c70d9e 0xa5a1f5c4af0082 0x125408687ab0616) (w 0x20e21d8c3b1095e 0x17dc4de47c384ba 0x152412c82530652 0x227a2fbc3bb0d9e)) (q (w 0x151240bc0050146 0x13041e9896902aa 0x188425784950986 0x1516257841304c6) (w 0x134c42385ad0959 0x151639e87fd0a8a 0x55c2c283f10dc5 0xef41dd83b504ba))))) (q (q (q (q (w 0x134c42384ad0b0b 0x12bc2a283250c43 0x1e643c645458e7a 0x105c20f859d102e) (w 0x12bc1f585ad095a 0x1514322873d0ffa 0x24e22a2c2ef0762 0xf541eb82030aa6)) (q (w 0x1c7426184c107a6 0x2a342ec46e38e76 0x53c33182e90b0a 0x1a842a285bd0dc6) (w 0x12bc2c384950762 0x151629483568763 0x23a42ec88170f31 0x1b8e20b841f0b3a))) (q (q (w 0x1eaa179c38f05e5 0x1fba081c3110206 0x1d40ef479985e6 0x25430582fd028e) (w 0xc3c31184b10136 0xb2422b83910716 0x5ac08688670626 0x1d8c3b386a9118e)) (q (w 0x109c53d87990e96 0x26e1d884950b0e 0x231c4a685bf124d 0x1d0c3a3874107b2) (w 0xec424a809b028f 0xcc4125801c8137 0x53c185866d03bf 0x1aac40882c90292)))) (q (q (q (w 0x71c07389bc8627 0x55c198832f05e2 0xc2c1f28389121e 0x12543d5847f0902) (w 0xd642f940e7895e 0x238c26384b10162 0x5ac28482a908ae 0x1a7434986a50ef2)) (q (w 0x43408786a30d4e 0xc4c07384950222 0x26c32287fd092a 0x77c33840b18762) (w 0x1abc164814f0616 0x2c43b588830292 0x1722058c3b1092a 0x10a434b85e50516))) (q (q (w 0x17fc26684f10362 0x5ac2bc84570f6e 0x238c1ec87791116 0x1c7429a8587092a) (w 0x1cfc28486c10e76 0xec43a1809b0c8a 0x20ca04dc0b10e8e 0xbcc35440b18baa)) (q (w 0x2fc3ba40e78d56 0x4460a78882821f 0xb8454d83651379 0x28ac17788e90bb2) (w 0x77e4d0800e8363 0x16cc073810d06ca 0x28ac25786450362 0x6c604d83b1092a)))))) (q (q (q (q (q (w 0xa2e1738835130d 0x4c11b8a090fd1 0x77c19184e10662 0x14bc07381c3021a) (w 0xcc2073c1570516 0xa2c535832305e2 0xeec1d780e702ae 0x2c4371834d0b66)) (q (w 0x12540d884af0ffa 0x26c2ea83b105de 0xb84174818e81cf 0x524198832f0d42) (w 0x125451582631106 0x39c3a184af0136 0x44433141b18762 0xa2c297842f0387))) (q (q (w 0x1ff40d886a102ae 0x26c0738743095e 0x130204dc3b1092a 0xf643a140e7829e) (w 0x19b40a786aa8363 0x16140efc4c1118e 0xb9433c42f188d6 0x299427089bd05e7)) (q (w 0x182400e831382aa 0x1ff421c84af08e6 0x12b4178809b0836 0x106c2258495095e) (w 0x22b4335409b8136 0x1302178c9070ece 0x110427f438b92d2 0xe4627184e50faa)))) (q (q (q (w 0xa021d8c3d90d55 0x52451a44cd902e 0x70e00e81c28a6b 0x9963ea82650e99) (w 0x6ae440827b0355 0x253448385a30f91 0x4040a545bf871e 0x1d8c47a86aa8297)) (q (w 0x1aac3ca87008bff 0xd2443646798cda 0x1ff420d8473095a 0x9d40f085b488e7) (w 0x4b44bc83070d47 0x5cc1fb412d8256 0xd4e2d7835287ef 0x23da192c5d50649))) (q (q (w 0x1a8c18246c1817e 0x68c30846a3860e 0x1b5e3c486d68c23 0x3660d280d9107d) (w 0x11ac25683b508e5 0x1c4a0d2c3250836 0x11ce24a8325920e 0x29bc20983650109)) (q (w 0x106c2ce84d311e2 0x12b420b841f108e 0x1d3612688cd0d9e 0x188c26385570a71) (w 0x1b3c2568409108e 0x26840b5809904ba 0x161c24a842710aa 0x26c389838f0e1a))))) (q (q (q (q (w 0x2120b5c09b0e32 0x1f9a204c6d304ea 0x12ac00d812b0a1a 0x741c8840904a6) (w 0x24e200dc31b0826 0x211c25683b50776 0x5ac00d83b589a6 0x18820b5c4af0e9a)) (q (w 0x12bc0b581a5834a 0x4b6096833082d7 0xc6c209801b049a 0x5ac385873d076a) (w 0x12bc0d284af0136 0x5a608a81688037 0x14120b5c1971089 0xc0a0d2c3630346))) (q (q (w 0x4563c4811502ca 0x5a21a9c5af06a6 0x44433541698232 0xed64d087cb0ec6) (w 0x2a08ac1190229 0x45436b41198842 0x1aac360866c8843 0x16fc38a450d8e02)) (q (w 0x99400545578e26 0x1b5c18387f103ce 0xcc419781c7022a 0xec0ee42658636) (w 0x18ec201860b0d76 0x7f44238609034a 0x218429e84c702fe 0x1c541c785551052)))) (q (q (q (w 0x13ac2c384950e26 0x734196403b8436 0x140c299824503bb 0xc6c1a983630346) (w 0x55c132403b8076 0x6c3fe803b0aae 0x7f625784950136 0xcbc0e387e70811)) (q (w 0x1f9c40a42658662 0x994095830703ee 0xc06c801d0722 0xec2ab831b03fa) (w 0x12bc04d84950ffa 0x6c24a81470036 0x20a41858a668077 0x4c0ec885e81b3))) (q (q (w 0x1c4c38a838f01b2 0x4ac27087e081b3 0x271c1a983910d46 0x55c09741f78636) (w 0x1ac4182804704ea 0xc6c08a8421060e 0x1504183404786a2 0x55c19883b501f2)) (q (w 0xc6c24a80470006 0x3640fb804786a2 0x44435040d9892a 0x1c2c3a183510cc6) (w 0x26c24a803b01b2 0xcaa01dc01b095e 0x52417840d985ca 0x9d446f80d9025e)))))))) (q (q (q (q (q (q (q (w 0x11fc07c83050d46 0x202437f41158636 0x74448380750eb6 0x4c23f80f9060e) (w 0xc6c08a81ab0f0e 0x11cc2568349077a 0xf94257809b092a 0x134c42386090806)) (q (w 0x6c24a81470076 0x1c4c24a85be822b 0x7b40b2412f8e2a 0x6ae03a8796828f) (w 0xd4c4e388cb0259 0x12b41a480470636 0x12bc04d812f0ef6 0xec26988470036))) (q (q (w 0x142c1014047822a 0x1cec38e88c7124e 0x12b41d183d90aaa 0x16f44238587092a) (w 0x1cfc00d87430e82 0xec2698115008e 0x167453784cc8037 0x105c20f841b07d6)) (q (w 0x1b3c25687fd0c8a 0x8ea01dc01b049a 0x15e40c385fd0aba 0x115c22d88e30ae6) (w 0x1c1c38686f1118e 0x1c5428483d90436 0x35c0cf84a2808f 0x92c43c83b70586)))) (q (q (q (w 0xc4c32e85730aa6 0xf642638509008e 0x1ff432282a90e22 0x12bc24a803b0e2a) (w 0x26c38c870f0036 0x11e3cb865c8077 0x4c34d81d9003a 0xec00980410de2)) (q (w 0xebc3e0403b8136 0xc6c49a40d78776 0x167413a827f11be 0x12b43fb8417083e) (w 0x6c25781ef01ae 0x55c41e41158076 0x2552097c275025b 0x20f419780f9053a))) (q (q (w 0xc6c24a8979060a 0x12bc00e831b025e 0x12b201dc1150076 0x28e2097c3490696) (w 0xea0c3c417083e 0x2c201dc1150b9a 0x1ff42568463083e 0x118c3714115825e)) (q (w 0x19143fe803b095a 0x10ba0cfc12f0036 0x53c145865d0a5e 0x231c441844b0292) (w 0x1a6c0cf85850e2a 0xec257809b092a 0x67e00d86450ffa 0x17dc12c81891379))))) (q (q (q (q (w 0xebc36785490aca 0x4ac25541898776 0x11bc52a412b929e 0x12b420b841f108e) (w 0x96453541898312 0x10e415583bb08de 0x4ac0c484630c56 0xa2a097c31b025e)) (q (w 0x16cc4ce89bd12f2 0x15940ef844b0162 0x4541dd83af0a92 0x12540cf8351025e) (w 0x19143fe803b095e 0xb0c08b403b8036 0x96406c832d0cc6 0x167412f82750b6a))) (q (q (w 0x4ac2568417083e 0xc6c37b873d0b5a 0x220a058c6450ffa 0x1d0c0e1831b0a6a) (w 0x12bc24a86a10162 0xec04d870b0036 0x44409787428163 0x2c41a886a10cc6)) (q (w 0x1c2c00d84af092a 0x1b82058c09b0076 0x61c25680d70082 0x6c01d870b0162) (w 0x1343c4401b8136 0x295c28e89f08077 0x26fc4a982bc8137 0x256c15f40b18bc6)))) (q (q (q (w 0x4a058c0b10326 0x14a41e140d78462 0x14a417383ef01b3 0xa3434c411582ea) (w 0xc64140412b941e 0x4be19682930402 0x2ca0c3c25305e9 0x2ce212859f013a)) (q (w 0x62638588370cf9 0x24420cfc0270359 0x8c20e1c2e705c2 0x28520ecc22f0dce) (w 0x12c20efc1410eea 0x133a0fbc45908ba 0x1844117894503ca 0x82404441fd8482))) (q (q (w 0xf5424c84c28477 0xa2e08e89d684cb 0xa36001800901b9 0xaa620680990fe5) (w 0xaae359821110c5 0x12fa178c563133d 0xb7c31a432b88a2 0x24028435185ca)) (q (w 0xd4e03b89a480a3 0x242a1d1c27913c5 0xc521d7c00b000e 0x77c38543b592a6) (w 0xeb447343b78832 0x90c49b43ad8a92 0x234c1bb84fe8777 0x40e24f810286ef)))))) (q (q (q (q (q (w 0x16721dec90d0465 0x27121e1c2a10526 0x1b6c19643eb85a6 0x5f418b89c307d6) (w 0xfbe18d8a6687d7 0x102615f85190bb5 0x93449a89850665 0xcc046440d83de)) (q (w 0x190c4d5408d80f2 0xb940a88660882f 0x53434041518d02 0x198214cc2990d3e) (w 0xc5c19782df120a 0x54220cc2990292 0x95c19883330636 0xa6401684190d7e))) (q (q (w 0x14842c141518292 0x1aac35b86a08533 0x8fc49a44198ce6 0x1afa20dc1e10632) (w 0x224a20fc3170632 0xc0a210c5250856 0x15542638275081e 0x443bd84d10e66)) (q (w 0x13b2207c011062e 0x134421086bf042a 0xb9c52d85d68843 0xc6435f85250616) (w 0x103c00884210e66 0x108417389dc8843 0x1e5c10e82b0884b 0xba4330812b0d3e)))) (q (q (q (w 0x20ac11b832d0586 0x108439986df0dea 0x27942e8812e843b 0xc44b78303100a) (w 0x4410e84d103d2 0x1afc21085bd0ade 0x24f2097c40f084a 0x4bc35189fd03c2)) (q (w 0x103c21084250d7e 0x1a02097c0110e5e 0x5640ab8271110e 0x8dc09781510662) (w 0x1ccc0088a4d14a2 0x103e00e8660843b 0x1344403825f022e 0x2a42468406822f))) (q (q (w 0x87c18285a11186 0x134408b80a984ea 0x87409786f50d3e 0xb2c20741178022) (w 0x4bc39c86f5022e 0x8541088988822f 0x65c23687fe825f 0x7bc3e2812f0d7e)) (q (w 0x87426880a9022e 0x15d400841178022 0x4ac157412f8ade 0xcb416182e5043b) (w 0x97c0088a510dea 0x168c400421f947e 0x87c403859b138e 0x5cc09787330aaa))))) (q (q (q (q (w 0x8ba097c0110152 0x28fc0cfc231033e 0x2a409786bf03c2 0xc0a054c1170022) (w 0x440f78275062e 0x45c05484d3147e 0x1cac24f88fe825f 0xc2c29b80f9023e)) (q (w 0x1a0208fc1ef126a 0x165429b811f0f42 0x13c428487390c9a 0x60426387310ade) (w 0x70426981ef045e 0x4bc0cf822f032a 0x4405484d303de 0x107c19740a9822e))) (q (q (w 0xf6a08bc33304ae 0xdc422c806f139a 0x221c0a281410986 0x19840958681094e) (w 0x4408b815902ae 0x54438d86bd0e5a 0xb2037c69f0dbe 0xb7c530411782b2)) (q (w 0x5444ed869e823f 0x47c08b8010825f 0x1be36f812f00de 0x28d208bc4f90bb5) (w 0x6560958a5102b2 0x1bc37a80110562 0x29441cb421f8e66 0x1bc10f82c30e66)))) (q (q (q (w 0x2a4037421f8022 0x23bc4f784d48153 0x272c20d81ef083e 0x15bc10f81ef0152) (w 0x18da054c01100de 0x604008806f03de 0x6540a0421f8152 0x1ccc008806f02a2)) (q (w 0x65607c869f043e 0xcb4161811f0439 0x1cbc37a86a3048a 0xc1c0f0830504be) (w 0x876008806f032a 0x1afc28087f10375 0x6ee18381e1138e 0xf9423b84930e55))) (q (q (w 0x1ce42878803092a 0x13241c487310376 0x133c2aa853b0a7a 0x97c0e8821d0e6e) (w 0x1bc0ca8305060e 0x1ccc05481810022 0x2944399406f843e 0x1be008806f043e)) (q (w 0x2a62bf8a3b1281 0x20a0cac11d0925 0x129c3958681023a 0x4426184950936) (w 0x1ce2041c3d302a2 0xcb416182e11492 0x20020ddc6bf083e 0x73439c832d12c2))))))) (q (q (q (w 0x15ec28381bb0a52 0x97439a41bb8aa6 0x82c18a421d80de 0x16040dd8179042a) (w 0x1bc39a821d0b06 0x14f2041c0110106 0x9c444341bb871e 0x1a04199815102b2)) (q (w 0xc6c12c8529039a 0x440378735083e 0xbb442687f0843f 0xcb434f81590256) (w 0x87c00881510662 0x13c20eec21f03ba 0x862172c031098e 0x7a42b182f50772))) (q (q (w 0x16cc2d886bf069a 0x4404182e50e5e 0x149c294821f0a0e 0x1f1c37a818b0e6a) (w 0x22ca172c06f03ba 0x166c12f82ad0586 0x443bd86bf0dea 0x1bc39a85290106)) (w 0x5eb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053941280395296874),(8,117660227911766),(9,1425454),(11,133606435250206),(13,133605495619799),(14,1425561),(15,8043627195683594010770),(18,101167351849095),(22,12550774944),(24,9187577560622870315190),(26,1384601),(27,116561924137097),(29,73449143430113391803678854),(32,1499183),(34,828754701151608862),(35,6862873374452841963534),(37,1085468127054266414),(38,96768768655499),(40,96768768565387),(41,7896044218846057586715),(42,1117024659184517152),(49,1121528810715840681),(52,102816149643417),(55,117659958911062),(64,8412544060560386654376),(65,133055269748822),(66,9150679560625795203240),(70,7674638264415596781703),(71,16711491741),(73,117570471175457090184601610),(75,102816485212313),(77,9187568552323835166900),(79,8892398125847945208020),(82,75264561580636308132782254),(83,133605830647955),(84,72846414752945833545949354),(86,16174743705),(87,1116942737514676249),(88,68915671624572380950904982),(89,40546383056589018126502645403584004248),(101,16174735513),(104,8670951598329846628490),(107,96768432914478),(108,136905372663977),(114,1062946279551926302),(115,50583440711705),(117,8670987639222433071242),(119,12349472925),(123,132506923434157),(126,1121523315976626345),(129,133596770164765),(135,3357573164031870754841),(136,62128581238809),(137,1683603422718953213516427619811334),(138,136905439977641),(139,9187519005030346064039),(140,8412557569709195894923),(141,78617229123606),(143,963872036626833494),(144,14026506272),(149,117659959230487),(150,9150431837357522264216),(151,963870386016665647),(154,136905372786896),(157,101166412398625),(158,1121528813870317752),(163,842269349062525062),(165,409857804741091353),(168,14362001441),(177,91819019944070),(178,94018043199622),(179,98416089710726),(180,1022419930287661190),(181,1121523314097250473),(182,92918531571846),(183,95117554827398),(184,99515601338502),(191,194621209362531),(193,8966090515553142882451),(194,981883686357368922),(195,1121528812595183789),(196,65893320060386139829428238),(198,8966090515553142907027),(199,6641625096038660710431),(200,10847144907794660253702),(202,8117553796212875288733),(207,8486322025807343861928),(210,1040455773166362759),(211,819750800968704134),(212,1035927981531660455),(213,30239724134425),(214,1035927981128999046),(216,131956025802833),(218,391843406298734606),(219,12349415581),(220,7785373756),(221,59380809293866),(222,10470228001),(225,9187505471139035340972),(229,102816686514329),(233,1035911484024758359),(234,1121500223614935217),(235,1080962878159519856),(236,8597218666330316988586),(238,9150634516933074354262),(239,6862891406991749799958),(250,837765199746654346),(251,15052993573043099418649),(252,1053944578930204810),(253,136901815623840),(254,8929264580848835207334),(255,297140974714950986839901093940),(256,6789212565475876470904),(257,2434171435411844410366175868420162),(263,8117396149881932038292),(265,10469744726),(270,117659959435350),(271,1049456373606563926),(272,299615644760879468440541593634),(273,1116994972370542650),(274,131956764016672),(276,100067437764751),(284,117570471193471488694116358),(285,7674638263316823261320),(286,131947570069534),(298,136905372631213),(305,981888633891168346),(306,6107537440),(307,950361788171845811),(310,119857572675616),(312,136353804386393),(313,846779546430816403),(315,117657945710681),(320,837769598330101906),(321,1089971177462849682),(323,136349643128921),(324,6241755206),(325,68916852234211894783967389),(326,117657945956491),(327,1121529913046393045),(331,16174776477),(332,1085494517749383337),(335,8855247897882786488352),(337,83571004612638),(340,16617236416925606785221221818539524102),(341,1121528813870252205),(356,1094424741257109535),(359,68915671624570731414888598),(364,15369650290),(370,71032989048968200292319279),(373,119856968712225),(376,9187564045425672847533),(377,96218610139289),(378,616567892636316538803816415270),(379,9150666044327744176160),(380,132506453704913),(393,124806315090073),(394,8929070911221921120426),(402,8633913946610403524666),(405,66526628208720),(410,100617059377312),(415,819754099772031030),(424,1089972826193207410),(425,102816082665611),(427,1121523865061089449),(429,14462706768234112671750),(432,136345414778905),(434,1417373),(436,64684394240786903817510934),(439,74962330121229046781771832),(441,6936818038306752430111),(442,819746951604134034),(443,1044962122311319761),(444,1053925882802675799),(446,1089954680358510679),(453,9150566928847762833440),(454,66528171884635),(456,133606166798551),(457,1053945129424298158),(458,131956763983904),(459,12617973935),(460,56630755123222),(461,12349464736),(465,842274297670353043),(466,50032946708506),(470,1062978719844090065),(471,8412526041763293757582),(472,16106790942),(474,8929070911222122463402),(475,8043618171432110120982),(477,1085470876840091821),(478,1026919682832384142),(481,133604757184693),(487,579425458409375846861707878513),(494,62129655570505),(495,1067478468093370536),(497,1026919682631073959),(499,8486349051803691532462),(500,981886983817895994),(501,842274297670443183),(502,136901614207006),(503,12550791325),(504,136901010129049),(505,131947569610782),(506,12470404365078758055954),(507,1085496168560328873),(508,12470512453668838203410),(512,1099011914909573335),(516,75264192524140601371189414),(518,8892389114797312303264),(521,132506856513705),(522,8043618171433854951451),(523,68915745429563624255651993),(524,1080983767805591582),(525,12550791341),(532,299616854756740847033538379810),(535,136904768684185),(536,101712946683992),(541,1044952773643403353),(546,128104850071694),(554,1121528814071316649),(560,7584178280),(561,1121521666105204940),(563,1121523315976626377),(564,1026940026482163865),(567,1121529911972421813),(573,12349415577),(574,414381199000559645),(577,58829979664410),(578,810742502202245148),(579,70730536080009972552138919),(580,1080981568514555993),(581,963872585039945786),(583,963856092365529116),(584,136904567341208),(596,284756435575738605669514952710),(600,15052993570294320398402),(613,75264561576132708304052391),(617,15705358563),(618,16242229475),(619,16108069005),(621,132506654941360),(622,1080993112984207494),(623,1099011912359174291),(624,96218878574749),(635,103366643605651),(646,8855256894083166494752),(647,544998784414605404),(648,136905439895721),(651,9150670557827942449320),(653,1026919682966642856),(655,409860004838113311),(657,9003105611335123452051),(662,75264561576132708304060583),(663,1080992019110232232),(664,1117020816129196200),(666,12617900065),(674,1121528812863414441),(675,126449676247070),(678,3209999198797743497241),(679,43985163116575),(684,1089975026223218802),(685,1080992019110232231),(687,842273747645841542),(691,12617973943),(692,74962256293718160435437736),(693,101716369547318),(694,131957301805228),(696,1117010367815032890),(709,66526560649241),(712,74962293200719305290121384),(723,136354072559709),(724,72846414752945833545949355),(725,11745411214),(730,1026919683100868776),(731,299615645683329272013247643682),(732,75263602219316446341030067),(733,136355885252788),(736,100617059303577),(742,1499310),(746,16711983320),(750,123615100291544634567647238),(752,544998784011919410),(756,14351864145614343323654),(757,1058442681200779406),(758,14499438098204019736582),(759,130304678666394),(760,14942159955973048975366),(761,15089733908562725388294),(762,103366442475693),(764,132506722107567),(765,75264229273503114548084790),(767,1080992560946307101),(768,846779546028261515),(769,132506990543023),(770,123615616849935886723506194),(772,1117026313418997970),(774,133605831155925),(775,5839020054),(776,127005405601927),(777,102816283861146),(778,101166815223965),(779,80273610948638),(780,891353100192596835057327996998),(781,132502896590990),(782,14942313105852063088706),(783,8634058113479887675422),(786,833266548055834670),(787,136901480038566),(788,8633913992245169733770),(790,391830761847857166),(791,1044962122311000233),(793,1058470171877130378),(794,1089970077414260850),(796,100617461956765),(798,1121528812326486185),(799,100059182276633),(803,100617126412441),(804,9150548929847785488473),(805,9150675030637351862389),(807,1094503917571121322),(811,684627416971264024),(812,1117024663345430617),(827,74962293200719307437867208),(828,8855256894083166371854),(836,8486204891527316242454),(842,50031738896413),(843,279807395206457740615961870370),(860,119857236893723),(863,963869287847886934),(864,247723820176367641),(865,56826413432934087280435375),(867,9150670557278186627245),(869,68915671633582329186009230),(873,8633923006042299809964),(884,8966198612941531087050),(885,8855495625550381531290),(887,8929066404872709161106),(894,1085468127255666827),(900,127005942538415),(942,1080980472493310064),(944,62129588363324),(950,62129588363334),(951,7583907910),(952,8929066404873044705419),(953,1117024659184681049),(955,1094503917638443206),(956,66528037625944),(957,1121529913046163637),(958,584376615431939793531317059724),(959,1058448728514674830),(960,8670811988390866796691),(961,75263602106724806187786394),(962,409860003831472142),(963,1053962165746810910),(964,1094477525801844870),(965,136355885252793),(966,16174743709),(967,544997684231733304),(968,8892375605098747134086),(969,824255500577489065),(971,30238650343438),(973,1044962122311065775),(974,1121523864993988761),(975,544994935586914384),(977,1085468127255675049),(978,837770697841574044),(979,539769061058762446553242501160),(980,116004383023126),(982,819735405792378934),(983,8412526041763025109131),(984,596752388752168830615831494825),(985,1121530462063755417),(986,9187573042176412975271),(987,14315123807345938333762),(988,102816686686381),(989,16309330098),(990,103366643826827),(991,1058448728581857446),(993,16174719136),(995,9187528005075795230806),(997,1053892896446726170),(998,1040432130981970062),(999,128657490427930),(1000,75264524660114467851730974),(1001,134702188167317),(1002,16309330130),(1003,1094498968694833299),(1004,102816619602090),(1005,16711983288),(1006,132505715417264),(1007,1094498968694874259),(1009,131957301846188),(1010,1031424380426772503),(1011,1116994424628682904),(1013,136901345673373),(1014,8929287095548503801968),(1016,102816753819802),(1017,2028448957264014187361744988487686),(1018,10469744670),(1020,66528238567449),(1021,136347294523422),(1023,1040428282691272873),(1027,1117026313418735794),(1028,463901001343385614),(1029,15905554492),(1030,66528238559257),(1031,119857237360700),(1033,129207784136843),(1034,102816686645402),(1035,69521204589670402100715667),(1036,129207784038539),(1037,11677196303),(1038,103915594293390),(1039,517946946456313882),(1040,1085497264380911776),(1042,522479686430359597),(1043,8966176093294126874824),(1051,409845160357371918),(1052,12148146336),(1053,1085495064887263292),(1054,9150431837357522288792),(1056,128106460790951),(1057,102815948423322),(1060,136905573990569),(1061,7584047136),(1064,14160715850),(1065,66528171720760),(1066,6107578442),(1067,103366375415984),(1068,851278747542053002),(1069,828762948562706598),(1070,132506990739625),(1071,7583907854),(1073,1121528813870252208),(1075,414381198463688735),(1076,8966135548799832473746),(1077,481935743770681373),(1079,58830449500202),(1080,69823878608786598065922194),(1081,68915708518061078327165096),(1082,134702725259445),(1084,544997684231471129),(1086,6107512858),(1087,25840670990362),(1088,1099011914909311159),(1089,7584055328),(1092,73450914529229594131062918),(1093,7584186472),(1095,7785513051),(1096,16442556507),(1098,788210208669253766),(1099,396364600662482975),(1100,8523413684433464967302),(1102,391843406298734618),(1106,15369437304),(1108,8120770592),(1109,6107627552),(1111,517946396499173414),(1112,1753179),(1114,16442556508),(1116,824254950418858126),(1117,6107562016),(1119,1049464069583937707),(1120,15772459226),(1121,133605831123122),(1123,7584055384),(1124,1121528813870399654),(1126,16175112368),(1128,614091105974070521880817033383),(1130,9150666051479267508390),(1133,101167352135815),(1134,788223952833077386),(1135,8412526043962652614802),(1138,391843957598208031),(1139,1062978719844090060),(1140,136905573990583),(1141,1085496168627699916),(1142,129207784546474),(1143,1080993118353195178),(1147,25840670990358),(1148,9150679551831715512498),(1150,56630687957006),(1152,10805280856),(1153,7584022560),(1156,396364601467789343),(1160,8412526042313250930856),(1161,98967590600734),(1162,12685107230),(1163,544999332492271641),(1164,136901815623856),(1167,63779258589244),(1169,5903503101271355359312),(1170,132503701921952),(1172,62129588363278),(1173,50033282244637),(1174,103366375219353),(1177,127558852821031),(1178,846779546095444138),(1179,846779546095444141),(1181,1116991675178483832),(1182,788225053955416210),(1183,1117026313418776754),(1184,1085496168627437740),(1185,102816283992218),(1186,1040455773099180166),(1187,66528171884636),(1189,544999334170198057),(1190,63779258589276),(1192,1094503917638443174),(1195,16174776480),(1196,95659659354134),(1201,842269349196808334),(1206,5368971293),(1207,8560329705972183711912),(1213,14631010397),(1214,132502896590987),(1215,102816149790859),(1216,833262699832221838),(1217,8670987648018593210506),(1219,136901010202784),(1220,1058449279075877039),(1221,6899893028269067485214),(1222,1085496717980590253),(1223,981870491076845706),(1226,130303873360038),(1227,579425760714622238660811366566),(1228,1053944579802652841),(1229,132503232192542),(1231,1121528814205984944),(1234,102816082665614),(1235,14630494238),(1237,8412566580757278351528),(1243,968375087236792473),(1245,136355684065397),(1246,124806650757288),(1249,102816686661805),(1252,544999334170386488),(1254,123615100178952994481725446),(1255,1012654900665982928595003260938),(1256,102816686538782),(1257,133606165790750),(1260,1026923531660058801),(1263,96218878656654),(1264,842270998598623371),(1266,1080993118353236138),(1267,132502896558222),(1268,1040432681274720431),(1269,69823878640316744065187990),(1273,1121529363692978356),(1275,517946396499173398),(1276,810742502202212376),(1277,824254950418882710),(1279,1026919682631098536),(1281,981870484633411611),(1282,8043483010116975058958),(1283,8486484121854260568154),(1286,69519950035413760782459014),(1287,963870386016215063),(1288,8928908745346887942176),(1289,85768014356507),(1291,963872585039691799),(1292,1035926881885814886),(1294,40686628233247),(1295,837755296490463263),(1296,391843957598109727),(1297,47834124779545),(1300,968367938397724810),(1305,837769598330101899),(1306,12617900192),(1307,56826413437437686773571754),(1310,94015492808778),(1312,1837523629790265410),(1313,1085494518957334697),(1315,123617129618052973334986786),(1317,1040432681274704047),(1321,66526628192288),(1326,1035927981732978822),(1327,68916815340722098231640220),(1329,463901001410535438),(1330,12147990681),(1331,12617900189),(1332,136905506881717),(1336,96768768688143),(1339,7181393946),(1342,265729972281516046),(1349,119859250946183),(1351,127008761127081),(1355,128657491050589),(1358,9003105606937009897652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd429482550d7d 0x1dec17a85b100de 0x1bd40c582e509a6 0x1cd428e80110106) (w 0xb9603781dd0f8e 0x262435f84d30ef5 0x147417280130776 0x1bc39a81dd0a52)) (q (w 0x87410f80110106 0x87e056812a83bb 0x1bd415682b30586 0x1a7a172c06f0e6a) (w 0xa9e0a882a711ee 0x87e037821f0e69 0x4bc08f81591249 0xb9415382b1043e))) (q (q (w 0x1bd40c5806f0e6a 0xffc0ca411f8022 0x14e439586810712 0x130c24a849b094e) (w 0xddc41384c70e66 0x154c1e984db05f2 0x47c398857f0b06 0x1cd4041872f02a2)) (q (w 0x8740ee801100de 0x2a62d480a88107 0x160c397807f0819 0x77405481ef0462) (w 0x1b7c0378735043a 0x2442008c0110106 0x1fca037c31f063a 0x219c04a840b007e)))) (q (q (q (w 0x50c00a83a508fa 0x13041b880ff0282 0x113c25840158986 0x71c28d403f889a) (w 0x256198832f0107 0x1862054c4d10c65 0x92c42b411f8992 0x65613482fc825f)) (q (w 0xb5c0fd81d50665 0x7764d5887283ab 0x28da0fdc2cd07d5 0x270c11f81e10632) (w 0x10dc20583f8843b 0xdfc044421f886a 0x217a01bc34d006e 0x6fc3bf42a780ea))) (q (q (w 0x16e2172c1ef0462 0x27cc29783430706 0x16d217ac26f04f6 0x9bc3d1822f0486) (w 0xdde3f183ac8487 0x19a21bfc5ff0e85 0xcca1c1c6a7029e 0x1aaa1d2c14913b2)) (q (w 0xbfc19643b988c2 0x1f6c2e688df045a 0xadc15c855f004a 0x90a012c27904de) (w 0x26c052424383da 0x1f6c121827b04de 0x26e15c8025056e 0x1f34116824705e9))))) (q (q (q (q (w 0x940f682b70572 0x4c01280770136 0x8b60a4832e814b 0xc00e84b301b9) (w 0x23dc4d383f281bb 0x1f6c05c80dd074a 0x9404d80a50436 0x130a012c279056e)) (q (w 0x204c375409b92f6 0x14a44f940a583e6 0x27ac26540dd85b6 0x16d416d80dd057e) (w 0x376012826f04f6 0x90e3ed82dd0921 0x26aa13cc21d0b99 0x173412687a3119a))) (q (q (w 0x178400742dd85fe 0x8042b488ef0e92 0x97c2da8635137a 0x80412287928403) (w 0xb742e6826f04f6 0x80613c856705fe 0x24ec32587f913f1 0x80416182d505a6)) (q (w 0x80613c826f04f6 0x16f416b88a501b9 0x20206ec2790402 0x5c20fdc1fb0326) (w 0xc5c1c981f309ee 0x22940fd80810fb2 0xda0f9c2d70b7a 0xa341a080650236)))) (q (q (q (w 0x16c418d891508e2 0xd5c2eb83e7087e 0x7140cd81bf13e6 0x7540a481f302ea) (w 0x7415e80b911b6 0x16f445287b903f6 0xde16b80dd0c4e 0xaec3dc81fb0b99)) (q (w 0x25343a8406581ba 0x1e041138591001e 0x220432580a10746 0x5dc0be84e909c6) (w 0xc2412580508237 0x129c08d816303da 0xaf415d831b0d0e 0x1b944f487b911b6))) (q (q (w 0x1b0c19640518082 0x19402086e500a2 0x2332028c03701ba 0x1e3c3a84065849a) (w 0x18943cd874900ca 0x1d64333804108be 0xdc271817b09ca 0xde02882d50586)) (q (w 0x7744ff83270605 0x173416982cd043a 0xde06e8051006e 0x216a00dc4b30035) (w 0x146122819305a6 0x37648883270101 0x12cc39c854d0ce1 0x46e3a386af029a)))))) (q (q (q (q (q (w 0x46c0eac1590c8d 0x138449d411b8496 0x7760ab8639066a 0x1aba08dc11b0d22) (w 0x1b543948757002a 0xdc38c86910936 0x7cc0a686ae83e7 0x1c6408d81dd0d22)) (q (w 0x5242e0411b806e 0x53c48941dd837a 0x37446083ce83e7 0x7cc4fc892d05aa) (w 0xcd431c84e108ea 0x26f40eb85690292 0x77431c84e10096 0x3760098149066a))) (q (q (w 0x18e4270804b053d 0x7ce06e8013066a 0x244403288c70ea1 0x7ee4fc845f0496) (w 0xb5404080650449 0x7ee028849b03f6 0xb344db8293072d 0x194210ec8b10403)) (q (w 0x92c41c8157002a 0x197c32a86530cca 0x87408d84c108be 0x4c08d80dd03f6) (w 0x25ec0ab81f2802b 0x4c08d8475002a 0x46c06e88aa802b 0x8042b841f38026)))) (q (q (q (w 0x7ec00a81f30446 0xdc009811b01ba 0x8fc0ea8222802b 0x5424d84c1006e) (w 0x756009811b01ba 0xad40f284d3127d 0x5e41de82310342 0x19aa0f9c23f02f6)) (q (w 0x1dcc24d866f0a1e 0x7cc468836f08be 0x82c0f282c305aa 0xef4118832d0342) (w 0x5ec0bc811b103a 0x1e141d841fb847e 0xcb2100c0670986 0x1604329821505aa))) (q (q (w 0x130c22f83d30f0a 0x8fc08d82010982 0x25ea0fdc1fb00ce 0x75423a81fb06ca) (w 0x4c08d80dd002a 0x81c480833081bb 0x68416a822f050e 0x1e3a0eac23f1496)) (q (w 0xb0c16a8743050e 0x8fc4ca885b0a2e 0x24fc3a241fb8e7e 0x1b1c2a984d3128e) (w 0xa1c3c7874311a2 0x5ec16182d5056a 0x8060ea873f047e 0x207435080671409))))) (q (q (q (q (w 0x80430a832d03ba 0x14438581d503f6 0x13840ee41d5847e 0x32c32c41dd8292) (w 0x130c26083d9050e 0x46c0ea84b303ba 0xd1c1cf40cb806e 0x1674050878b0926)) (q (w 0x7f4202827d0582 0x5bc1b2897b0966 0x216c026849500f2 0xef411f822f03ca) (w 0x2860bc817b0342 0xec20eac3d90911 0x130c0fdc3d30b02 0x19c10a823f14fa))) (q (q (w 0x285a0fec4a7103a 0x51438584b302b2 0xccc0fe869b106e 0x7f640e8067047e) (w 0x14c06081590ca1 0x50c0a28a050966 0xccc0fe867d0ce6 0x185440e8067047e)) (q (w 0xb5c48c81dd00a7 0xcb20fec23f006e 0x14e0ee823f00a6 0x129c3fa862d0ca1) (w 0xb540ee83650426 0x37401b80cb00a6 0xdba0eec1fd0436 0x8c40f9820b11a2)))) (q (q (q (w 0xa1c0ee8067077a 0x28402982c305aa 0x7f408d80dd0196 0x5ec0bc821b006e) (w 0xa4c0974053847e 0x1c42050c2cd057a 0xe62065c0370d12 0xda434f412f88a2)) (q (w 0x46c0a4812f03bb 0xcb419080cb006e 0x52405080b90496 0xe640ee412f859a) (w 0x32c09788e90896 0x52405080b9006e 0x92c19682a10642 0xa1c2604037859a))) (q (q (w 0x35410988e901ba 0xa8401b8427087e 0x86c125832d0642 0x1c240a480a1059a) (w 0xde166839b059a 0x14c16b82430101 0x1de450c40a1806e 0x28408d85690c92)) (q (w 0x86c02581d7137a 0x12e0298037066a 0x16f416b88a50101 0x12c2598185002a) (w 0xdc029821b066a 0x22940288080802b 0x612025c5bd05ae 0x12cc02580dd00a2))))))) (q (q (q (q (q (q (w 0x12e01b80530436 0x20604083291221 0x192404080650729 0x52401b805300a2) (w 0x28200ac04b002a 0x56025801500a2 0x1a3201bc1490f85 0x2694009404b86fe)) (q (w 0xcb2028c06700ea 0x8c44d581e10386 0x1962aa888e80a7 0x146a012c025057d) (w 0x9415d4081848e 0x2860cc82db004b 0x18a065c4e707bd 0x2ac40b406385ce))) (q (q (w 0x3561a187b08157 0x18a06ec33b0551 0xf8406a406382e6 0x29940aa809481ab) (w 0x1d42f580128237 0x2074198412f80ce 0x23040054199847e 0x40c339400b81a2)) (q (w 0x5600a85cc81a3 0x40e262896d091d 0x6220e1c49b0cc5 0x77620c8189940a) (w 0x1a820f9c1bd0311 0x16c405941fd9156 0x1f440c384d307f6 0x3644cd88631226)))) (q (q (q (w 0x220c26186ab07a6 0x6c057849d14d2 0x12cc3508673037a 0x6f4455844b0ca6) (w 0x1302059c4b30d42 0x206417240d9837a 0x290c00541879306 0x13843454201931a)) (q (w 0xfda109c149029a 0x2944c1421b8492 0x88e2b688e6843b 0x89640c89e50461) (w 0xeb42c088bf0af9 0x153a113c8ed0ac2 0x6fc1a7829907a6 0x2c29089510eee))) (q (q (w 0x239c10085630026 0x5e00b83470966 0x294100c0150501 0x1ba41ce80090487) (w 0xd1c25988c3002e 0x82c1218632802f 0xd1c25988e70ada 0xd0c46180170156)) (q (w 0xa422442438c1a 0x8cc42d8165056e 0x9243d181930dfa 0x2ac1fd80410026) (w 0x18341a188c3002e 0x239c12185630016 0x1a82020c4b3068e 0x1bda057c653015e))))) (q (q (q (q (w 0x223c137c663017e 0xcc40a480af11ee 0x4c00e855304b2 0x239c2b1800b030e) (w 0xd9c06d844884f3 0x9e417f86330006 0x1044348187003a 0x2ac12185630016)) (q (w 0xd0c25988e7002e 0xa3c461860d068e 0x5e1fd85990b46 0x198c3a3880d0ded) (w 0x1b2c07940418936 0x11240118029005e 0x297449a402381a6 0x203a014c1ed0c02))) (q (q (w 0xa4121c30b0636 0x2ac00e802302ce 0x1042f240238966 0xf4c33b40298616) (w 0x20f20b3c4c300aa 0xa402081670292 0xd1c1a588690046 0x166421185a3051e)) (q (w 0x2ac259801707f6 0x5430683431186 0x81c176832c8047 0xef4118819703f2) (w 0x7cc0594167802a 0x266419941f38966 0x7cc1b28157010a 0xd2c125816700ce)))) (q (q (q (w 0x2a3c09d805482cf 0xc2c2f242798826 0x94c146c32d04fb 0x21417681a711aa) (w 0xd2c020816704f2 0x5c2cc85a3051e 0x2400280230966 0x59e1fd801510d2)) (q (w 0x740ac827d1469 0x9e60aa84e084a7 0x7413c897b04a5 0x2140fc87fe84a7) (w 0x59c00e824b04a6 0x12cc00a88690012 0x16642d1828f0696 0x59e011801707f6))) (q (q (w 0x65c11489a50109 0xc2c114c601126a 0x1e240f6827b0372 0x7b413d822884a7) (w 0x25ec10d811883db 0xc2c48f85e50e86 0x1e24129874103da 0x168c147834b034a)) (q (w 0x12cc00b83fb0b32 0x7b646181670046 0x1a84331814f0715 0x6f418d883c8437) (w 0x9ec01442298292 0x79e0f383728053 0xd8c282802b0891 0x69c0df83f68057)))))) (q (q (q (q (q (w 0x8a401481e684a7 0x464059808504f6 0x15412985010a42 0x104114802b0f12) (w 0x9ec0f6801d0026 0x168c00b802302ce 0x1834461828f0b32 0x5e259834b07f6)) (q (w 0x4644bd897d00a9 0x141444c819710e2 0x12cc30487890882 0x8a413f8391002e) (w 0x72401d402384f6 0x19b2014c1970c5e 0xae331866b0eda 0xee2cc85cf0891))) (q (q (w 0x6f4025897b1105 0x106c4b740418a3a 0xd3408c88890082 0x3f423385b50f12) (w 0xe4400b84b30046 0xd4c3c4402384f6 0x8c1c885b5003a 0x8e011801d0052)) (q (w 0x3e402e831f026d 0x14441b81430cf6 0x12cc0a781ab0dee 0x50a014c27b0036) (w 0x4dc09c80f90292 0x1942020c31f00ba 0x1d402081bd106e 0x2d400d80290cc6)))) (q (q (q (w 0x6742da827f002e 0x4c1b185050722 0x12cc01181a5003a 0x38c07081fc8053) (w 0x194c34c82ad0566 0x7428281810052 0x9ec01181a506c6 0x274a011c4b304be)) (q (w 0x120a014c6a10906 0x1d0a020c94301f2 0x106283804108c2 0x1043a08a9708fd) (w 0x12cc1f2894301f2 0x168422084ff0a3a 0x204c0f480a88083 0xf8c4a185bb0082))) (q (q (w 0x110427f8505038a 0x12cc01185a10b36 0x24f2011c391002e 0x2a2c092889903c6) (w 0x13e02789de8083 0x2264027807700ad 0x7141f1800300b6 0x6f2027c50509fe)) (q (w 0x50c02bc1490262 0xa6014807500c2 0xc9202dc26f0289 0x16a02ec10d0936) (w 0x1d402e8663029e 0x1761dc89d280b7 0x147402e805b0051 0x13c0b740298a0e))))) (q (q (q (q (w 0xaf402081a510e2 0xd34221859b0ba2 0x7141f1801708ce 0x1104282839109fe) (w 0x12cc01185a10806 0x4c05a8028809f 0x1041f2804f003a 0x110c2cd85d1057a)) (q (w 0xf8c00b8467069a 0x14141c884ff038a 0x8c2d084030882 0xcb2014c4b30036) (w 0x13e1028041840e 0x166c2e880290c9e 0xf8c00b8467069a 0x14141c884ff038a))) (q (q (w 0xa640385a10882 0x8c01484030401 0x174422382be80b7 0x176a02ec5010a0a) (w 0x13fa042c43d09f6 0xad4042803b8076 0x16ec2cc805d0572 0x16c2cc8029002e)) (q (w 0x21603381f280bb 0x862070c81d0646 0x19f203ec22b00fa 0x38e385871310d6) (w 0x2cc0718a0305f9 0x744104813712f6 0x12cc00d807d0462 0x8c409b808480fb)))) (q (q (q (w 0xcc403e80cb042e 0x69c00d823f01c2 0x794054407d885e 0x12cc0d384fb00fa) (w 0x81c04a407d887a 0x9041e0822f00fe 0x6c4ca862900c2 0x18625983a10722)) (q (w 0x187c0de807503b9 0x74009820f0966 0x2a2030c01b00c2 0x14742e88061009e) (w 0xd3401d807d0a02 0x182407e84670b6a 0x24053809d0146 0x166402e8869000a))) (q (q (w 0x8c014825f00b6 0x8e00b84b30722 0x239c10a82110659 0xa60b9852f0682) (w 0x2c0e4897b0519 0x8c01885d10052 0x5244c3403b8966 0x13c4418678809f)) (q (w 0x17c26b88e680b7 0x9ba02ec0670112 0x1864d381450936 0xec027805d00b6) (w 0xddc00581cf0392 0x8c259801d0052 0x19b2014c0310ba2 0x1c043a18715021e)))))))) (q (q (q (q (q (q (q (w 0x220c02dc6ab0077 0x67a02ec4b300c2 0x13c030c00b03ca 0x1fe04089e480fb) (w 0x874460805d00fa 0x22fc4f2405d8966 0x1f4c3eb80b68103 0x28a407980f502a6)) (q (w 0xc4011801700ba 0x1114477804d00ce 0x1840b981c5039e 0x173c2e880290102) (w 0xc425988c10046 0xefc1d985488053 0x20604189e480bb 0x2304040898100c1))) (q (q (w 0x12cc460807e8103 0xec41ec803a80ff 0x1e74225807d098a 0x1f6259821d0bb6) (w 0x20e20180ab0b41 0xd04041807909b9 0x1f42e980810446 0x1840b988ef03e2)) (q (w 0xc401184b300fe 0x1f651981f48063 0x4dc4bd80570981 0x9fc17f8301016a) (w 0x112c21c85a100fa 0x88c02e82e70bb6 0x6c259817311de 0x1f6018801d002e)))) (q (q (q (w 0x4dc02d82a70165 0x1454580b500ae 0x7400b801b0966 0xe404440578026) (w 0xe241a0805700f6 0x82c07583ad11ce 0x81410381eb0412 0x12cc005801d03d2)) (q (w 0x524153803a8073 0x2d409b83310166 0x204c1c48049042a 0x152c4f28009014a) (w 0x2c01c86330aa2 0xc400e801300fa 0x12cc00b801b0052 0x17409b82f68053))) (q (q (w 0xc0405a82230452 0x18cc42c801d03d2 0x2a7420180a5043a 0xa440385bb0c12) (w 0x5400b801b0966 0xc611286328053 0x2a744fd800b03ca 0x22e201dc01d043a)) (q (w 0x7c4005816500f2 0x87454e803103ca 0x166420184b30886 0x152018c0290b46) (w 0xc0409b897b037a 0x6c25981f510b2 0x29400a8a9c8093 0x212402e804900af))))) (q (q (q (q (w 0x166c477800b0446 0x110c01d80b50872 0x166420180170966 0xee01485a30062) (w 0xa601485a300ad 0xa431980150071 0x12cc018803b02e6 0x59405085ba8053)) (q (w 0x352018c7df1102 0x5c1a6846306be 0x89c47385630016 0xe625980291182) (w 0x1eb430b81ab0cad 0x100c13f85a08077 0xd7c21c80d48093 0xec01c834d0c12))) (q (q (w 0x18cc0fa80310092 0x239c2b1800b002e 0x7425988c1044e 0x352018c0290026) (w 0xd5a01cc4390882 0x14ac01c860908c6 0x158c0058017069a 0x12cc460822711ce)) (q (w 0xe41a6403b8052 0x239c2b1800b002e 0xa425988c1044e 0x11240e387908073) (w 0xe430484630bb6 0xd34295803b01b6 0x7401880030012 0x158c0058023002e)))) (q (q (q (w 0xa4460822711ce 0xbe431e40318966 0x92400b8a9d0b76 0x158c0058031030e) (w 0xa4460822711ce 0x1f7c46e40398966 0x64c11986fd0f46 0x2c01882490072)) (q (w 0x230411388e70ac6 0x1df2005c0290966 0xd9404d4029870e 0xa41e980870292) (w 0x9040cf820b0412 0x5ec0b984b30036 0xe0411d819e8053 0x21a421c80290ab6))) (q (q (w 0xc1d089a5000a 0x84013802f0966 0x540b981a9035a 0x90400b80230016) (w 0x5cc01180150352 0x269454e85bb04aa 0x5c0d481ad004e 0xe0b980150046)) (q (w 0xba411f8041045d 0xef440d4005803a 0x1405981f300ce 0x2a742dd800302f6) (w 0xe1b28017002a 0x8605a809d0fad 0x25ec12a88830095 0x205410482ed026e)))))) (q (q (q (q (q (w 0x6c0a488430632 0x5cc00a84b30016 0x8600b80210006 0x5ec42183190129) (w 0xa010c0030042 0x1440a14029805a 0x3e401481490f9e 0xc259800b0042)) (q (w 0x784120819e8043 0x5cc0018021003a 0x5b2001c0150046 0x91c119804d00f2) (w 0x16d42d04021803a 0xe3c42a83e50faa 0x2c010800f030a 0x8602480030966))) (q (q (w 0xf9403387d5075d 0x23dc42a81450026 0x27e405f838f029e 0xcfc00781851226) (w 0x195c3cb87ac8053 0x1344c5806700f2 0x1822017c2470466 0x217c1f2866d08aa)) (q (w 0x198c335838f10aa 0xf441ac80008063 0x76c3c381270132 0x269c05987cf071e) (w 0x1e5c34e86a10d52 0x202411b815d0062 0x44a000c4b314c6 0x1cc0368787024e)))) (q (q (q (w 0x1a4c4d380b30f9e 0x403a84b30d3a 0x19a41c186c08003 0x1152000c0010d4e) (w 0x1c04304803184b6 0xe3c42a885f07ca 0x1a6437b86ff00ea 0xbc00984b30002)) (q (w 0xa402482ef002e 0x2c00a80030042 0x1dca000c4b30046 0x112c44180350f6a) (w 0x6fc0e289410982 0xcb418d897b0382 0x1d72010c1bf0382 0x13941e983d911d6))) (q (q (w 0xf8c45d83450692 0x2742010c021030a 0xbe0a489130382 0x5240df81c10665) (w 0x121412580688073 0x53401c80290352 0x12cc0008021005e 0x540058023002e)) (q (w 0x1e7409d40018006 0x8602781c9038e 0x3c0c2806503ad 0x1e9c1ee873e8053) (w 0x247c385830f061a 0x126c25084a50aaa 0xbe0d78883152e 0x1d8c3a1810d14ed))))) (q (q (q (q (w 0x8401787150d56 0x21a2010c4b30052 0x3c006838f10a2 0x61454e84e90062) (w 0x168c2dd80210062 0x540018001153a 0x8c00b84b30016 0x26f412089368003)) (q (w 0x21fc05740038002 0x361b280b28017 0x524016400f90fe 0x74009800f002f) (w 0x26f418380f90006 0x22ec14340038002 0xf4c114800f898a 0x9ba010c99f0b02))) (q (q (w 0x12cc47b850d1096 0x1a8443789d28047 0x8400b84b30046 0x146c269801d0026) (w 0x7440f481e10416 0x26f427184c70006 0x26f418c800104f6 0xc6418140038002)) (q (w 0x44de800303d2 0x174c21c859c802f 0x148c1b281228043 0x12cc3de841b1286) (w 0x13dc1ba40238632 0x482014c4490a06 0xd340b483c112f6 0x1744014835d06c6)))) (q (q (q (w 0x8401185930b62 0xc0c1d0820b0412 0x1ee418c801d0f7a 0x12cc4a184e30836) (w 0x134c00d89bd0006 0xc0a00dc001002e 0x8e0a48319012a 0x1674224841d0b75)) (q (w 0x263c117840309fa 0xc0c18f820d0246 0x425981e113c2 0x2c00940299286) (w 0x8c00d8029003a 0x12cc4a180f909c6 0x5c26989bd0006 0xeda001c0150002))) (q (q (w 0x58c20184490172 0xef43d7861109fa 0x17d403382ed0042 0x138c07080b303e6) (w 0x26f411f8003002a 0x2e259800109a6 0x11ac00282e9022d 0x5e0ac87a4800b)) (q (w 0x1ebc44a80e90305 0x44de84e30332 0x8603381888037 0x13f40d180170036) (w 0x426984b30006 0x6e0108232802f 0x8e21c846511f1 0x8fc00180170035))))))) (q (q (q (q (q (q (w 0x5e00089bd0966 0x1a8400dc0d10d35 0x2c0028023002e 0x134c00189bd0966) (w 0xc8c53340058002 0x1600089bd000a 0x14005c4d100c1 0x5400089bd047e)) (q (w 0x9bc47b40058966 0x1e1402386f0802f 0x1d400b80150053 0x4c259800d002a) (w 0x44de8005003a 0x6340b140058006 0x8bc013807709fa 0x74011881d033e))) (q (q (w 0xc3d2801505d2 0xd941288331040e 0x44de80050292 0x26f40028365037a) (w 0x24a435540058002 0x1a32006c6a113a6 0x53410986830ec2 0x19c27c857f001a)) (q (w 0x664005819f045e 0x81c10a81bd003a 0xd9412883310616 0x44de84b30292) (w 0x12cc010400d802a 0x112c07680d88043 0xef42fa84fd0892 0x134c0108199103a)))) (q (q (q (w 0x26f4271823f0016 0xa0405180010b2e 0x3400280150006 0x622005c4b312f6) (w 0x2c00980750966 0x19ca005c00d0006 0x2c350869b0d2a 0x1412f80030966)) (q (w 0xe00089bd06ca 0x198a002c6c10025 0x4c03a80050052 0x2e2a981fa800b) (w 0x362c081c90af9 0x1a6437b851f0de1 0x5ac21e85da8043 0x73441d40238a4a))) (q (q (w 0x52419883330616 0x96425980af134e 0x70a013c00300c6 0x9c25985e7029e) (w 0x7342c140278aa6 0x96400781b707a6 0x52401388208053 0xc03182590052)) (q (w 0x202c00640278616 0x6f44bd800f07a6 0x18c259830b004e 0xf4c007400d8006) (w 0xcb40a481cd0b06 0x18c12c800d0662 0x3600180350006 0x5cc2698487132d))))) (q (q (q (q (w 0x9e01a8002801f 0x12007c245001d 0x2ba002c4b3002a 0x840028419011e) (w 0x54013800d0966 0x4001800f0026 0x274c3b086aa800b 0x53c015400f8d42)) (q (w 0xc2c281834f001e 0x6dc19881c1039a 0x140a481bd04ae 0x134c0018027001a) (w 0x1b4a002c4b30002 0x8c2d185950486 0x5cc29282e70bae 0x4001800509a6))) (q (q (w 0xc6c096400f8966 0x34007822905ee 0x142598015004e 0x23c1b088c6800b) (w 0x1aac0598653134e 0xc013800d0966 0x86164865c801f 0x23c19882290616)) (q (w 0x5240de814f04ae 0x3c0018015004e 0x168c18581b88047 0x112c12b8849065a) (w 0x9c02a82e71156 0x126c0118003001a 0x9143da82328047 0x514009844b00ce)))) (q (q (q (w 0x9bc0b980171206 0xb9c331814f002a 0x1d1c1658878802f 0x1cfc3a18663002e) (w 0x12cc01180150dee 0x13440018027001a 0x60078001000a 0xbda001c24b1071)) (q (w 0xcbc0a4815704ba 0x16cc14e82a1065a 0xa8419784b302b2 0x1daa002c001053a) (w 0x36357825d0222 0xcc40ab814b0d21 0xc5c19083b6801f 0x53c05f800d001e))) (q (q (w 0x1d1c38285a70ce2 0x25ec10d400d8d5e 0x299c4ac400f8642 0x22ac00780e712f6) (w 0x3e0a780bf08be 0x19442ce83e51255 0x255c19681570522 0x8dc110401784ba)) (q (w 0xf64463883908ae 0x5c02a866d0292 0x126c32f8655050a 0xc2c18b8020802f) (w 0x340078663002e 0x196c0a7858a801f 0x3e006800f0dee 0x194c01b845f0479)))))) (q (q (q (q (q (w 0x3400789a7015e 0xcbc0a4826c801b 0xb8422584390786 0x4259800d14d2) (w 0x2b40d8400d800a 0x29944bd82df0986 0x7a007c4b30002 0x5e13a831709be)) (q (w 0x62409f83c510f9 0x3c00d84c3076e 0x4532801712f6 0x16002800d0966) (w 0x7400281490005 0x600a8001001a 0x3c2001c0150021 0x1052002c0f50536))) (q (q (w 0x1d406b400d9406 0x1114009400f80ce 0x5e0a288f700ce 0x7200dc9fb059d) (w 0x115c463401f833e 0x291c2e540218942 0x291a011c55d0852 0x8452085b7104a)) (q (w 0x144c16383d9118e 0x26f446440278b8e 0x21bc364402987c6 0xcc2015c15d02c2) (w 0x11ec2ac402f882e 0x5640168351065e 0xde18d82968063 0x1c0a01cc11d0c25)))) (q (q (q (w 0xee03a80150f2e 0x1ab401d801d0cdd 0xd44199403b8dda 0x125c1eb84b08083) (w 0x9940fb84c1098a 0x126125803a808f 0xc44025ca670d1d 0x1c5c01d82fb0616)) (q (w 0x12cc53b8744809b 0x19bc00d8702809f 0x13c39b80c1019a 0x7843b281410172) (w 0x1d540e8804d03de 0x2694058401b8076 0x3340a1870300ce 0xec3aa81410172))) (q (q (w 0x212c3b4404d8036 0x1d140a180670c36 0xec02687370966 0x92c007404d8036) (w 0xec25987450f0a 0x13602687170036 0x10b43028289007d 0x240c4418141018e)) (q (w 0x1d4c39386d107b2 0x50c033861a809f 0x13c3b440518076 0x6c026873700a2) (w 0x1a3c13c80408037 0x53c0a6866f0496 0x1fb2026c03b0292 0x54c020404f8aa6))))) (q (q (q (q (w 0x3fc01887168083 0x104347804d0036 0x4a402540318092 0x13400d830b0076) (w 0x220c02782028083 0x28441e9837107aa 0x1c9c02084c30982 0x124018804d0ea6)) (q (w 0x11641d581fe8083 0x28442f285e706e2 0x19bc39384c30982 0x5141e384348097) (w 0xdf4060804f898a 0x126c3a284b30e6e 0x12e337804d0096 0x10602082850062))) (q (q (w 0x7043cb80670779 0x1d5400a832d0e06 0xb1415740518076 0x2fc38b804b04c2) (w 0x1302025c0310cde 0x1d14259873706fa 0xc6c3478101094e 0x13400d830b0096)) (q (w 0x14401880150e06 0x18d402480310cde 0x1bc38b40318082 0x1d54080810d0d1e) (w 0x160c3b440418076 0x13cc1e983d90a0e 0x6843af835511fa 0x12cc39b80cd0e06)))) (q (q (q (w 0x6040a280410e8a 0x8341038067045e 0x13400d803b103a 0x19ba020c03102e6) (w 0x3fc34780c104f2 0x4343a284b30e6e 0xec01889370e2e 0x126026801b0082)) (q (w 0xd541e4817f0a7d 0x177431d8631043e 0x3c038876503a2 0x1b440248145025e) (w 0x12cc39b81050e4e 0x24dc38b810d0e8a 0x6c020803b0062 0xec0188241009a))) (q (q (w 0x554179401b8d5a 0xee2bd81d88063 0x10624b84990f6d 0x12e422b85b70f3d) (w 0x169442985c9097a 0xd943f589f88093 0x284c3e5404b811e 0x400d404d8d42)) (q (w 0x14612583f08003 0x12c0a783ed0089 0x5240de8365011e 0x12e15186ae808b) (w 0x6a02ac5b30035 0x161c14140578b3a 0x1762c384d480b7 0x1dc2030c5870ddd))))))))) (q (q (q (q (q (q (q (w 0x161c29640638b0e 0x1a6200801a80cb 0x1442036c5871375 0x11bc00d406f8b0e) (w 0x1d62c3811480e7 0xc5203cc5870769 0xf0c00d407b8b0e 0x6e3dd801a80fb)) (q (w 0x1fe0dd8a070a75 0x20633d814d0d31 0xd4016809714bd 0x1384179833e805b) (w 0x206040814914ca 0x97c02b4083803a 0x20c31f865a80af 0x1a940a686868107))) (q (q (w 0x21e1798912810b 0x58a02bc5a300ad 0x279c046808b00b2 0x27402d4059849e) (w 0x16e1828133052a 0xa2019c03301e9 0x754155813d05a2 0x163a014c44b07a6)) (q (w 0x97446640898bbe 0x23e086881e811b 0x5f400d826705b1 0xfbc00e86668037) (w 0x220c4898085029e 0x5f40bd81770936 0x5dc2598648810b 0x1cf4463817d02f6)))) (q (q (q (w 0x53c3524095810a 0x1f6a04cc667012f 0x8c2bb409b85d2 0x144c1988a41046e) (w 0x1a1c491831b0a2a 0x25425384b90976 0x52404c809b0eb2 0x1bec38f86c509b2)) (q (w 0x239435f4023802a 0x72c02d82c300d2 0x1bec27484e302aa 0xe412f811d002a) (w 0x5ec0bb831b1226 0xb2c452405b82fa 0x199c3f282af0586 0xe412f891300b6))) (q (q (w 0x220c24a84a70d0e 0x1bec042873d0046 0x5f40bd8177002a 0x25c48140238ea2) (w 0x112c04d86670ea2 0x9c42940398baa 0x1bec38f86c509b2 0x6c01c806d0eb2)) (q (w 0x9e3a880150046 0xb1c2e286971115 0x8437d871f0d8a 0x8c00d806d1296) (w 0x116c3a883d9002a 0x8601c8759004e 0x272445789330e91 0xe43ac806d0042))))) (q (q (q (q (w 0x1d44011870f0036 0x5437d84e509c6 0x3423f401b811a 0x9e4488402192f6) (w 0x6c23440238036 0x1e00d8006804f 0xa2a01cc01b1221 0x6c28d405b8036)) (q (w 0x14e00d805280d3 0x46a036c01b07c5 0x6c01740858036 0xb600d802c805f) (w 0x21a00dc01b0051 0xa60aa827914ca 0x21e19c83371439 0x29c41e8408d8d3a))) (q (q (w 0xce419b853f03a2 0x4a04ac24f067a 0x8a04ac095011a 0x8e126803114ca) (w 0x93417887e70c29 0x1ffc2a18a8e8063 0xc8401c852110ba 0x8c01882970f1a)) (q (w 0x25439182a5049a 0x256066860e8063 0x1c6c259892b0e39 0xcec018867f012a) (w 0xc450e86dc8063 0x1b72018c339066e 0xc434e4087810e 0xf2c1e985f88063)))) (q (q (q (w 0x13bc2838339066e 0x256390833d066e 0xcf427a40978062 0x25c36e818b066e) (w 0x1dba018c0310e42 0xc43928339066e 0x2543b787248063 0x1a740438339066e)) (q (w 0x19c4f38724810f 0xce419b83d10ede 0x1b7401886f30342 0x662018c087011a) (w 0x29f42b5815900ce 0x21fc36c81410256 0x1a64378867b01fe 0x50a043c4b3002a))) (q (q (w 0x273a046c06b0216 0x9ca04ac0310176 0x425a4097863a 0x66c20485028133) (w 0x1cc204dc52505b6 0x564028409d83a6 0x234049804080a3 0x131426083d70143)) (q (w 0x204c03140a38062 0xf5c1ad40a59306 0x3241e683d10bda 0x1e2053c031028a) (w 0x5400081cb010a 0xf1c26240018636 0xa242614079886a 0xfc0c883d506aa)))))) (q (q (q (q (q (w 0x1e42f885f30c0e 0x5040a2810900e2 0x28201fc03111ee 0xc42f940798062) (w 0x286018861c810b 0x12c2054c0310f6d 0xc42f440ab8062 0x2c60188604815f)) (q (w 0x2732059c0310bb9 0xc452040b58062 0x24e0188092816f 0x11a060c0310471) (w 0xc402040478062 0xc601880488083 0x1262e58057055d 0x10ca02bc0151079))) (q (q (w 0x30c48b82af0b12 0xea406e40cb8596 0x130401e801906d6 0x53c3cb889d1446) (w 0x2ba01ec0c30866 0x130a068c04100d6 0x9741d840d587aa 0x35e25989a70986)) (q (w 0x854026807b0d35 0xb841b2820b01ee 0xf4c0fd801507da 0x35c04c86a11176) (w 0x130a026c4b3134e 0xfca005c9470016 0x269c00586af009a 0x136259809901ae)))) (q (q (q (w 0x112c2a988b50bb1 0x13445d84c103f6 0x1a8404c800b0d5e 0x2e25989a701ae) (w 0x13605284f90f7d 0x1be406bc085008d 0x1b0405e80bb0d6a 0x21205dc08d11ee)) (q (w 0x5140a08071020e 0x1ad437c8047012a 0x92c0774047811a 0x25616180bb0026) (w 0x4c0db826314cd 0x37c04a826f11ee 0x1d403240958586 0x14c119817500de))) (q (q (w 0x4c03387470496 0x23dc0a283b70596 0xb0c06f826f0dee 0x19d408380d680a7) (w 0x52c0a080710d0a 0x23402380bf0f2e 0x16aa029c09500a6 0xac4037c0670302)) (q (w 0x11c00980bf0f2e 0x1bc00940478176 0x1bdc47b81450562 0x37c029804704de) (w 0xf341d384c2808f 0x54023405387aa 0x11e00584b30132 0x1be0a180710951))))) (q (q (q (q (w 0x40432e80370ca1 0xf643368663021a 0x50403c806e806f 0x195433283d7006e) (w 0x10201bc6630cb6 0xf3400c836d015e 0x6608384790796 0xde33180371175)) (q (w 0x2a200cc08d0031 0xca020c411094a 0x51c16181531452 0x184157868300c6) (w 0x24413580fb0e16 0x4fc02080af0182 0xdc00e806b00e2 0x2640058047002a))) (q (q (w 0xce25980f90896 0x31405580430109 0x51402983cd0192 0x131400c84110066) (w 0x1d1a019c00b0986 0x6401988a900a2 0x11c00a8037003a 0x130c25980990016)) (q (w 0x5640164019898a 0x11c00a80370002 0x625980990016 0x1c2c1348089103d) (w 0x26421383f50002 0x131426184110966 0x18c40058141018a 0x31403580851176)))) (q (q (q (w 0x640a081430192 0x22ec37b40018016 0x625980150002 0x170c2d187b30da9) (w 0x1ad4156858d0586 0x2640af815b02c2 0x22ec39d40198966 0xdc26280190002)) (q (w 0x2640058047002a 0x22443d940018966 0x12cc37b85fb05c6 0x1c042c085530b06) (w 0x641c687048033 0x93c2c085530dee 0x2c0238037003a 0x1c041e984b30132))) (q (q (w 0x6600a800107b2 0x1ec00787850de1 0x640bc820b042a 0x1bdc380824f0b02) (w 0x11c00a8037003a 0xf4c25980990016 0x1c6200cc00107b2 0x3c016c785071a)) (q (w 0x82c10a821100f6 0xe2019c55302f2 0x75a020c24f0532 0x93c01c4043806a) (w 0xcc00e8043006a 0x2942c8404387b2 0x5d4259809900ba 0x82029c01d049e))))))) (q (q (q (q (q (q (w 0x14224815307ca 0x283451440058966 0xe14029800501a6 0x67c29887dd06f6) (w 0x1600e824f02ea 0x77c033815300b1 0x7405c80cf028a 0x2c0238015006e)) (q (w 0x12cc04c800107a6 0x5c403b80588043 0xff4224405382a6 0x210402f809f004e) (w 0x3c4f3808b03f2 0x14c004802d00ce 0x14308855302a6 0xcc02183d30b06))) (q (q (w 0xdc00e824f0002 0x2640058047002a 0xfa2004c0210966 0x3c24081d1032a) (w 0x240068189078a 0x64000801d049e 0x12cc04c8047006e 0x1a2a004c00b002a)) (q (w 0x29c07c838f012e 0xac04688370286 0x294c054400d8122 0x6ec3b3874b01a2) (w 0x1c400780af03a2 0xac0b88091001a 0x1844004804d12fe 0x93c2c1800509d6)))) (q (q (q (w 0xf541eb83d3003a 0x10c0198553011a 0x11c01b80010032 0x2640058015084e) (w 0xe343b540058966 0xf6425980990aa6 0x2a2002c0050002 0x23404980a308ae)) (q (w 0x34452980aa8013 0x5040388107010a 0x1d3c3668009028a 0xf541eb83d90ed6) (w 0x740028603011a 0x2c0238015006e 0x26400c800107a6 0xdc00e80510966))) (q (q (w 0x2640058047002a 0x1fc3a040058966 0x17401d80a503a2 0x1fc405640098aa6) (w 0x93c2c085ef0082 0x28f4007400d87a6 0x3407c8143078a 0x160c004804d0e82)) (q (w 0xf4c12785810aa6 0x74400740098362 0x1ae2006c143032a 0x24385800d0046) (w 0x6400281b1049e 0x5401b801d0002 0x2c2598099008e 0x1600e85350003))))) (q (q (q (q (w 0x207a004ca1f0d35 0xe419180090d72 0xbcc185802f1072 0x92c00a80810292) (w 0x12cc04c8005003a 0x53c35740058002 0x23c32e40098ce2 0xc2005c30b0636)) (q (w 0x15c33682c3050a 0x5240058297065e 0x5404182eb037a 0x11400484b30132) (w 0x14000814f0caa 0x12c3fd89168017 0x20c004800b0ca6 0x40028045002a))) (q (q (w 0x244a000c4b30132 0x1a2002c485029a 0x2e1198235038e 0x2c2006c03d112d) (w 0x2a007c0c7085a 0x4c033843b0382 0x447b8145002e 0x5e00084b48017)) (q (w 0xfa00cc7f10f05 0x27dc15981050366 0x196c0958269113a 0x194c32a8665002a) (w 0x1762010c0010cc2 0x92011c2d110ea 0x26c2a282db00ca 0xd5408f40258002)))) (q (q (q (w 0x28404e83790c82 0x7541ea801b01ee 0x9dc261888307a6 0x944fc844d0cca) (w 0x113c010848b0046 0x112c00082710cc2 0x23dc0f080128037 0x12dc328800f00b6)) (q (w 0x27e400d84a7016e 0x19543328023004a 0x5c010848b0ca6 0x112c1388661089e) (w 0xf54055400f8002 0x6e2478103016a 0x6c00c800b13f1 0x19c038801312c6))) (q (q (w 0x22740da88f701f2 0x122c007865b0256 0x1994138844b0042 0x194c227844d0caa) (w 0x9c402280010cc2 0x354055400f8002 0x51403880b3016e 0x197400a812b0282)) (q (w 0x113c22686550cca 0x9c402286530cc2 0x1fc42ec40138002 0x660398055091a) (w 0x194c4fc841b12b1 0x6400a812b008a 0x9c400b800f0026 0x64005844b0002)))))) (q (q (q (q (q (w 0x112c00980150256 0x9c400b80450ca6 0xa005c00f0002 0xe005800108a6) (w 0x1a62005c04f0d5d 0x2c065800f809e 0xc00a80110256 0x32c004400b8002)) (q (w 0x2c0a880150106 0x122005c0010006 0x151c21a40138f52 0x6e16580128033) (w 0x4ac0088003001d 0x1aba007c0150002 0x1b5400640218036 0xc00d80110eae))) (q (q (w 0x409580110016 0x3c010800f002a 0x4ac008800b0006 0x22006c0150002) (w 0x30c00580030036 0x400a80110106 0xc0274009801a 0xc840c7400b8cc2)) (q (w 0x5241168333036e 0x4ac0058652801b 0x2e00a80010012 0x2c0de84310019) (w 0x2433880030ca6 0x1f412b89f8801b 0xccc19783e5041a 0xc00982c31212)))) (q (q (q (w 0x3432d86610ce2 0x283c00581490012 0x243298001002a 0x13c09a83b08013) (w 0x2400184c507a6 0x54000812b0022 0xc02780188017 0x54000812b0022)) (q (w 0x11400440038016 0x1b44a240038006 0x55418982f3000e 0xc0008a6504f2) (w 0x7c1038038800f 0xbcc1258a351072 0xc00e80150292 0x21c0da80e48013))) (q (q (w 0xe40cc821500ce 0x56419888390666 0xc00e824b006a 0x540008011002e) (w 0x92c0ac802e8017 0x13a006c003003a 0xbcc19f8649019a 0x299413c802902aa)) (q (w 0x40088003003a 0x74028800b002a 0xcaa005c00d0006 0x288435781fb0fea) (w 0x81c10a822f0302 0xccc41c80050586 0x92c0288a35000e 0x524004808305e6))))) (q (w 0x7400a80110016 0x30002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1089 18),Z2102,Z3496⟩,⟨(R u72 Z391 72),Z1282,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3950⟩,⟨Z622,Z1490,(R (R Z2642 u119 119) u123 123),Z4046⟩,⟨Z917,(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z917⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3639⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),(R u62 (R u48 Z2341 48) 62),(R Z3971 u79 79)⟩,⟨(R Z665 u79 79),(R u96 Z1538 96),Z2680,Z4091⟩,⟨Z961,(R (R Z1904 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z961⟩⟩,⟨⟨(R u1 Z211 1),(R u72 Z1211 72),(R u111 Z2207 111),Z3799⟩,⟨Z519,(R (R Z1393 u95 95) u123 123),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3997⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2732,Z4128⟩,⟨(R u82 Z998 82),Z1955,Z3086,(R u82 Z998 82)⟩⟩,⟨⟨(R u72 Z289 72),Z1236,Z2247,Z3929⟩,⟨Z571,(R u96 Z1433 96),(R u34 (R u18 Z2561 18) 34),Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),Z1782,Z2782,Z4156⟩,⟨Z1051,(R u72 Z2056 72),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),Z2117,Z3521⟩,⟨(R u72 Z402 72),(R u18 Z1293 18),(R u111 Z2306 111),Z3955⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2652,Z4054⟩,⟨Z934,Z1852,Z2922,Z934⟩⟩,⟨⟨(R u65 Z127 65),Z1161,Z2172,Z3665⟩,⟨(R u65 Z450 65),Z1349,Z2362,(R Z3976 u79 79)⟩,⟨Z681,(R u96 Z1649 96),Z2691,Z4099⟩,⟨Z965,(R u34 Z1916 34),(R u62 Z2972 62),Z965⟩⟩,⟨⟨(R u65 Z227 65),Z1215,(R Z2220 u123 123),Z3848⟩,⟨Z529,Z1403,Z2499,Z4007⟩,⟨Z777,(R u98 Z1740 98),(R (R Z2747 u119 119) u125 125),Z4142⟩,⟨(R u82 Z1009 82),(R u39 Z1971 39),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1248,Z2258,Z3934⟩,⟨Z597,(R u96 Z1439 96),(R u98 (R u82 Z2587 82) 98),Z4029⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R Z2801 u126 126),Z4162⟩,⟨Z1058,Z2067,Z3317,Z1058⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R u34 Z2128 34),Z3550⟩,⟨Z406,(R u82 Z1316 82),Z2320,Z3959⟩,⟨Z638,(R u62 Z1510 62),Z2656,Z4059⟩,⟨Z940,(R u39 Z1867 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z940⟩⟩,⟨⟨Z141,(R (R Z1179 u95 95) u119 119),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3706⟩,⟨Z501,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2379 u112 112) u126 126),Z3981⟩,⟨Z719,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2697,Z4118⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2994,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 (R u72 Z1222 72) 96),(R u48 Z2229 48),Z3918⟩,⟨Z546,Z1424,Z2525,Z4011⟩,⟨(R u48 Z790 48),(R u39 Z1751 39),(R (R Z2752 u119 119) u125 125),Z4146⟩,⟨Z1023,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3112,Z1023⟩⟩,⟨⟨(R u39 Z318 39),Z1265,(R Z2271 u112 112),Z3938⟩,⟨Z613,Z1452,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4034⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2872,(R u82 Z903 82)⟩,⟨Z1065,Z2080,Z3325,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1126,(R u98 Z2151 98),Z3632⟩,⟨(R u1 Z424 1),(R u82 Z1325 82),(R u48 Z2331 48),(R Z3964 u79 79)⟩,⟨Z652,(R u96 Z1528 96),Z2671,Z4063⟩,⟨Z951,Z1888,(R (R Z2959 u123 123) u125 125),Z951⟩⟩,⟨⟨(R Z191 u66 66),Z1186,(R u111 Z2197 111),Z3773⟩,⟨Z512,Z1381,(R u48 Z2448 48),Z3985⟩,⟨Z723,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4122⟩,⟨(R u18 Z981 18),(R u98 Z1944 98),(R Z3016 u126 126),(R u18 Z981 18)⟩⟩,⟨⟨(R u72 Z275 72),(R u96 Z1226 96),(R u48 Z2236 48),Z3922⟩,⟨Z558,Z1428,Z2541,Z4017⟩,⟨(R u96 (R u72 Z820 72) 96),(R u39 Z1765 39),(R u62 Z2762 62),Z4150⟩,⟨Z1038,(R u48 (R u39 Z2019 39) 48),(R (R Z3120 u123 123) u128 128),Z1038⟩⟩,⟨⟨(R u72 Z332 72),Z1273,Z2285,Z3943⟩,⟨Z618,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2624,Z4042⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z910 82)⟩,⟨Z1074,Z2089,Z3488,Z1074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1094 18),Z2106,Z3500⟩,⟨(R u72 Z395 72),Z1285,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3951⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4047⟩,⟨Z922,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z922⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3641⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),(R u48 Z2342 48),(R Z3973 u79 79)⟩,⟨(R Z666 u79 79),(R u96 Z1540 96),Z2681,Z4093⟩,⟨Z962,Z1905,Z2965,Z962⟩⟩,⟨⟨(R u1 Z212 1),Z1212,(R u111 Z2209 111),Z3800⟩,⟨Z522,Z1394,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3998⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2733,Z4129⟩,⟨(R u82 Z999 82),(R u39 Z1959 39),Z3087,(R u82 Z999 82)⟩⟩,⟨⟨Z293,Z1239,Z2252,Z3930⟩,⟨Z575,Z1436,(R u98 (R u82 Z2577 82) 98),Z4026⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2783,Z4158⟩,⟨Z1052,(R (R Z2058 u103 103) u112 112),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),(R u34 Z2119 34),Z3525⟩,⟨(R u72 Z403 72),(R u18 Z1299 18),(R u111 Z2313 111),Z3956⟩,⟨Z633,Z1500,Z2653,Z4055⟩,⟨Z935,(R u39 Z1854 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z935⟩⟩,⟨⟨(R u65 Z128 65),Z1167,Z2174,Z3670⟩,⟨(R u65 Z452 65),Z1355,Z2364,(R Z3977 u79 79)⟩,⟨Z701,(R u96 (R Z1653 u95 95) 96),Z2692,Z4114⟩,⟨Z966,(R u34 Z1917 34),(R u62 Z2977 62),Z966⟩⟩,⟨⟨(R u65 Z231 65),(R u96 (R u72 Z1216 72) 96),Z2223,Z3854⟩,⟨Z530,Z1404,Z2511,Z4008⟩,⟨Z778,(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z4143⟩,⟨(R u82 Z1010 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 Z1010 82)⟩⟩,⟨⟨(R u39 Z315 39),Z1251,Z2259,Z3935⟩,⟨Z608,Z1440,Z2594,Z4030⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R Z2804 u126 126),Z4163⟩,⟨Z1059,Z2070,Z3318,Z1059⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1119 82),(R u34 Z2131 34),Z3551⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),(R Z2327 u125 125),(R Z3961 u79 79)⟩,⟨Z639,(R u62 Z1519 62),Z2664,Z4060⟩,⟨Z948,(R u39 Z1868 39),Z2946,Z948⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z1180 u95 95) u119 119),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3726⟩,⟨(R Z506 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u127 (R u111 Z2420 111) 127),Z3982⟩,⟨Z720,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2699,Z4119⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2995,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1223 96),(R u48 Z2230 48),(R Z3919 u79 79)⟩,⟨Z547,(R u96 Z1425 96),(R Z2537 u97 97),Z4012⟩,⟨(R u72 Z814 72),(R u39 Z1752 39),Z2753,Z4147⟩,⟨Z1025,Z2011,Z3113,Z1025⟩⟩,⟨⟨(R u39 Z319 39),Z1267,(R Z2275 u112 112),(R Z3940 u79 79)⟩,⟨Z615,Z1455,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4036⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z906 82)⟩,⟨Z1069,Z2083,Z3327,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,(R u98 Z2154 98),Z3633⟩,⟨(R u1 Z426 1),(R u82 Z1328 82),(R u62 (R u48 Z2332 48) 62),(R Z3965 u79 79)⟩,⟨Z653,(R u96 Z1529 96),Z2673,Z4081⟩,⟨Z952,Z1898,(R (R Z2960 u123 123) u125 125),Z952⟩⟩,⟨⟨Z194,(R (R Z1203 u8 8) u32 32),Z2198,Z3774⟩,⟨Z513,(R (R Z1389 u95 95) u123 123),(R u48 Z2450 48),Z3986⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4125⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R Z3017 u126 126),(R u18 Z983 18)⟩⟩,⟨⟨Z283,(R u72 Z1227 72),(R u48 Z2240 48),Z3923⟩,⟨(R Z559 u79 79),Z1429,(R u34 (R u18 Z2551 18) 34),Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,(R u62 Z2767 62),Z4153⟩,⟨Z1039,(R u48 Z2025 48),(R (R Z3122 u123 123) u128 128),Z1039⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1274,Z2294,Z3944⟩,⟨Z619,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2630,Z4043⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2898,(R u82 Z912 82)⟩,⟨(R u18 Z1077 18),Z2093,Z3489,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),Z2109,Z3503⟩,⟨(R u72 Z398 72),Z1288,(R u111 Z2303 111),Z3953⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4048⟩,⟨Z924,(R u98 Z1841 98),(R Z2911 u128 128),Z924⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2166,Z3644⟩,⟨(R u65 Z447 65),Z1341,(R u62 (R u48 Z2343 48) 62),(R Z3974 u79 79)⟩,⟨(R Z670 u79 79),(R Z1551 u126 126),Z2682,Z4095⟩,⟨Z963,(R u34 Z1906 34),(R u62 Z2966 62),Z963⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1213 96),Z2211,Z3816⟩,⟨Z524,Z1397,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z4002⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u98 Z1737 98),Z2736,Z4130⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),Z3091,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1242,Z2253,Z3932⟩,⟨(R Z590 u140 140),(R u96 Z1437 96),(R u98 (R u82 Z2583 82) 98),Z4027⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1794 u97 97) u103 103),Z2789,Z4159⟩,⟨Z1053,Z2064,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),(R u34 Z2122 34),Z3546⟩,⟨(R u72 Z404 72),(R u18 Z1303 18),(R u111 Z2315 111),Z3957⟩,⟨Z634,(R u62 Z1507 62),Z2654,Z4057⟩,⟨Z936,(R u39 Z1855 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z936⟩⟩,⟨⟨(R u65 Z129 65),(R Z1176 u95 95),Z2179,Z3697⟩,⟨Z486,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2376 u112 112) u126 126),(R Z3978 u79 79)⟩,⟨Z713,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2693,Z4116⟩,⟨Z967,(R u98 Z1932 98),(R u62 Z2978 62),Z967⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1217 96),(R u48 Z2224 48),Z3866⟩,⟨Z531,(R u96 Z1421 96),Z2512,Z4009⟩,⟨(R u48 Z781 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),Z4144⟩,⟨(R u82 Z1011 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u82 Z1011 82)⟩⟩,⟨⟨(R u39 Z316 39),Z1254,Z2265,Z3936⟩,⟨Z610,Z1444,Z2598,Z4031⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),(R Z2805 u126 126),Z4165⟩,⟨Z1063,Z2076,Z3319,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1120 82),(R u98 Z2145 98),Z3601⟩,⟨(R u1 Z421 1),(R u82 Z1322 82),Z2329,(R Z3962 u79 79)⟩,⟨Z650,(R Z1521 u32 32),Z2665,Z4061⟩,⟨Z949,Z1877,Z2947,Z949⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z1181 u95 95) u119 119),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3756⟩,⟨(R Z509 u66 66),Z1369,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3983⟩,⟨Z721,(R (R u96 Z1658 96) u128 128),Z2700,Z4120⟩,⟨(R u18 Z973 18),(R u98 Z1942 98),Z3001,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u72 Z1224 72),Z2233,Z3920⟩,⟨Z548,(R u96 Z1426 96),(R Z2538 u97 97),Z4013⟩,⟨(R u96 Z815 96),(R u39 Z1763 39),(R u62 Z2755 62),Z4148⟩,⟨Z1027,(R u48 (R u39 Z2013 39) 48),(R (R Z3118 u123 123) u128 128),Z1027⟩⟩,⟨⟨(R u39 Z320 39),Z1268,Z2276,Z3941⟩,⟨Z616,Z1464,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4039⟩,⟨(R u82 Z907 82),(R Z1824 u164 164),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z907 82)⟩,⟨Z1070,Z2086,Z3328,Z1070⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1135,(R u98 Z2157 98),Z3635⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),(R u48 Z2333 48),(R Z3967 u79 79)⟩,⟨Z654,Z1532,Z2678,Z4083⟩,⟨Z953,(R (R Z1900 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z953⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1208 u8 8) u32 32),(R u111 Z2201 111),Z3793⟩,⟨Z517,(R (R Z1390 u95 95) u123 123),(R u48 Z2453 48),Z3995⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4126⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z3071,(R u18 Z985 18)⟩⟩,⟨⟨(R u72 Z287 72),(R u96 (R u72 Z1228 72) 96),(R u48 Z2241 48),Z3924⟩,⟨(R Z560 u79 79),Z1430,(R u34 (R u18 Z2557 18) 34),Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,(R u62 Z2768 62),Z4154⟩,⟨Z1044,(R u48 Z2028 48),(R u62 Z3194 62),Z1044⟩⟩,⟨⟨(R u72 Z381 72),Z1277,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3945⟩,⟨Z620,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2636,Z4044⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),(R u82 Z914 82)⟩,⟨(R u18 Z1081 18),Z2094,Z3491,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1107 82),(R Z2112 u97 97),Z3505⟩,⟨(R u72 Z400 72),(R u18 Z1290 18),(R u111 Z2304 111),Z3954⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2647,Z4051⟩,⟨Z926,Z1850,Z2912,Z926⟩⟩,⟨⟨(R u65 Z126 65),Z1156,Z2170,Z3661⟩,⟨(R u65 Z449 65),Z1344,(R u62 (R u48 Z2345 48) 62),(R Z3975 u79 79)⟩,⟨Z671,(R u96 Z1643 96),Z2690,Z4097⟩,⟨Z964,(R u34 Z1910 34),(R u62 Z2971 62),Z964⟩⟩,⟨⟨(R u65 Z226 65),(R u72 Z1214 72),(R u111 Z2214 111),Z3823⟩,⟨Z525,Z1398,Z2488,Z4006⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2745,Z4131⟩,⟨(R u82 Z1007 82),(R u39 Z1965 39),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 Z1007 82)⟩⟩,⟨⟨Z300,Z1247,Z2257,Z3933⟩,⟨Z596,(R u96 Z1438 96),(R u98 (R u82 Z2586 82) 98),Z4028⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1795 u97 97) u103 103),Z2795,Z4160⟩,⟨Z1057,Z2065,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z1057⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1114 82),(R u34 Z2125 34),Z3547⟩,⟨(R u72 Z405 72),(R u18 Z1306 18),(R u111 Z2317 111),Z3958⟩,⟨Z637,(R u62 Z1509 62),Z2655,Z4058⟩,⟨Z938,(R u39 Z1866 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z938⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1177 u95 95) u119 119),Z2185,Z3703⟩,⟨Z498,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2378 u112 112) u126 126),(R Z3979 u79 79)⟩,⟨Z718,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2696,Z4117⟩,⟨Z970,(R u98 Z1936 98),Z2989,Z970⟩⟩,⟨⟨(R u65 Z233 65),(R u72 Z1218 72),(R u48 Z2228 48),Z3868⟩,⟨Z542,Z1423,Z2513,Z4010⟩,⟨(R u48 Z784 48),Z1746,(R Z2751 u125 125),Z4145⟩,⟨(R u82 Z1012 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3111,(R u82 Z1012 82)⟩⟩,⟨⟨Z317,Z1262,Z2269,Z3937⟩,⟨Z612,Z1447,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4032⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2859,(R u82 Z902 82)⟩,⟨Z1064,Z2077,Z3321,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1121 82),(R u98 Z2148 98),Z3613⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),(R u48 Z2330 48),(R Z3963 u79 79)⟩,⟨Z651,(R u96 Z1527 96),Z2670,Z4062⟩,⟨Z950,Z1886,Z2958,Z950⟩⟩,⟨⟨(R u72 Z186 72),Z1182,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3765⟩,⟨(R Z510 u66 66),Z1370,(R u48 Z2446 48),Z3984⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2706,Z4121⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z3007,(R u18 Z974 18)⟩⟩,⟨⟨Z244,(R u96 (R u72 Z1225 72) 96),(R u48 Z2235 48),Z3921⟩,⟨Z554,(R u96 Z1427 96),(R Z2539 u97 97),Z4014⟩,⟨(R u96 (R u72 Z817 72) 96),(R u39 Z1764 39),(R u62 Z2761 62),Z4149⟩,⟨Z1037,(R u48 (R u39 Z2016 39) 48),(R (R Z3119 u123 123) u128 128),Z1037⟩⟩,⟨⟨(R u72 Z329 72),Z1271,Z2281,Z3942⟩,⟨Z617,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2623,Z4040⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z909 82)⟩,⟨Z1072,Z2088,Z3445,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3637⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),(R u62 Z2339 62),(R Z3970 u79 79)⟩,⟨Z663,Z1534,Z2679,Z4088⟩,⟨Z960,(R (R Z1901 u97 97) u103 103),(R Z2962 u123 123),Z960⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1210 96),(R u111 Z2203 111),Z3794⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3996⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4127⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z3085,(R u82 Z997 82)⟩⟩,⟨⟨(R u72 Z288 72),Z1235,(R u48 Z2242 48),Z3926⟩,⟨Z565,(R u96 Z1432 96),(R u34 (R u18 Z2560 18) 34),Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,Z2776,Z4155⟩,⟨Z1046,(R u72 Z2053 72),(R u62 Z3196 62),Z1046⟩⟩,⟨⟨(R u72 Z388 72),Z1280,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3947⟩,⟨Z621,Z1478,(R (R Z2641 u119 119) u123 123),Z4045⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1087 18),Z2096,Z3495,(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
