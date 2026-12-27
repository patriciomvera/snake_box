import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7315234859) (lf 8855378520966094717072) (lf 136905641238713)) (node (lf 113809185431691) (lf 7852204085) (lf 136904298930389) (lf 3244337)) (node (lf 48932092846103) (lf 851282596235411612) (lf 1917155) (lf 3359083)) (node (lf 123156108116112) (lf 1679437) (lf 1135039063399416012) (lf 113260167282716))) (node (node (lf 11208351879) (lf 25841409253391) (lf 6241853525) (lf 139104060407996)) (node (lf 7674566190327676371080) (lf 12282388647) (lf 190221015138330) (lf 3547567)) (node (lf 3959660571) (lf 12027736546106405347334) (lf 62129454243881) (lf 3391859)) (node (lf 96218610196615) (lf 1695823) (lf 132507057660081) (lf 136351656640566))) (node (node (lf 2885804043) (lf 11216124826914660876304) (lf 1540279456911474758) (lf 3326211)) (node (lf 12013723795) (lf 833265998702641304) (lf 123709890928797) (lf 3539279)) (node (lf 103914386186389) (lf 5436416071) (lf 1925227) (lf 3416479)) (node (lf 11342766217) (lf 113813011087502) (lf 8389599349) (lf 2064508))) (node (node (lf 112709673787531) (lf 3557187603) (lf 48934106505241) (lf 3490079)) (node (lf 5838675991) (lf 103366643826858) (lf 12987084341976316379168) (lf 3277149)) (node (lf 1318945) (lf 8560262142083443769480) (lf 62129722712109) (lf 126453501706256)) (node (lf 10994736881380184383498) (lf 114912858316945) (lf 1892535) (lf 138553498501216)))) (node (node (node (lf 9799024774) (lf 11879686315) (lf 696403) (lf 68727329235005)) (node (lf 113811198697611) (lf 16443154611) (lf 123709622395033) (lf 3408183)) (node (lf 119309428072601) (lf 1745097) (lf 1612345848116297766) (lf 3506539)) (node (lf 1482921) (lf 6241787981) (lf 1974385) (lf 136349911810076))) (node (node (lf 13356032135) (lf 1360112928808026126) (lf 14564368595) (lf 8658067577)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 8389402717) (lf 3260741)) (node (lf 221195) (lf 113812943986823) (lf 13282160193960348811304) (lf 3228021)) (node (lf 127005875364007) (lf 43435743043599) (lf 132506990543024) (lf 123157785346106))) (node (node (lf 5033517067) (lf 132503030849705) (lf 14564384967) (lf 3482023)) (node (lf 7748434236364146507923) (lf 33539064487963) (lf 139103053717661) (lf 3408215)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 1630362445917470762) (lf 3408255)) (node (lf 15637815465) (lf 53331750412361) (lf 13724936103172250435636) (lf 128656685744206))) (node (node (lf 918828892453707914) (lf 11289668611578937106450) (lf 66526963769417) (lf 3195173)) (node (lf 3691175943) (lf 102816283967642) (lf 123709890896033) (lf 3490145)) (node (lf 2214797329) (lf 7181295691) (lf 68727060930605) (lf 100065759117336)) (node (lf 129205167038635) (lf 132506252353743) (lf 66528306077753) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 11879686285) (lf 679955) (lf 14020102025498287898684)) (node (lf 97316511015053) (lf 16443220149) (lf 9150562459341049888920) (lf 3522871)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 15638257831) (lf 3309933)) (node (lf 30239724216359) (lf 14832738507) (lf 70926084186193) (lf 102266795671606))) (node (node (lf 92919001325703) (lf 96768768688294) (lf 16443449557) (lf 8658034785)) (node (lf 3422740499) (lf 11511025036863824265240) (lf 8389369885) (lf 3211591)) (node (lf 102814874558611) (lf 118211393151111) (lf 132506789404841) (lf 3252619)) (node (lf 1384489) (lf 1504245711217672206) (lf 7852548147) (lf 138550948364346))) (node (node (lf 10403045515) (lf 797232803100295312) (lf 1777753) (lf 3244303)) (node (lf 117108525670547) (lf 1414163272303001626) (lf 1843297) (lf 3539287)) (node (lf 2214813719) (lf 15638012103) (lf 129758144512202) (lf 3539327)) (node (lf 1400875) (lf 62127843434513) (lf 138555110105300) (lf 123159664394326))) (node (node (lf 5301739535) (lf 100067639189650) (lf 136903762043093) (lf 3211559)) (node (lf 100615582834835) (lf 68723570860061) (lf 123709823844512) (lf 3342691)) (node (lf 53328528777233) (lf 12175328513094859710474) (lf 139104396091627) (lf 123155503644696)) (node (lf 129205167022219) (lf 123709085556881) (lf 13872528070710125199416) (lf 136355548954736)))) (node (node (node (lf 9597689991) (lf 8707709976289488486540) (lf 1744981) (lf 139104127525053)) (node (lf 114910844559501) (lf 1396146674501828646) (lf 5570650139) (lf 3440955)) (node (lf 1946378259) (lf 47834057990151) (lf 1044962122311188646) (lf 3457393)) (node (lf 56628540137479) (lf 14027432077) (lf 13577380161132188794928) (lf 123157516910646))) (node (node (lf 756688309946753158) (lf 1450033) (lf 16443416725) (lf 3195139)) (node (lf 5570453523) (lf 101717107875993) (lf 53332555702301) (lf 3408207)) (node (lf 102265051635850) (lf 1035941177416278150) (lf 136904835670185) (lf 3187075)) (node (lf 7046832169) (lf 114363102478534) (lf 203417436569650) (lf 1884262))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 53332287348809) (lf 3359007)) (node (lf 1237015) (lf 103916399648923) (lf 53332287299617) (lf 3473755)) (node (lf 157232310468630) (lf 14027399305) (lf 129207784521898) (lf 102264245534736)) (node (lf 58827831894059) (lf 62128917192721) (lf 2040039) (lf 136353804124246))) (node (node (lf 5301723143) (lf 4094074931) (lf 123709622509721) (lf 3359023)) (node (lf 118209782161559) (lf 139100906021037) (lf 1859683) (lf 3506535)) (node (lf 123705863938201) (lf 129206509461643) (lf 139104127639725) (lf 136349643374616)) (node (lf 1053944578930204810) (lf 132505178546321) (lf 16712114393) (lf 1053944578930204810))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 1728595) (lf 1121530463204868280)) (node (lf 96216999387271) (lf 12416622771) (lf 123709622493337) (lf 3277107)) (node (lf 84628054252200188107210772) (lf 696397) (lf 1892455) (lf 3391851)) (node (lf 123156108083344) (lf 5436448843) (lf 1080994218401956012) (lf 117658213859356))) (node (node (lf 13355835527) (lf 1360113478899417126) (lf 7852499029) (lf 1139544861982818492)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 1810525) (lf 3178821)) (node (lf 3959644179) (lf 12027736550504451858438) (lf 66527500755017) (lf 3424627)) (node (lf 127005338443943) (lf 44535523139655) (lf 132506789224625) (lf 138550679928886))) (node (node (lf 5033287691) (lf 97318524526737) (lf 1540279456911474710) (lf 3350935)) (node (lf 12013756563) (lf 1116994424628740264) (lf 139103322218701) (lf 3211601)) (node (lf 121506572181645) (lf 5973286983) (lf 59930565173323) (lf 3539325)) (node (lf 15637749927) (lf 1712209) (lf 8121131093) (lf 117661569302606))) (node (node (lf 95118293082253) (lf 3959873587) (lf 66526426882073) (lf 3522847)) (node (lf 47832447000599) (lf 103366643826842) (lf 12987084341976047943712) (lf 3318163)) (node (lf 2214830105) (lf 1663051) (lf 68726792478797) (lf 128652524994576)) (node (lf 102816082665643) (lf 123709085573321) (lf 1761463) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 12684992683) (lf 5704933395) (lf 14020102025498824900700)) (node (lf 113811198697607) (lf 12685090997) (lf 136904298930329) (lf 3424567)) (node (lf 6789122479188201341064) (lf 1745101) (lf 1612345848116068390) (lf 3539307)) (node (lf 1482925) (lf 7315529805) (lf 70926084186217) (lf 138548935098396))) (node (node (lf 7305658333200028598407) (lf 97318524510351) (lf 14832804051) (lf 8658067569)) (node (lf 1204243) (lf 66524279136281) (lf 6510321693) (lf 3293509)) (node (lf 483355) (lf 118210990497927) (lf 13282196226605859799080) (lf 3277173)) (node (lf 127005338427527) (lf 1504246261309063238) (lf 132506722107568) (lf 126456320278586))) (node (node (lf 10403029131) (lf 132503030849681) (lf 14430134471) (lf 3514795)) (node (lf 86321931657363) (lf 33539064422427) (lf 139103053652125) (lf 3424599)) (node (lf 8117414157133615939724) (lf 5436416009) (lf 1630362445917274154) (lf 3441023)) (node (lf 12416524425) (lf 44535523123217) (lf 139104933028053) (lf 131955220676686))) (node (node (lf 1171471) (lf 102816619602099) (lf 66526963769369) (lf 3227941)) (node (lf 5838659591) (lf 1548349) (lf 123709622460577) (lf 3514795)) (node (lf 6509830169) (lf 5302214667) (lf 13429734148749316948012) (lf 102264782405656)) (node (lf 102816082649227) (lf 123709085573265) (lf 66528305946681) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 15906250925) (lf 118211795902611) (lf 139104664527069)) (node (lf 88520417992841) (lf 9002857885867424759956) (lf 6241804363) (lf 3211577)) (node (lf 7969822190145161576584) (lf 56630151028807) (lf 128108608413863) (lf 3342701)) (node (lf 56628540153895) (lf 15906480331) (lf 13577380161132188991568) (lf 1490998))) (node (node (lf 110511187370119) (lf 96768768688270) (lf 14564368533) (lf 8657969249)) (node (lf 5570224147) (lf 11511308765289616048152) (lf 68725987057749) (lf 3342663)) (node (lf 102814874558603) (lf 127007486173319) (lf 136905372803273) (lf 3375481)) (node (lf 3825541159) (lf 114912858300559) (lf 7852417075) (lf 1687630))) (node (node (lf 11476787339) (lf 1080961229026328744) (lf 53332287348821) (lf 3162391)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 53332555800657) (lf 3359067)) (node (lf 2214813711) (lf 13490512009) (lf 129758144512170) (lf 83572547584016)) (node (lf 58827026571307) (lf 62128917192781) (lf 138555110105268) (lf 126458199326806))) (node (node (lf 3154239499) (lf 102266662445202) (lf 119311441764505) (lf 3162411)) (node (lf 118207768879251) (lf 103916399665309) (lf 123709823778976) (lf 3408231)) (node (lf 53328528744465) (lf 129206509478091) (lf 132507057873101) (lf 126454038577176)) (node (lf 837765199746654346) (lf 132505178579089) (lf 13872528070710125068344) (lf 138554572243056)))) (node (node (node (lf 11208302727) (lf 1433647) (lf 5973385299) (lf 139104597410012)) (node (lf 97317584773257) (lf 1396146674501828630) (lf 190221686292554) (lf 3506491)) (node (lf 1946378251) (lf 56630151012359) (lf 1908841) (lf 3482023)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 13577380161131920359472) (lf 126456051843126))) (node (node (lf 900812294115631238) (lf 62125695688749) (lf 1761367) (lf 3227907)) (node (lf 10403094675) (lf 136901614297241) (lf 68725987057693) (lf 3440975)) (node (lf 102264984453258) (lf 1035945575462789254) (lf 1080992019110232232) (lf 3219847)) (node (lf 7046897705) (lf 936862535504150670) (lf 203417436438578) (lf 1917034))) (node (node (lf 13624500363) (lf 1466419) (lf 66526963769431) (lf 3408159)) (node (lf 1677910035) (lf 103916399583387) (lf 12987084341976316444752) (lf 3490139)) (node (lf 157232310468622) (lf 15638143177) (lf 1941613) (lf 1179664)) (node (lf 58827026554891) (lf 101553901350691461298487368) (lf 2040023) (lf 126458870415456))) (node (node (lf 5301985295) (lf 7852171315) (lf 136903762043081) (lf 3457327)) (node (lf 118209782145159) (lf 139100906021021) (lf 7181492323) (lf 3178857)) (node (lf 123705863938193) (lf 113263389532298) (lf 139104396091597) (lf 100066027552796)) (node (lf 1417261) (lf 132506252353681) (lf 16712016089) (lf 1417261))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 5839167571) (lf 2072701)) (node (lf 113809185431687) (lf 12685058227) (lf 136903762026649) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 178126521466952) (lf 57731273482311) (lf 3441003)) (node (lf 160532187676712) (lf 6241755211) (lf 1135037413930401964) (lf 123155772080156))) (node (node (lf 11208417415) (lf 1360113478899417102) (lf 6241820693) (lf 1139544861982818492)) (node (lf 7674638256168252850316) (lf 1515577) (lf 6510321749) (lf 3195205)) (node (lf 221203) (lf 118211393167559) (lf 66527500754985) (lf 3473779)) (node (lf 100616656707719) (lf 44535523139599) (lf 132506990739664) (lf 1523770))) (node (node (lf 2885902347) (lf 132503030849709) (lf 1540279456911376406) (lf 3416479)) (node (lf 14161240211) (lf 1531963) (lf 123709890863261) (lf 3375445)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 59930564976683) (lf 3359103)) (node (lf 12416589993) (lf 53331750412365) (lf 8121131061) (lf 123159127523406))) (node (node (lf 112710479126669) (lf 3691405331) (lf 66526963769429) (lf 3277089)) (node (lf 3691175955) (lf 103366643761306) (lf 123709890961617) (lf 3375457)) (node (lf 2214830097) (lf 5302231115) (lf 68726792478765) (lf 138548129792016)) (node (lf 129204361732267) (lf 132505178595529) (lf 136354878636214) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 712787) (lf 14020102025498824900668)) (node (lf 783705509597364358) (lf 12416622741) (lf 136903761928345) (lf 3473719)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 1612345298024710182) (lf 3178861)) (node (lf 12081004712) (lf 7315628109) (lf 62129722695761) (lf 100067235512366))) (node (node (lf 84122371432583) (lf 97318524477583) (lf 16443416787) (lf 8658067553)) (node (lf 1812111379) (lf 66524279119897) (lf 8389369941) (lf 3342661)) (node (lf 3959644179) (lf 127007083520135) (lf 136905372803303) (lf 3309941)) (node (lf 1035923583082487942) (lf 1504246261309063182) (lf 1085497268139327664) (lf 128655343566906))) (node (node (lf 11476770955) (lf 132503030833297) (lf 14430036119) (lf 3547567)) (node (lf 99516071190675) (lf 32439015923739) (lf 1008927826794610844) (lf 3473751)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 1630361895557480490) (lf 3473791)) (node (lf 15637881001) (lf 62128917192783) (lf 139104933028021) (lf 136353267253326))) (node (node (lf 1140973579) (lf 102816485367955) (lf 66526426767385) (lf 3309861)) (node (lf 5838921751) (lf 68723570860085) (lf 123709823844560) (lf 3228003)) (node (lf 6509830161) (lf 58829174300683) (lf 13429788191944845393964) (lf 1245208)) (node (lf 129205167055019) (lf 132505178595473) (lf 70926621024345) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 15906349229) (lf 14363033811) (lf 139104664527037)) (node (lf 97317584773263) (lf 1499191) (lf 6241804315) (lf 3309881)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 15504007335) (lf 3285391)) (node (lf 56628540203047) (lf 14832771277) (lf 13577380161132188991536) (lf 113261912113206))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 16443482325) (lf 3162371)) (node (lf 3422773267) (lf 101717107974297) (lf 53332555767837) (lf 3162443)) (node (lf 85772310036618) (lf 1035945575865450695) (lf 136905372803241) (lf 3408249)) (node (lf 7046766631) (lf 114912858267791) (lf 6644457523) (lf 1753174))) (node (node (lf 13624270987) (lf 1080961229026328720) (lf 66526426882133) (lf 3277079)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 53332555800609) (lf 3391835)) (node (lf 2214780943) (lf 14564335817) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 58827831877675) (lf 62128917192777) (lf 136355885252788) (lf 128657222615126))) (node (node (lf 5301723147) (lf 1482805) (lf 123709622509769) (lf 3309867)) (node (lf 100615582834823) (lf 139100906021045) (lf 123709555343520) (lf 3424615)) (node (lf 10625756950164750401552) (lf 113813212455051) (lf 132507057873069) (lf 128653061865496)) (node (lf 1053944579064430763) (lf 132506252353737) (lf 13872528070709319761976) (lf 138555109113976)))) (node (node (node (lf 13355786375) (lf 26941189349391) (lf 6241820755) (lf 139104597409980)) (node (lf 114910844690577) (lf 1396146674501730326) (lf 190221686292506) (lf 3522875)) (node (lf 3959660571) (lf 56630687883271) (lf 66528037642343) (lf 3506545)) (node (lf 10847144912192706764806) (lf 15906480269) (lf 132507057856721) (lf 128655075131446))) (node (node (lf 1138699) (lf 62125695688745) (lf 48934106587207) (lf 3260675)) (node (lf 12013707411) (lf 136901614280857) (lf 105181121531399715324264476) (lf 3457359)) (node (lf 1286173) (lf 1035945575865442438) (lf 1117020816129196200) (lf 3375485)) (node (lf 11879653543) (lf 114363102478478) (lf 203416228479026) (lf 1966192))) (node (node (lf 7453250302387237781643) (lf 3691421747) (lf 53332287348761) (lf 3440927)) (node (lf 1677910023) (lf 102816351084699) (lf 12986944727638820388896) (lf 3539291)) (node (lf 157232310435854) (lf 14564270217) (lf 68727060930667) (lf 113259361976336)) (node (lf 58827831861259) (lf 123709085573325) (lf 2039991) (lf 128657893703776))) (node (node (lf 81605370723237347941498886) (lf 4094107701) (lf 119311441666201) (lf 3506479)) (node (lf 963870385950048390) (lf 139100905971869) (lf 194620672491619) (lf 3309929)) (node (lf 123705863905425) (lf 128656552321162) (lf 139104396091565) (lf 102265050841116)) (node (lf 3288703019) (lf 8855446076609906966728) (lf 16712016057) (lf 3288703019))))) (node (node (node (node (lf 1204363) (lf 7315365933) (lf 5839167571) (lf 68727329366109)) (node (lf 113811198713999) (lf 12148170901) (lf 136904298930377) (lf 3326259)) (node (lf 119307280490633) (lf 1679561) (lf 1612345848116297798) (lf 3457387)) (node (lf 1417385) (lf 7315497035) (lf 1135039063399170220) (lf 126454307012636))) (node (node (lf 13355901063) (lf 1360113478899384334) (lf 102762974726248130400632852) (lf 3129472)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 6510321741) (lf 3227973)) (node (lf 3959644171) (lf 127007486189767) (lf 66528037642281) (lf 3506547)) (node (lf 100617059360903) (lf 44535523106831) (lf 132506990739632) (lf 117660227125306))) (node (node (lf 5033385995) (lf 97318524493969) (lf 1540278906820018198) (lf 3449251)) (node (lf 14161436819) (lf 33539064487979) (lf 139103322218653) (lf 3359063)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 1630362445917470794) (lf 3383707)) (node (lf 11879653513) (lf 62127843434573) (lf 68727597867061) (lf 126457662455886))) (node (node (lf 774704907479523466) (lf 3959840787) (lf 66526426865689) (lf 3178789)) (node (lf 5838659603) (lf 846779546229620890) (lf 123709890961569) (lf 3408225)) (node (lf 6509830173) (lf 7181279307) (lf 68727060930637) (lf 85772107743256)) (node (lf 102815948431499) (lf 114912858284177) (lf 2039929) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 5839151123) (lf 14020102025498824769596)) (node (lf 1187857) (lf 16443187381) (lf 9150593986187843240136) (lf 3506487)) (node (lf 7969822190145161576596) (lf 1630279) (lf 15638257863) (lf 3244397)) (node (lf 1368103) (lf 14027432139) (lf 62129722695729) (lf 1425454))) (node (node (lf 110510650499207) (lf 96218744414351) (lf 14832836821) (lf 8658034801)) (node (lf 1812127763) (lf 66524279021593) (lf 8389369933) (lf 3162439)) (node (lf 3959644171) (lf 127008023109831) (lf 132506789404873) (lf 3342709)) (node (lf 1035927981128999046) (lf 1504246261309030414) (lf 7852548179) (lf 136351925076026))) (node (node (lf 13624254603) (lf 132503030800529) (lf 972895731106496662) (lf 3383707)) (node (lf 117108257235091) (lf 1414163272303001642) (lf 1135028616360984732) (lf 3490135)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 130307900137643) (lf 3506559)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 139104664330421) (lf 138552290541646))) (node (node (lf 3154255887) (lf 102816619585683) (lf 123709622509781) (lf 3326245)) (node (lf 84023517546404981246148614) (lf 68723570860077) (lf 1013430876934635680) (lf 3309923)) (node (lf 53328528777241) (lf 7181262859) (lf 13429788193594314162220) (lf 117657945423896)) (node (lf 129204361715851) (lf 132506252353741) (lf 13872528070710125199448) (lf 138554169589866)))) (node (node (node (lf 4765048839) (lf 15906218125) (lf 14228807826) (lf 139104664395965)) (node (lf 114908697043081) (lf 31339772796951) (lf 6241738779) (lf 3391803)) (node (lf 1269787) (lf 56630687948871) (lf 15503777959) (lf 3375473)) (node (lf 56628003266567) (lf 15906513101) (lf 13577312604388730732592) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 96218677297294) (lf 14832803989) (lf 3187075)) (node (lf 5570256915) (lf 136901614297269) (lf 68725987057741) (lf 3342667)) (node (lf 102265051635858) (lf 963883583378350214) (lf 132506789159081) (lf 3449251)) (node (lf 3825606697) (lf 113813078204559) (lf 203417436569682) (lf 1835104))) (node (node (lf 11476885643) (lf 1080961229026295952) (lf 48934106603545) (lf 3522841)) (node (lf 954862087519248530) (lf 103916399648939) (lf 70925010313297) (lf 3440987)) (node (lf 1812127759) (lf 15638077641) (lf 129758144315562) (lf 100065222246416)) (node (lf 32438747488267) (lf 53331750363153) (lf 138554908508340) (lf 131955757547606))) (node (node (lf 3154239495) (lf 3825639475) (lf 136904298930391) (lf 3326251)) (node (lf 118207768879239) (lf 103916399599773) (lf 1013430876934635680) (lf 3457383)) (node (lf 88521223381137) (lf 129206375243915) (lf 139104127639757) (lf 131951596797976)) (node (lf 1053937981860438154) (lf 123709085524113) (lf 16712114409) (lf 1053937981860438154)))) (node (node (node (lf 10134610055) (lf 26941189316623) (lf 7852433491) (lf 139104597278908)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 190221686226970) (lf 3350935)) (node (lf 237595) (lf 12027664488512367419398) (lf 62129454243913) (lf 3359091)) (node (lf 100617059377319) (lf 8707854109071898132620) (lf 132507057856689) (lf 131953610063926))) (node (node (lf 1812062219) (lf 62125695688721) (lf 48934106587159) (lf 3293443)) (node (lf 10403111059) (lf 136901614182553) (lf 139103322218709) (lf 3490127)) (node (lf 121506840682651) (lf 1646665) (lf 1117024664621220008) (lf 3391869)) (node (lf 12416524455) (lf 114363102445710) (lf 2007157) (lf 2031736))) (node (node (lf 86321394720907) (lf 3959857203) (lf 66526426882121) (lf 3473695)) (node (lf 3691192343) (lf 846779546229620890) (lf 12987084341976316444704) (lf 3244381)) (node (lf 157231907782670) (lf 15638012041) (lf 62129722712141) (lf 123154966773776)) (node (lf 10994520702001000833034) (lf 132505178595533) (lf 1892567) (lf 136354475212896))) (node (node (lf 96216999387275) (lf 3825639445) (lf 136903762043033) (lf 3522863)) (node (lf 1253401) (lf 139100905906333) (lf 1884387) (lf 3342697)) (node (lf 88521156264080) (lf 128656686538890) (lf 132507057627309) (lf 1277980)) (node (lf 4094009387) (lf 8265082710607389065360) (lf 136905641238745) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fde3ad823f0f1d 0xef23fcc3550619 0x8923fdc3c1069a 0x1d1c32c47fd80de) (w 0x1dce23587728cb3 0xef23ffc12b02b1 0x200e043880187c2 0x1dce3f387730fb5)) (q (w 0xc32402c12b0f51 0x1d1c33c480788fa 0x202628e85ee8cf3 0x189a405c6590dc9) (w 0x1b92406c64f0e8a 0x1d1c3a2480f8e8e 0x189c409c6e51023 0x1bda40bc4e3102b))) (q (q (w 0x206628686f78c92 0x189c408c8110e65 0x20761c787f89037 0x1d1c38b481f877e) (w 0x189c2cd88218e8a 0xf841f3830c9047 0x209e3268662904b 0x15b435387310e1d)) (q (w 0x7b411b456d860a 0x20ae0ca82229053 0x189a33cc6790e2d 0x19343a8482d8e9e) (w 0x56a331c6630c4e 0x207c1e0482f8256 0x20c60ec8224903f 0x1832419c3eb077d)))) (q (q (q (w 0xbb631485c705da 0x171e0b580df02b9 0x20d6105820d0c39 0x169241bc1790f6d) (w 0x15c42a848398ae2 0x1f0417d87a49077 0x1cfc3a086e6907b 0x21061f484f4907f)) (q (w 0x42a421c2fb05c5 0x1bac37448458572 0x1af638d86bc908f 0x1afa424c3f509e9) (w 0x191c34546bf8dd6 0x1a2e3a386d28c8f 0x192c34d484b8dca 0x1a5e3a086968d37))) (q (q (w 0x1a6c36d484d8cb6 0x213e31687c08d37 0x1a2c39e4851906e 0xc1432186ac90a7) (w 0xf8c18648558cde 0x13c427a84c3097e 0x216619783b890af 0x13ca3a5c74b0c4d)) (q (w 0x120c18684c307ba 0xc3242dc8570912 0x201a42ec4c3097e 0x192433d480788e6) (w 0x4e4003813690bf 0x4e61ee830c826f 0x1cdc36548618f66 0x1114431c65d0d97))))) (q (q (q (q (w 0x1b1e3a386c690cb 0x191c32e48678e66 0x21ae05f80fc90d3 0x189c33d871b0e99) (w 0x19fa436c2270cf7 0x1b2c35d467f8c9a 0x1e5c22d87a090df 0x1d0439f48718f32)) (q (w 0x192e325866090e7 0x614349873b0cd1 0x21d635183048cc3 0x190e0c286430cdd) (w 0x19be32287210b75 0x1a2243bc1ed0aad 0x98c16848798d2e 0x21f61fa885c90f7))) (q (q (w 0x1b2443fc7410da9 0x220e31487be9103 0x1efa442c325077d 0x1af432f48878c5e) (w 0x1f7a445c3af1113 0x1efa446c62d0c52 0xc32447c7b70c62 0x224627983b90722)) (q (w 0x1aea449c86502b9 0x147428548958e6e 0x226627d87dc912f 0x226e04481eb0465) (w 0x16a42d383570a79 0x1d3e375874e913b 0x16aa44fc66302b9 0x1c62450c35506b6)))) (q (q (q (w 0x12c43f046498c92 0x14bc1b047198f0a 0x1d1c38048a387ca 0xccc1df47018e66) (w 0x229e201844e914b 0x1a64454c7370e45 0xf041c7837c8d33 0x14c04f48ab877e)) (q (w 0x1d1c38f48ad809a 0x169c1cb85848e3f 0xcc41df47478b56 0x22c62e0860e915f) (w 0xd82322c6450e7e 0x1ccc2fa41cd839a 0x22d61e183be9167 0x22de141828b05c5))) (q (q (w 0x199c45cc7390c69 0x76c45dc1850002 0x1d0439048bd83a6 0x23060ec8228917f) (w 0x1c8639087410de5 0x1f62461c35d0075 0x1f4a462c7e70bbe 0x1f4e46285d90bb6)) (q (w 0x18d631b86350001 0x16ea31bc34d0675 0x18dc1de48c58b82 0x8240fc46378782) (w 0x2326131829a918f 0x1a72465c3e50619 0x654286464d8c9a 0x15c02c85588d3b)))))) (q (q (q (q (q (w 0x7442ad855280af 0x176c2e087de919b 0x14c02a8558919f 0xf6411f859a91a3) (w 0x23562b8855291a7 0x8d246bc5bf0c35 0x7b411948d98052 0x21e643c829891b7)) (q (w 0x13fa46ec5710c35 0x178427f48df8bb2 0x238e21885d491c3 0x239640380f3089d) (w 0x239e25185bf0c3d 0x186a474c71b0e0d 0x8ca475c6210522 0x8ca476c20b041e))) (q (q (w 0x940d748ef837a 0x23c61198237037a 0x1c0a479c2890ba9 0x23d634487038e82) (w 0x160a47bc3e5077d 0x1cdc38248f98b42 0x1c8e2db85470e46 0x169247dc52f0b49)) (q (w 0x10d431048fd8ab6 0x1ad639c86b491ff 0x1ef2480c3e909d9 0xaac3df49038b56) (w 0x241e2ae8598920b 0x218239bc7370de9 0x1dfa430c7b307c6 0x10bc186490985e2)))) (q (q (q (w 0x243619283b89217 0x14f2487c18b04b1 0x24462d285a90392 0x244e23784750619) (w 0xc3248ac4870619 0x118c2f94917869e 0x95c0c382549233 0x95e12d82e884ab)) (q (w 0x1ee448dc4fb0f75 0x10ae2158416923b 0x4e248fc8e90a95 0xfa41dc413987c6) (w 0x193c39e86109243 0x445c86a28c23 0xfd4186464f860a 0x13d41ca84f08d47))) (q (q (w 0xc1c18584911173 0x215642a81849247 0x2496279835509e1 0x138a493c4310c35) (w 0x1bac38e492987b2 0x1e3403787568e3b 0x1e3607081588eaf 0x17ca495c7410cb5)) (q (w 0x1704408c6271022 0x24be40a84de925b 0x126c498c87f0e91 0x18b425489338c4e) (w 0x24de2ef84fe926b 0x24e61b2836b0c9d 0x24ee14d886902b9 0x13b4278817b0801))))) (q (q (q (q (w 0x161249ec30b0612 0xb342de493f8736 0x184436949418a9a 0x15742a346118936) (w 0x250e29685aa8da7 0x1ffc36ac92b0da9 0x193a495c12b093e 0xc32202c40f080a)) (q (w 0x24524a2c4890906 0xfbc35149158902 0xda408f849e8d47 0x1694109893e928f) (w 0x1c6c36c493f8b56 0x1c1e2a6849b0e0e 0xa44170471b86d2 0x4740ac49498512))) (q (q (w 0x2536254849e9297 0xef2477c8ef046d 0x137a4a7c05900a2 0x1ada4a8c49d1096) (w 0x41b886410d3e 0xdcc2bb855092a7 0x1ba638e86e892ab 0x57238ec8690535)) (q (w 0x164a434c44310c6 0x12ac4974957879a 0x2196432815892b3 0x1b3a4adc3c909c5) (w 0x11143a7c6270e9e 0x257e3a4862692bb 0x1d224b0c4a9125d 0x1cfe313873f0e82)))) (q (q (q (w 0x1ab418247418c16 0x1d2639e860c8d5b 0x1d163a2880f09b5 0x2572367c6eb0d9d) (w 0x19343a8480f81da 0x259631382d512c7 0x1d44348c6a10d21 0xee214dc6270536)) (q (w 0xb424b3c3bd0046 0xfa44b3496985e2 0x25b6348829e92d7 0x25be1dc89670675) (w 0x56240dc81b1011 0xe5c276497181da 0x208431349738736 0x25d628e85069043))) (q (q (w 0xc124bbc3630ab1 0x58408746a78d4e 0x25ee1b9896e92f3 0x127a4bec30d0272) (w 0x1aac182497f8256 0x2606102856c8d57 0x141c28681b50a55 0x1d163a28626836b)) (q (w 0x189a36dc6eb0db5 0x16c1bd46eb92c6 0xb424b1c5530aa2 0x225437a46eb8dd6) (w 0x189c40984e08deb 0x127244ac4a91027 0x13d2498c6271262 0xeaa4c1c4f3085e))))))) (q (q (q (q (q (q (w 0x14b42d24985862e 0x1c4445815a930f 0x202631788089313 0x24a2451c3271145) (w 0x130449e49298c66 0x18fe31f8000927b 0x2320c6410001 0x18ec00046398c72)) (q (w 0x631e80008c77 0x61231ec6670309 0x19ac0c246678cd2 0x61633681848cd3) (w 0xc12335c6a50609 0x1b1421343058d52 0x19b63a88626884f 0x195a313c74d0c4d))) (q (q (w 0x1ce435746578d42 0x194e39c86528d43 0x18e2339c7390ce5 0x1cec33346398e76) (w 0x19ae39d866a8ccf 0x1ca2352c7310dd9 0x1cc431d46a98e62 0x19a639886688c77)) (q (w 0x2353c7310d4d 0x1c5418240018e2a 0x18fe371863e860b 0x19da355c6e30d55) (w 0x1a7c34346778d3e 0x190634f86408d0f 0x23e2216c42d11e5 0x18b44b0469f872e)))) (q (q (q (w 0x1b1631688948d5f 0x1b8e22f84550d55 0x128422381570761 0x189c43f86cb0d7a) (w 0x2612376c95f0e96 0x21fc35c471586d2 0x61c29e85aa8e53 0x2444398c5850426)) (q (w 0x1cee09089688e73 0x21523a6c39b0b51 0x149442a4751868e 0x20842cc48958a46) (w 0x23ce43783b09043 0x244247cc11f12e1 0x22240ad49618af6 0x1541be48898762))) (q (q (w 0x16124b4c3bf0772 0x26162d285ab0426 0x262e30f82150b05 0x263607580e70c81) (w 0x263e18c83110c9d 0x13141f8817b09e5 0x264e02981f69323 0x56a4cac2ab1021)) (q (w 0x47c3c6499780d6 0x20862ae88209333 0x1884298820f04a1 0x266e2bd85a50b52) (w 0x2676416864b02b1 0x24e24c4c1651311 0x1ca424d499f8822 0x268639f860e8e53))))) (q (q (q (q (w 0x126c4d1c6db0df1 0x26961b483170a0e 0x1d024d3c6d50939 0x150c30549a98aba) (w 0x150e439849b0b6e 0x154001833b077d 0x25bc4d5c37d10e7 0x1cec2d9849c935b)) (q (w 0x16cc307473b8c1e 0x26be17d861e8b67 0x224d8c0e30885 0xc4449c49b38042) (w 0x1aac37e49b58632 0x3840b48868936f 0x190437f49b988c6 0x26f645f85b69377))) (q (q (w 0x1c424dfc57112c5 0x81c2b589c18d56 0x151c47486cc9387 0xda418b84fb0882) (w 0x1c0436949c5881a 0x1c062e084fb1012 0x1e324e3c03b0221 0x1acc19049c982d2)) (q (w 0x262c30d49cb8c82 0x1cea4e6c5cb1317 0x127239dc4b10242 0x18824e7c11f0962) (w 0xa442ea49d18522 0x275645486d693a7 0x24ca4ebc51b0b49 0x274c31049d986d2)))) (q (q (q (w 0xe442a849db8c36 0x151c100856e93bb 0x4419149df8a9a 0x27861e687448647) (w 0x20442f781bb0a51 0x1324265830c8a53 0x1c4e321871293c7 0x276c493c42f124d)) (q (w 0x279e09584a093cb 0x15aa4f4c55d0c15 0x177c48849eb8e1e 0x23f628d88fc93db) (w 0x27be1a8834d0b49 0x27c62d483570b4d 0xc8e1d683230755 0x27ce1c483850755))) (q (q (w 0x260214bc29704d1 0x14742c9859b071a 0xe341c285469303 0x27a62e089e893eb) (w 0x141a433c8670bdd 0xa1413849d793ae 0x27e617482e513ef 0x27ee1aa835b1071)) (q (w 0x7c44fec13305c9 0x3dc079800893ff 0x280e35184f29403 0x1102502c0eb1271) (w 0x7a42c34a07862e 0x164a504c5590aa2 0x11bc2784a0b8ace 0x15ec4ed4a0d9406)))))) (q (q (q (q (q (w 0x258c29784fe941f 0x186a508c5711072 0x15cc2a84a138af6 0x285e299830c942b) (w 0x11ee23d84710619 0x123624684850619 0x1fe621783950ff1 0x188250cc5730b49)) (q (w 0x187a50dc57905f2 0x9c250ec5cd05ea 0x287e17082e50186 0x19ce31e867303bd) (w 0x28863a588a90b6d 0x146c2854a2389f6 0xa4614885d6944b 0x289e2bc82ff0c41))) (q (q (w 0x942514c0350225 0x1a8c41c4a2b8412 0xbf417f818c945b 0x267e204899e945f) (w 0x2862518c40d140d 0x1d3c5184a198d46 0x28d612685ac9467 0x56251bc2150c3d)) (q (w 0x18c04f4a3981be 0x28ee2be861c813f 0x1cea51ec0af0c7d 0x54424e473b85e2) (w 0xd3c4b74a3f8886 0x8340f94a418772 0x291627d85069487 0x4ac24e4a47861e)))) (q (q (q (w 0x292e04080089493 0x1ad643a86b506e1 0x1722526c4ff0aa1 0x293e2db85bd04f6) (w 0xc324d8c45d1361 0x7408849cd939a 0x632528c33b004e 0x541904a5385ea)) (q (w 0x276a190c4430882 0x14c1de4a558aee 0x29661bc855914af 0x32250ac3731429) (w 0x1ac418f40cf819e 0x296e284866b002e 0x133252ec66b0d61 0x64c2844a5f8612))) (q (q (w 0x3b40ae4a618a4a 0x29961b183bc94c7 0x242a533c30f0a0d 0xd441dc4a698722) (w 0x29b61bc83bc94d7 0x1692400c3731001 0xdcc1dc4a6f8726 0x232e1ef88ca94e3)) (q (w 0x25ea486c3e51219 0x249c186497b860e 0x29d62b889fb14e7 0x29de183830b091d) (w 0x1cc253cc0ed0ffd 0x29bc4c247318726 0x1cc6398891094df 0x16f2341c68304d1))))) (q (q (q (q (w 0x124c4ef4a7b84b6 0x29f63a7844093bf 0x283a53fc6cf0e4d 0xe5c1864a0f8616) (w 0x2a0e18585829503 0xf6449486e90b35 0x2a1619483be8dd3 0x1102543c40d0885)) (q (w 0x14742cd4a89881a 0x38420688689517 0x126c440844690d3 0x2a3e0708a8d881a) (w 0xb4a548c74f1511 0xd3c4b4469b8d36 0xd3c4fd89689527 0x1a1c35649fb860e))) (q (q (w 0x2a5613d82690d0f 0x13d4279848710b9 0x2a662fc861a952f 0x1ca61b487290e29) (w 0x1c2254dc59d0c35 0x19341694a9d8d7e 0xc341cd85a4953f 0x16942ff861a9543)) (q (w 0xf7448a4aa38af6 0x1cb631f872c954b 0x191626f86450dcd 0xb92373c1210939) (w 0x7b41744aa783d6 0x2aae2e087a09553 0x2ab609281290c7d 0x2abe26284c10619)))) (q (q (q (w 0xe2c2b74ab189da 0x2ad61b988029567 0x2ade172828505d1 0x8d255cc5110461) (w 0x92c1194abb8106 0x2afe0f682e4957b 0x2b0628885a30469 0x2b0e47781af046d)) (q (w 0x8da562c2850c3d 0x224a563c235118e 0x286448a489381c2 0x92c11a4ac98902) (w 0x137c425849a9597 0xc5c4798a309097 0x1284440844091e7 0x154c1c9837a9103))) (q (q (w 0xfac2794acd8ab2 0xefc1c88916959f 0x4c40a44917877a 0x177c4384ad185f6) (w 0x21c11a4ad38bb2 0x145e28b81ae95ab 0x2b5e0a580bb029d 0x8c256cc1c3035d)) (q (w 0x30c1704adb8346 0x83c2d44add85ca 0x1b943638a8695bf 0x47c0ad4ae189ba) (w 0x2b960c7823695c7 0xefa4ebc6f713ad 0x1422573c331010a 0x19a574c7050e6e)))))))) (q (q (q (q (q (q (q (w 0xf941dc40678422 0x1c8639085b68423 0x2272575c28904e1 0x2ba244ec187048a) (w 0x3040044ae9831e 0x2bbe2b2860c95db 0x27e2578c1ff1175 0x98c14c4af383d6)) (q (w 0x2bde065810e95eb 0x1542168c87905a1 0x43243cc5591486 0x98c2dd4a4386a6) (w 0xa7c0e882568b77 0x13fc2aa42578446 0x297652e831e8aab 0xa4257cc67f0445))) (q (q (w 0xca447b42918c2e 0x26141a883be8c2f 0x130409c48f787ca 0x29a4279498589ea) (w 0x19ac36183da95f7 0x19ae27d854887b7 0xcea361c32710b9 0x19c40ce4afd86a2)) (q (w 0xd3c19d419d8c72 0x2c0629985a495ff 0x2c0e2a983930ab1 0x1d7603d806f0eb9) (w 0x110a582c317075d 0x5b43ad4b0781da 0x12ec26f4b098f6e 0x2c362ba85529617)))) (q (q (q (w 0x2c3e0b080a91611 0x133a49dc0ed1275 0x2c4627684f5027e 0xec2589c3cd0759) (w 0x2c563e587e5062e 0x1eca4abc63312ad 0x18fc33a4b1780f6 0x26ca58dc1df1633)) (q (w 0x26ce119823100a2 0x2216fc27105bd 0x2b744d94b1d83d6 0x2c860f18b1f85ca) (w 0x2c8e30e84350ba9 0x116c3da4b258c42 0x2ca620687b4964f 0x2cae3dc83170f69))) (q (q (w 0xb82596c8e11599 0x6fc1184b2f8516 0x2c8c50d4b31838a 0x287a50dc2f90af2) (w 0x23fc2ea4b2385f2 0xce019810c91ff 0x2cce11b81e5158d 0x154a59ac57d1139)) (q (w 0x23b41724b378af2 0xa0c5974b3983c6 0x174e47f85d2965f 0x1f2e1e783d90f95) (w 0x1e2e25484ab0f15 0x169a47fc6a30b55 0xda41d54b3b8ae2 0x2cfe18b8794967b))))) (q (q (q (q (w 0x10125a0c4fb0f35 0x160a5a1c36b06ca 0x7b45664b458736 0x2d1e0f68558959b) (w 0x133a5a4c5010a31 0x1c625a5c3070612 0x2d1430f47198f16 0x2d361478b458c3a)) (q (w 0x2d3e11881ed0e8d 0xc320d0c1a11575 0x13321f8c3f107ee 0x10d44f1839510ba) (w 0x2d460f28b0c899b 0x6dc13e83890ea1 0x183430585930406 0x1382101c62b0b2a))) (q (q (w 0x14742ca4751879a 0x2d4e01b810c8b2b 0x2d56220886f0755 0xa5e13b80b1052d) (w 0x27462b889d111b9 0x133630e84cd0c41 0x18725abc52d0b4d 0x13b25acc5cd05ea)) (q (w 0x173430d4b5b8d46 0x2d7e1b4849e96bb 0x141a5b0c3f90619 0x7642a447218e42) (w 0x2d9602c813a96c7 0x2d9e1f580870779 0x22343f086310fe9 0x213e42787b6911b)))) (q (q (q (w 0x12ac4cc880b09b9 0xbfc31244dd88ba 0x2064313480b93c6 0x118c3b5481989f6) (w 0x10343734b698f5e 0x2db61ab853e96d7 0x2dbe22d84630ee1 0x2dbc3bc845d0fbd)) (q (w 0x1f44235876e8ef3 0xc24185840096df 0x1de45b787d896e3 0x1f661b487ee8ef3) (w 0x1dd25b7c7170b25 0x8c23bac7dd08ba 0x2c9c3df4b7380a6 0xea593c5dd0bc6))) (q (q (w 0x2dcc11a4b7586b2 0xc1c4a2884896e7 0xfa41fd875c96ef 0x2a1c53f85bc96f3) (w 0x70c11a4a7f881a 0xc1c47b41c38392 0xc1c1be87fa91ef 0x28e60b18a3896f7)) (q (w 0x2df63cf83cd0f29 0x4525bfc91309e9 0x1ec3ca4b8181a6 0x1ab403986409707) (w 0x2e1e2e7830c970b 0x2e2624682bd1701 0x14f41ad835f0229 0x1a7e109869e9717)))))) (q (q (q (q (q (w 0x10aa148c4350521 0xa428b442b818a 0x2b4e2f08ad28a2f 0x2c02483c62b120d) (w 0x18a44584b8d87ca 0x26660b189989163 0x1d424fdc35513f5 0x62c50d47518c66)) (q (w 0x27b62ed89ec9437 0x137248bc42f122d 0x18bc40d44dd82c6 0x24b6314892c9037) (w 0x27a24f0c63313c1 0x1fe448b49e98c5e 0x2bce0038af2971f 0x2602508c3071421))) (q (q (w 0x8342c149818c5e 0x18ec328807c9723 0x2e5627d85089727 0x144e014851315b1) (w 0x153c02d820d03f1 0x1f3c18b87e8972f 0x2e6e5bd833a9733 0xac25cec05b0c6d)) (q (w 0x7ca158c6670d26 0x199e2a9855100b6 0x161a349c2730545 0x2daa5cfc5531606) (w 0xde431b4b6b8946 0x2a1c3e84ba18006 0x2e961b484a09747 0xce25d3c3690a99)))) (q (q (q (w 0x13b43db4ba98612 0x2eb600281349757 0x8c25d7c0bf0269 0xe740344bb183ca) (w 0xe761d9855080d3 0xabc42a4bb38b52 0x2fc0d682a2855f 0x15f431041ad800a)) (q (w 0x2ede20685b6976b 0x174e2be85d31475 0x1fca51dc26b0319 0x23641e04bb98b82) (w 0x16409a48d98116 0x2a1a5ddcadd05ca 0x13ec4ba4bbd81c2 0x14ec1ab8a6a977f))) (q (q (w 0x2f062758a4094d7 0x2c7a5e1c51d0be1 0x4643204bc583da 0x10c42e841198236) (w 0x174604182368237 0x187a5a6c18b1699 0x241a216c42d0856 0x118c543490787a2)) (q (w 0x2f265978a1e978f 0x2d145928a830ba9 0x2e7c10985529507 0x18a439f88b09797) (w 0xa4427386028e7f 0x2cbc598818c8523 0x22c617a82e289cf 0x2f3641686bf0761))))) (q (q (q (q (w 0x1c45e7c663105d 0x2f4e0f18adc97a3 0xa625eac3690f89 0x23d60ca8b6311ea) (w 0x23d2495c3691255 0x26da47ac26309f6 0x6e42958387083e 0x15342de85b9068a)) (q (w 0x23d411185090a1a 0x1bdc42f84fb03b2 0x1a2445f868d11d2 0x1a260ca82630532) (w 0x1a36071845d15c1 0x1e643b4845d10d1 0x37c3b748f59276 0x1034394476f81da))) (q (q (w 0x24ee31888128e53 0x5be0b8816f0ea5 0x1df20b8c631102d 0x3843d34753823e) (w 0x3843cb476b8ed6 0x2bd23b4c76f0ed2 0x2be4336476f832a 0x26de1f685aa8f2f)) (q (w 0x2bc2570c0ed0539 0x2be611382230082 0x88a59bc1e9166d 0x3dc0044bd783a2) (w 0x213c2e6888e97b3 0x2ede27c8bb697b7 0x16ea5eec0730c7d 0x1fdc3de45bb881a)))) (q (q (q (w 0x1e740ca87e297bf 0x94a418c2271062 0x94e05280a1038e 0x2f8615e82bf0319) (w 0x206a34dc69b093d 0xf4c5054be38b82 0x7ee0fd8b9e87a7 0x282e25b84b30d59)) (q (w 0xb8a4adc46912b5 0xa9c3214be584da 0x163430546438552 0x2fa6098800897cf) (w 0xb8a5f5c05f0289 0x1ac1df4bed8262 0x15b61c6856c97df 0x29725f8c8e90a91))) (q (q (w 0x27aa5f9c46508d2 0x2a7c33649eb8cd2 0x924122818c953f 0x2fde1f584f497eb) (w 0x13d427884c107e1 0x2fee4c8894517f3 0x25125fec0e90c69 0x14c459d4bff87ba)) (q (w 0x300e06580fc9803 0x2b62602c6d5128d 0x4e42764ad98042 0x107e20f85c8980f) (w 0x172615f85350c05 0x13da604c53311fd 0x12042784c0b87e2 0x16fc46e4c0d9406))))))) (q (q (q (q (q (q (w 0x13cc24183f0981f 0x98c3754c1189e2 0x30563178bc29827 0x14aa512c30f1449) (w 0x14ae284850d068a 0x16a4450839b0619 0xaa40c88298982f 0x8a40ab829e9833)) (q (w 0x307615488ba9837 0x183a5fec0e517f9 0x245427a4c1f8952 0x308626084c50272) (w 0x13cc27a84c51229 0x308e2e588ca898b 0x107e2dc841f0b79 0x30965fe82a70c79))) (q (q (w 0x16a25eec07717b9 0x2ff431e4c278ae2 0x305e2178c168c7b 0x13c2614c3e90b55) (w 0x84c2ab4c2b90ba 0x15fc50b42138412 0x2d822abc5a90b56 0x285e2ab857f87e6)) (q (w 0x2d86147828b0c39 0x1892616c4fb0b79 0x24ba617c4a305d6 0xfe447d4c318946) (w 0x1c4e389856e9867 0x30d629783f90b55 0x1532411c51d1045 0x13ec61bc95f0e06)))) (q (q (q (w 0x30ee37f852a9873 0xc3261ec07b105d 0x27ec4d54c3f8a6e 0x310e48a84f09883) (w 0x2e02608c17d1821 0x1abc3e04c45856a 0x312625487f4988f 0x26da4fec1eb13f9)) (q (w 0x22c11a4c4b8a62 0x313e11a878e989b 0x1ac0c78c51843e 0x1c744b84c538472) (w 0x224477471d81da 0x315e0618aea98ab 0x174262cc0350221 0x63c41445d183da))) (q (q (w 0x1e3c58b889e98b7 0x317e045823698bb 0x9c2630c06b14c5 0x12a44d04c63817a) (w 0x14d412785aa9343 0x24143b64c6587da 0x1b6c21f849c920b 0x294e17c8a5298cf)) (q (w 0x2e12436c19510d9 0x104420d838300ee 0x209c24e849f15c6 0x19b4497887f068e) (w 0x47c255895f1026 0x2e161878a888837 0x26724acc45b12b1 0x319e497882d18ce))))) (q (q (q (q (w 0x267436784950885 0x205a634c82d125e 0x12a43b24c6b879a 0x31b6413815a8ecb) (w 0x2b8a637c6350e19 0x12d43564c05980a 0x4ac63344b58972 0x319e095899c8973)) (q (w 0x193a5dac2ff1769 0x192c5714c71824a 0x183c1c589c298e7 0xe0c24f49c38c16) (w 0x129c4af881310fe 0x2fa60998be898eb 0x2eb263bc0630295 0x30c40a54bad8006))) (q (q (w 0x31e635787a29863 0x31da63dc12b0f21 0x2b5c5b24c7785fe 0x3540a34b65873e) (w 0x31fe069810a98fb 0x8a2514c2b91451 0x93c625467b8cf6 0x2fb61378bec9897)) (q (w 0x32061278537136d 0x43c085835d13c5 0x321602f80a09907 0x18c0f485750431) (w 0x2d965b2814a8433 0x321e21784370219 0x43a644c2fd0319 0xf2440b4c8b81aa)))) (q (q (q (w 0x1ac0524c8d88b2 0x12943564c8f8472 0x1d1a649c4a71923 0x1fba64ac5a7042a) (w 0x20f43bf4c978952 0x326e2e08a209933 0x1ab2330c6610565 0x5540ab864118ea)) (q (w 0x234264ec07300ee 0x59c3bf4c9f89fe 0x16f434c82d49943 0x328e255877e8d33) (w 0x28fa652c57b130d 0xdbc2504a3f881a 0x182a654c129194f 0x8240c6485390a6))) (q (q (w 0x2e52656c1c91957 0x28c43f14caf832a 0x5ac3b64cb18f92 0x11740708c689967) (w 0x89c293819c98d3 0x1d520cec23f0b36 0x5be0b7876702e6 0x2e820b9c5710ccd)) (q (w 0x4ac3ac459b91a2 0x1d560ae815900de 0x22ca2ebc4350bad 0x1d9e28e8759901a) (w 0x2dba459c32f103d 0x206c4f0880d0c0e 0x1d1a5b7c3cd0a3a 0x8ec0c24cb58a62)))))) (q (q (q (q (q (w 0x676009819c996f 0x672469c51d11a5 0x56c11381270246 0x1bc11f83d9113e) (w 0x234c416864b02da 0x203433687170cfe 0x67611f86e88247 0x1562374c5dd1649)) (q (w 0x85c0344cb99776 0x85e10d8bde80d3 0xf4a5a6c28b1699 0x18bc2ca43d38c56) (w 0x86612682188b2b 0x174a469c62f11a5 0x30c0d645d38316 0x2f7e1848c08835b))) (q (q (w 0x26825fdc17717f5 0x18c44ad49a18c5a 0x30263168c1e92b7 0x208210cc2f70431) (w 0x93450b48218c56 0x106e0b3841a942f 0x1fc43eb8bb91231 0x8340c647778eee)) (q (w 0x21fc45f85429233 0x13d44c184908a87 0x307e0b28ae29773 0x13d265dc4a31821) (w 0x120c5014cbd928a 0x2ee2660c4f1197f 0x2a4e49184f51526 0x225cfc215173d)))) (q (q (q (w 0x116c3d44cc384de 0x434147a78f4e 0x1ea611583bc8d07 0x1eba662c85d0c41) (w 0x5b44944cc78f4e 0x3326187897482db 0x1f02665c3cd1609 0x2f8e3dc87bd17c6)) (q (w 0x1ed2666c5c11341 0x2c9c5f14ccf950e 0x33462f187b497c7 0x2045d04cd388b6) (w 0x27f45f680089743 0x31a43da49fd85f6 0x1dfa5f6c76d0bc6 0x335e0998cd58836))) (q (q (w 0x30c25f6ccb317d9 0x1dfc17d817700be 0x6743ad80090836 0x33520cec7b90a3a) (w 0x67413782e305f6 0x4c466a419d8f1e 0x1e3c0ce8cd70012 0x30c615c8c58833b)) (q (w 0x2a0a0cecb270339 0x9ac00489ff03ce 0xbec17282e304de 0x1dfa62cc1670efe) (w 0x335e0b38cd597d2 0x2f8c5f6819d18b2 0x2fb620d8786833b 0x1ef262cccc305c5))))) (q (q (q (q (w 0xf54648419d833a 0x138c26f86411923 0x94a66cc46b01b6 0x1dfc0bb805f18ee) (w 0x137c1e184a30956 0x8844b24cdb89c6 0x297464e88970162 0x336c22d846508d2)) (q (w 0x1ac03b8cd90eda 0x1cdc3ad882f187a 0x48c63a86e50c96 0x319c406882d0e96) (w 0x1e3c3dc87a50256 0x2045364123807a 0xdc4f18c7694db 0x48a64ec0a104a6))) (q (q (w 0x48e5f1819d052a 0xf844f18c7d0619 0x17c0408c9d07ce 0xebc2f18b2a98fb) (w 0x31f458b87b3079a 0x1d6c65981670efe 0x20b438b86bf11a6 0x5843c787b9101a)) (q (w 0x138a091cbe30246 0x3bc22d84b91922 0x336432080010caa 0x192c417807700e6) (w 0x20344168c750dca 0xa5425cc12b18ce 0x2405587a50f1e 0x31dc64481488cab)))) (q (q (q (w 0x31f601a803713c6 0x63403182ff0289 0x31f408582b50572 0x3c40b3877f0196) (w 0x19540b08cb31612 0x6745f184d10012 0x5dc08541238246 0x32c63e46558196)) (q (w 0xeec52387ba9923 0x31ac1e187b314da 0x1d2c39b851d02e2 0x1c5c469875b164e) (w 0x1443dc878f101a 0x2ac25c43bb80b2 0x1e3c14a83bb0012 0x278c31143bb8f4a))) (q (q (w 0x284129820f006e 0x16541e1855b014a 0x94e40687171046 0x94c11e823b0561) (w 0x1d6440d82810b7e 0x1d6c07f851d052a 0x1e3c406871711a6 0x1dfc0b08b270f72)) (q (w 0x12c0288cb302ce 0xd40d641678776 0x2fc65981370caa 0x1c5c15288d30eb6) (w 0x24593880d0eb2 0x1ee428e83bb02ce 0x2f8c0ce81230f1e 0x110466841238f7a))))))))) (q (q (q (q (q (q (q (q (w 0xefc18789750b5e 0xf0c3d9875b010e 0x206c0b88c6b1252 0x20b4367880d0dca) (w 0x1ee4593874b0e6e 0x9bc17441678246 0x328c497419d83da 0x3432980ee835b)) (q (w 0x31d4571899d10ea 0x3be416864b0f06 0x3282129c9fd1941 0xa14143816117d6) (w 0x116c543428184e6 0x246c2cd87b28777 0x63c2858509062e 0xeea25cc4ff0546))) (q (q (w 0xa0425c862381b2 0x1b3c3da84d11612 0x14743a58737105a 0x1ed422d8767054a) (w 0x243dc82530bc6 0xa0617d8c5884a7 0x1d9c1528c7d0ca9 0x178c06587b508b6)) (q (w 0x3c465084d11612 0x94c3dc81611966 0x48e0b3812317c6 0x188a129c1331941) (w 0x188e3da882d0d9e 0xa141438c83029d 0x1c0b084b904e6 0x188c3da8ca11966)))) (q (q (q (w 0x1ed422d8767054a 0x9ce3a587370a3a 0xa163dd8ba50f65 0x94c3dc85e304e5) (w 0x230c08542538096 0x15e46444273821e 0x1424493861f1236 0xdc0c7848f13c6)) (q (w 0x1954151810f006a 0x206c15285bf0bc6 0x14743a587370ece 0x13445848cb302c2) (w 0x2ec66987b91942 0x94c00480c3017e 0x30e0b38be30246 0x194464683d700f9))) (q (q (w 0x39c320863b0d5a 0xdc050407d801a 0x1efc06187bc8247 0x1ed44ac877e8187) (w 0x190418a8c9282cf 0x3ac0738a8909be 0x1ee43da845b150e 0x193a129c8470d9e)) (q (w 0x2a2407580e7062a 0x156c2a543d7950e 0x188e36783d68973 0x94e01e82531059) (w 0x94a31dc05b14ad 0x103442542538bc6 0x1f0459386ae8ca3 0x1d9e2068c2c8ca7))))) (q (q (q (q (w 0x178c0b382810ca5 0x674004416784a6 0x94e49687c0833b 0xa063dc88190f75) (w 0x1b3c01e83d70fd1 0x194e25384a5105a 0xf5c3d58c3d0f8d 0x2a241878a0f12d2)) (q (w 0x128c367864b007a 0x5c41e184a7094a 0x1abc4978653105a 0x59c3c787b508b6) (w 0x5ca329c5e30186 0xf5c5cc8bed144e 0x13fc01e8a591512 0x129425383c308b6))) (q (q (w 0x24bc0b886cf0946 0x116c3c7882d0d5e 0x59c32985e30f6a 0x1f441746538186) (w 0x1294311882c80fb 0x188e01e892f094e 0x2a1c311807d0f55 0x192c36784a5094e)) (q (w 0xf4416892f02e2 0x178c3da845b0436 0xc3201ec65302ce 0xd0454a407d92c2) (w 0x103454485bd1442 0x1d2c454882d0d9e 0x138c25284a719a2 0x2034372829509be)))) (q (q (q (w 0x1eac3d684fb0156 0x188c2f18cc68c47 0xf5a311c00909a2 0x194e2068cb11952) (w 0x2a241878bef105d 0x1b6c32586530786 0x137c25384a509c6 0x1b3c3da880d0dca)) (q (w 0x2e144b44653905a 0xf432986228f5b 0xdb4250465382ce 0x1a8431a8321025e) (w 0x2a2400a834110ea 0x10343f180ab150e 0x1b3c3da86530012 0xf4311882d0db6))) (q (q (w 0x137c25384a509c6 0x178c0b3880d0dca 0x116c623436d99a6 0x235410585d28c47) (w 0x188c668465382e6 0x59c27f86531047 0x24420b3c0c306da 0x25a41dc83070726)) (q (w 0x32c4654863486db 0x541a0887506da 0x10345438a89061e 0x129c00480ab0786) (w 0x205c36786db094a 0x116c061882d125e 0x1ed2417c03d0f6a 0x2ecc11a484b8c46)))))) (q (q (q (q (q (w 0x6341bd8249033e 0x15c42a889d1141e 0x230c25186509187 0x2cd42b8855106c6) (w 0x1ed422d882f1096 0x13fc0618167007a 0xc2c1ef807c807b 0xf62f1803c82cf)) (q (w 0x1946124819f0461 0x5ce46a820b02e5 0x2b12417caa718b1 0xd4c08842898512) (w 0x2cac3d9484b869e 0x2409981ac9253 0x4c40d64959807a 0x12720d6c03d12b2))) (q (q (w 0x12ac4ce86db0166 0x178c3c1882d01de 0xa54004813301df 0x11ac22d803d022e) (w 0x1e0e0d6846908ca 0xa543c1813101dd 0x11ac22d803d022e 0x3be0d6846908ca)) (q (w 0xf5c25083690f8d 0x18920d6c40d1962 0xc1c3d643d785fa 0x1eca3c1c36d0676) (w 0x6b23d6c7b91466 0x1e0c2068cb1194e 0x20b436d86cf094a 0x24bc40b83890786)))) (q (q (q (w 0x30c01e8cd3022e 0x127a0d6c5e30f6a 0x128c26f86e50d16 0x178c3da88c308b6) (w 0x15c2a8889d06c6 0x45c0d685710ca6 0x30c41184ff007a 0x14431b403d81de)) (q (w 0xecc1bd40ef80b2 0x2841a9833a835b 0x1eb41f6808106da 0x13445848ca100be) (w 0x116c01e80c302c2 0x28fa3c1c0090f6a 0x290a411c7c10952 0xfb41b6833b069e))) (q (q (w 0x3c4065845b0f5a 0x32cc5848ca10f6a 0x58406184d10f06 0x28a40c64783807a) (w 0x32417984150852 0x3c410c826f18b2 0x21fc411489d8196 0x208e3a5895f0d96)) (q (w 0x2e84004889d0ca6 0x1e0c3da845b0f5a 0x32cc27f81610186 0xf465084d11612) (w 0x2ec08647838bc6 0x2419d834f06a6 0xfb432980ef06da 0x116c3d680d91046))))) (q (q (q (q (w 0x13fc0b087b50776 0x1b2c2688b091966 0x1e0c2f18cd70e96 0x2e9a1a9c03d0186) (w 0x1e0e3d983bb89f6 0xdc19d48238f76 0x21c1f683bf014e 0x32cc0b087b50f5a)) (q (w 0xcee2688b090496 0xcea3d6c0871579 0xd4c01e8cd30bc6 0xfb41df403d8186) (w 0x1efa1a9c30f0677 0x22c563489d807a 0xe41b048c3834e 0x11bc23a807c8073))) (q (q (w 0x244a03ec3e908ee 0x15cc489495986e6 0x11d44ac88591222 0xcac22748599202) (w 0x27f60f58ac292c3 0x1e4a4fbc9f705d1 0x18a43f94a27920a 0x18ac3f8462f8c5e)) (q (w 0x1b545244a438c52 0x58c3b64a478ffe 0x65433d41638efe 0x1d361ca874c8cf7) (w 0xe6e1ca839b1221 0x84e1c882130e99 0x64e15481930539 0x1fd252bc62b0f79)))) (q (q (q (w 0xda4369462f8c5e 0x2a560be84f494b3 0x221c3de4aa787ee 0x2b1665087b6910f) (w 0x2b1e06580f30219 0x297a59ac57113e1 0x18cc3de4a5f860e 0x11d623a885c9733)) (q (w 0x18ba441c8830f81 0x19ec3c9462f9486 0x32d2521cb170f72 0x6ac55d4ba1830e) (w 0x2ece23c84f49577 0x89252bca570f81 0x8e45eb4be38eba 0x1dfc60287ba97af))) (q (q (w 0x1a96352870e97d7 0x2fb62b884cd1221 0x20b25f7c5350b49 0x1b6c4164c0598e6) (w 0x25bc1c989aa985b 0x25ba61ec3e90b52 0x3844324c73930e 0x31f6119878e90cb)) (q (w 0x3843c982bb0ed9 0x5a43ad4c8381da 0x1a6e090869a9913 0x111a646c863088d) (w 0xcf401c4c93862e 0x8c00c83608073 0x8cc01081ae867b 0xfbc2ce89628043))))))) (q (q (q (q (q (q (w 0x32865648602993b 0x2b661188ad90465 0x329e0ac87ff0ea5 0x572658c5db0f69) (w 0x7b465c4cb580e2 0x32961f78ca49973 0x1382663cc1709e9 0x56a1e2c3c5094e)) (q (w 0x2dc3274cd9823a 0x6cc11140b7883a 0x1094056864e99b7 0x4c0d98af0815b) (w 0x89c11280af008a 0x209c33f815d02b6 0x15f456f40af84fa 0x278c2bf8122844b))) (q (q (w 0x116c3a241238992 0x1fe408a42278c62 0x1fe40544425828e 0x2640a74745821a) (w 0x2bc608b815e8133 0x321266ec66302bd 0x177c19c4c858102 0x33864a284f699bf)) (q (w 0x1ff20d6c38f0359 0x5dc08647fd847e 0x33960d3882899c7 0x339e62f80890011) (w 0x1dfa0b4c1690ed9 0x13ec3dc4ce9823e 0x33b6038875a99d7 0x33be2de89d50941)))) (q (q (q (w 0x28c2678c5c10f81 0x24c2679cb0510de 0x32340af4cf5881a 0x15c459a8cc499ef) (w 0x208e41187b8998b 0x1c7251cc6d51471 0x30fc516471d84c6 0x4ac08f8c98945b)) (q (w 0x33e620684a09933 0x262267dc28b0c3d 0x13ec3f6498987a2 0x33fe124878e99fb) (w 0x269236ac6d50941 0x1ac44949a589f6 0x15ba680c3bd061e 0x5ec6764c6f98de))) (q (q (w 0x128c25884f30efe 0x10341f788f30936 0x1ecc51886c910fe 0x1144243848112fa) (w 0x1f04564852d0f72 0x11dc3da891514ae 0x1542676c84f1106 0x14b427f8ced06c6)) (q (w 0x220c48a8ac90ae6 0x1ee2564c84f14ae 0xc3c28d852d148a 0x1ecc1de83bf14de) (w 0x1d6c4348cb500d6 0x1dfc262899102c2 0x1b3441386f71332 0x11440708a870da2))))) (q (q (q (q (w 0x122c3b684770f6a 0x295c441891507de 0x14b656487bb109e 0x3282564c9910eb5) (w 0x175e0c481c50bae 0x254676c22b1455 0x3182681c3bd0ab2 0x209c2ee879302c2)) (q (w 0x340c1b1849b0dba 0x24fc2eb840d0946 0x24042ec84ff1852 0x14b442083e91106) (w 0x2a32630c84f14ae 0x31841df830f01da 0x1e4c2eb8d0306c6 0x2104614893f0bba))) (q (q (w 0x176427f84a307d2 0x220c52b852d1202 0xc3c5474c61909e 0x2540be83bf0eda) (w 0x240425183e91082 0x2a3e2968a57109e 0x21040bf8c8314a1 0xe4418684371562)) (q (w 0xd8c251830f151a 0x1ed4630853312de 0x213c48085d907d2 0x320e52b88830a5a) (w 0x298c681c5dd0f25 0x320c1df806b1a0b 0x209c4208161151e 0x25bc1b1849b0dba)))) (q (q (q (w 0x103425185d907d2 0x220c3da8c610a66 0x14b452b884f1202 0x1ac6828882951f) (w 0x295c427884102c2 0x740514d058a5a 0x34141df8afd1906 0x209c54785a900d2)) (q (w 0x21cc206849b0dba 0x14cc558896f06c6 0x240425185d918c2 0x213c4418a5707d2) (w 0xdea547c7b50a5a 0x58447c437b8722 0x213c3da852d09ea 0x111c36888270efe))) (q (q (w 0xc5c2ee879301da 0x2a3c3d985d90f72 0x2ac644187b5081a 0x6bc00d851706c1) (w 0x291c41487a48a2f 0x1da420682510a2e 0x2f7c2ee85750bae 0x5ec42885331602)) (q (w 0x5843da8ab1155e 0x13b42ec84a309ea 0x220c52b852d109e 0x10344d287ba8a2f) (w 0x1ed449f85758a36 0x1ee42518a8f0f66 0x14b442784ed0bb2 0xe24d2c88314ae)))))) (q (q (q (q (q (w 0x14cc5ef833d0bae 0x1764557817b10a2 0x13b44d285171562 0x213c4418a5709ea) (w 0x340a01cca8f0a5a 0x1b2c223833d81da 0xc5c58285178d76 0x1ecc3da88830f72)) (q (w 0x176403583c3151e 0x1ed420680391106 0xa942df8ca08a5b 0x1a4445f88c90b76) (w 0x103422386d10d92 0x13fc01c8a8f193a 0x1e4c0768a570bb2 0x1ed442788830bba))) (q (q (w 0x1af43ae8b048baf 0x111c46d86cd0f1e 0x1ecc4b1840d0b42 0xfbc1fd83c3151e) (w 0x13fc3dc852d0072 0x1e4c0768a570bb2 0x1ed442788830bba 0x220a296c5d70f4a)) (q (w 0x14b418b87b90bb2 0x14b654787b30f6a 0x220c20685171679 0xf0c54787b30f6a) (w 0xe629687bb0072 0xc5c28bc5d90f71 0x1ecc3da88830072 0x222c65a4039951e)))) (q (q (q (w 0xaf40bf452d80e2 0xaec0bf45d7812a 0x220c2ed80388577 0x213e107818c8073) (w 0x1e4a428cb990f6d 0x1a263dc87bb0d12 0x632441c22504a1 0xe45ac861d05f2)) (q (w 0x89447186249117 0x154a4d2c2510316 0x15c45168b3519da 0x217419283bf06da) (w 0x1f448084bf0986 0x176c447888707d2 0x28b601c89370bbe 0x28ac52bc4ff11a9))) (q (q (w 0x8ac52b4a8f8072 0x169429b89f1151e 0x23ec4f7836d077e 0x223c1f4890110ba) (w 0x29124f8c039110e 0x1bdc36584410bda 0x1dfc37386d90dae 0x128c3dd87bf0f72)) (q (w 0x25a4193830f098e 0xe4480885d0986 0x1ed4443888f07d2 0x4d22f6c7b5081a) (w 0xfa41728add129e 0x17b43d28887111e 0x15c430c84c7145a 0x223c01c890113e2))))) (q (q (q (q (w 0x8ac5bd46d9910e 0x30a436c863b03ee 0x15f42b8896906a2 0x2404261885d13e2) (w 0xe4447888707d2 0xdf43d481f68db3 0x21843d4c2090c76 0xe8401c84bf0986)) (q (w 0x29165b0818c93e3 0x232c2e58603038a 0x2a3e10485a30b42 0xc1c2bd839118e5) (w 0x27c44288a8f0f52 0x17dc5094ab18072 0x1ea4428857b0b4a 0xe25efc03909da))) (q (q (w 0x172c4304a8f951e 0x8ac0e181c50c06 0x2a3c428825504b2 0xe41048ab117be) (w 0x82636c8a2d0742 0x273212ac86110a1 0xf8c1ee8255097e 0x21861d0803910a2)) (q (w 0x2a3e01c85cb1069 0x7e400180891739 0x14d444541f583ea 0x1272630c5a717bf) (w 0x196c171887f022e 0x1da447a815d04b6 0x103411a806b1612 0x2e7247aca2d0f6a)))) (q (q (q (w 0x7de0fb89930006 0x18dc1178be111e9 0x7dc44d837d11b2 0x16742ee8603054a) (w 0x2a3c0fa8c610c32 0x172c51683df0946 0x8241f488cb0bb2 0x23d636c88610072)) (q (w 0x264e2be820b0c49 0x1b2c543866b0ee9 0x57432d865d0e06 0x18dc584876900d6) (w 0xdf430188d9057e 0x6342ad859d0bba 0x7dc50e8c611136 0x23d43dc899303ea))) (q (q (w 0x1ed446585cb0bb2 0xe443083e907be 0x8240e886d9145a 0x14cc1be896e83eb) (w 0x16a42d5863b0af6 0xafc0bf41f79286 0x180c5a68835031a 0x13b426384f50db2)) (q (w 0x26ea3bac03910a2 0x14340da84470026 0x1c9c1b786f70d9e 0x13ec2db87070e4a) (w 0x4e3eb87eb0fca 0x1c84392858b17e1 0x1eec3dc84fb0b6e 0x1dd42df8b290026)))))))) (q (q (q (q (q (q (q (w 0x2bf4004833f0156 0xdf4187896712de 0x7442f3863b12d2 0x214427684c30946) (w 0x1b6410481f503ee 0x25a2009c039145a 0x176400941f58d86 0x3b452340138db2)) (q (w 0x1ed425187a50f26 0x8260b081ed03ef 0x88c33e864b11f1 0x1ee43bf8793032a) (w 0xe442884c70f6a 0x8243c7821702c2 0x13d42ec85dd1652 0x74436c8a2d09da))) (q (q (w 0xb3a104c8510026 0x98c0958971109a 0x58401c8605107a 0x7b43fb42cf85d6) (w 0x19240c485970602 0x180c32f851b0a76 0x5840bf8be111f2 0xb3c3bf87bd0bb2)) (q (w 0xe441a85dd0f26 0x186c2ad87b503a2 0x172c25f88570c3e 0x8241e183e304aa) (w 0x1b6451683a110a2 0x1e92104c0390026 0x180c29a888b0d36 0x1b2c4d8876d17c2)))) (q (q (q (w 0xd8c206849b0dae 0x177446f87930aa2 0x2174175877f0f6e 0x237430e84a313c6) (w 0xe42b881d1106a 0xc344c3897a859f 0x1ed416785cb1196 0x1b6401c8571171a)) (q (w 0x4e0098209145a 0x7145b0884f0999 0xe434f85a30c06 0x98c09086988413) (w 0x1e3c0ec87930efe 0x177420684fb15b2 0xe44f187bb0f72 0xc0638e8792859f))) (q (q (w 0x28b43da82cf0c35 0x172c63087a50b4e 0x8c43c742cf8072 0x176400982ce87c7) (w 0xf7c18685cb0412 0xb3e36c83e50072 0x1db40b784ab0d19 0xbec3db877f0f26)) (q (w 0x1e3c34487a502df 0xa2c0c68b31057e 0x167430185dd054a 0x4c2f382cf0afa) (w 0x28b43da83c30b12 0xf7c18685d90b96 0xfa401c86d907ca 0x1a245e487a4859f))))) (q (q (q (q (w 0x14ee15285e70bba 0x165e301859d0999 0x2cc4010c0210461 0x16242ee853b0f1e) (w 0x4c10482cf0b2e 0xf7c18685d90b96 0x82601c86d907ca 0x822167c12105a1)) (q (w 0x1b6401c85d914ae 0x7142d542098026 0x14cc4d642d18a6a 0x16a44a185ab0af6) (w 0xa2c0c64597984e 0x19f601c82250b47 0x165c2cf86010c39 0x2c2409583008c03))) (q (q (w 0x177414182e10f4a 0x18042d2857d031a 0x28b400987b50cfa 0x82416882a50072) (w 0x175c5fa43018db2 0x176419485dd1586 0x15f42b8825112d2 0x131c261885d171a)) (q (w 0xb4418089011082 0x1b6410485970026 0x1ee2180c039145a 0x1e943dd81d90cd6) (w 0x88c0ca87928baf 0x7642eb870b0cfe 0x1eec3dc82490f1e 0x185450f87a5031a)))) (q (q (q (w 0x180c2ee85d90b9a 0x156c2be85710b3e 0x632111c0390472 0xe431088eb044a) (w 0x23541be83910c03 0x25bc27f853510e6 0x88c5c689870b4a 0xe410485970602)) (q (w 0x82600986d9145a 0x4c2ee8b2303ed 0x13b459484f502c2 0x1b64516820910a2) (w 0x275437341f78072 0x287c3c987a50b76 0x180c2ee82910b7e 0x1ed43bf885d0a72))) (q (q (w 0x13d400981f7031a 0x1b6459484c70946 0x82442884ed0072 0x209c47c41f7945a) (w 0x1dfc3c9849b0dba 0x29ac1b18a2d0f6a 0x173430185dd0bb2 0x28b459481f70312)) (q (w 0x13b426384a30db2 0x214427a81610072 0x131c27a82bb0412 0xe4104885109da) (w 0x2ca424e41f78db2 0x47c111c65b10fe 0x1dfc0fb879311f2 0x131c2518a2d0f6a)))))) (q (q (q (q (q (w 0x13d40b0803909da 0x25c20fbc20910a2 0x326441e887b109a 0x177430f879305d6) (w 0x12fc36c85cb0c0a 0x95401c885702c2 0x82442883a103ee 0x23e2148ca2d0f6a)) (q (w 0xd8c206811f0daa 0x237c4c587930ab2 0x1b642e580130bba 0xe442b8161097e) (w 0xe840fb83dd04aa 0x82451687b510a2 0x180a009c2910efe 0x5720fbc53505a2))) (q (q (w 0x180a104cb090ed2 0xaee5ed8291857a 0xc06443848710a1 0xf7644782d10cf9) (w 0x4c01c89fb0601 0x19ae584815a8a73 0x1db233ec2370f1d 0x2514344c7b51126)) (q (w 0x114451680891336 0x13cc0b0806b0026 0xfa429c803910ba 0x19c2d4468d911e) (w 0x12442bd839f02f2 0x1a22033c85d061a 0x114434680670906 0xc3c516896f0026)))) (q (q (q (w 0x5841de806b1242 0x14e401c885d09e6 0xc32033c88f07d2 0xfa4240896f194a) (w 0x19c2ec896e8d13 0x1cb2346ca2d0a72 0x293c096812f002a 0x22a41698a871512)) (q (w 0x1c2c382864d0d96 0x18143d285d703b2 0x13ec3da840d0072 0x5bc2ebc7b90f76) (w 0xf0c00984510072 0x5be1758a2d0f6a 0x1da410488630885 0x1e3c46c863700d6))) (q (q (w 0x249c2ad85a102de 0x179c22885dd0c3e 0xf7c2468a750ff2 0x176446584310832) (w 0x1a243da840d0d1a 0x28b4009853900ce 0xe8412a40678072 0x1c9c3678bbc82df)) (q (w 0x1db468083b88413 0x122c2288a2d0f6a 0xe40b78a9702c2 0x214444380130902) (w 0x235c2db406780ce 0xe4c20684fb0412 0x214424589150eda 0x28b43da84510072))))) (q (q (q (q (w 0x14e4009806714d2 0x14d4441862482df 0x15ec2cb85a50bfe 0x4c516803907be) (w 0xe42d0861a8413 0x10c4516837d10e6 0x14e45348209061a 0x175a12ac01300ce)) (q (w 0x14d412a85a70ab6 0xbec17e82ff031a 0x114401c814d05d6 0x28b4077804f0bce) (w 0x10cc20c837d0006 0x29a410d8209061a 0x53600980670a72 0xf0c0a684dd0efd))) (q (q (w 0x24543b688730f6e 0x5bc104848d06fa 0x29a43dc8a2d0f6a 0x86c29c801300ce) (w 0xfa44d5414d8a82 0x59e447888702ce 0x28b401c8541029a 0x21420a6c0670a72)) (q (w 0x29d418688870902 0x14e4009803906e6 0x162c2a3416f80ce 0x1bdc474830f0a0e) (w 0x110c03586cd1156 0x103427d80e110d2 0x13cc3b6887302c2 0x21443de848b154a)))) (q (q (q (w 0x28b43da836308a2 0x4c0338a690f72 0x8260b787bb0a72 0x6340bf85ff07ad) (w 0x15ec12282490b4a 0x122c48a84f3187a 0x29a4516803907d2 0x1e3c29c801300ce)) (q (w 0x8240b787bb029a 0x21cc551837c829b 0x19c5348a2d0072 0x8240b785390026) (w 0x13740a3877e84ab 0x3bc3b687b70306 0x12141be8003009e 0xf0c40e83df0866))) (q (q (w 0x1ed4104814d04aa 0x4c0338a69145a 0x5bc0b3816f0a72 0x19c29c8a2d0072) (w 0x10340958880809f 0x5362ec888e81df 0x17844fb4167809e 0x1e920c1c0390c3e)) (q (w 0xc3c0c187b501de 0x15402c83e9077e 0xdf4443800700b6 0x10c4217848102de) (w 0x4c2288a2d0616 0x59c027806706c6 0xe44d285a880b3 0x3be44385a50a62))))))) (q (q (q (q (q (q (w 0x9140b7c8eb0319 0x16a42d2853101de 0xfa44a28a690726 0x28b401c88870922) (w 0x13c03385390026 0x13c2ec805902ce 0x207c03588688027 0x47c3da8865061e)) (q (w 0x11dc240877f0eda 0x5ec0b084ed08a2 0x13e00984f302fa 0x16a424880951165) (w 0x166183830b0af6 0x207a033c8fb14e5 0x30d41a780ef812a 0x21943b64167861a))) (q (q (w 0x1e940958969061e 0x10c430f82f50f6a 0x19c2be818d02ce 0x312c02c891314ea) (w 0x114401c804f110e 0x13cc0be816109da 0x29d41be404f8026 0x2f04184830b10e6)) (q (w 0x13b4443803900fa 0x228202cc04f09e6 0x164248834f01de 0x13b401c888700fa) (w 0x13c00984f302fa 0x1b2c5948442809f 0x47c070878d0cba 0x11dc3bf876d0f6a)))) (q (q (q (w 0x5840bd817d009e 0x4c27684f308a2 0x11ec6208a40809f 0x18042ec85710af6) (w 0x4c4288c650072 0x165a02cc04f111e 0x164301859f0bb6 0x6345ed861f07ba)) (q (w 0x214463286010afa 0xe4009804f111e 0xfb41f58850809f 0x14ec30140598026) (w 0x15c430c859f1562 0x1764125878f0b12 0x165c126818d17b6 0x4c632803900b2))) (q (q (w 0x2352033c88f10a2 0xe4427f837d03e6 0x2e345ac896f10e6 0x92c0c685d900ce) (w 0x13c01c8597049a 0x4c4288c6500b2 0x19e44785db111e 0xe42bd89fb0619)) (q (w 0x1640278067085e 0x17ec2d2407d90a2 0x223c428806700fa 0x2541df406780b2) (w 0x1e9203ec5a913de 0x130c4b483250bda 0x27ec424807d0ae2 0x13c033801310ba))))) (q (q (q (q (w 0x2a32077c03900b2 0x3bc2ee81678ed2 0xc3c55384a30f6a 0x2541de8363064a) (w 0x15c44b483511852 0x27ec424807d0986 0x164027806710ba 0xef45dd80390026)) (q (w 0xd4461489f1012a 0x1f42b8861912d2 0x4c42e89fb1092 0x13c03384c70986) (w 0x1e3203ec03900b2 0x1db425187b50446 0x1f42ed8886812b 0x2a9c0b0811f012a))) (q (q (w 0xc343bf8301152e 0x130c263807d110e 0xe40278067097e 0x25a2009c0590026) (w 0x1b6c5af404f86a2 0x19e00987b280b3 0x28c42ad89d70d99 0x1f627d8317138a)) (q (w 0x135c35383cb0ebd 0xb345af84a1083a 0x1aa40c68275083e 0x1e3c387824b048a) (w 0x2e9c0ea81d90ade 0x1b6c38188bf167a 0x141c37c86f30d7e 0x223c2f380390c0a)))) (q (q (q (w 0x19c1b488510b12 0x99c67740ef89f6 0x75463741f38822 0x30bc5af420983ba) (w 0x193436d822385a6 0x8245d3870b0e12 0x9561b4860503e6 0x1c6c45484230b6d)) (q (w 0x21d45d384090e0a 0x4bc09686350412 0x3bc189831b04aa 0x21442c480390c0a) (w 0x1c8a077c4fb00ce 0x22a424a8a4f0846 0x88a12ac5470e0a 0x7ca097c12f03ba))) (q (q (w 0x95424d412d825a 0x1cbc35684090942 0xc4c097812d0c82 0x1b6c2848507002e) (w 0x1c14384864d0e6e 0x14d407785470e16 0x16a42d2851b0bfe 0x1ed423d83810af6)) (q (w 0xe430284fb00fa 0x223c2f3885108a2 0x1ee43dd806706d2 0x2a8c1c88a4c80fb) (w 0xe403e8a750ae2 0x222a03ec851111e 0x15c441c8bef0bfe 0x3be428888f0072)))))) (q (q (q (q (q (w 0x223c2d285ff17bd 0x11444e2412d90a2 0x11ec097c7b500ce 0x1eec096855b0af6) (w 0x1ee403e87a501de 0x1764428888f0072 0x4c3ae407d911e 0x1fe42d08a9881df)) (q (w 0x1f444788510072 0x7ce126818c825b 0x223c5ab8cf30f71 0x88e1e1806710a2) (w 0x29d43dd812f0a2d 0x88c2ad803907e6 0x223c2bf84710f6a 0x1f44288451025a))) (q (q (w 0xeb454e854c825f 0x1eec27d836903b2 0x214401c87a502e6 0x19aa111c21b00ce) (w 0x74412d82e9022e 0x1c0c45f854d0b72 0xeb436086b9104e 0x2cec3dd84fb06d2)) (q (w 0x88c30d85bf0bfe 0x2d5c3dc84ff0c42 0x4b409783ff072e 0x214444780130072) (w 0xd543fc83c300ce 0x271428b412d80fa 0x1ed403384510ab6 0xfcc53a87bb08e2)))) (q (q (q (w 0x223c428807d0afe 0x1f42bf89270072 0x3bc097c8510072 0x2d740c640ef825a) (w 0x223c01c82450492 0x1bd4284412d90a2 0x8c4035818f075a 0x8c64c988ed0447)) (q (w 0x2dca111c2230465 0x7440fc8ba715d2 0x13ec1b482310446 0x17fc46e8c610f76) (w 0x4b431085a70a36 0xffc1cb814d0f72 0xd54077878f025e 0x19c03e83c30ff2))) (q (q (w 0x4c01c888f10a2 0xe44938a0280fb 0x3be03e84eb09ca 0x4b603e83ef1229) (w 0x289c3bf8263059d 0xbd417e87a50f26 0x14640c781a3031a 0xe42068b55061e)) (q (w 0x187c3da82eb0bc2 0xf0c22880390a02 0x16742be807d09ca 0xda421889451226) (w 0x4b427284eb1406 0xe42b887bb00ce 0x4b603e83ef01de 0x4b43dc89c50f69))))) (q (q (q (q (w 0x15c403387bb1226 0x114401c80ef0ab6 0x2f1a077c07d07de 0x1db407183ad10de) (w 0x17843df87930eba 0x4c2ad89c50f72 0x1ed4077878f07f6 0x1eec03383690786)) (q (w 0x1f41f7803914ea 0x120424189e508a2 0x1f4272803908de 0x3bc351807c81df) (w 0x1db4071879281df 0x14640028336825b 0x14c42d581bd0306 0x152c0c687b903a2))) (q (q (w 0x156c2be82f5138a 0x4ac3d289e50c3e 0x23a443f84a1022e 0xc2422886cd0d92) (w 0x19c1b480ef0862 0x1ed420685010f76 0x10bc1858a7508de 0x1f424080390026)) (q (w 0x2a1c2f0812c825f 0x4bc51887b90906 0x114423787b500ce 0x804169412f80fa) (w 0x128c24d414d840e 0x1b242ad887f13ca 0xda451889c5081a 0xe448987b90f6a)))) (q (q (w 0x4c3d9807d08a2 0x130c50741838f76 0x1a4414e879283f3 0x289c0968a870da2) (w 0x1ed428c85e1031e 0x2514280835b069e 0x29d40c1830d1226 0x4bc228803903f2)) (q (w 0x1f448a812d80fa 0x4bc2618aa2825f 0x1f409680ef0072 0x4b62ec888681df) (w 0x24a45aa412f81de 0x11dc3da84510026 0xda4077807d110e 0x307)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,1695873),(16,8486322025807343861928),(25,65289410570967669760229511),(28,2064513),(30,74961887142613322904313953),(39,8634125679572349976777),(43,129207784136843),(44,1932103070188691482),(51,1056846),(52,130302598029450),(62,15034163329),(74,995413175593861146),(76,544756790596415182150296567953),(79,53199119357155448965939336),(86,28110329535413350150782982),(87,130868470732792170920804366),(91,28110587807869520008265734),(97,74962256289190918019350625),(103,64383048328715367900954771),(119,16175014017),(140,224852074258438),(141,138555110105305),(145,5132046383621863369512268780912780),(150,16108019841),(151,15503925377),(155,12483526811),(156,123709286916303),(166,1414190210337841178),(177,10470228001),(179,64684246648823217857839174),(180,10200817681),(182,1585329197751664657),(183,1139540462862172328),(184,544988887132012576),(185,76473450479738993235148974),(193,69521241095792348797468751),(194,222104838832168),(201,11437526317883373985814),(206,71031291808897980798419078),(208,792729753027223687),(214,114912589373578),(218,891425031574052344718489616454),(225,128104850071694),(230,65289669010057027776749704),(249,1085466478122434705),(250,626468390562259068385643585740),(251,9187577559522083471529),(252,1139547061341659341),(253,9298240006267967193133),(257,63145794036037720617211347521329856569),(260,2515296122368783587787465577086982),(264,1085481323207401670),(265,1085496717645291693),(267,131951059410991),(268,8892389092256384262289),(274,1139543210836074669),(275,544988887400505424),(297,138546585993272),(299,6288294749438710112992674367979542),(313,455612715245090992391564951686),(320,1053968765232398374),(322,1558374127755739162),(324,139102986346675),(328,9187577554574280925337),(331,1378133375638200343),(333,576491542320398358),(343,299606879753503323454850826265),(344,2103172047373022330904),(349,75264192569185943292158081),(360,1121528812326559913),(367,56826413423925238221193362),(374,14020088512500382261301),(384,131955959603329),(386,220457719136328),(400,846849518089030855946956030024),(401,827042477460455760500823244872),(413,1085481322938507406),(414,16710819863),(425,1085481319381712967),(438,74962293200719307437891782),(445,121509860958346),(461,9150670554528803823816),(462,8707921672962181816463),(477,1630361895893065770),(482,12987084341975443939360),(489,13577366650333038387277),(493,33853465102418673280843848),(497,96768433111086),(504,123709286916241),(514,3210107309380807507974),(525,70375254122525),(530,4239479217460481894408915371786376),(531,124523639479311455545344020),(533,14832787611),(534,9335169510015715664027),(570,1139534415615697111),(573,136903762043084),(582,136903761952921),(602,1837521980522823709),(604,1630433364417265706),(610,1121520016233332893),(614,1139540462124204220),(627,842274846889312426),(649,128106460790951),(660,7627077366491404415415201427030088),(661,891425031574052344718489354278),(662,2951834874649145163793),(673,126035239624321693385457746),(682,1062978720112394410),(683,9187564032779745624237),(694,37480722275694266527842348),(698,8634125621840271040591),(703,132505379938449),(714,13577348635934797389872),(715,76473745654659174557671600),(717,8671005666816961405067),(721,103916265373864),(729,114852675792873177769017395),(733,1666395639640449079),(739,1288082823433101326),(740,9187577559522083152025),(744,8670811983992216232071),(745,1139547061341356205),(776,38690238400125903772926012),(779,1085481323139809415),(785,1134973633061117984),(787,3473536),(791,138555110064257),(794,213856219643910),(795,8486466158039661658246),(796,216055242899462),(797,114363102224523),(798,2029376059480614297610),(799,222652312666118),(800,224851335921670),(801,1842038771873669164),(802,316950433453469273120892747808),(803,3449143),(804,3481969),(805,3514655),(806,3547451),(807,3099395317538511470598),(808,1085468127255675049),(809,76473708761182573218447534),(810,55616380669045303061651592),(811,3547417),(812,3383583),(816,4427475311459307946008),(817,2351232),(819,8707921672960638042284),(820,218256548134952),(822,3539072),(823,229255959691314),(825,17531343052985563827470346),(827,3350827),(828,3023151),(829,4722830383870988599310),(830,93469629595694),(831,3547439),(833,17531416866987303042629638),(835,168780672630856),(837,3383643),(840,3547447),(841,56221839838157080735432850),(843,3416379),(846,13208332681418425950255),(848,3187015),(849,132506252378321),(850,2990435),(851,218258695880776),(853,222656742391880),(854,224306009833544),(855,68725987016736),(858,32039633624114613744893962),(862,3481935),(863,3514703),(866,68725986951200),(867,3383639),(869,3449175),(871,3514711),(873,13356005721448725102666),(877,3514715),(881,1824024375511933004),(884,1139540460714778804),(885,576493741612089370),(886,4722758341122505392198),(891,3481959),(896,37783396483988588098945098),(897,3416427),(905,37480832969660159670714408),(906,12322906983028797079631),(908,138553498763357),(911,3383667),(916,3948067153118837211215),(920,623996742093032377856596467912),(923,3449191),(924,623996742093032377856596476104),(925,114860719424489438734409757),(927,68727597662268),(928,576529479565672540),(930,4482848325663525781442146834940040),(931,9298244509318241452204),(932,15200693646216236204092),(933,3440768),(934,132505983885488),(935,2809984),(936,12987016787981905813536),(937,102265050841115),(938,10552375358860546015254),(939,819750799357165583),(940,576527279736946744),(942,113259361722383),(946,1134986277444886544),(947,1666390692912095282),(948,117659959230487),(949,963872585039691799),(951,11437445228900892729391),(953,9150621011629736509529),(955,7626810007715084128178996790558776),(956,1117015867252736089),(961,1630416321987272746),(965,138548934877277),(966,1288077324331466777),(971,576487143736950822),(979,8265105217604838694970),(980,8634013089031708352683),(982,1085481321395208337),(997,1080977166776803345),(1001,8053899350),(1004,1135035757279961163),(1020,14832836817),(1021,113813011112078),(1022,1360149213027319825),(1023,157234122457110),(1024,1058459725644046478),(1025,932357836364963985),(1026,123157785346075),(1027,119311441690777),(1028,13872496542763753201752),(1029,9335151509361906786461),(1030,3383424),(1031,576509136654090295),(1032,576527280542253112),(1033,576514084792041504),(1034,2891904),(1035,576514084523606048),(1036,576519583088295974),(1037,544999334170386520),(1038,119311240405195),(1040,563012083009585200),(1041,1630431723405295658),(1042,116562259992721),(1043,3547423),(1044,1058448728514674830),(1045,11142297321521979711530),(1046,3506304),(1047,6936818045462168944774),(1048,747786514375139103323181146126),(1049,1013423728900579470),(1051,88521223381088),(1052,1139543212648366288),(1053,1139543212648317130),(1054,103914385932346),(1055,3121505),(1056,1085491219751624864),(1057,1139513522008596634),(1058,55314591967526261657600136),(1059,3514721),(1060,1085491219751575712),(1061,7416487435122425118868),(1064,16107962497),(1065,12802616916633994494044),(1066,3099395317540793450536),(1067,1139534415280070816),(1068,614091105937163543278098448591),(1069,1139534414675706009),(1070,139103322218696),(1071,3481903),(1075,12655042961845294792792),(1077,963870386218524806),(1078,4722830383871055749134),(1080,9150593984536427307062),(1081,69521130771167260804972683),(1082,213310893555784),(1083,1062978718233223343),(1084,8670987639222433071242),(1085,1414163272303042586),(1086,1139543211977187537),(1087,3416411),(1090,968388282987126926),(1091,16644964481),(1092,2914918868503589240846),(1094,138555109933185),(1095,16644833409),(1096,68009899709672679297040544),(1098,36573880323514957748928556),(1099,13208413754460270542886),(1100,1053965465020031072),(1102,9150620989088540393569),(1103,70370891841550),(1105,8892371093803075444872),(1106,1040445877024571527),(1107,972895730300797011),(1108,3449203),(1109,1053956125546889354),(1110,6494024117452704669832),(1111,968388282986643591),(1112,1139513522210095258),(1114,113812742193233),(1115,102816753819802),(1116,123709555318944),(1117,1918659564040838266886),(1118,32340684347767820887670790),(1119,3416435),(1120,11142315338119445266446),(1121,70729798237272470224715911),(1122,1666400589724663858),(1123,1053944579265749130),(1124,1396148323836420118),(1125,132505379938511),(1126,129207783759915),(1127,1008924522420543584),(1128,129207784038539),(1129,111225640025575111036100625),(1130,1139543212648317098),(1133,1058448728581857422),(1134,1139544862318485724),(1135,2040035),(1136,1859767),(1137,136355885293748),(1138,7933045819780329840787),(1139,139100838338653),(1140,3481963),(1143,96218677321870),(1144,8486322025257252348046),(1145,3800425643785434251278),(1147,9298244509316563935374),(1148,1288077325875019805),(1149,1085497268072218825),(1150,132505110683753),(1151,1085495068646342832),(1152,1085491220020134095),(1153,127557308907632),(1154,136349642858551),(1155,111225787599529898527817745),(1156,85770296074299),(1157,121510599164104),(1158,1085485721589465289),(1159,1080963428250878096),(1160,9150670557827942711496),(1161,123709622509772),(1162,136904298930380),(1163,995414828620832910),(1164,130304208887976),(1165,15704318051),(1166,15705358435),(1167,1914089222441615402),(1168,1085491219147604166),(1169,9150598488137598763160),(1170,123709823721632),(1171,139104060383445),(1172,126458200178759),(1173,3948017606374231113750),(1174,68727597629496),(1175,576514084792107040),(1176,70374918864922),(1177,70374918864970),(1178,68725986967626),(1179,1859799),(1180,3099408829990284967942),(1181,544988887400448032),(1182,8855450584058294812829),(1183,9298244509318241820880),(1184,916185040805901156987932467227),(1185,1121528813870252208),(1186,123709622419609),(1187,1558304301116940317),(1188,134702725243050),(1189,1288061931168702486),(1190,1558314197057093658),(1191,114363102093451),(1192,38689205310397982976507930),(1193,32039412254177976394006534),(1194,1139539913509298381),(1195,13577312604388730871887),(1196,8670983143871089336523),(1197,12987052816778052313120),(1198,576509136654090262),(1199,3408000),(1200,7969961829224621981831),(1201,1062978719843991756),(1202,576493191252230170),(1203,114363102478471),(1204,1053956675907190982),(1205,1085491219147604103),(1206,1950088878576943126),(1207,8486466158589753508040),(1208,1288077325875019802),(1209,130307229155533),(1210,13208413754460270772294),(1211,129207784259659),(1212,7969822186296669536289),(1214,71032878418060948539039944),(1215,190221686227003),(1216,61147003124512628533347499552801423432),(1217,123709354016928),(1218,8302030247448095752349),(1220,4169319983513774276625),(1221,9335151511563212128460),(1222,224855966539786),(1223,26297235985448724523532298),(1224,123708816728209),(1226,4722911482202137485337),(1227,157239759601690),(1228,157236001480729),(1230,70370891874326),(1231,373842204814802950),(1232,68727262158908),(1233,2941275),(1235,157786093273114),(1236,4722929496602325114972),(1237,579425459516329135913662243016),(1239,1139544860908806301),(1241,792729753094414482),(1242,3210111814629904146450),(1243,1085495067438088337),(1244,4464503924086947323918),(1246,229255959822418),(1247,9335137998015013961932),(1248,200666509836360),(1249,63140926257732844179407098236942032968),(1250,3984978661712146915407),(1251,4381495706021261461097490666356870),(1252,1288077323928805393),(1253,30830486416546749686562822),(1254,76473745650166570851860680),(1255,190223900885021),(1256,1139543212648267957),(1257,136355885252797),(1260,576519582350196815),(1261,1139547061006074068),(1262,1062978719844114637),(1263,7383693401798483610300884229709900),(1264,508960090381549647),(1265,139103053611165),(1267,190221015138363),(1268,14020088512500718198876),(1269,33853944816841031007174696),(1270,1085497266998477000),(1271,132506990485703),(1273,1504253408134668358),(1274,1630361895557636173),(1276,842273197286178962),(1277,1139543211440201929),(1278,69520134529876093897367686),(1279,1058449279075721355),(1280,118207768879242),(1282,26297235985448174834868242),(1283,12618036865563303231567),(1284,76171182131347189529133243),(1285,1837537373954220104),(1286,1085491220020125856),(1287,1139547061341618381),(1288,9335137998013806002377),(1289,1139544862318362829),(1290,1085496717980852429),(1291,1121528812594897041),(1292,8892389116998885998797),(1293,1139547060938694829),(1294,1139547609687875765),(1295,846779546498138282),(1296,70376529608786),(1297,576524531159326802),(1298,1612416773058781222),(1299,136351656902713),(1300,65288746528717261354746001),(1301,797232803033186448),(1303,139100905865373),(1305,576517383058546767),(1306,8892393620597372199057),(1307,1139544862049927341),(1308,1562779309213696025),(1309,842273747646120104),(1310,1823972694035611654),(1311,12766687180663011598369),(1312,8486479672687237652682),(1313,8486430115493780512810),(1314,1139540460513362088),(1316,190221686292539),(1317,932325396946477190),(1319,112443752373287389384835154),(1320,569517707961641409315949715604),(1321,139100906021032),(1322,9335169523212002951373),(1324,13356005721448725102671),(1325,59485062437019035034756677438475403335),(1326,25995004526041467670028294),(1327,123160135016604),(1328,13208413748962376736809),(1329,1288077325875019790),(1330,114363101986891),(1331,1612398074985767010),(1334,1058460275534078091),(1335,9298244509318241714379),(1336,1058460275534569670),(1338,1139543212648243404),(1339,1117015867454570701),(1340,1288077326143643680),(1341,203421664428114),(1342,576509136654188614),(1343,441401147832811542),(1344,130306356682952),(1345,76473708756678421285077164),(1346,936862535436583047),(1347,188022394642454),(1348,188022394642502),(1349,111225898316026437949849648),(1350,414378999440523286),(1352,70374650470470),(1353,614088989947994790009343574168),(1354,1013428677374058641),(1355,1139547610023592096),(1357,9335151512112900833489),(1359,576493741612023834),(1360,8892375600151817486536),(1363,1013428676904296593),(1364,1058448728716075162),(1365,1116992771535577142),(1366,27179311110),(1367,123709890822301),(1369,13429788193594314203180),(1370,1058459725644292241),(1371,102816485294234),(1372,1049465718582927530),(1373,1040428282691068039),(1374,1085463728873414798),(1375,1058449279075868826),(1376,8892380109248801398926),(1377,8486322025257252274310),(1378,15033663521),(1379,65289927079803932852248712),(1380,123708816728080),(1381,1085463728604979342),(1382,8670987641421523443850),(1383,1013430876330262673),(1384,76472675500278829288685715),(1385,127008626122806),(1386,932341891634348177),(1387,8117414157133615882380),(1388,8597218666330316988586),(1389,1040428282691272873),(1390,103366643761299),(1391,1085497266528559277),(1392,1396163716999208998),(1393,157232310493198),(1394,96218677100583),(1395,968388282986668167),(1397,134702389682322),(1398,98416425255046),(1399,114852675792886373519163437),(1400,157240564826126),(1401,842273197621723275),(1402,1396148323836420134),(1403,65288783381671362860073107),(1404,6125438744705404038538038238920710),(1405,8302012228651271651488),(1406,1049465171377447046),(1407,1035947225669755014),(1408,1121528814205796553),(1409,129207784546474),(1410,12322888959833724805134),(1411,1540279456911474743),(1412,15033565217),(1413,106390195055573522660458525),(1414,1085496717980573866),(1415,8265078190510791786529),(1416,76170628643448889009602715),(1417,12322934001327489499150),(1418,827016490278240978391219650574),(1419,13824811023),(1420,164378196393990),(1421,17531121683048928624328710),(1422,842269349062525062),(1423,846779546095444138),(1424,846779546095444141),(1425,9334894774494990540970),(1426,1139547061005811892),(1427,12281716825),(1429,126458199138375),(1430,1058459174412042378),(1431,102816753819818),(1432,101716571013289),(1433,6862977020473640075402),(1434,1139543212648112304),(1435,1139539913509134509),(1436,842269349196808334),(1438,1504261104783188038),(1439,7600878270131204579382),(1440,1035927977034801206),(1441,3210107311030276784134),(1442,9335151511563211866284),(1443,1058470170803527855),(1444,1053969871657287846),(1445,138553297805468),(1447,623994626140594960057253593254),(1448,1085496717980590253),(1449,65289410570967669760229521),(1452,1139547610761617589),(1453,1085491220020134100),(1455,1558304301116940314),(1456,139104060121269),(1457,13355929156955920621615),(1458,4787193422950786419182440184782988),(1459,1013423729169260689),(1460,9150422813659485626426),(1461,1558366972944015389),(1462,1117024664621293736),(1463,316950433453541336762848837711),(1464,1080981022584717456),(1466,941344690761965702),(1467,1085491218744606873),(1468,1085491219280551951),(1469,1053956125748215946),(1470,8855364996965891448886),(1471,1013428127618662560),(1472,65288783476248604570755208),(1473,927841582420713487),(1474,188029843734615),(1475,1139545409590984885),(1476,75263159357832243644145800),(1477,614088687900872197106937569428),(1478,1121528814205788361),(1479,121510599188622),(1480,1080994218401956011),(1481,23575750664013640577925126),(1482,1612347497450889254),(1483,130305752514731),(1484,16107184225),(1485,579425459516324627911827079302),(1487,76171182140359338062487722),(1488,9298244509318174343337),(1489,12618581870388051640342),(1490,1558304300445851674),(1491,1630361895557521450),(1492,1035945026109628550),(1493,120960776274016),(1494,10470252679),(1495,85772310077578),(1496,1058442681200779430),(1497,1013428127618302105),(1498,1139543211641249949),(1499,203424885801047),(1500,74961702814824861019668632),(1501,914334090999971996),(1503,13208413754460539248710),(1504,69521536640073127620591777),(1505,113643749955257346237980728),(1506,1058449279075877039),(1507,1540297598852866070),(1508,846779546699481258),(1509,9298240006267967250602),(1510,576504187979350030),(1511,70372703862798),(1512,576504186972405777),(1513,846779546028318867),(1514,1008919573410086987),(1515,1360184405720948774),(1516,968358042658816138),(1517,134705208270977),(1518,222654258888719),(1521,11142761241211866308650),(1522,846779546430816403),(1523,940873120095325175170542043217),(1524,102814874558598),(1525,8633778838620776693774),(1526,76473708761182573486997692),(1528,1914089222441812010),(1529,299610809242095478857383075846),(1530,132503232192687),(1531,1013428677307007121),(1532,1013428674152865937),(1533,123705595469969),(1534,213858702778378),(1535,1013429227197423769),(1536,9335137998015349260457),(1537,64684246671374755394920582),(1538,70370891898894),(1539,1013430876934668495),(1540,1711436585662947388),(1541,8302025743848803926161),(1542,1121528813467697312),(1543,1139543212648267893),(1544,123709823328401),(1545,576493741612130330),(1546,13872496542763753201720),(1547,1085489020795486384),(1548,11437526291494759424041),(1549,767614100285683728870908674075),(1550,299598718729367594470465421318),(1551,157232109068302),(1552,9187491980133442781341),(1553,9335174032310597722319),(1554,36572109219889106869477386),(1555,1139543212648169648),(1556,1085495068646301872),(1557,1139534415280013472),(1558,2842752),(1560,65288746528713412862705809),(1561,1085497268072161425),(1563,576519582752784426),(1564,576519583088328746),(1565,1010267275345448851108805279782),(1567,1085495617529675945),(1569,1121520017038999712),(1570,65288746582760457151651976),(1571,138544975380512),(1572,1135043453593067613),(1574,932341891634348167),(1575,96768164479022),(1576,6494001589552519897103),(1577,3288653839),(1578,932341341543014539),(1579,134702389682331),(1580,6936818045460759527558),(1581,1058448728514478119),(1582,927837189340135446),(1583,932341341542989959),(1585,100067639189653),(1586,1121528812259319953),(1587,70372703862806),(1588,576514084456103961),(1589,4722875442959758254112),(1590,238046415110158),(1592,3099395317539115450374),(1594,576514083785015322),(1595,76472675437228434505547921),(1596,9297978721614015414304),(1597,102266795638811),(1598,96768432914478),(1599,55617266144289887205113992),(1600,1085481323140030609),(1602,62871780292669494613074056),(1603,8154420235271450837128),(1604,9663946777),(1605,65289853400915678606860438),(1606,1292580927314640918),(1607,7674566190327541407759),(1608,626446022704158281875865084041),(1609,12618036865013211848726),(1610,9298244509318241558704),(1611,1135035756072149085),(1612,12684591131),(1613,576529479901134930),(1615,129208052473995),(1617,10469777501),(1619,1288131758478589974),(1620,190222692925451),(1621,98967926169768),(1622,128105185681579),(1623,13208350699117684908079),(1624,2039894),(1625,10201341985),(1626,1288072926284922897),(1627,14905478146905801613352),(1628,8670987631525918793884),(1629,123705326968925),(1630,1013424279059169433),(1631,8892344074405005230233),(1632,1085491220019675289),(1633,842273747645841542),(1634,9335137998014946705584),(1635,8892344074954157195424),(1636,13208765039629923311714),(1637,100949475365906288218857486),(1638,68727597703228),(1639,188030850367510),(1640,1499222),(1641,100613434908761),(1642,102814740168732),(1643,842258351462817825),(1644,1288061931168702478),(1645,11142090152090762821673),(1646,70370489188366),(1647,968387183005720710),(1648,8302025739450220544153),(1649,65287787225962336526409864),(1650,8670811988390866698375),(1651,7637740269920173834383),(1652,1277979),(1653,15435915363),(1656,16912425077),(1658,70374918905882),(1659,3210102802479558344718),(1660,190221350682650),(1661,1139544860908789941),(1662,1117021358502240355),(1663,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80400780b51635 0xfc53f854d1282 0x13ec18b89c50a1a 0x1bdc35e87e5162a) (w 0x128445f86cd11d2 0x103422186c910fe 0x27143dc422386d2 0x4bc0c182230b22)) (q (w 0x103410d84510026 0x1f444384770f6a 0x11dc3da80e101de 0x1f4443848b0eda) (w 0x1d74479418381de 0x11dc3da84510026 0x1e3c1b4807d110e 0x3bc09787b90306))) (q (q (w 0x2c5c08f88888447 0x88c4c8877f02c6 0x1204186848b0026 0x60c3c783690602) (w 0x1ed409787b9062e 0x3bc03e888708ee 0x2724564877e825f 0x2a1c36888271332)) (q (w 0x15dc31080e11932 0x130c033812f0f76 0x12043da876d061a 0x221c18084770916) (w 0x1814228807d01de 0x5ec278407d8072 0x32ec24e40ef898e 0x209c43f89990eda)))) (q (q (q (w 0x103454386d10d92 0xe4077877f023e 0xeb2097c85100fa 0x1b2c35e84431686) (w 0x197432f83190622 0x60e038815d0a5a 0x59427884c70efd 0x1d6c1e8818302c2)) (q (w 0x214403e8039025e 0x4be443833d0f7a 0x217455381630129 0x3bc3bf811f0876) (w 0x25601c807d10a2 0x24a40c1c40d088d 0x266432e86cb025a 0x254608876d01c2))) (q (q (w 0x4c01c80ef0efe 0x25621d885100fa 0x47c4c485d91251 0x10ec3de88870026) (w 0x1272096c0950eb6 0x1a9c09286df097a 0x1af41d683651272 0x197c21e831910fe)) (q (w 0x115c0ae852d0cb6 0x5e43b680e108c2 0x13c40b0812d0efe 0x2e6403e80390c0a) (w 0x1ef41e8812f10a2 0x4b604a875b00e2 0x2624571843d134d 0x131c3bf8165023e))))) (q (q (q (q (w 0x1d6c038812d0946 0x214401c812f012a 0x2564438cb10f7a 0x30aa096c8290f1d) (w 0x184c2d2412f9092 0x172c2fb86a316b6 0x141c4d184a08447 0x21742748a108463)) (q (w 0x251c08f8a3884ab 0x131c12a877f0f76 0x223c09780130946 0xb3601c807d012a) (w 0x1eec167c3690759 0x188432f85710d7a 0x1d6c17d8071196a 0x13b41e183fb02fe))) (q (q (w 0x58446487a5059a 0x1f404a888f025e 0x1db406f8a270072 0xfec27643018f26) (w 0x25403e82cd0eb6 0x1a3c3258cb5111e 0x5843b680df0602 0x1f404a888f025e)) (q (w 0x2faa166c7930072 0x128c42e84e91422 0x223c09781610026 0xc0601c807d012a) (w 0xda43dd8937137d 0x2b8c32f86bd075a 0xe409781610026 0x13b41f783c300e2)))) (q (q (q (w 0xc04447809500fa 0x5e43ad877f00e2 0x1f404a812f02fa 0xb32180c88f0072) (w 0x1dfa166c3010bc6 0x2b8c070876d02f2 0xc060b0888f02ba 0x23744df85bf176d)) (q (w 0x1af41d683690f76 0xc0432d865f117e 0x4c1e183ef09d2 0x1f404a888f025e) (w 0xc0616687b50072 0xc04276801304a9 0x1f404a888f025e 0x128c2638beb0072))) (q (q (w 0x4bc0b0830109da 0xe403e8095111e 0x1a40268b1e84ab 0x1eec49580a30f4a) (w 0x2174070835f0c32 0x16ac2d48c270946 0x5f412584ed0eda 0x1e3c3ad83fb01de)) (q (w 0x954035807b00e2 0x4bc0b082cd0f6a 0x25403e8039111e 0x12840ab8446809b) (w 0x1ae435d887f0d96 0x1a61b483170e2a 0x28e2ec84ff137d 0x1ee405187290f75)))))) (q (q (q (q (q (w 0xe41e183950bb2 0x128c04a804d0026 0x309c2ba87b88027 0x128c00989430b56) (w 0x254125804d0072 0x103427d82308027 0xda450e87a50256 0x15f43dd8317031a)) (q (w 0x309c3dc851b0a6a 0xe44a185ab0b52 0x1a2051c04d012a 0x23743dc87bb081a) (w 0xf0c2bf85cb0bb2 0x1d6c12580130146 0xe403d80710f1e 0x132009c04d012a))) (q (q (w 0x16aa009c0131962 0x32cc3db40698a66 0x44c0128c028147 0xd42ed81cf022a) (w 0x14d42ee824f057e 0x456531879281df 0x73e02685dd0026 0x20e4118c3690f75)) (q (w 0x1af458283b10786 0xe418b81cf0cbe 0x13404a85350026 0x1342ec87b50f72) (w 0x28a0e7c04d0bb6 0x1f45848ac501de 0x73c0b0804d012a 0xe40e78161025e)))) (q (q (q (w 0xe2077c09500fa 0x58404a807d025e 0xaec0f985aa839f 0xe44f1853307f2) (w 0x3bc026809500fa 0x73c0518ac51612 0x2f6c17e861e80fb 0x2b1403e8bb5031a)) (q (w 0x3bc04a8039039e 0x103418b8c8c8073 0x1e4c3da8a6301da 0xe400985dd0bb6) (w 0x4e02685d90f72 0x19a01cca9b0c05 0x21b43c840138026 0x1272026c8310f56))) (q (q (w 0x1ac44f4067881a 0xc3c528816680fb 0x1ed40b9822b077e 0x235421b818d16b2) (w 0x128c112837d061a 0x18741b188730722 0x17f42cf896f0c36 0x177429985350bee)) (q (w 0x2562ed859711be 0x1eda077c013113d 0x59e0b08cb310ae 0x1ac1de83631519) (w 0xc3c3b4816701de 0x1ed42ee82bd12d2 0x176c41c85a50af6 0x180c145861f0946))))) (q (q (q (q (w 0x1d520b9c5cd012a 0x3194174878f0cc6 0x6344a78ac304e2 0xef41be8003000e) (w 0x59c03e81cf8bba 0x15f42ee80130ed2 0x15ec2ed85970f52 0x5cc04a88390b4a)) (q (w 0x287c026407d8bb2 0x7dc12486150f1e 0x1ac313885f031a 0x1ea42be82390bba) (w 0x59e2bd85db0b2e 0x217c07687570099 0x1ed40b08627039e 0x71c174878f0226))) (q (q (w 0x3f41388c6505a2 0x1c0c6894f1586 0x59c1de837d0006 0x15f411c85dd0026) (w 0x176c2cb857b0f52 0x20e42d2817300fa 0x1eda026c5d9012a 0x2c241e180131026)) (q (w 0x1f602683ed07d2 0x1eda04ac5db0ed1 0x1d543c741679946 0x1ac17d864b046a) (w 0x6fc44f8167105a 0xa2c00982c1038a 0xbe43318ca682cf 0x59c15f8a2f031a)))) (q (q (q (w 0x186a0b3c28b0026 0x5ce251818d0afa 0x59c0b982bf0129 0xfb41f4828b1612) (w 0x128c611861f0072 0xe6026807d0bba 0x205a026c5710999 0xe3c4b1407d88ba)) (q (w 0x91459040958aa2 0x84c105862082cf 0x1d2a0b9c57d11aa 0x1eca0dfc5b91152) (w 0x103419040398072 0x7ce1838962839f 0x110a0fbc4b10e7d 0x111a105c46301c2))) (q (q (w 0x4c41642138d9e 0x956337895e844b 0x12b42508ca918e1 0xc64188887f095e) (w 0xda4376895f13b2 0x1ec0af428b881a 0x57c1d484468577 0x1af431342bd8942)) (q (w 0xb061f685a8857f 0x3302166c91f0c4d 0x2112168cb77155e 0x137a018c03101ea) (w 0x192c11243018952 0x16aa18cc1590623 0x128c0a443218a62 0x9c1b0433d85d6))))))) (q (q (q (q (q (q (w 0x35e21b80d686bf 0x189a011c023066d 0x20343a4433791d2 0x95a1b0c55d0c56) (w 0x9c212bc67f0d22 0xf6427043cb818e 0xf662448aa687af 0x20321eecc1110ba)) (q (w 0x131c27843df8026 0xffe2da84a087df 0x31b220fc1ab18bd 0x17345a2443180d6) (w 0xed428c44338316 0x18721dac2350b56 0x235221ec2f51292 0xcdc2a4445783da))) (q (q (w 0xd34011433789f6 0x68c19082350a32 0x5e416840238a62 0x309c5eb88d485a3) (w 0xb361b482cc8643 0x56c0ae80e90231 0x21c425d86448233 0x1dec3d187a10f32)) (q (w 0x1034142445d911a 0x1e742068ba488c3 0x17ac2dd446f8f2a 0x1a440768b071192) (w 0x1b5c45486cb0dba 0xc1c0274471881a 0x177c224836c809f 0x25bc1c889aa88ef)))) (q (q (q (w 0xe461c883b88907 0x22ea242c9750f71 0xb4c020800d03aa 0x20b4325899d02b6) (w 0x1ab20eac95f0d2e 0x2402169c45308b2 0x198c0ad44919226 0x12ee18b895c892b)) (q (w 0x21da26bc5c10e81 0x1b6c67c44dd8ae2 0x145e009895e89d7 0xfac043891717ed) (w 0x2bea296c3eb09e6 0x14e65fb83eb0912 0x1efc39f80af1259 0x2be009866d0f82))) (q (q (w 0x1b3c0578a3f0f69 0x4c4af882d10fe 0x114411c885b0946 0x30445fb848b08f2) (w 0xef4296878f00d6 0x19b2057c53907d6 0x3b414f452d92da 0x152e00986268a77)) (q (w 0x1e3a2a6c54d11d2 0x98c4b24575848a 0xcb619685188aef 0xe22c5c24915b5) (w 0x7bc2ac459194ea 0x5dc5a9459786f2 0xff649e83fc8b3b 0x72661381c91071))))) (q (q (q (q (w 0x169e263817909e5 0x7b411981bd1051 0x43c1ae890a837b 0x24c08742338216) (w 0x1540d640938222 0x16ee0988144835b 0x258a04cc09d0131 0x15c461383f30582)) (q (w 0xfce3fc8c16813b 0x2f8a0dfc4fb037d 0x1d9c3e145cb842e 0x1f6a2e6c7c90f8e) (w 0x5ec62145d79132 0x60a2f6caaf1322 0x1b3c54345f7862e 0x18060f685528bfb))) (q (q (w 0x4e609c8a8512f9 0xefa309c0291155 0xefa1c7c3c1071e 0x1d9c3da4615810e) (w 0x22a432fc7bb0f72 0x6fc3dc46638e96 0x2c8a0dfc0130f76 0x30fc47f466b8316)) (q (w 0x1a2622d88088cdf 0x160e5c8866b0b05 0x16aa346c45b09bd 0xae415145358a6a) (w 0x1d6a347c0f5034a 0x28620b2c77f02ca 0x3fc05146998616 0x1a7e0f48b0c8d37)))) (q (q (q (w 0xf5a351c62d1615 0x18b418043d78c66 0x13e1ab804e8603 0x2ba01ec6310079) (w 0xfa442c40af82fa 0xe6e183839a8c5b 0x11da354c0131139 0x160c2c044778bb6)) (q (w 0x5ae0b58c688b03 0x26a22c1c62f0eed 0x18a4322462b8c56 0x8e12480228c5f) (w 0x2dba1fec30907f9 0x5dc09146458c66 0xf62f3803c8247 0x135a140c0130501))) (q (q (w 0x18cc63544d78c52 0xff618583fc8c53 0x290a319c01318b9 0x18c420d46b98026) (w 0x1aee10a85848837 0x2b9a360c0ed1925 0x2a041de46c3904a 0xbbc57746cd8ff6)) (q (w 0x19a434082408da3 0x67e0cf878e8483 0x632334cb09102d 0x161c4b146818512) (w 0x16a465685a48b0f 0x15ce5818573012a 0x4ec09b804b029d 0x4de0958ba48097)))))) (q (q (q (q (q (w 0x8236aca370c35 0x14409d46d783ca 0x15602a837e8db3 0x2b121bfc4a90c55) (w 0x26fa36ec1610296 0x3cc32a45738ae6 0x1b9e4038ac68dbf 0x1ecc3ad8bd10f49)) (q (w 0x4c40a46ed8026 0x1bd607980c88de7 0x8da025c04b0291 0xd4448846f999ce) (w 0x8ac50a83bf0b22 0x309c2b881c91456 0x1c161d088d51072 0x1102383c40d1265))) (q (q (w 0xd2622f834910ce 0x12c427788370efd 0x2812277c7b70946 0x2a2422384550162) (w 0xd2441682550d9e 0x1c26009840d0b82 0x118c3b6817909ed 0x1dfc25187b708a2)) (q (w 0x13f44de470b8962 0x1c2c2208a330d92 0xe2425686ab0dde 0x17041a483c30e0e) (w 0x1b263848013081a 0x20b438586cf0881 0xf0c00986c913b2 0x214c24d46c9881a)))) (q (q (q (w 0x18ac1ed83830716 0x1d3c54484550e16 0x10342e083490786 0x24c2384c6c90026) (w 0x1c1c1c186b5008e 0xd241e184550e16 0x1b24009840d0b82 0x4c2068a7d0e12)) (q (w 0xd2422d8a7c8693 0x27aa1a4c40d0026 0x6ec103827d0716 0x17bc2f98c090c16) (w 0x12a42e087330e7a 0x11c1d189528d93 0x231405880150706 0x1c7c221849b093a))) (q (q (w 0x12a420686c70d16 0x2f9c2f743a388b6 0xe8c399873d0d92 0xe8e22d84a90b82) (w 0x12a41d1854312bd 0x29ba1d1c40d0b82 0x1cd449085ef0a36 0x4c4ec85430f66)) (q (w 0x150e2a085c10c0a 0x1bf440687330a51 0x12b41ed86ab062e 0xf0c3de85430712) (w 0xd04187840d0b82 0x4c1a483a30f6e 0x149c36881848a53 0x110c2f78685052e))))) (q (q (q (q (w 0x1b3c399873d0d56 0x24b41c484ad04fa 0xd84416880d04aa 0x170400985290c56) (w 0xa5e1a48341081a 0x1ecc1ed838112d1 0x115438589d90c56 0x17041e18541052e)) (q (w 0xe8c1a0830f081a 0x9a214bc0130692 0x1a1413e82c9016a 0x17c4321825519ea) (w 0x16342b486e30d5a 0x182c30789c30ace 0x1c2c40687330e7a 0x10342e083c308aa))) (q (q (w 0x4c1a483a30682 0x16344e142c9852e 0x1ccc39e85ef0c16 0xe061a085c1101a) (w 0x6ec2c6820713d5 0x17cc305860f04fe 0x1ccc39e84270bde 0xe0440683030b82)) (q (w 0x141427e427f881a 0x203439985ef1442 0xe2425686ab0dde 0xd0414b82c904fe) (w 0x1704009840d0692 0x744035867a84ff 0x2d1c2ac86cd0f1e 0xa5e1b9830b0aa2)))) (q (q (q (w 0x119c23682ad055d 0x13bc674849e855b 0x15443b6836302f2 0x159c2b487bb055a) (w 0xab6268855b0aba 0xab426b84ad0405 0x13fc2e0881b1786 0x1cf439987170a06)) (q (w 0x4c4af887f101a 0x80e3df851d09ea 0x47c0358a65093d 0x4c4af887f180a) (w 0x13b425184c70efe 0x13d40b082030f82 0x177c19b87b88407 0x4c2bb42ad8026))) (q (q (w 0x1e6a164c7a5055f 0x65433e430381da 0x1fe45504337831e 0xf343d94349885e) (w 0x92429a43818f7a 0x2c1c59f83028747 0xd82213c4430882 0xfdc2f643618b82)) (q (w 0x14e45b343f7898a 0x119e06585ba8883 0xfac1f883fb07f9 0xff64c88b7f1226) (w 0x174a236c48b17ed 0xf740b144ad841e 0x1efa262c165098e 0x4c3de87b91516)))))))) (q (q (q (q (q (q (q (w 0x126c43f851689df 0x33d2294c3690a4f 0x2dac3bf45358026 0x150e0098a208a73) (w 0x4322b3c317177d 0x1d4a146c113051a 0x30b4230458d8256 0x76454f44618026)) (q (w 0x70e0e1878e8b77 0x30022f6cbc50f1d 0x5940ad45f38492 0x189c47485468c1f) (w 0x1a1600987bb06d2 0x1ba2363c5dd1435 0x197a366c2f90316 0x96c2f18517117e))) (q (q (w 0x1b1c366820d05c2 0x244a106c5e105f2 0x296c28346998d32 0x147425489de8d8f) (w 0x27d435586c70e22 0x257c3a587030e6e 0x18c631884fb1442 0x1ef43ad8217120d)) (q (w 0xa3e1478cfa8d57 0x25f2366c4030935 0x120624084870bb2 0xe0e1c1838b0a8d) (w 0xe2e0dd81b30a11 0x205a243cb410f39 0x76441546d188b6 0x1ac62d87a48dc7)))) (q (q (q (w 0x1a442e387ff053a 0x289c009866d104e 0x1e4c06f84d10d36 0x4c33646e98eda) (w 0x1cc1a580ac8e0f 0x414081829d001e 0x195c34885c702b2 0x137c1c48707104e)) (q (w 0x1a6c235801309c6 0x1e3c37980df09a2 0x1e4c3df876d0dd2 0x24dc2ac40ad944e) (w 0x4162f189f88207 0x94661381c904a1 0xd2e0098b2b1799 0x4ac26fc67503c1))) (q (q (w 0x33740fe8129155a 0x26fa2e3c67b10da 0xa0232bc57113ba 0x10ec18b834b12ee) (w 0x8c21a5c50309fe 0x140c27f83630ab2 0x1ecc009867b03a2 0x146c28e89028463)) (q (w 0x1bce06f876c8dd3 0x2dfc0b0817d0c66 0x86c1c082170f6e 0x134c5d547098786) (w 0x170425185ef08a2 0x1c2446a87c109ae 0x1eec2a98b030ab6 0xeb41e186e9195e))))) (q (q (q (q (w 0x1ed42ed87bf0462 0x74411c84ff0696 0x1af43d9867b10da 0x203439986270dee) (w 0x8c60ca85030026 0x128c254862d0f6d 0xd2e2ed87bf09ae 0x1c261f583e9042d)) (q (w 0x141411d856d0b25 0x179c2c88a4f0f7a 0x257c45f86270c92 0x14163e085410026) (w 0x205c3de809d1611 0x14143df845b1302 0x129425383050e56 0x103449a849b0f82))) (q (q (w 0xe843db823906e6 0x189c32487b5062a 0x4c3dc882d0db6 0x2c2204ec4ff0a82) (w 0x17743548817010a 0x1ac33d8793164e 0x4c2ac83c103a2 0x272282c7b90f6e)) (q (w 0xc3c27f850506c6 0x12e204ec7090786 0x18d430d81db06de 0x2a1c51080b10b7e) (w 0x21d427d8767081a 0x189c474831d062a 0x128c4af88bf0d9e 0x12a43e084a7094a)))) (q (q (q (w 0x20b442387b709b6 0x1eec3dc83c30026 0x542f4829c862b 0x32bc1a28a5d0c62) (w 0x178c3df8793032a 0x1eec18a87b50bb6 0x1a4431386f70742 0x136c25384a50cda)) (q (w 0xf0c009882d108e 0x2b4218ac7b90f6e 0x24465865301a2 0x29744c0800b0f7a) (w 0x1f0425183c30742 0x322a068c7bf0a82 0xa945138a01100e 0xcfc291830d0eb2))) (q (q (w 0x14141b9837901a2 0x176c2f189370f7e 0x1ee418a809d0876 0x58431386490436) (w 0x129c25284a9102e 0x1c243db84db1946 0xf0c009882d108e 0x3b43c9409d861e)) (q (w 0x178466787b501a3 0x20b4367809d0bbe 0x19a43db409d8026 0x27427783e907da) (w 0x189c32485db0786 0x28f204ec0130bbe 0x12840c280150252 0x16bc2e282a9053e)))))) (q (q (q (q (q (w 0x14242f787590b62 0x21b40fe82390dd2 0xefc1b1806b0cf6 0x1efc187809d0772) (w 0x178c3c981950bb6 0x20b436d86270dee 0x19b4348880d0e66 0x27600985df0f72)) (q (w 0x22f440382970f75 0xa9451382a70126 0x306414f829901d2 0x96c57680bd011a) (w 0xba400280070156 0x19ec34881d113f2 0x1efc49b80130cda 0x1ee40ca821b0bb6))) (q (q (w 0x1ac2f187930bbe 0x3064612829e8127 0x1a440fe81d715ea 0x98c336867b10da) (w 0x75e0ca80130f4a 0x1ac0eb80930461 0x177c3dc85e30f26 0x1ee2049c5db0f7e)) (q (w 0x178c3c985df0462 0xb4410b431580d6 0xdce0428bad1612 0x1edc25cc47917ed) (w 0x5841b98cd7011a 0x192c06f815b0eda 0xc54416886d19ba 0x75c049811700a2)))) (q (q (q (w 0x176c3df801300d6 0x1ee410d85e30f26 0x1c245d940518bbe 0x58466b876d0f6e) (w 0x21b466e815b01be 0x192c2f1879303ae 0x176c3df8013105a 0x23608b85df0f72)) (q (w 0xa743db84b9144d 0x176c0b0815519ae 0x2a52049c5e30f26 0x335218ac3eb08f2) (w 0x1db418a87b70836 0x654049899d01be 0x19b434885e30f26 0x1efc00985df0f72))) (q (q (w 0x1bc3ad81170bb6 0x39457c4093811a 0x87460c829f054e 0xb241318af51826) (w 0x23403b80930f4a 0x178c3c98195022e 0x1ee433686910cfe 0x176c3df80130bbe)) (q (w 0xa9c0ff863c811b 0x304c2bb8c19053e 0x1a44131812b15ea 0x253441e40938cda) (w 0x74445e82e506e2 0xc841a587c08593 0x1ef415683ed0f76 0xb243cb823b040a))))) (q (q (q (q (w 0x24dc15482a7030a 0xe842f18793032a 0x19b433f882d0db6 0x1efc00985df0f72) (w 0x190435b87a50bb6 0xbac666883c8593 0xb2414c825b05c6 0x1edc63a841b0efe)) (q (w 0x5543b68bdd062a 0x1a4406f815701ca 0x1bc3ad80770cda 0x65403980930f4a) (w 0x178c3c985df0f72 0xb2600985db0f7e 0x1dfc3dd834b1079 0x81420d87bd055a))) (q (q (w 0xc540c287b70476 0x289c10e82e317ba 0x95c12d825d04ca 0xb2414f829d0326) (w 0x1cc3ad80930f4a 0x178c3c9819500de 0x177c3dc866d0d22 0x24e2ed87bf0026)) (q (w 0xa5c0ad880712f1 0x22f40c287bb155a 0x3a41528a27054e 0x2f460c829f0532) (w 0x1c055825b15da 0x7440fe89f905d2 0x24c0eb867b10da 0x1e4c0ca8937011a)))) (q (q (q (w 0x1a44416864b0bc6 0x4c2ef87b90cda 0x1282046c5db0f7e 0x1db408b8807114e) (w 0x74406c80df13f2 0x1e4c0eb867b0b8e 0x4c41686db0bc6 0x177c3dc85db0f7e)) (q (w 0x129c366844e8127 0xd0c52e80f7100e 0x1edc44b80ad013a 0xfb41f584190f7a) (w 0x24c037875b0d86 0xefc1be83630a82 0x2c198838f0782 0x1bdc0468003000a))) (q (q (w 0x4c41686270db6 0x6542ed87bf0876 0x178c3c985df0f72 0x8c2028c3a100a2) (w 0x177c3dc8051162e 0x942028c5e30f26 0x5a2046c571073a 0x89a049c75b05a2)) (q (w 0x29e43d2409d8952 0x1db4051807c8157 0x1f63db801301ea 0x5dc63b8a3b05c5) (w 0x128c65181a50f4a 0xac08b812b1932 0x1b6c01684a10936 0x5ac41687c10eda))))))) (q (q (q (q (q (q (w 0xd8c009840d126a 0xfac042807d0f6e 0x2141e083bf0786 0x23f42a3407d8012) (w 0x189c37b88e90a0e 0x338a06fc01309f6 0x47c3b6877f01aa 0x111c250845101c2)) (q (w 0x20b436786db1512 0x200418680e1881a 0x259c1b180df0f76 0x1ee43da801307da) (w 0xd8c07040df810a 0x2a42070c01312ce 0x3841f587b7164e 0x1ed40098801061a))) (q (q (w 0xca400e8027010a 0x17743df40e1861e 0x189c37b897502d3 0x1ef407087bb09f6) (w 0x7401387b901be 0x1f418783330652 0x1f63da80090026 0x279a06fc51b14cd)) (q (w 0x1e9443c8363081a 0x2c24593881681c3 0xf0c00983e90f6e 0x5dc3fe87bc82ef) (w 0x1e943ad81d912ce 0x4c313885f0f76 0x64e461878e82ef 0x1784675417782ee)))) (q (q (q (w 0x4c3d281d9186e 0x5dc0c987bb06c6 0xad465541778012 0x96c07a868f0546) (w 0x19344e482d50eda 0x4c33681d1104e 0x22c11a87a50eb6 0x4ac00481a718be)) (q (w 0x30b407041938f4a 0x4c0bb819311c2 0x1ff4466859481c3 0x5de3ad87bd042e) (w 0x1f0404e845b0d91 0x1a7c168808d0f6e 0x26e43b681770b12 0x1e3c2a0875b0026))) (q (q (w 0x5a438b806b081a 0x192c42f8c1f0efe 0x13fc406882d0c4e 0x1ac3ad80130f72) (w 0x80a046c0e10bc2 0x156c3e08139124e 0x165413f83c30f6e 0x17743df84ef11a6)) (q (w 0x1d6c3da87bd042e 0x4c3dc880d0e2e 0x12bc1a383da813b 0x1f0424d8a89126a) (w 0xefc3828363061e 0x1b3c20683c312ce 0xe84009882d0db6 0x1c2c54441398b12))))) (q (q (q (q (w 0x126c18787c10f7e 0xd8c1df87050bba 0x10343db896b07d2 0x2c9c271417789fe) (w 0x4e40bb84d11612 0x185c50a830d0832 0x1b9436786db013a 0x178427f880d105a)) (q (w 0x24009878f011a 0x3392046c7b500fa 0x384004808d0116 0x57a046c7b500fa) (w 0x32a434180b501ce 0x1034510827b00de 0x17843dc84fb0cbe 0x257c32586db117e))) (q (q (w 0x4c14a878f044a 0xb143ad80090016 0x1eec3da807d01c2 0x186c3e0409d811a) (w 0x156c67a84a30c0e 0x23a43418549016a 0x1ee461c862706de 0x4c14a85b10bc2)) (q (w 0x1eec162800b0f6a 0x317c0e8827b0b7e 0x17843314139834e 0x1ee209cc0130272) (w 0x1eec00985e11446 0x2743da840d0272 0x2403e80e1011a 0x1704344408d8f6a)))) (q (q (q (w 0xc002808c813b 0x2c24049816481c3 0x5de25484d68273 0x2620c9c2b518fd) (w 0x209406a810d085e 0x27c031820f0142 0x354194848e813f 0x6940188a290056)) (q (w 0x2b140c9809f031a 0x2c24042802d0bc6 0xc607a85dd02c2 0x28a042c0031185) (w 0x2244fe40318062 0x2bfc44840898006 0x17844c183d909ea 0x58c0b0800507d6))) (q (q (w 0x27e0b28ac50bc6 0xdd4030863b00b9 0x32f202ec081129e 0x20405780a500c2) (w 0x5841f5809f00fa 0x178c0b28163158a 0x1f60c4890e80c3 0x13c2040cb9f0aa5)) (q (w 0x1ed204fc4f317fe 0x5ec1fe41a58bbe 0x2045e58bc483af 0x116c351408183da) (w 0x83e66384f28407 0x30445fb80af07e5 0x2cc250423182fa 0x20b436d8125133a)))))) (q (q (q (q (q (w 0x68c12483b484a3 0x7c41442498a62 0xaac14e4025804a 0x9fe28a8b5084af) (w 0x13214bc91709e9 0x834335404d966a 0x39c15e42ab83c6 0x16c45542ad881e)) (q (w 0xa24151405b8782 0x1407a81a70d26 0x69c0d4803c8513 0x8d428983be8353) (w 0x1360268c26857b 0x84215ec2bd0b55 0x6ac2e84211864e 0xb562cf8ad88593))) (q (q (w 0x1dfa18ac12b02bd 0x102c2de43218242 0x1c3c31a86a704c2 0x163c2b787130e1a) (w 0x10c00882050372 0x2e541148797068a 0x189c37b866d0cfe 0x30dc1c3895f117e)) (q (w 0xafc59e422989f6 0xafe27d8a5884c3 0x116426c8b430755 0x1afc18b84bb088e) (w 0x21d2193c82d0d9e 0x287a194c4a5094e 0x38c5d1434b83a2 0x11d4506436f8ee2)))) (q (q (q (w 0x217465f4371825e 0xea1b9cb77025e 0x113c088884b003a 0xee1f483bc803b) (w 0x14f41a883e506d9 0xd4607687b48223 0xd4218ac07b0629 0x11dc4b943518bb6)) (q (w 0xe3e1c9892086eb 0x151c4ec86071441 0x4c1b4862711d2 0x6f459c818c8727) (w 0x23921cec1ed156e 0xd843de43b58826 0x7d21ecc7c10f76 0x1cf42d941f58986))) (q (q (w 0x4c40686eb1262 0x1f04178811d0962 0x2b140b1816507ba 0x1ec24a411d8efe) (w 0x91c0c642f18026 0x4743d243db8486 0xf964b8846e823b 0x326a0f4c1e9143d)) (q (w 0x12821fec013081a 0xab21b5c12906d6 0x12143de42ad824a 0x103e4da83ac8817) (w 0x14b220cc2451761 0x4c2bb82630442 0x2654473892e8443 0x17d220dc01308d6))))) (q (q (q (q (w 0x4c2f7446f8026 0x121600985f088eb 0x164a247c0130b31 0x4c30544958026) (w 0x12be009860c894f 0x184225cc01309c1 0x4c49744d98026 0xa6e009829a89b7)) (q (w 0x203a270c01312a1 0x4c40844e38026 0x144e009874a8a0b 0x1cea28ac01312c9) (w 0x4c519452d8026 0x14f600988168a63 0x204a2a4c0131031 0x4c375456d8026))) (q (q (w 0x15de0098bcc8adf 0x21b22c7c0130f2d 0x4c4e145938026 0x16be0098c748b33) (w 0x5aa2d9c013153d 0x4c609416b8026 0x30e00980c28b8f 0x19ea2e8c01318cd)) (q (w 0x4c49845e98026 0xf1600983c48bdf 0x12ea0eac01303a9 0x4c14544bb8026) (w 0x17c60098c048517 0x1a32166c0130599 0x4c66e45f58026 0x182e009895c8c0f)))) (q (q (q (w 0x2f3a12ac01304a9 0x4c2dd460d8026 0x94600982508b77 0x8a2308c0130da1) (w 0x4c13042298026 0x4e009832684c3 0x892193c7830f71 0xaba02cc4b100b2)) (q (w 0x15ec5c34627822e 0x2fc22bdc6210c3e 0x12ba30fc54b09f6 0x98c29d46318b62) (w 0x2b5c09d814a8a77 0x52e28e8b948277 0x103411286cf160d 0x1e4c13181be8c93))) (q (q (w 0x1eec65787928cc7 0x10ac22746698f72 0x57e03c815e8cdb 0x89233dc4c314ed) (w 0x10c67c45fd8bfa 0xc2c21b82328d1b 0x3540838c0a8467 0x3382083c037155e)) (q (w 0xdc5578065012e 0x1a61258068886f 0x13c2347c17b17f1 0xe5c31046a3930a) (w 0x89a2d3c2fb0b4e 0x15f458042278786 0xfe61fc8a348d4f 0x98c3d787a70a09))))))))) (q (q (q (q (q (q (q (q (w 0xbfc52f46b78536 0xc242be85d313b6 0x10fc13182548d87 0x1efc28286b70f4e) (w 0x10fe0b0812f0f6a 0x4bc2be880b1589 0x1b0c21f85bf02c2 0x174a21fc161025e)) (q (w 0x12b42d6450585fe 0x10bc33d830d06b6 0x238c36a857d0ff2 0x2c921adc18b087e) (w 0xd6c217c18b05f2 0xbfc562435b8afa 0x174c1b8c16106e2 0x116c2fe435b86b6))) (q (q (w 0x2b7c6518226887f 0x15f41b987bf0f6e 0xd6c48282ff02c2 0x89e2e983710f6a) (w 0x584606887d152d 0xdc629983f886b7 0x15f41b889e31769 0x89c5628b0906e3)) (q (w 0x1882113c22706b6 0xbfe17f857d098e 0xd6e5da86a713c5 0xdc416780710ebd) (w 0x152c2b686bd0fba 0xe8425184ff0cae 0xd6c1e185d90072 0xb3e5da82ff044e)))) (q (q (q (w 0x144c26d86cb06dd 0x114423d848d0f6a 0x2ed425184cb059e 0x89e282822705fe) (w 0x163a167c06f0b25 0x78c01042ff832a 0xe842c84021830e 0xd220b9c173137e)) (q (w 0x2e9a1adc5ff171a 0x16921a5c7bb0696 0x146c1a580390ff2 0x13ec0b3878f0cd2) (w 0x1e943dd82f90c42 0x15f40c5829502e6 0x23a4289873709fe 0x10bc3d241678a96))) (q (q (w 0xd6c3e3434b8afa 0x187425189470072 0x1f8c3c382f90c42 0xd2c0b981670f56) (w 0x89c2be851710fe 0x16fc331416789fe 0x74417588d50c3a 0xa5409082af0b8e)) (q (w 0x1dfc0b384ff0afa 0x17642e94121844e 0xbac190887a82cf 0x1934090822702ce) (w 0x176421787a50e0e 0x17f2090c57d0242 0x19543da845101b2 0x5845b086df1702))))) (q (q (q (q (w 0x14a43dd4167806e 0x59c2b8840d0f66 0xdc37387b50946 0x28c0b08b0913c6) (w 0x2442d541678996 0x2fc0a286370222 0x2e244fd828d1146 0x15f430c837d031a)) (q (w 0x15fc00380050ae2 0xdc37380cb0992 0x2464f18c810996 0x2e341268a451715) (w 0x24461982c10b4a 0x15fc4f181611902 0x28c06584c91612 0x18c054409182ce))) (q (q (w 0x14dc2d540bf849a 0x24405f818d049e 0x28c4f1857f006e 0x2b1426481611612) (w 0x17c5ec810c8123 0x2fa436c41678286 0x34c146814501ee 0x48c127818d05fa)) (q (w 0xdc05f8167161e 0x2c242bf81610146 0x13242658091061a 0x167c1af4123958a) (w 0xa345c08b6101fa 0x244127818d188a 0x5845628037017e 0x43400f8008817f)))) (q (q (q (w 0x2c3c053814300be 0xdc0b08123017e 0xc34584857f0146 0x2b1426484cb0122) (w 0x1b3c36d8a3e8123 0x114423e87b5044a 0x128c051830d0122 0x24656284cb0992)) (q (w 0x2b1205fc2210c0d 0x108c2a140fd898a 0x94431a4123880e 0x5241438c6282cf) (w 0x10a420a414985c6 0x88663c879882e7 0x22113c4ab09c1 0x31243ef42c18592))) (q (q (w 0x84e10982248593 0x7de3e081f70efd 0x15aa190c3d90f7d 0x1f021a5c4fd0d4a) (w 0x182412a435b9212 0x98c20685c70a6a 0xd7e2ae861e84ab 0xb3a042c0850079)) (q (w 0x364578423f847e 0x292c58442cf80d6 0xdc627a80a286df 0xdce3db86110f7d) (w 0x12e21adc35b0f49 0x181a1ecc75f0eca 0x38c12b43f981b2 0x95e2ef877281c7)))))) (q (q (q (q (q (w 0xeba203c5c11829 0x1bdc2a543af881e 0x10560fa84ec881f 0x1002211c9ff18b1) (w 0x216c2d384f305a2 0x10a6263892507ba 0x10be03a812902b5 0x153223dc2f317c9)) (q (w 0x1ed2246c541123a 0x6f40d7446188c2 0x104c06741af9052 0x12ae23584da819f) (w 0x1db20c3c1870dad 0x20fc25344ad9912 0xdfa180c4a90602 0x1efc3e087bb0b82))) (q (q (w 0xcbc27187b486ff 0x444e5432f861e 0x84c22c803f024a 0x10342fe80ef0632) (w 0x141c1a184748973 0x195c4e844c58a46 0x132e12285568993 0x128401f89f30c9d)) (q (w 0x115449c85770936 0x17da22fc40d08be 0x103c28444e18d9e 0x141e5fe83288a0b) (w 0x136c32583c9085e 0x982291c2250a7a 0x98626983290686 0xe72264c4c90ae5)))) (q (q (q (w 0x298c4b8806b022e 0x2b1c0e5810e89a7 0x72e065847902f2 0x14f20f4c2f703d1) (w 0x2aba29bc60b074e 0x1afc1d744898912 0x15ae1e18557844a 0x292071c19501c5)) (q (w 0xfac05780a7086e 0x1a8c244809e814f 0x128c29a409f82f2 0x2dfc26184f282f3) (w 0x12062ed8480886f 0x10620f4c18b03d1 0xc4466c427f84fe 0x1e4a188c7a50efe))) (q (q (w 0x58a20cc7a50b8e 0x58456281650882 0x3b464689708883 0x130e132829e8913) (w 0x2e9c2a382011635 0x103c5ca457386d2 0xd041c480b6881f 0x14de29b80ee8713)) (q (w 0x2b2a2bec40d0425 0x2384566459f8106 0x5922d2c08b0006 0x1bb40b084ad0326) (w 0x7940418019031a 0x7c0458003165a 0x12b437641938b4a 0x64c0c486930572))))) (q (q (q (q (w 0x7c0d3808b0106 0x63200fc5a5000a 0x64e11a8693038a 0x1ee43df84070f81) (w 0x7961ef87330b06 0xac04d802d1245 0x2342c38307066a 0xc599819300fa)) (q (w 0x17742f08235000a 0x7c41485e311c2 0x29243b5409b834e 0x1b6c1878183081a) (w 0xbc112802b0d9e 0xf7434084a310ba 0xa8c2f187b50136 0x2ccc0c9807d0312))) (q (q (w 0x20a411a80050006 0x1e92017c1a7003e 0x131c11286db0a72 0x178c3da81e5051e) (w 0xbc15282b5056e 0xc59981930bc2 0x140d3801f1052 0xfa42d08094805f)) (q (w 0xd741a7802a812b 0x1bb2015c4f51772 0x25401581610b3e 0x178c11a85e109fe) (w 0x7c01788290bba 0x153c488402b834e 0x1bb204dc03b0c2e 0x167c01582d102ca)))) (q (q (q (w 0x8d427f80950136 0xbc41485e10bba 0xae00f81a7046e 0x1dfc228868f0eb5) (w 0x1ee44a584bb196a 0x1e9404687b30bc2 0x209c3da80050006 0xac07d80d90e0e)) (q (w 0xbe0d3801f1052 0x1db43df84630c15 0xfdc41985e11252 0xbc0b084ad02c6) (w 0x1ed407a802701b2 0x7e00f802b01f6 0x322015c24b0f79 0x1574166402f82e6))) (q (q (w 0x256114861e811b 0x14d204dc49914f5 0x5540a98a8709aa 0x3ee18b857681eb) (w 0x211c217895b0a0d 0x278c2bd41538c96 0x36c31f417385fa 0x1e418d83b081b7)) (q (w 0x64e09587a48307 0x441a186350651 0x49424b83ab075a 0x119443a41a7885e) (w 0x192c2178bfd0a46 0x90c58441e5844a 0xad61238b088453 0xade07b802d0519))))))) (q (q (q (q (q (q (w 0xca15cc6390d61 0x732019c47d01ee 0x18c186818d0656 0x178c16141cd80ca) (w 0x44c05485db038a 0x3dc0b0802d056e 0xb3427a8b08859b 0xb360b0837102c2)) (q (w 0xca195c16106e1 0xce27b8aaf0286 0x44c08680d50399 0xcc584802d056e) (w 0x584166832b01ee 0xcc27a8ac48067 0x164c3c9403382c2 0x1e3c2ef85e30f72))) (q (q (w 0x2a403580830472 0x2c2401680650142 0x58423c8807158a 0x75c25640338066) (w 0x2a6051808382c6 0x2abc27840338066 0x12b4584816508f2 0x50e019835902c2)) (q (w 0x73605181d702c5 0x25820a1c143005a 0x3542788aaf082e 0x11e407b810d000a) (w 0xb360a181610106 0x43416680d709e1 0x20c07b8479051a 0x35e0a1800502c2)))) (q (q (q (w 0x7140d080510f1d 0xadc2f185db0586 0x50c0b080f70226 0x3de06b8b090146) (w 0x1f041bf88cf1035 0x24dc30d87b90aa2 0x1efc3fc84510bbe 0x201c1cb881d08fe)) (q (w 0x3dc239857f0f7a 0xcc06b8b090146 0x50e32287b6821b 0x11cc23f89d30219) (w 0x43606b80a301ee 0x50c15bc5df0f71 0x1efc22886210f82 0x15fc3de839708fe))) (q (q (w 0x2c2423988250f66 0xcc40387f9021a 0xce06b80a301ee 0x113a06bc16109e9) (w 0x75c08e40f799be 0x2b1c0e58b74821b 0x11e4019816101e6 0xd341fc844e8287)) (q (w 0x2dc445c8401082e 0x5840c9875b00e2 0x5940a182d108f2 0x1c608687b3095a) (w 0x3242086c5e30f25 0x337a0e5cac7018a 0x3da166c34d0066 0xc341ca8147018a))))) (q (q (q (q (w 0x584563859d012e 0x31606580f30066 0x53c17585e30831 0x31440387f90732) (w 0x2b1405181610196 0x3160388b090326 0x12c31280d30ba9 0x12a420c87c105d6)) (q (w 0x2b140b089e10bc6 0x11fc22881930f6e 0x1ecc2bf87bd0146 0xe5c3fc8b09018a) (w 0x3de03880a3100e 0x7443c7807f11e1 0xabc2ef8051089e 0xb342f18793082e))) (q (q (w 0xcc062800901ee 0x64c03887a51612 0x15c5af87ba80ff 0x17c02581450946) (w 0x2c245628161000e 0xed400440c58f66 0x106436d82eb018a 0xce427f85e3044a)) (q (w 0xc2c18481930066 0x177c56280a301aa 0x1552038c07100fe 0x1f041bf894d06c6) (w 0x25c373407f8f6e 0x1fc4f1804b029e 0xabc175855b03a2 0x14743c98419092a)))) (q (q (q (w 0x1b6c2ed87bf0186 0x1ef41ef82250e2e 0xcc0b087b70326 0xf9c1f687a50786) (w 0x1ee4562882501aa 0x28c58483e10bbe 0x27c0b2404b80e2 0x1c402583eb095a)) (q (w 0x12b45d98b088097 0x12c06b407182c2 0x25e3d6878e80ff 0x2af2062c0870f1d) (w 0x35e0438911172e 0x1e4c14186270de9 0xc3408785e30826 0x32ac0048ab501a6))) (q (q (w 0x74431d8a01118e 0x58411a8237048e 0x21c3d28ac50066 0x225c0c7804b00e2) (w 0xefc18780d70f7a 0x144c39b8087077a 0x1ee43df804b00e2 0x1dbc3c940d780fe)) (q (w 0x32c08782a50bc6 0x5841b780f781e6 0x1c1c3488ac50066 0x3da0a7c78f0f72) (w 0x43207bc78f02c2 0x2943dd82390dc6 0x3dc004805f14da 0x1a4406b878f029e)))))) (q (q (q (q (q (w 0xcc0b087070cfe 0x1e94562804b00e2 0x2206bc07f0f72 0xc1c01b8c850dce) (w 0x58403f8ac501ae 0x1fe02580710066 0x14340e884f91605 0x29c4035830f0bd2)) (q (w 0x65428987371002 0x1b8c64788c081af 0x1e4c0ca80d70f76 0x1e3c383867f0bc6) (w 0x1943dc87a502c2 0x1c423e8473061a 0x1fc23c8ac50096 0x1f0438087bc81af))) (q (q (w 0x8a409d818d05fa 0x1eec1b180350496 0x200c05080a5122e 0x17406b8087156a) (w 0x1efc3dc845102c2 0x11f4239830d00ca 0x11e4562804b00e2 0x12c03881cd00fe)) (q (w 0x1c60b08bb280bb 0x1eda03fc0a90096 0x280457b40d782ee 0x15444b183770012) (w 0x305415280d70ab6 0x13fc054803302c2 0x1ee41ef8733158a 0x1fc3df85c100ba)))) (q (q (q (w 0x1ef40f9891081ef 0x156c27f804b01ee 0x1efc02e87c101ae 0x26843db40f780fe) (w 0x13ec1dd85b9058e 0x145c45f87030f76 0x199a09dc7bf0b82 0x1ef42d6824b049a)) (q (w 0x114423a881b0a36 0x2c2427f804b01ee 0x35c09d855b0b82 0xf7c39987c10f7e) (w 0x1e9402e87b30f72 0x170c42a40f780fe 0x98c53085b90b8a 0x25d418985e30f26))) (q (q (w 0x1cdc27d855f0ac2 0x72c227413b8a26 0xc1c0048a010672 0x5842a8896306ee) (w 0x53e5848ac50066 0x13ec1b4813b0a8d 0x156c4ab87b68277 0x147409d87bb029e)) (q (w 0xf7c38b87bf09fe 0x1ee428b88bf0e06 0x1fc3d280f70f66 0x4ee3de805d0152) (w 0x156c4ed83091221 0x1eec27d83690a8e 0x13fc0488a0f137e 0x1ecc3dc85170e06))))) (q (q (q (q (w 0x1541ed80a48123 0x1e3c5b2839f05fa 0xeec2a381d90ab6 0x5843dd84fb06d2) (w 0x2c2403287b30f4a 0x201c4f18a55158a 0x24409d847308fa 0x1ee428b870301ee)) (q (w 0x174025807f158a 0x1e3a025c5db0152 0x92c3c7405587b6 0x12e2ef804a80bb) (w 0x1fe06982f30289 0x79c048c5e305bd 0xbdc23380090266 0xcc0b0818b00c6))) (q (q (w 0x2c2456280a30096 0x12c03f809080c7 0x176c3df409182c2 0x2a607c8a28814b) (w 0x29439f84a90f6d 0x24417582fb0f82 0x28c5628133000e 0x65415b40918096)) (q (w 0xd5405487930b1e 0x29658480a302c2 0x1b7417d88210f81 0x354052830d072a) (w 0x7141e184250f7a 0x1eec0508239049e 0x7c402988ad0f1e 0xd404881d103d6)))) (q (q (q (w 0x584099807f031a 0x2c2456280a30096 0x7143a2405380c6 0x51c0c680350dbe) (w 0x4c407980cb00fe 0xcc0b080530012 0x2c2456280a30096 0x9b4067405380c6)) (q (w 0x167401a830d031a 0x1b9c09880f30196 0x17c0328009100e 0x2b14584806300a6) (w 0x12c01981610146 0x13c419c866c80a7 0x5842ef88b717ee 0x43c01b804b0066))) (q (q (w 0x2407980cd051a 0x14c23c803302c2 0x3cc11983f0806f 0x13c427a82c30012) (w 0xcc0b085e30bb6 0xde01b805308f2 0x240798c8707e1 0xd401984f109ea)) (q (w 0x5840298479006e 0x240a184f4806b 0x58423c803502ca 0x14c04180530066) (w 0x14c07f80828067 0xde0eb8052806b 0x14c01a80710ed9 0xd8c0f8810280bf)))))))) (q (q (q (q (q (q (w 0x1b6c02c849f0f76 0xfac3d98225023e 0x1f0402584a300be 0xdc01983dd0efe) (w 0x304402980350eda 0xde02980350eda 0x1eec2e586790d55 0x7440f581f10f1e)) (q (w 0x24c00387b3020a 0x59421487c10266 0x14c01a876d006e 0x1a8c0b0804b0066) (w 0x1db423c803702ca 0xce0298161006a 0x152201ac1250631 0x1532007c00f0022))) (q (q (w 0x336a01bc045008e 0x78c3c7404b836e 0x16659c878e80a7 0x14d202fc1bd0f1d) (w 0x2b43db40638326 0x1c6269878e80cb 0x1f3203fc39d0f1d 0x20e3f687f50516)) (q (w 0xa6a048c03702b5 0xe2429e4093944e 0x3bc01f801109b6 0x89436784430632) (w 0x12ec36787c5088a 0x14dc3ed403f844a 0x2e4a01fc03f0f8e 0x1a8419440a18022)))) (q (q (q (w 0x1b3c5448341039e 0x29611284db0a7a 0x3ea054c3a30f1d 0x101403a815b008e) (w 0x1af44f983c9140e 0x14f407588270d96 0x1c1c289854b09b6 0x181a056c3170976)) (q (w 0x19c431c8075024e 0x232414f82a90336 0x336383869104c6 0x11ea067c6cb199d) (w 0x263416940d38262 0x35605284b90b5e 0x3ce07680ad0f29 0x12e2010c2450041))) (q (q (w 0x18a43f240f78606 0xf5429e40f98f8e 0xfc07980f881f7 0x1e8c53c87b0807f) (w 0x40e07685f681e7 0x11440a8817909ed 0x1b3c0b08a890426 0x1832082c40d044a)) (q (w 0x1e4463d80d50d1a 0x35611286db0f32 0x3b44b884b91009 0x1ed4112864b01aa) (w 0x49e121818681ab 0x127a09dc18104e5 0x328c0a1c56d074a 0x21fc325815b0f6e))))) (q (q (q (q (w 0x16345628517044a 0x51e5da816e828b 0x51c25185350349 0x6920a3c5710be6) (w 0xe840c9814707ca 0x894325851710fe 0x1e8a0a7c1450bc2 0x50c16484a902a6)) (q (w 0x894325815b0632 0x21fc0a781930f6e 0xd2a0a1c5e10a2e 0x1f0406b83fd029a) (w 0x12843dd8365028e 0x1efc206812b026e 0x50c01987b50f4a 0x1a5c0a285890a06))) (q (q (w 0xbc206bc51710fe 0x50e06b878f0326 0xff42a18c0f0f81 0x1eec32086f109fa) (w 0x4dc1b580eb0946 0x103415683151492 0xcc3da87a50f7e 0x145c43f85030286)) (q (w 0x1e3c11286cf0c96 0xda40b340d781ae 0x192c217879d10ea 0xf743794137844a) (w 0x17442f087930dda 0x50e3d280d70742 0xfec1ad8837041d 0x1bb420c802b0de6)))) (q (q (q (w 0xbc43c785e10f26 0x1e9409581430ba2 0x35c26883a10b12 0x128c2288a3e8057) (w 0x13cc27a887f0d9e 0x4e41fd8517044a 0xac0b080330f6a 0x2174276402b81ae)) (q (w 0x7e41f48a7511f6 0x15c43d985df01aa 0x35e2f0802b0a06 0x50e28185df01a9) (w 0x1e4c19781f912d1 0x50c1f4841508a2 0xac2f080d70f66 0x1df404f8b6881af))) (q (q (w 0x1e4c4e78b0714f2 0x1ed406a840d01e6 0x192c36787b30bbe 0x178428b822510fe) (w 0x356015850301ae 0x33da06bc39112d1 0xef41dc806b061e 0x1efc2388cf906c6)) (q (w 0xfb420681930f4a 0x3b409c802b0f66 0xcc3da85e10f26 0x5ec567402b81aa) (w 0x3b40d240d5898e 0x17442f0879301e7 0x12941d741438f4a 0xcc3da83cd01ea)))))) (q (q (q (q (w 0xf4409183ae81eb 0x1994377817509fa 0xc5407580010c7e 0x3d4206836b00f6) (w 0x1b6c3838827055a 0x1afc36780330f6a 0x57c0664001844a 0x42f0879301da)) (q (w 0x1b3c36d82ad0416 0x1c1c1128063104e 0x140c3d984610a82 0x1ed420687a50326) (w 0x50c08e813d0066 0x1ed421f87b68003 0x9543e040cd8066 0x3345b384ad10b6))) (q (q (w 0x2fc67c878f06c6 0x17843c980ed08e2 0x58401987b50002 0x1e943df87bd0286) (w 0x1d6a000c02b0326 0x3a40ae402b87ba 0x27c56784ac817f 0x94410440cd82c2)) (q (w 0x1834006854d0a8e 0x151c4bf838d0ba2 0x256c232898081eb 0x48e1e686290ea2) (w 0x1662056c0ad0f69 0x1b14357846508d2 0x50e1ef873d0952 0xfd44f783bf06f5)))) (q (q (q (w 0x33145f686210456 0x12520a2c1ef0ae2 0x25fa0a3c3830abe 0xd8c2b886210946) (w 0x64c2d9414f9076 0x7440a7815185d6 0x1b6c3d284ff11aa 0x1ed20a7c001044a)) (q (w 0x187c16585e30f1a 0x54c103871282a7 0x1db451384ab13ea 0x89432587bf0f4a) (w 0x1cdc1c585170e06 0x9f400087b90a26 0xc6431e82b082a7 0x187c02482cb03fe))) (w 0x144c39b838b0a8e 0x15f84fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644890810),(7,58830784421895),(9,31133418915283601407000582),(14,4381532852081048213366829793575056),(15,1058469619772547207),(16,8892366574258851537069),(17,72846304045474638944657577),(18,1058448728514551943),(21,139103321661456),(23,65592121722282586550730899),(24,1008920128266493985),(25,1761313),(26,2147663891),(27,58830448975883),(28,1139547611097399374),(29,1085491219147604110),(30,1035928528602734689),(31,4868347825001918953359860426268704),(37,1360118426701742121),(38,1139543212648005808),(39,128658498511049),(40,1761327),(41,102815948431406),(42,98967925956654),(43,129207784136843),(44,842268248410013742),(45,1053956125547126926),(46,132503030603822),(47,1058448728111824942),(48,113811735674913),(49,12483002455),(50,1117021915238023320),(51,190221686333466),(52,9187564030580252598417),(56,86446866914381592246206496),(62,131953543487632),(63,1058448727105191982),(64,9298240006267967332527),(65,9298276034513887756375),(66,579425459257975626493840007265),(68,8486434621845811880075),(70,563012083009577002),(72,10552019549200209526795),(73,9150404799258694139926),(74,37480648475195075696345126),(75,1085481321059459118),(76,66498631664601462463430801),(77,1666430274995052571),(78,113643639274791254042091607),(79,123708950945945),(80,23576673127319215200657418),(81,15033630753),(82,3763572688584954200096),(83,68009715026031669142495374),(84,1121528812326428718),(85,1288131753848266784),(86,7895670387641527427104),(87,1013423727491358865),(91,28110587807869520008265734),(95,1288059732145324039),(97,9150666050926625734753),(98,113809185431598),(102,1013430876330237985),(103,231461559664662),(104,12214525975),(105,102816485187731),(106,1139534414675681425),(107,1053963822799904966),(109,1823971594523983878),(111,1612416773058781282),(112,117661637206151),(113,93696215596118192817561625),(119,2147663886),(121,15502598167),(122,7343088968509923137284191679897632),(123,69519949702104501967241248),(124,72544035606949261717733408),(125,508960090112991264),(126,139103053250593),(129,1540287703248658487),(130,1013424271206694945),(131,68007981018575742270840969),(134,1761334),(136,74962293200720958181728424),(138,1288129554824822798),(140,15090724712026558668814),(141,138555110105305),(142,12483526689),(144,139104395567159),(145,61151627521332319459823603763085172768),(147,8671005642625088069777),(150,1058448727910498350),(151,1139543211977146528),(155,4746534482819147897407736583028742),(156,16174415905),(157,4543715363933071692003986176606342),(161,37783396497502135961526304),(162,42041866001037801908819384600676917419),(163,111234531356220838533414989),(164,66497856896849516015362202),(165,13208413754460539248678),(166,1414190210337841178),(167,1139547061341741242),(168,103916331556906),(169,337591015619706257788380296682107388239904),(175,60149757574454939492066101774245953560),(177,10470228001),(178,10470162465),(180,1499256),(181,6510272537),(182,1585329197751664657),(184,544988887132012576),(185,1139543210299138205),(187,68727597793377),(193,1504258905692782599),(194,222104838832168),(201,1523739),(206,71031291808897980798419078),(207,100616656707630),(208,792729753027223687),(210,1892438),(211,6775032938642011780032444294758427),(212,824254950284402785),(214,14027415695),(215,71032878246906568029356166),(218,891425031574052344718489616454),(223,128658296438834),(225,128104447197230),(228,1139543212648169641),(234,264937304471315608136763785234),(242,299610808873115558086973849623),(244,1058448728984494237),(250,76473192207307015183794383),(251,138548935073852),(252,1139547061341659341),(253,9298240006267967193133),(257,106390084357094681826557981),(260,2515296122368783587787465577086982),(261,1540297598853333017),(262,139100771770541),(263,1085491219214500000),(264,1085494517682487497),(265,47834259308566),(267,131951059410991),(268,8892389092256384262289),(272,9298167919527609155616),(273,9335174032310597853400),(274,428),(275,3579064712148986077210),(280,1085491219147202705),(287,508963386433069073),(288,4132304886632550826000),(292,8892371099300633370793),(296,4966318099),(297,138546585993272),(298,562997786136993818),(299,9150593985084169961561),(304,14315155339691296497743),(319,1085496718316134573),(320,128658296061990),(322,1558374127755739162),(324,626464157661498782072014315655),(325,68726658097231),(326,7969808679346279465096),(327,139102986379445),(328,9187577554574280925337),(331,8302030243050049241230),(341,139100771705005),(342,12766687287315572318227),(343,32439284351002),(346,1008903635055484961),(348,179771359182854),(349,1288072927291588630),(350,72845455409661261185933454),(351,13356005721448725143631),(352,71032915140390865211629706),(359,157240565883023),(360,132506251927705),(361,1837521980254511180),(362,72846525437937515333279914),(367,56826413423925238221193362),(374,14020088512500382261301),(383,463901001410535466),(384,4612208495364301062176),(386,220457719136328),(392,102265050628110),(396,2147696662),(400,1135043461647253564),(401,827042477460455760500823244872),(403,1630429522770616362),(404,213311766110280),(406,8560329705973458714759),(411,765690008891220007),(413,1085481322938507406),(414,5903665253400881897533),(420,1085495068377948360),(424,16710557719),(425,1085481319381712967),(431,563012083009773610),(432,563016481458970684),(438,74962293200719307437891782),(441,1117015858729320480),(442,596758736424455113903668060365),(448,131955220553809),(449,1630361895557537869),(453,1612345298024603689),(455,8892398120348642025670),(457,563008783870738511),(461,1117025214175879373),(465,1121528812326477993),(477,1630361895893065770),(482,1585320400450592800),(485,116010692018355),(489,13577366650333038387277),(491,12987016787981905428497),(492,106394770293986003725320208),(494,139103321661585),(495,413),(497,96768433111086),(498,856740954015589664296890794010),(503,1139534415279685789),(505,132505983983792),(507,1121520013012082833),(510,68727597711447),(511,1558299901862240282),(514,3210107309380807507974),(517,13208949747138566045766),(519,58830852251686),(524,102266795687962),(525,76471494611385895008600089),(527,1040445325121503367),(529,71031328720404924974973062),(531,103371644007166285533864018),(533,14832787611),(534,9335169510015715664027),(535,157235464634379),(536,238053864243226),(537,9335174029561348718773),(539,1139534415212970144),(542,1139540460647653546),(544,113811198804001),(555,9335137998015013806255),(558,5111781306087448420074736876699680),(559,7018540703383010556353637383290886),(560,128657223434266),(566,9187491972433707212945),(567,1693419987324829752),(570,1693419988130267224),(571,8892384605152250298575),(576,1121525514932789455),(577,70730646945142892467445960),(578,1693419988130267192),(579,1053968768856514614),(580,3210102802481504583706),(582,126451018448938),(583,1657386792527724592),(584,8892344074404871397580),(586,1657386792527921232),(595,1711436585663037532),(598,10201727009),(599,1711436585663037500),(602,1837521980522823709),(604,3763572688034594029590),(609,1396146123604934675),(610,113652235457531251960594505),(612,1139543212648317134),(613,9187564032779745616045),(614,1139540462124204220),(619,68727597793372),(620,4612172457770182328380),(621,53332488683552),(622,9335137998013403193519),(623,14905446625006609326090),(624,1932100870829891606),(625,48384350666807),(627,842274846889312426),(629,235851083235354),(631,13577920662914648899632),(642,57181517660198),(649,420),(650,32438948806682),(651,416),(659,6174687306),(660,58830046773327),(661,891425031574052344718489354278),(662,14021083914122044071965),(664,56630755123279),(666,6174728218),(669,1396163717200535590),(670,53332220182560),(673,7785431122),(676,58830784872486),(677,424),(678,58830449360938),(683,3210111815179927961614),(691,108203325476540737525571663),(693,7711130882162963922958),(694,53332488618016),(695,32989308665882),(697,7342497225311909192203862630547462),(698,132503030833198),(699,43435675926542),(701,9335137989766931775669),(702,5839044630),(704,8855504637148823773366),(709,1085494515534741673),(711,26391433527334),(712,9335174030111171772494),(713,463901001410535438),(714,13577348635934797389872),(715,1058470171138973835),(717,8671005666816961405067),(719,1085463728604979335),(721,103916265373864),(727,53331481591834),(729,32989308600346),(733,481918149437284378),(740,9187577559522083152025),(742,111834272426525270594928690),(747,1053968771675086944),(756,463901001343385614),(758,1058449279075876910),(759,6174687258),(760,2147721230),(762,12987052816778924843040),(763,1540287703248658454),(768,1062978719843836079),(771,1745010702),(774,3959685134),(775,1288115264998817806),(776,544988887064903712),(777,8634008563437687357575),(778,936862535235526801),(783,59380809392170),(785,1134973633061117984),(789,563013732679901276),(790,74962293205220159091564751),(791,37783396411922746716946464),(792,14020088505352952709171),(793,113261374865430),(794,213856219643910),(799,222652312666118),(800,224851335921670),(801,1842038771873669164),(803,3449143),(804,5906292791),(805,3514655),(806,3547451),(808,1085468127255675049),(809,76473708761182573218447534),(812,3383583),(815,1666460520424325170),(816,4427475311459307946008),(817,1053968768856653883),(820,13208922725544895512623),(821,1139513522277163178),(823,8892344070006086434985),(825,17531343052985563827470346),(827,3350827),(830,93469629595694),(832,1139531664017686696),(833,17531416866987303042629638),(834,128650109009999),(835,168780672630856),(836,113643491678320666228826199),(837,3383643),(840,3547447),(844,8892389116998886039767),(845,15032655897),(846,13208332681418425950255),(847,1085496717980688557),(848,3187015),(849,1013428677307007133),(852,1117019163707097185),(854,224306009833544),(858,32039633624114613744893962),(860,1035941176207073322),(861,1135037413930401981),(862,3481935),(863,3514703),(864,12618036865013211848759),(866,68725986951200),(867,7261360160768925175141195976376392),(869,3449175),(871,3514711),(873,13356005721448725102666),(877,3514715),(886,113262181089312),(889,10200997911),(891,3481959),(892,932341341542989970),(897,3416427),(899,432),(905,37480832969660159670714408),(908,138553498763357),(920,623996742093032377856596467912),(923,3449191),(924,623996742093032377856596476104),(927,68727597662268),(931,9298244509318241452204),(934,132505983885488),(936,12987016787981905813536),(947,1666390692912095282),(948,117659959230487),(956,1117015867252736089),(965,138548934877277),(966,1288077324331466777),(997,1080977166776803345),(1001,8053899350),(1004,1135035757279961163),(1024,1058459725644046478),(1037,544999334170386520),(1041,1630431723405295658),(1042,116562259992721),(1043,3547423),(1045,11142297321521979711530),(1047,6936818045462168944774),(1051,88521223381088),(1053,1139543212648317130),(1056,1085491219751624864),(1057,1139513522008596634),(1059,3514721),(1066,3099395317540793450536),(1069,1139534414675706009),(1070,139103322218696),(1071,3481903),(1077,963870386218524806),(1080,9150593984536427307062),(1087,3416411),(1090,968388282987126926),(1098,36573880323514957748928556),(1099,13208413754460270542886),(1106,1040445877024571527),(1108,3449203),(1109,1053956125546889354),(1111,968388282986643591),(1112,1139513522210095258),(1114,113812742193233),(1117,1918659564040838266886),(1118,32340684347767820887670790),(1119,3416435),(1122,1666400589724663858),(1124,1396148323836420118),(1128,129207784038539),(1130,1139543212648317098),(1133,1058448728581857422),(1135,2040035),(1138,7933045819780329840787),(1140,3481963),(1143,96218677321870),(1147,9298244509316563935374),(1148,1288077325875019805),(1152,1085491220020134095),(1158,1085485721589465289),(1161,123709622509772),(1162,136904298930380),(1164,130304208887976),(1165,15704318051),(1166,15705358435),(1168,1085491219147604166),(1172,126458200178759),(1181,544988887400448032),(1183,9298244509318241820880),(1186,123709622419609),(1191,114363102093451),(1194,1139539913509298381),(1196,8670983143871089336523),(1197,12987052816778052313120),(1204,1053956675907190982),(1208,1288077325875019802),(1215,190221686227003),(1217,123709354016928),(1221,9335151511563212128460),(1223,26297235985448724523532298),(1224,123708816728209),(1227,157239759601690),(1231,373842204814802950),(1239,1139544860908806301),(1241,792729753094414482),(1243,1085495067438088337),(1248,200666509836360),(1251,4381495706021261461097490666356870),(1254,76473745650166570851860680),(1255,190223900885021),(1265,139103053611165),(1268,14020088512500718198876),(1270,1085497266998477000),(1274,1630361895557636173),(1276,842273197286178962),(1280,118207768879242),(1284,76171182131347189529133243),(1285,1837537373954220104),(1289,1139544862318362829),(1291,1121528812594897041),(1294,1139547609687875765),(1295,846779546498138282),(1298,1612416773058781222),(1299,136351656902713),(1309,842273747646120104),(1311,12766687180663011598369),(1312,8486479672687237652682),(1321,139100906021032),(1328,13208413748962376736809),(1329,1288077325875019790),(1335,9298244509318241714379),(1345,76473708756678421285077164),(1347,188022394642454),(1348,188022394642502),(1353,614088989947994790009343574168),(1364,1058448728716075162),(1365,1116992771535577142),(1366,27179311110),(1369,13429788193594314203180),(1370,1058459725644292241),(1371,102816485294234),(1372,1049465718582927530),(1373,1040428282691068039),(1374,1085463728873414798),(1375,1058449279075868826),(1376,8892380109248801398926),(1377,8486322025257252274310),(1378,15033663521),(1382,8670987641421523443850),(1383,1013430876330262673),(1385,127008626122806),(1386,932341891634348177),(1388,8597218666330316988586),(1389,1040428282691272873),(1390,103366643761299),(1392,1396163716999208998),(1393,157232310493198),(1394,96218677100583),(1397,134702389682322),(1401,842273197621723275),(1402,1396148323836420134),(1406,1049465171377447046),(1409,129207784546474),(1411,1540279456911474743),(1412,15033565217),(1416,76170628643448889009602715),(1417,12322934001327489499150),(1419,13824811023),(1420,164378196393990),(1421,17531121683048928624328710),(1422,842269349062525062),(1423,846779546095444138),(1427,12281716825),(1431,102816753819818),(1432,101716571013289),(1435,1139539913509134509),(1442,9335151511563211866284),(1444,1053969871657287846),(1445,138553297805468),(1447,623994626140594960057253593254),(1455,1558304301116940314),(1457,13355929156955920621615),(1462,1117024664621293736),(1468,1085491219280551951),(1469,1053956125748215946),(1470,8855364996965891448886),(1471,1013428127618662560),(1473,927841582420713487),(1474,188029843734615),(1476,75263159357832243644145800),(1479,121510599188622),(1481,23575750664013640577925126),(1485,579425459516324627911827079302),(1488,9298244509318174343337),(1492,1035945026109628550),(1494,10470252679),(1495,85772310077578),(1500,74961702814824861019668632),(1501,914334090999971996),(1504,69521536640073127620591777),(1507,1540297598852866070),(1508,846779546699481258),(1513,846779546028318867),(1514,1008919573410086987),(1518,222654258888719),(1524,102814874558598),(1529,299610809242095478857383075846),(1530,132503232192687),(1533,123705595469969),(1534,213858702778378),(1539,1013430876934668495),(1542,1121528813467697312),(1544,123709823328401),(1546,13872496542763753201720),(1549,767614100285683728870908674075),(1550,299598718729367594470465421318),(1552,9187491980133442781341),(1556,1085495068646301872),(1560,65288746528713412862705809),(1565,1010267275345448851108805279782),(1571,138544975380512),(1574,932341891634348167),(1575,96768164479022),(1576,6494001589552519897103),(1577,3288653839),(1578,932341341543014539),(1579,134702389682331),(1583,932341341542989959),(1586,1121528812259319953),(1598,96768432914478),(1610,9298244509318241558704),(1611,1135035756072149085),(1612,12684591131),(1615,129208052473995),(1617,10469777501),(1623,13208350699117684908079),(1624,2039894),(1627,14905478146905801613352),(1628,8670987631525918793884),(1633,842273747645841542),(1636,13208765039629923311714),(1637,100949475365906288218857486),(1640,1499222),(1641,100613434908761),(1656,16912425077),(1660,190221350682650),(1662,1117021358502240355),(1663,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c1c1838d1275 0x54c07f815f040e 0x1c0c3df87a504fa 0x144c39b838b0a2e) (w 0x1eca07fc0010f72 0x1ee404285e3015a 0x1e3c0c985ba810b 0x1db4513846b010a)) (q (w 0x1eec3df87a50002 0x1ed42f18662815b 0x1e9426d85f50bd6 0xf20a9c3df0dca) (w 0x128c0c984190512 0x1e945b1878f02a6 0x247415285170e06 0x64c0a641678f76))) (q (q (w 0x97c0df414d8f4a 0x27d40a687130b8a 0x3fc056816702a6 0x53c48e87bb0716) (w 0x1f043dc87bf0f4a 0x193428987370b12 0x428b87030e0e 0x7440a88144815b)) (q (w 0x13fc32988d51076 0x36a07fc7a50002 0x7fc18c818501ba 0x187c0af80490596) (w 0x144c39b838b0a8e 0xe1c4bf40db84fa 0x36c1038713071a 0x1c0c11286db04fa)))) (q (q (q (w 0x144c39b838b0a2e 0x2c412f81d481b7 0x64c06ec3190ade 0x24743dd838b01b6) (w 0x1e9405687b701fe 0x1cdc2c487c10f72 0x11ba056c0010a26 0x2984292879319a6)) (q (w 0x1714059863f030a 0x56c0df85bd001a 0xb2c0ff82c70632 0x1e942a3861f0092) (w 0x192c1ef87330f72 0x144c4548737044a 0x1eec48e85170e06 0x2acc23289c08093))) (q (q (w 0x15b426d8383068e 0x150c24980f481b7 0x36c25186250b7e 0xbac024855b040e) (w 0x1b6c3e085890f4a 0x247428b8703044a 0x2c9c04240498f76 0x2d8c3c781930832)) (q (w 0x247428b87030f4a 0x99c10440858f76 0x16cc2b7815b001a 0x36c4fa81930632) (w 0x1e940248085029a 0x89432585890f7e 0x145c38187070c9a 0x1eec000891d015a))))) (q (q (q (q (w 0x1eca024c7c1029e 0x56c035803b0d0a 0x151c30f83630596 0x1c0c112864b0f72) (w 0x2163dd891d0a2e 0xd8c2a2803b064d 0x64c0ad806b01ea 0x192c2c487a5010a)) (q (w 0x145c38182250db6 0x53c3dd8001123a 0x12602487b70f82 0x1ac2928ae5081d) (w 0x56c06e878f03a2 0x1240c985bb0b66 0x894325814f0f76 0x43dc87bf0f4a))) (q (q (w 0x1ac30640498f82 0xe345f94085877e 0xdcc49d8171092a 0xc3c00b80850786) (w 0x1ef428e840b0a12 0xf7c38b87b90f7e 0x1ecc3db85130e6e 0x64c1ff8514815b)) (q (w 0x15442a9836303a2 0x36e11286db0f4a 0x64c44b8c5302b5 0x12541e18085061e) (w 0x2b406d855b0b2a 0x13fc3db81230f66 0x1efc3de851d0f4a 0xf7c38b86e50f72)))) (q (q (q (w 0x144c39b82250c96 0x2b62a080010092 0x10dc3ad817b0621 0x1ecc49483d1074e) (w 0x1f043d2830f010a 0x2b402487bd0002 0x1ac62840858786 0x8e4112864b02b6)) (q (w 0x21444b8193031e 0x1ef428e8595092a 0xf7c38b87b90f7e 0x402485130e6e) (w 0xe1c4cf86b4810b 0x25fc19f84090086 0x1884251885d0bde 0x156c11286db0f82))) (q (q (w 0x16cc0e8855281b7 0x56c00680db05d6 0x2142ad81930632 0x1e9427f8541015a) (w 0x21600082250c96 0x24a44ad81e50219 0x2b61ef86e50f66 0xca45c9846902d9)) (q (w 0x25fc0ec81dd0c6a 0xf7c372848d04a2 0xf0206dc2250db6 0xe8406d80dd86c6) (w 0x1eec0a387a5015a 0xf7c38b85170e06 0x24742848017061e 0x144c39b87b90a3a)))))) (q (q (q (q (q (w 0x37424640ad80d6 0x2b420540db80d6 0xc6428987370f7a 0x192c48e819302b6) (w 0x1bcc09b40ad844a 0x2d7c1ee841d0bc6 0x24a437682850626 0x1c0c0a386db0f66)) (q (w 0x5c1ef87170a2e 0x1cdc3dc851d0a12 0x64c18c82250a26 0x19f200bc91d0f76) (w 0x5c06d81d103b2 0x64c0ad806b061e 0x14240c782250c96 0x247428987370a3a))) (q (q (w 0x1edc3dd87a50f72 0x21448e840b015a 0x1243de85130e6e 0x5e00087bf0f82) (w 0x282c024c6430219 0x11d422d84690f6a 0x12cc1778895090a 0x135c25782ed096e)) (q (w 0x1cf439985c10f4a 0x17040a1408587be 0x16242a087bf002e 0x1e346688792815b) (w 0x1dfc168876d0de6 0xf7c39e87a50a5a 0xc64383864d0db6 0x1edc0c982250c96)))) (q (q (q (w 0x1ab2056c017015a 0x11a43da85690092 0x1a2404283d308ca 0x1ccc60a851d0e2e) (w 0x1ee43de881b07be 0x1efc00b85c10002 0x41c35186ec8093 0x1dfc41b810f0226)) (q (w 0xf7c39e87a50a5a 0x1edc383864d0db6 0x1db418c80d9044a 0x1240c983190202) (w 0x206c60a8451054a 0x17043dc80ad0f7a 0xf7c39987bf002e 0xff466840498002))) (q (q (w 0x1704024891d0cc6 0x43d287bf002e 0xf340d38750802f 0x2094442830c8093) (w 0x2b642e8c06810b 0xfa447b87310075 0x17dc075845e8077 0x192c2988317055a)) (q (w 0x89436d86cf0d7e 0x10840aa856a81b7 0x17dc1568531020a 0x1f9c3e683170a6a) (w 0x1b6c367864b0f6a 0x4e207ac033044a 0xc1437040ff8462 0x36c3da4101897a))))) (q (q (q (q (w 0x1aa2083c033020b 0x33a086c7b70062 0x4343c9810f81da 0x1ee428981070f66) (w 0x1efc3db845b0002 0x41e00b80330f6a 0x1ecc3dc81050f7d 0x400b8033020b)) (q (w 0x44e48e840a8003 0x1ed403184a30199 0xcc0008107023a 0x1e405f4001802e) (w 0xe8c265818c802f 0x2fe22886a280c7 0x12a431585c10fa5 0x1b1a083c7e90fca))) (q (q (w 0x4444b411d88ca 0x1cdc074819901de 0x11a407d40118a26 0xfb404382bc81f7) (w 0x39415c831e810f 0x22f209bc0ed01d2 0xa7c03b826504ba 0x50e289864701de)) (q (w 0x1140fe863f09bd 0x3a40ab85e90b26 0x11c589404581ca 0xc8a023c07502b6) (w 0x1e8a03ac2610d42 0x95c3bc41458d8a 0x53e0f6878e829b 0x1e3a045c08b0f1d)))) (q (q (q (w 0x7ac3c741518356 0x556117878e82a7 0x1e3a0afc22d0f1d 0x68c3c741678456) (w 0x5c6123878e82df 0x1e3a0bac8ef0f1d 0x2ae43c74179956a 0x61e560878e8303)) (q (w 0x1e3a0c5cac30f1d 0x2bcc3c7418f95aa 0x66e56d878e8333 0x1e3a0d1cb1f0f1d) (w 0x26cc3c741a7969e 0x6f6598878e8357 0x1e3a0e2cacd0f1d 0x2f4c3c741cb957a))) (q (q (w 0x73e273878e839b 0x1e3a0eacc550f1d 0x86c31941d798be 0x776328878e83b3) (w 0x1e3a0f1c82f0f1d 0x2aec3c7419d833a 0x79e56c878e83cb 0x1e3a0f5ccb90f1d)) (q (w 0x2aa43c741ed957e 0x7c6300878e83df 0x1e3a0f9c4570f1d 0x165c3c740238046) (w 0x82626e878e840f 0x1e3a10dc58b0f1d 0x236c3c74229883e 0x8b637c878e8457))))))) (q (q (q (q (q (q (w 0x1e3a117cbf50f1d 0x9243c741a18342 0x8d613f878e8467 0x1e3a044c0890f1d) (w 0x31343c740818102 0x96012878e846f 0x1e3a121c2ab0f1d 0x6a43c7424585aa)) (q (w 0x91e58e878e8353 0x1e3a010c0210f1d 0x1a43c742498582 0x6be0d7878e80d3) (w 0x1e3a125c4410f1d 0x167c3c7424f856a 0x7e00f878e84af 0x1e3a043c0870f1d))) (q (q (w 0x49c3c7425f8c2a 0x18e031878e824f 0x13c2130c0330f69 0x98e0b083ef01fa) (w 0x133a133c29709e5 0xfa427989830736 0x209c0558cb084e7 0x1982055c0010e0e)) (q (w 0x106415781ff04fa 0x232429d81930366 0x1a443d285e7052a 0x1a6c07680010e0e) (w 0x2c620c9c0ab04c2 0x340ff81e10162 0x2bd414c829d0082 0x6ce0ca85931056)))) (q (q (q (w 0x2454256899102c5 0x2ac131c2630916 0x9520c9c1930002 0x1e943e082610256) (w 0xfda055c0ab0326 0x3084066412b82f6 0x1e4009417b82c2 0x1edc3de8ccb01da)) (q (w 0x4e11286bf04c2 0x64e1d089550b21 0x154c1b1855b09b1 0x17404342558ab2) (w 0x9f60168b88810f 0x1efc3db845b0149 0x9fe0628c7c814b 0x1f8a141c17b0495))) (q (q (w 0x1fac3f687c90246 0xf7c38b86e50fba 0x1ecc15f87ba8247 0xa163dc87c10f7a) (w 0x1eda144c27b0a85 0xd2450942958d12 0x33c40df4297860e 0x1b4048429b8f7e)) (q (w 0x83a036c707104e 0x1e4a048c3fb00ba 0x600085dd0156 0x1eec3e0891d0da5) (w 0x2e6c45540ab8f7a 0x99e1f48266841f 0x216c25680d502c5 0x29bc1de42a582c2))))) (q (q (q (q (w 0xf40d482568553 0x1d8c1e786108353 0x1db212bc7ed0f92 0xb1400042ab978e) (w 0xac65758b44855f 0xf0c1b9811d0a79 0xd8c18781470772 0x123420580fb0a3a)) (q (w 0x1ef43db87b9123a 0xf7c38b87bb0f7e 0xe842a588e90dee 0xea408c84b4823b) (w 0x1dfc205895b0ea2 0x1edc48e848d0f66 0x1b943df87930f7a 0x1bdc383882707be))) (q (q (w 0x1ac08c41478a96 0x52c18f83370d66 0x1dfc205801101f6 0x1ef43db87b9123a) (w 0x1c1c41387bb0f26 0x10ec562854b0dee 0x4663df83a10bca 0x12d4102867703bd)) (q (w 0x14743a884ef092a 0x51c3bf804701f6 0x1edc3dc87b30702 0x1c5c37287bf0f7a) (w 0x1af4383882707be 0x51e1578ac50a96 0x1fc43f3835f0fe9 0x77e13580008297)))) (q (q (q (w 0x2102c26d0001 0xbcc000426b85ea 0x53e0a7800084db 0x215ac2dd0001) (w 0x4cc00042b785b2 0x4c609880008267 0x215cc2e10001 0xb9c00042bd85ca)) (q (w 0xb0e17180008583 0x2162c2fb0001 0xabc0f042c785d2 0x9a6157826883c3) (w 0x2029c0530001 0x9bc000415382a6 0xb2616b800084df 0x2165c2f90001))) (q (q (w 0xb6c00042cd85ee 0xb5650e800085a3 0x216bcadd0001 0x66400042d99412) (w 0xb6e1578b1a8333 0x20d1c1a30001 0xb7c00041a7834e 0x7160e2800085bb)) (q (w 0x2096c12d0001 0x2cbc000405980b2 0xb8651d800085bf 0x19ca171cbbb0001) (w 0x22c400042e5855e 0x7360e6800085cf 0x20e7c1cf0001 0x86400042e994a6)))))) (q (q (q (q (q (w 0xbb65f480008433 0x20f1c1e30001 0x2f24000419d833a 0xbc650f800085df) (w 0x20f5c1eb0001 0x7bc00041ed83da 0xbce21e800083df 0x20f8c1f10001)) (q (w 0x17b400041f383e6 0x826104800085eb 0x202fc05f0001 0x2cdc00042f78b02) (w 0x8ae115800085f3 0x217dc9f90001 0x19ac00042fd8d3e 0x83610680008607))) (q (q (w 0x2182c9af0001 0xabc34140898112 0x2060408000860f 0x2012c0250001) (w 0x2adc00042438486 0x91e12380008613 0x20a4c1490001 0x92400040218042)) (q (w 0xc3666180008493 0x2069c0d30001 0x1fc00041af835e 0xc46211800080ff) (w 0x2038c0710001 0xabc2b941e983d2 0x642180008627 0x632022c2af0089)))) (q (q (q (w 0xe0424742af82ea 0xf7c38b856103fa 0x2cc24385bc862b 0xb6a058c0e50162) (w 0x16415740b3862a 0x5c40d040598612 0xc562f180e08343 0x1f3218bc4310e0d)) (q (w 0x21c422d87e70d82 0x16da191c7b5084e 0xcae24387a31556 0x1e4a197ccfd0fcd) (w 0x2394032433592e2 0xbec1db83cb0bca 0x1fc0f785590612 0x19627f814f1606))) (q (q (w 0xb2419bc2051505 0xcfe0e8811c8673 0x184c11b434180ca 0x31410742378116) (w 0x8dc1a080331612 0x5221a4c0650332 0x58456282c513c6 0xd240b38b7b0682)) (q (w 0x4620a4c0650332 0x1940a482bd058a 0x1814193812280cb 0x5260e888228233) (w 0x714193c54b11d2 0xd060cc84ff00ca 0xb1456281470245 0x1940e28341057a))))) (q (q (q (q (w 0x19627f86050332 0x51e3cd835f0f45 0xd062a588e90509 0x2ac3e0854502ed) (w 0x1eec3df88e9023a 0x2ae27f80810a96 0x1ef43e0809d0f71 0x1efc39980ab04c2)) (q (w 0xaf204ec7b707be 0x2041a040ab85d6 0x196032809d09fe 0xc6402180e51725) (w 0x32641eb8ae3093e 0x1ee4651877f0022 0x1b9438388270f26 0xb1411286db07be))) (q (q (w 0x328c3a8409d8c0a 0xf7c37282c5013a 0x2df40a2409d8f7a 0x5160a7833e823b) (w 0x1ac27d8cc91155 0x1c1c413815b020e 0x41e044854b0dee 0x41c455845b1709)) (q (w 0x209c044815b00d6 0x41e11286cf0e0e 0x51419fc0330bc9 0x97c2518098828b) (w 0x1f41438029093e 0xb5c178822d0012 0x1b6c17a81eb0572 0x1efc0448225013a)))) (q (q (q (w 0x13fc040855906c6 0x57c3094029822e 0xb5c0d1822d0012 0x2663df8089013a) (w 0x2643dd81070f79 0x1efc03281170052 0x19241304029828a 0x1efc130845b0f26)) (q (w 0x4641a040298052 0x152c47481d1029e 0x15c0e240998052 0xb5c15882b880af) (w 0xc4a04ec303013a 0xc6407480470162 0x1fc43d087cd065e 0x45c3028123013a))) (q (q (w 0x89435f8707104e 0x144c454854b11d2 0xa427f80570132 0x13fc02b834100ca) (w 0xc8a032c02900ca 0x98411286cf081a 0x1edc01480650066 0x196228828c8053)) (q (w 0x3ba04cc4ff00ad 0x27603f806b01a2 0x3463da84eb0449 0x15641b1809d022e) (w 0x2763da84ff029e 0x1ac455830f0af9 0x1c1c41380ed14c6 0x96c000877a820f)))))))) (q (q (q (q (q (q (q (w 0x41c3ce8767023e 0x144c45487b50112 0x1d9c14483068233 0x3ac3ce8487081a) (w 0x25c40ad804301ce 0x1ed408c80d102b2 0x144c4548707104e 0x2743da83a101ee)) (q (w 0x16bc169816c813b 0x3ac3cf8b930c82 0x25c40ad804301ce 0x209c3da80d102b2) (w 0x39e1ef86e50e0e 0xe842ed809d022e 0x15c0cc81c4813b 0x153208cc8df01d7))) (q (q (w 0x1e0427d80010136 0x74428988a90f92 0x1e0416282bd0f8e 0x1f94081879e8137) (w 0xf9408f809b0092 0x1b6c2ed87b5007e 0x209c37286bf0d9e 0x46438383df044a)) (q (w 0x32c201fc029013a 0x1c1c413811707ca 0x27408c82250db6 0x6d201fc029007e) (w 0x1265fe81370df6 0x9ec13483670d0d 0x1b4c2db845908a6 0x121c3d182210ece)))) (q (q (q (w 0x41c092879f0f3a 0x1ed407380f7081a 0x23a404483a10bb6 0x20428988a90a96) (w 0x26e01f802909fe 0x965d7802505d9 0x5c04ec2510625 0x1f3c3ec84fb008e)) (q (w 0x2043f987e90fde 0x1afc383882709fe 0x39e2a588e9044a 0x126c22383a50141) (w 0x3b453181250252 0x176c3da83e5081a 0x39c36284a90f96 0x47441386cf0db6))) (q (q (w 0x13fc0408707044a 0x45c035807e8143 0x282073c15902ba 0xfe014803f0136) (w 0x5e40d7827d055d 0x26e093814f018a 0x2c2404d80130f65 0xa43dc80a3158a)) (q (w 0xa601f879302c2 0x9c02a806509c5 0x22ac11b802d061e 0x1ecc04480c5041e) (w 0x1ee40518b090026 0xcc13087930052 0x4e3db803f02c2 0x63415781ad0391))))) (q (q (q (q (w 0x53c2b8820905e6 0x113c1db807e804f 0x126c24f8403022e 0x1a2c07380d906c6) (w 0x1d0c39e87b5104e 0xc04253845108b6 0x156c3e085c10952 0x9c27f85530ab2)) (q (w 0x4c0a787bf0042 0x1fa418e86348053 0x4a422c84a90652 0x2a1c223849b024a) (w 0x21fc365840d19f2 0x3b4038865b0cba 0x53c46f855906c6 0xa42ed87b50f26))) (q (q (w 0x1edc0098021004e 0x9c04b8b08804f 0x3aa013c14f0026 0x9e013802989fe) (w 0x133449d82c51945 0x156c48689ed0786 0x1eec246861f06c6 0x1efc0e885e50f72)) (q (w 0x32644cb82ae805b 0x7201fc60504d6 0x1db40af8b8f1402 0x10b41168681050e) (w 0x106c16b82ef19fe 0x68c15e82b905e2 0x2243838827007e 0x1efc2f28021010e)))) (q (q (q (w 0x4c0138793005a 0x1e4c32487b4803b 0xe8401c85db08a2 0xb400e87b6805b) (w 0x158c42a401d8026 0x97423484650aca 0x1f04623861f14c2 0x1ee43dd891d0536)) (q (w 0xb92016c54b0dee 0x9740bb806d0aca 0x1f043ad802d14c2 0x1ee43dd891d0536) (w 0x1efc043854b0dee 0x840f38746805b 0x74016801280ab 0xaa2016c793004e))) (q (q (w 0x3bc03588ab01be 0x1b141a380490786 0x1f043ad8c4700da 0x16243dc87bb123a) (w 0x1962a586f70742 0x192038ca631961 0xb42f380870112 0x1e4c0098027003a)) (q (w 0x4c0438b090f6e 0x94410082da8027 0x1a141dd842f002e 0x1ee43dd891d06d2) (w 0x1c1c41387930f66 0x9c009854b11d2 0xe4c2088312803b 0x24743dd842f002e)))))) (q (q (q (q (q (w 0x1c1c41387c10f66 0x5e3c9854b11d2 0x1ecc11280ed09c1 0x7413087930f72) (w 0xc5435440138026 0x71400186a8803b 0x1ac02f4003803a 0x13fc04082e90be2)) (q (w 0x95420687d0804f 0x7cc3f087190bc6 0x2b143c282eb004e 0x67418682ed0572) (w 0x53c0098315040e 0x234403f402789fe 0xc01381c500ae 0x1eda001c01309fe))) (q (q (w 0x2ca00ec013003a 0xda41dd804704a2 0x1afc38388270f66 0x1ef42a588e9044a) (w 0x1d2013c0c30016 0xda43a883cd08b6 0x3ec01387c701f2 0x1ef411286bf0dca)) (q (w 0x11c04e402787be 0x9c3e6832f06d2 0x89435f8707104e 0x2c3de854b11d2) (w 0x181409180278186 0x1f2464b8750805b 0xf7c372802d004e 0x159c3df40278f7a)))) (q (q (q (w 0x9843dd87b90f66 0x152c37b87bd004e 0xb612b87d4804f 0x1ab419484090a51) (w 0x256c12886410c6a 0x1ecc1b483c5085e 0x1b943838827005a 0x6a400585e307be)) (q (w 0x1efc0d48b09007a 0x740018013004e 0x1e418d85768017 0x984128842f0626) (w 0x175c5ea87c501b6 0x2c3ed87dd0fbe 0x1c1c2a5882711d2 0x4c2ee8003003a))) (q (q (w 0x63416581cc8007 0x13ec0c183128017 0x25642f2401386d2 0x30a200ec61909da) (w 0x204117802783ce 0x7c418481ad003a 0xa403f81ed0ab2 0x322016c4ff029e)) (q (w 0x262c31084390592 0x1124603830b05ee 0x16c42e844b089a 0xb0a023c15316f6) (w 0x1ac0ad86051932 0x89432585e5008e 0x2a0a023c003005a 0xce402340578592))))) (q (q (q (q (w 0x11e0018053005a 0x12444b4832510b9 0x16a02fc3e903f2 0x11c123808b0662) (w 0xc01685e500be 0x152c4748822808f 0xc016832680cb 0x113c5d4866e80eb)) (q (w 0x11e023807480f3 0xb0c03ac2eb0641 0xc3c089409b805a 0x52c2a586f700b6) (w 0xa6a04ec1d10f76 0x11c04d80a184b6 0x161204dc003005a 0x69c2d48afd06ea))) (q (q (w 0xdb4045815502ce 0xb404d83e90076 0xc9c02380530006 0x75a023c003005a) (w 0xfc15e409b8c26 0x284160403f8486 0x11c01f832105d6 0xc01682250c96)) (q (w 0x2860558320807f 0x2c117805f00f1 0x244c00280c70182 0xbec18482c70bca) (w 0x16001802d03f2 0x290423c8a2704a5 0x24fc537890108a2 0x33fc00b83e90222)))) (q (q (q (w 0x1efc01f800500aa 0x16001802d008e 0x2e3c988f90efd 0x89432581150f69) (w 0x1e740a3879e802f 0x2dec22480ac805b 0x265c0a9814f1156 0x2d1454185cf0bca)) (q (w 0xb4402981170006 0x53c112864b000a 0x56c035809c807f 0x53c112864b022e) (w 0x22ba01fc005007e 0x1d3439c40478116 0xec192890102ce 0x179402f836d08ee))) (q (q (w 0x53c001803f07d2 0xfe0e8814f00ca 0x8ac5d680d504b1 0x7aa02ac1af02ea) (w 0x6b400e84ed098e 0x90c2f2895900aa 0x13fc0f885590102 0xedc5d7844e803b)) (q (w 0x18b40c5842b027e 0x17945bf80470d32 0x7c400e83e9048a 0x13fc00185591606) (w 0x26c0c5401d8112 0x45c00e83170112 0x4a00ec03f000a 0x1ee43dd87b30082))))))) (q (q (q (q (q (q (w 0x23a411286bf1046 0x56c05880290a96 0x22a4112864b0632 0x1408b80290a26) (w 0x7041f14005803a 0x131c1824013838e 0xb5c15c813518ae 0x1ed408b8334803b)) (q (w 0x6400d812c807f 0x89432583348033 0x5c4256401b8f6a 0xb340e7818d0216) (w 0x11e0b0826d0282 0x17e223830f1155 0x12b2002c33f0009 0x13945494079813e))) (q (q (w 0x58406686a3013e 0x24409c409b8066 0x6840c6409182c2 0x5a04ec053048e) (w 0x186427640ab80d6 0x1fc0f680ad8766 0x154056801c8167 0xde448a85790166)) (q (w 0x2c0c0f880290102 0xc002814f0ab2 0xc2c603401d89fe 0x217454489cd08a2) (w 0x1ed44558b7b061e 0x142ed80ab0bb6 0x7411286cf0006 0x1ac02f40558112)))) (q (q (q (w 0xb4206801701da 0x1ed404482250d9e 0x17e0558058805b 0x1542ed802d03a2) (w 0xc9a016c01d000a 0x197a016c02d003a 0xb4163825b0bb6 0x7428b88bf000a)) (q (w 0x192c2ed803e803b 0x76002801d044a 0x24542fd85f9052d 0xfec2e4817e805b) (w 0xb542768305031a 0x18c148817e807f 0x12fc27480690a66 0x88c01f84c710ba))) (q (q (w 0xc002802d025e 0x12016c01d0042 0xc24117403f8bb6 0x24fa013c14f004e) (w 0x29ba027c483009e 0x30344808bc10bf6 0x1401683e9009e 0xfe01f801d0006)) (q (w 0x10d430185a305c5 0x2c4412289010982 0x2c0c0f88481004e 0x2a401f814f0ab2) (w 0x13fc001800507d2 0x76016801d0042 0x5c035814900b1 0x145c00285db0e06))))) (q (q (q (q (w 0x6c08b801d0052 0xa0c00bc0050bb6 0xa1200ec003000a 0x2442a588e904c6) (w 0x1400b801d0052 0x6f415140058006 0x9ac5d7818d033e 0x5e0a782b9058a)) (q (w 0x2ec16f8b4b138d 0x2ebc09a818d09da 0xfa404f89450462 0x86136818c803b) (w 0x25c010817f04e5 0x5c04081dd003a 0xc340ce82b9042a 0x17740f88b03040e))) (q (q (w 0x14001801f09fe 0x327c1864017829e 0xc00f807f03de 0x5c04c401d800a) (w 0x32640ad4017803a 0xc540a9820f00d6 0xc3200ec2250c96 0x178c00e82c703aa)) (q (w 0x1814106826b031a 0x1418a81e3002e 0xc540f182eb0642 0x142ee8005002e) (w 0xa0c04d8060803b 0x1400b8003003a 0x7e2f18004803b 0x83c57e81670b55)))) (q (q (q (w 0x1418a8153003e 0x8600183e906da 0x16ac2ba82e1058d 0x1401081dd0222) (w 0x12010c00307d2 0x7401080278bba 0x74400b8065002e 0x96c2f1865e803b)) (q (w 0x7428988a9058e 0xc6200ec017000a 0x894325815b001a 0x314098860e801b) (w 0xc54107824700d6 0x7408b8017000a 0x23a400f882302a6 0x744112854b0c96))) (q (q (w 0xadc541401f802e 0xb3c151402183be 0x6340cf82af037a 0x192c01082b904d6) (w 0x5c00f801d044a 0x13ba010c005041a 0x8e4004894f0786 0xa600283150356)) (q (w 0x8419082eb0571 0x72016c01f002e 0xf7c38b801f0052 0xa6002802d04de) (w 0x192c0ad806b0cf9 0x7c08b82a1044a 0xfe002802d003a 0x33e407a88c50fb1)))))) (q (q (q (q (q (w 0xcc13085cd081a 0xb412d8029007e 0x89428986db1152 0x5c00e81170006) (w 0x9ac0c640218042 0x1d6a014c20d0572 0x27d40e5840500da 0x13143da806b0b6e)) (q (w 0x340ad85c10e7e 0x1efc3e0891d0bc6 0x45c17587b90f76 0xf7c39982250c96) (w 0x22a42a588e90dee 0xa400e82b90a26 0x7c010809103ba 0xe0018005002e))) (q (q (w 0x77c137822f0355 0x1400f80210006 0xc62001c027003a 0x18143c980ed1932) (w 0x177c3da82eb0642 0x23e43c940058006 0x7bc00282c2801b 0x5e04d824a800b)) (q (w 0x14641ab81c30a7d 0x544199808b077e 0x404e8164803b 0xbac002832105ce) (w 0x1f0200fc1ef0586 0x863dd87b3011a 0x1ef41b0833d13d1 0x1efc06580010f82)))) (q (q (q (w 0x7bc3dd80a3158a 0x30440b2402782c2 0xa600080fd02c6 0xb0c01481ef00e9) (w 0x1cf400f8005004e 0x2d22002c2c707be 0x22c452818916da 0x91c13881510666)) (q (w 0x15a00fc14f0006 0x1400f8205029e 0x188c3df402780a6 0xa62ef87b50f6e) (w 0x1e4c04f87690125 0x192c2ef87b50016 0x96c0138029044a 0xac2005c003000a))) (q (q (w 0xcdc0a782c900a6 0x9e0a782c900a6 0x9c010c0210f79 0x53c00281d10016) (w 0x9e01380048017 0xa6584824f031d 0xa2016c10b0959 0x8140c6816f002e)) (q (w 0x53c0298003003e 0x53c0e88020802f 0x140058027002e 0xc2ef805e8017) (w 0xc240c640178016 0x7a40fb401f8606 0x7b418482eb031a 0x7c050801f0f7e))))) (q (q (q (q (w 0x30401640218016 0x4c1388171017a 0x840c4819b037a 0x14001801702c2) (w 0x61c1df40058016 0x544199808b0a32 0x1edc37282028017 0x298c32c87c10efe)) (q (w 0x1444627806b0f7e 0x116c3174013992a 0x5e3e087b70f16 0x8cc0c680d30025) (w 0x1174029814f0a02 0x1404119818d01a6 0x1ed41758053029e 0x103408f84888027))) (q (q (w 0x16c18780170f12 0x34c22e801302ce 0xbac0298233031a 0x53c28085df0f6a) (w 0x143c1c786ba8027 0x5e1f48c290b52 0x59c02d850f0551 0xb0c00983e9002e)) (q (w 0x634173800b048e 0x53c28080030466 0x91c1028053000a 0xc119818d0016) (w 0x53c2808053000a 0x5e67f8ba08027 0xb9c2ef80230319 0x7dc041402180a6)))) (q (q (q (w 0xbac13685df0f6a 0x8400b818d0586 0x140a785010026 0x1eca00bc0530006) (w 0xcb2010c7bb0516 0x47c23040278a5e 0x54401381730efe 0x8c0c68205048e)) (q (w 0x14c00280030bbe 0x5c009814f0a02 0x1ed401087c0802f 0x4c00b80030bbe) (w 0x34c0c64013829e 0x21c0f28023048e 0x2445628b0900ba 0x14c28080130066))) (q (q (w 0x4e0028003029e 0x86c18482350319 0x5e0098003000a 0xc2411781811929) (w 0x7e10d801f057a 0x7a010c5df0005 0x1400b80030026 0x4e2588534800b)) (q (w 0x45c00185df0035 0xf943da4017800a 0x89432586db0042 0x7e1528ac48037) (w 0x7c3bf80130f81 0xc00e82470262 0x9840a78501022e 0xcc08b84608027))))))))) (q (q (q (q (q (q (q (w 0xcc0098460803b 0x53c0028117002e 0x1274251828e8027 0x21fc0a6813b081a) (w 0x3b432d865d019e 0x1034113401f92e2 0x7c3bd8ad30f32 0x15ea00fc7b50a06)) (q (w 0xfa41be81f50422 0x54c08b801f03f2 0x8cc0c6808705a2 0x4c42ef886b00a6) (w 0x140400582470176 0x140018013029e 0x196c43f8066803f 0x1ed438c879312e2))) (q (q (w 0x35c287893e8043 0x5fc08482928047 0x8c48084f30236 0x2ec00f802107d2) (w 0x177c0c682470262 0xc04382330016 0xad41688053022e 0x4c0a78501000a)) (q (w 0x53c00281170036 0x1740f282468017 0x2445628b090262 0x1400180130016) (w 0x594057827e8017 0x8a41768ac502c6 0x5c00580050006 0x1f402382f08027)))) (q (q (q (w 0x6ac12480250032 0xc098813305da 0x1efc27c83fc8033 0x5941ee80810f82) (w 0x1400c8ac502c6 0x7400b82610016 0x4e00b80050026 0x6aa00cc0911611)) (q (w 0x64562805d0262 0x1400b80130122 0x176400185e10016 0x1442f240038006) (w 0x1e4c22d810e800b 0xa005c7b50f7e 0xd445d4005800a 0x30541a182a7026e))) (q (q (w 0x1cc44b823b1036 0x65441585c10022 0x1efc3c987c10bd2 0x217c1ef87330f72) (w 0xe843de854b0dee 0x29c3bf40118d72 0x5e022815a8027 0x142c24a830f1169)) (q (w 0x17a428e819500d6 0x1c5c3dc87bf0f26 0x1ef42a586f707be 0x5c07740198ab6) (w 0x16c41ee8294802f 0xa7c3ad85050eda 0x8fc0ca851d01c6 0x1ccc3dc87bf01da))))) (q (q (q (q (w 0xc289864707be 0x1edc0b582b28037 0x6c4095869504ba 0x6343bf8aad053e) (w 0x23e44b880ed15c2 0x1dc2ed87b505f2 0x179c27f8541002e 0x191c112864b000a)) (q (w 0x1e4c3dc81950a26 0xd440a1401d8006 0x19a41408521012a 0x6543ad801d0f76) (w 0x143dc8793047e 0xc2a586f70c0a 0x176c068401d8f7a 0x8ec0c2825d1836))) (q (q (w 0x152c42f858f047a 0x7e0ca85130c8e 0x7c0e881fb03c1 0xd8c1288bdd0cea) (w 0x2c5c039880105b2 0x8fc00b875b00d6 0x192c2a084ff0f72 0x863c9801f844a)) (q (w 0x76c0a182bf026d 0xd7c2a4851f0a42 0x1f043dd8669032a 0x8e2a586f70f72) (w 0x8428b87030f26 0x14001801d0f7a 0x12c5ee8cb6803b 0x152c42f85e90b1e)))) (q (q (q (w 0x7441634021832a 0x99412e8021004b 0x654570829f04b6 0x3b428986470f72) (w 0x1ef4001879304c2 0x6fa00ec01d0043 0x3a445e825d0b8a 0x152404a81430162)) (q (w 0x1eec33481950a4a 0x1bdc3dc87bf0f26 0x9e28988a90a96 0x1bea014c1930991) (w 0x50c0ed852b17fa 0x1a740c680950362 0x1eec48e81950242 0x18142c487b90f26))) (q (q (w 0x179c014854b0dee 0x7427f8003000a 0x8943258016800b 0xa60288002802f) (w 0x1d6c22d82310f6d 0x3b457080cf144e 0x7458b80290f6a 0x1bc0ca85130c8e)) (q (w 0x1efc0018541002e 0xa62014c7930f72 0x612016c25d054e 0x74c27d863f14c2) (w 0x5c05880e903b6 0x152c37b80ef0bd2 0x191c0ca802d1152 0xfb41ec402d8a26)))))) (q (q (q (q (q (w 0x76c3208c3a806b 0x17a405880e90372 0x144c45480ef0b26 0x152c37b81950a12) (w 0x1d6c1a98280807f 0xb4035806f162e 0xc3dc87bf032a 0x159402188ba805b)) (q (w 0x17a430f854d001e 0x12bc1c680b6801f 0x2e418382790e7e 0x65c00a85488087) (w 0x3bc0ad80370086 0x16e439e82250c96 0x1bdc26285131152 0x561ef87330a96))) (q (q (w 0x1e6413c8a0b0e7d 0x2e0c01d83070c82 0x54035807700e6 0x1e742dc84c50172) (w 0x1e8c24387a11556 0x22a4016879b0656 0x152c28987330dee 0x74001802907be)) (q (w 0xd4414f4015800a 0xc2898647032a 0xc7c0dd8ae08053 0x1a74284852b068a) (w 0x2de401a4037832a 0x84c65840358786 0xc01a83be8077 0xc3c58b803580d6)))) (q (q (q (w 0x1acc01b85b50076 0x16245ee86410dfa 0x211c03980770bce 0x5c03d806f044a) (w 0xd4401482650a82 0x144c323854b0dee 0x192c03840438006 0x31943b04045844a)) (q (w 0x11e03d806f0f8e 0xc021818d008a 0x7400a82fd000a 0x13ec01f404389fe) (w 0xd4c01d403f802e 0xdc27d85b50ec6 0x2f7432086fd0d66 0x16241a8802904ca))) (q (q (w 0x191c2a586f70bce 0x1ec03b806b0a26 0x116001806f00e6 0x9dc1c588bd001d) (w 0xc6414e829f016a 0x32bc2a483450092 0x1143e487cf09f6 0xfc03b807b00e6)) (q (w 0x1bdc2f38589032a 0x3e28986470a96 0x298c3e940458006 0x114112864b0bce) (w 0xb74003837c8093 0x16a418582151232 0xfb41268a17077a 0x11c3e38761031a))))) (q (q (q (q (w 0x124035807b00de 0x140218003008a 0x163c9801d002a 0x17a40db81fd0481) (w 0x942f440078b26 0x4e419d87b2802b 0xdc2da803b061e 0x2f7432086fd0d66)) (q (w 0x1ac03b807b00e6 0x99419f85e7002a 0x1bdc323829f04b6 0xc0ca854b0a26) (w 0x9843c980ed0b12 0x163dc801d000a 0x162409c808f000d 0x173c00c861c800f))) (q (q (w 0x87435c8955010a 0x1ac1358003042e 0x660e88308802b 0x1427f80150b1e) (w 0xc2a08017032a 0x1ed400d87bc802b 0xb9a00ac7b9002a 0x543dc802904b6)) (q (w 0x8f43de4015800a 0xa00dc1910b1e 0x1418481d10022 0x4400f87bc8023) (w 0x5418481d10036 0x463c98003000a 0x18141358433004d 0x152c4748022802b)))) (q (q (q (w 0x443c980150f7a 0x1f02008c0050006 0x1acc37f80370c62 0x994160864105d6) (w 0x154c2ad802904b6 0x1cf427f82ff03a2 0x191c2a586f707be 0x1cc03d80770a26)) (q (w 0x179c0018541002e 0x26dc5128034802b 0x6e0018b170eb6 0x442c480150472) (w 0x1bdc1128847032a 0x1ee400b806f0a96 0x307200ac0030a82 0x12bc0ff81b304a2))) (q (q (w 0xf7c39e87bf0b82 0x144c323854b10be 0x1f0400b807300ee 0xd8c00182ff0a82) (w 0x7442a985590ab6 0x6a00ec00305fe 0x1bdc1128847032a 0x7411c806f0a96)) (q (w 0x1413a8011002a 0x15043dc801709fe 0x39426140158006 0x6600c82fe802f) (w 0x1340e8823905fd 0x1ee400a826b11aa 0x4400284ff0006 0x5c5ee40158f26))))))) (q (q (q (q (q (w 0x246c01b401b843e 0x1ec32086b30dfe 0x6542c4801700ee 0xb200bc0410bce) (w 0x1ee400a8011001e 0x5c013400f8006 0x152c37b82ff0b26 0x5e30285130c8e)) (q (w 0xfc03d83f30071 0x162400185e705aa 0x181400b80270472 0x4400287b9001e) (w 0x3e3c98003002a 0x1e4c00180190f71 0x1a6c1594011800a 0x6c58b82670d2a))) (q (q (w 0x2b840db800700d6 0xcfc28985e70c8e 0x9d400187b9032a 0x3c0b0879304c2) (w 0x3a002c011000a 0x1ed2003c0050042 0xc18c80ed00a2 0x3e3c98007022e)) (q (w 0x1c1c41389710349 0x5607980ee8023 0x3c00180f303b1 0x662ef800e802f) (w 0x12e43bf812b0f6d 0x192c037875b001a 0x4a00dc003044a 0x1d6c00682ab02fa)))) (q (q (q (w 0x192c1d087bf014a 0xe8400d82250d9e 0x1ed4001806f00d6 0x140c00881570032) (w 0x1e4c0078017002a 0x32007c5e1001b 0x177400640118bc6 0x3c00881050027)) (q (w 0x1bc01587c08023 0x27c3bf85f1139e 0x1edc206820b0eda 0x1b3c00187bf0f6a) (w 0x38435482250db6 0x44009800f0bc6 0x2c3db400d801a 0xf1c4c7400b8066))) (q (q (w 0xab409485570426 0x33c15d8455081a 0x1ecc58b87bf0f7a 0x1b6c367864b01da) (w 0x1e4c0198513044a 0x1764001800d04c2 0x2c5fd82aa801f 0x1b3c3bf85d90f7e)) (q (w 0x181c1128513023e 0x3b40018139162e 0x343c9800f04c2 0x3b458b8606801f) (w 0xc00682610f26 0xe0078007022e 0x36c0b4400f8bc2 0x3c13087b90f66))))) (q (q (q (q (w 0x372001c00d0006 0x1b6c30384a100d6 0x2c289400f844a 0x2e00685d90bc2) (w 0x5ec0b1846d02c9 0x12c42f7401182c2 0x1f043bf840d023e 0x3400182a504c2)) (q (w 0x144c05f80ce8027 0x1e4c076803302c2 0x4c006800304c2 0x3a00ac5e10016) (w 0x402007c213061e 0xd0c26a8421070a 0x45c109806719f2 0x1e4c00380ed160e))) (q (q (w 0x5411286db0d9e 0x5e0068261081a 0x1c0768117001d 0x103400a80030f26) (w 0x1e2ee800d04c2 0xc302810d002d 0x1c562813d002a 0x170414a4017801a)) (q (w 0x1c3df80170f82 0xf7c39987b90f7a 0x1e0068261002a 0x114451f84a3159d) (w 0x1b6c36781610d46 0x4c03c8261044a 0x1e0068003000e 0x3b408b840d001d)))) (q (q (q (w 0xc1308793000a 0x16003800d0016 0x32c0c6802f1861 0x24186826d01e2) (w 0x13fc2cd82190622 0x43e0400985da 0x175c3b383fd04b6 0xf417680090f76)) (q (w 0x144c45485dd0f7e 0x2c3dc80050062 0x9840198ac50146 0x3400381390006) (w 0x10341b185268003 0x2ee4251834f1242 0x3fc420801109e6 0x58409c83ed0002))) (w 0x1c00682610066 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h55 h57 h59 h61 h79 h95 h96 h97 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1083 18),Z2060,Z3112⟩,⟨Z330,(R u18 Z1303 18),Z2261,Z3547⟩,⟨Z575,(R Z1547 u96 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3801⟩,⟨(R (R Z827 u79 79) u96 96),Z1905,(R Z2800 u114 114),Z3949⟩⟩,⟨⟨(R u65 Z126 65),Z1141,(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z401,(R u123 Z1382 123),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3620⟩,⟨(R u45 Z628 45),(R Z1769 u33 33),Z2654,Z3835⟩,⟨Z949,Z1958,Z2901,Z4048⟩⟩,⟨⟨(R u1 Z206 1),(R Z1208 u32 32),(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨(R u65 Z446 65),(R Z1441 u96 96),Z2368,Z3688⟩,⟨Z703,(R u34 Z1800 34),Z2700,Z3875⟩,⟨(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),(R u57 Z2966 57),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z277,(R u57 Z1245 57),Z2232,Z3465⟩,⟨(R u15 Z519 15),(R (R Z1495 u95 95) u125 125),(R Z2459 u47 47),Z3746⟩,⟨Z777,Z1850,Z2757,Z3912⟩,⟨(R Z1048 u17 17),Z2041,(R u127 (R u123 Z3062 123) 127),Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1103 82),(R u57 (R u45 Z2070 45) 57),Z3196⟩,⟨Z342,(R u82 Z1323 82),Z2267,Z3574⟩,⟨Z610,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z2859,Z3959⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),(R u63 Z3265 63)⟩,⟨Z405,Z1403,(R u45 Z2332 45),Z3637⟩,⟨(R u45 (R u15 Z633 15) 45),Z1779,(R Z2670 u50 50),Z3845⟩,⟨Z961,Z1971,(R (R Z2909 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R u1 Z213 1),Z1215,(R u123 Z2204 123),Z3335⟩,⟨Z455,Z1453,Z2374,Z3718⟩,⟨Z720,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R u82 Z1009 82),Z2016,(R Z2991 u50 50),Z4109⟩⟩,⟨⟨(R Z298 u66 66),(R Z1256 u17 17),Z2240,Z3489⟩,⟨(R u15 Z529 15),(R (R Z1499 u95 95) u125 125),Z2476,Z3762⟩,⟨(R u15 Z782 15),(R u45 Z1866 45),Z2768,Z3923⟩,⟨Z1058,Z2045,Z3086,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1114 82),(R u57 (R u45 Z2083 45) 57),(R Z3201 u61 61)⟩,⟨Z382,(R u82 Z1332 82),Z2273,Z3579⟩,⟨Z615,Z1751,(R u123 Z2629 123),Z3816⟩,⟨Z922,(R u98 Z1936 98),Z2873,Z4034⟩⟩,⟨⟨Z175,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),(R u63 Z3270 63)⟩,⟨(R u1 Z420 1),(R Z1415 u32 32),(R u45 Z2339 45),Z3644⟩,⟨Z650,Z1790,Z2680,Z3854⟩,⟨Z970,(R (R Z1984 u47 47) u55 55),(R u57 Z2921 57),Z4064⟩⟩,⟨⟨(R u65 Z231 65),(R Z1229 u96 96),Z2223,Z3385⟩,⟨Z492,(R (R Z1470 u31 31) u61 61),Z2435,Z3724⟩,⟨(R u15 Z725 15),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨Z1023,Z2021,(R (R Z3012 u114 114) u121 121),Z4115⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1285 u81 81) u121 121),Z2252,Z3500⟩,⟨Z541,Z1510,(R (R Z2484 u111 111) u128 128),Z3774⟩,⟨Z792,(R Z1875 u33 33),Z2781,Z3931⟩,⟨Z1069,Z2052,(R Z3093 u59 59),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1126,Z2117,Z3223⟩,⟨Z395,(R (R Z1363 u31 31) u59 59),(R u45 Z2294 45),Z3593⟩,⟨(R u15 Z619 15),Z1764,(R Z2643 u119 119),Z3829⟩,⟨Z937,(R u98 Z1944 98),(R Z2883 u55 55),Z4041⟩⟩,⟨⟨(R Z188 u66 66),Z1182,(R u98 Z2163 98),Z3319⟩,⟨(R u1 Z426 1),Z1428,Z2344,Z3682⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1795 u97 97),Z2693,Z3866⟩,⟨(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u96 96),Z2228,Z3460⟩,⟨Z512,Z1479,Z2453,Z3738⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1838 98),(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨Z1038,Z2031,(R u127 (R u123 Z3049 123) 127),Z4122⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1293 18),Z2256,Z3536⟩,⟨Z548,Z1535,Z2488,Z3791⟩,⟨Z816,Z1894,Z2788,Z3938⟩,⟨(R Z1074 u81 81),Z2056,(R u123 Z3100 123),(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),Z2064,(R Z3123 u128 128)⟩,⟨Z332,(R u82 Z1316 82),Z2262,Z3559⟩,⟨Z588,(R u34 Z1723 34),Z2594,Z3803⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1906 34),(R Z2802 u114 114),Z3950⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨Z402,(R Z1388 u95 95),Z2329,Z3632⟩,⟨(R u15 Z630 15),(R Z1770 u33 33),Z2655,Z3837⟩,⟨Z950,Z1959,Z2904,Z4049⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨(R u65 Z449 65),(R Z1442 u96 96),Z2369,Z3690⟩,⟨Z715,(R u34 Z1801 34),Z2706,Z3879⟩,⟨(R u82 Z1000 82),Z2011,(R u57 Z2968 57),Z4103⟩⟩,⟨⟨Z287,(R u57 Z1248 57),Z2233,Z3467⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R Z2460 u47 47),Z3756⟩,⟨(R u15 Z778 15),Z1852,Z2761,Z3913⟩,⟨Z1051,Z2042,(R u127 (R u123 Z3063 123) 127),Z4153⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1107 82),(R u57 Z2074 57),(R Z3198 u61 61)⟩,⟨Z345,(R u82 Z1325 82),Z2268,Z3575⟩,⟨Z612,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z2870,Z3960⟩⟩,⟨⟨Z139,Z1158,(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨Z406,Z1404,(R u45 Z2333 45),Z3639⟩,⟨(R u45 (R u15 Z634 15) 45),Z1781,(R Z2673 u50 50),Z3847⟩,⟨Z962,(R (R Z1979 u47 47) u55 55),(R (R Z2910 u119 119) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z225 65),Z1218,(R u123 Z2210 123),Z3337⟩,⟨Z486,Z1455,Z2375,Z3719⟩,⟨Z721,(R u34 Z1812 34),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u82 Z1010 82),Z2018,Z3003,Z4110⟩⟩,⟨⟨Z300,Z1262,Z2242,Z3491⟩,⟨(R u15 Z530 15),Z1500,Z2479,Z3763⟩,⟨(R u15 Z784 15),(R u45 Z1867 45),(R Z2776 u50 50),Z3924⟩,⟨Z1063,Z2046,Z3087,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1115 82),Z2094,Z3220⟩,⟨Z384,Z1337,(R u45 Z2281 45),Z3582⟩,⟨Z616,Z1752,Z2630,Z3817⟩,⟨Z926,(R u98 Z1937 98),(R Z2880 u55 55),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z176,(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),(R u63 Z3272 63)⟩,⟨(R u1 Z421 1),(R Z1420 u32 32),Z2341,Z3651⟩,⟨Z652,Z1791,Z2690,Z3858⟩,⟨(R u18 Z972 18),Z1988,(R u57 Z2922 57),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1230 u96 96),Z2224,Z3422⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),Z2446,Z3733⟩,⟨(R u15 Z726 15),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z1027,Z2025,(R (R Z3013 u114 114) u121 121),Z4118⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1286 u81 81) u121 121),Z2253,Z3517⟩,⟨Z542,Z1532,(R (R Z2485 u111 111) u128 128),Z3786⟩,⟨Z795,Z1881,Z2782,Z3934⟩,⟨(R Z1070 u81 81),Z2053,(R Z3094 u59 59),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1129,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z396,(R (R Z1364 u31 31) u59 59),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3595⟩,⟨(R u15 Z620 15),Z1765,Z2647,Z3830⟩,⟨(R Z940 u17 17),(R u98 Z1948 98),(R Z2884 u55 55),Z4044⟩⟩,⟨⟨(R Z190 u66 66),Z1186,Z2170,Z3321⟩,⟨(R u65 Z437 65),Z1430,Z2345,Z3683⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1796 u97 97),(R Z2696 u114 114),Z3868⟩,⟨(R u18 Z985 18),(R Z2006 u111 111),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,Z2229,Z3462⟩,⟨(R u15 Z513 15),Z1481,(R Z2456 u47 47),Z3739⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1839 98),Z2753,(R (R Z3903 u32 32) u96 96)⟩,⟨Z1039,Z2032,(R u127 (R u123 Z3050 123) 127),Z4135⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1297 18),Z2257,Z3540⟩,⟨Z558,Z1536,(R u57 Z2499 57),Z3793⟩,⟨Z818,(R (R Z1900 u97 97) u109 109),Z2793,Z3944⟩,⟨Z1076,Z2057,(R u123 Z3105 123),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1089 18),(R u45 Z2065 45),Z3177⟩,⟨Z333,(R u82 Z1319 82),Z2265,Z3560⟩,⟨Z590,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2597,Z3805⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1910 34),(R Z2804 u114 114),Z3952⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),(R Z3229 u128 128)⟩,⟨Z403,Z1394,(R u45 Z2330 45),Z3633⟩,⟨(R u45 (R u15 Z631 15) 45),Z1777,Z2656,Z3839⟩,⟨Z951,Z1962,(R (R Z2906 u119 119) u128 128),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1212,(R (R Z2195 u47 47) u59 59),Z3331⟩,⟨(R u65 Z450 65),Z1447,Z2370,Z3707⟩,⟨Z718,(R u34 Z1802 34),Z2710,Z3880⟩,⟨(R u82 Z1007 82),Z2013,(R u57 Z2969 57),Z4105⟩⟩,⟨⟨Z288,(R u57 Z1251 57),Z2235,Z3472⟩,⟨(R u15 Z524 15),(R (R Z1497 u95 95) u125 125),Z2472,Z3758⟩,⟨(R u15 Z779 15),(R u45 Z1854 45),Z2762,Z3917⟩,⟨Z1053,Z2043,(R u123 (R Z3068 u121 121) 123),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),(R u57 (R u45 Z2076 45) 57),(R Z3199 u61 61)⟩,⟨(R Z347 u79 79),(R u82 Z1328 82),Z2269,Z3577⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z2871,Z4017⟩⟩,⟨⟨Z172,Z1161,(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨(R u1 Z411 1),Z1410,(R u45 Z2335 45),Z3641⟩,⟨(R u45 Z637 45),Z1782,Z2678,Z3848⟩,⟨(R Z966 u81 81),(R (R Z1982 u47 47) u55 55),(R Z2911 u128 128),Z4060⟩⟩,⟨⟨(R u65 Z226 65),Z1224,(R u123 Z2216 123),Z3339⟩,⟨Z488,Z1464,(R Z2377 u109 109),Z3721⟩,⟨Z722,(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u82 Z1011 82),Z2019,Z3004,Z4112⟩⟩,⟨⟨(R u15 Z302 15),Z1267,Z2243,Z3495⟩,⟨(R u15 Z531 15),Z1507,(R (R Z2482 u111 111) u128 128),Z3769⟩,⟨(R u15 Z786 15),Z1868,(R Z2778 u50 50),(R (R Z3925 u32 32) u96 96)⟩,⟨Z1064,Z2047,Z3088,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3221⟩,⟨Z387,Z1341,(R u45 Z2283 45),Z3586⟩,⟨Z617,Z1754,(R u123 Z2635 123),Z3823⟩,⟨Z935,(R u98 Z1942 98),(R Z2881 u55 55),Z4038⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),Z3317⟩,⟨(R u1 Z423 1),Z1423,Z2342,Z3661⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1793 u97 97),Z2691,Z3859⟩,⟨(R u18 Z974 18),Z1991,(R u57 Z2932 57),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1232 u96 96),Z2226,Z3427⟩,⟨Z498,(R (R Z1473 u31 31) u61 61),Z2448,Z3735⟩,⟨(R u15 Z729 15),(R u98 Z1836 98),(R Z2749 u119 119),Z3896⟩,⟨Z1032,Z2028,(R (R Z3015 u114 114) u121 121),Z4119⟩⟩,⟨⟨(R u15 Z315 15),Z1288,Z2254,Z3524⟩,⟨Z546,Z1533,(R (R Z2486 u111 111) u128 128),Z3787⟩,⟨(R Z803 u32 32),Z1882,Z2783,Z3935⟩,⟨(R Z1071 u81 81),Z2054,(R Z3096 u59 59),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1132,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z399,(R (R Z1366 u31 31) u59 59),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3596⟩,⟨(R u15 Z621 15),Z1766,Z2652,Z3831⟩,⟨(R Z941 u17 17),(R u98 Z1950 98),Z2897,Z4045⟩⟩,⟨⟨Z194,Z1189,Z2172,Z3323⟩,⟨(R u65 Z440 65),Z1436,Z2355,Z3684⟩,⟨Z671,(R Z1798 u97 97),(R Z2697 u114 114),Z3873⟩,⟨(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z244,(R u57 Z1239 57),Z2230,Z3463⟩,⟨(R u15 Z517 15),Z1490,(R Z2457 u47 47),Z3741⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1840 98),Z2755,Z3906⟩,⟨Z1043,Z2039,(R u127 (R u123 Z3051 123) 127),Z4136⟩⟩,⟨⟨Z323,(R u18 Z1299 18),Z2258,Z3542⟩,⟨(R Z564 u79 79),Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨Z821,(R (R Z1903 u97 97) u109 109),Z2794,Z3945⟩,⟨(R u18 Z1077 18),Z2058,(R u123 Z3106 123),(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),(R u57 Z2067 57),Z3194⟩,⟨Z336,(R u82 Z1322 82),Z2266,Z3561⟩,⟨Z606,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R Z2805 u114 114),Z3955⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1154 u31 31) u55 55),Z2140,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z404,Z1398,(R u45 Z2331 45),Z3635⟩,⟨(R u15 Z632 15),Z1778,Z2665,Z3840⟩,⟨Z960,Z1965,(R (R Z2907 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z212 1),Z1214,(R (R Z2196 u47 47) u59 59),Z3333⟩,⟨(R u65 Z452 65),Z1452,Z2371,Z3716⟩,⟨Z719,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u82 Z1008 82),Z2014,Z2978,Z4108⟩⟩,⟨⟨(R Z294 u66 66),(R u57 Z1254 57),Z2239,Z3488⟩,⟨(R u15 Z525 15),(R Z1498 u125 125),Z2474,Z3759⟩,⟨(R u15 Z781 15),(R u45 Z1860 45),Z2767,Z3918⟩,⟨Z1057,Z2044,Z3071,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),(R u45 Z2077 45),(R Z3200 u61 61)⟩,⟨Z353,(R u82 Z1329 82),Z2270,Z3578⟩,⟨Z614,Z1746,(R u123 Z2628 123),Z3813⟩,⟨Z917,(R u98 Z1932 98),Z2872,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z174,Z1167,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨(R u1 Z417 1),Z1414,(R u45 Z2337 45),Z3642⟩,⟨(R u45 Z638 45),Z1789,Z2679,Z3849⟩,⟨(R Z967 u81 81),(R (R Z1983 u47 47) u55 55),(R u57 Z2920 57),Z4063⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R Z2218 u111 111),Z3341⟩,⟨Z489,(R (R Z1469 u31 31) u61 61),(R Z2380 u109 109),Z3722⟩,⟨Z723,(R u98 Z1827 98),Z2736,Z3885⟩,⟨Z1021,Z2020,Z3010,Z4113⟩⟩,⟨⟨(R u15 Z308 15),Z1273,Z2250,Z3496⟩,⟨Z536,Z1509,(R Z2483 u111 111),Z3773⟩,⟨Z790,(R u45 Z1872 45),(R Z2779 u50 50),Z3929⟩,⟨Z1065,Z2051,(R Z3092 u59 59),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1121 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3222⟩,⟨Z392,Z1344,(R u45 Z2285 45),Z3591⟩,⟨Z618,Z1763,(R u123 Z2640 123),Z3826⟩,⟨Z936,(R u98 Z1943 98),(R Z2882 u55 55),Z4039⟩⟩,⟨⟨Z185,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3318⟩,⟨(R u1 Z424 1),Z1424,Z2343,Z3670⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1794 u97 97),Z2692,Z3861⟩,⟨(R u18 Z981 18),Z1997,(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1233 u96 96),Z2227,Z3439⟩,⟨(R Z510 u66 66),Z1478,Z2449,Z3737⟩,⟨(R u15 Z735 15),(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨Z1037,Z2029,(R (R Z3016 u114 114) u121 121),Z4120⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),Z2255,Z3525⟩,⟨Z547,Z1534,(R Z2487 u128 128),Z3789⟩,⟨Z814,Z1888,Z2787,Z3936⟩,⟨(R Z1072 u81 81),Z2055,(R u123 Z3099 123),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1135,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3613⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1768 u33 33),Z2653,Z3833⟩,⟨Z948,Z1955,Z2898,Z4046⟩⟩,⟨⟨(R u1 Z205 1),Z1192,Z2174,Z3325⟩,⟨(R u65 Z443 65),Z1440,Z2367,Z3686⟩,⟨Z701,Z1799,(R Z2699 u114 114),Z3874⟩,⟨(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),Z2965,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z275,(R u57 Z1242 57),Z2231,Z3464⟩,⟨(R u15 Z518 15),(R Z1494 u95 95),(R Z2458 u47 47),Z3745⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1841 98),Z2756,Z3909⟩,⟨(R Z1044 u17 17),Z2040,(R u127 (R u123 Z3061 123) 127),Z4139⟩⟩,⟨⟨Z329,(R u18 Z1302 18),Z2259,Z3543⟩,⟨Z565,Z1546,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3800⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z1904 u97 97) u109 109),Z2795,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u18 Z1081 18),Z2059,Z3111,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
