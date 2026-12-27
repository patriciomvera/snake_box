import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 548871) (lf 12416622771) (lf 7181492323) (lf 10939924496)) (node (lf 13892968591) (lf 614467) (lf 68727060930637) (lf 1876003)) (node (lf 12550627467) (lf 1504246261309063238) (lf 139105067245789) (lf 126457662455886)) (node (lf 12416589993) (lf 48934106603545) (lf 3473751) (lf 12416589993))) (node (node (lf 10134610055) (lf 101167352135830) (lf 1612345848116068390) (lf 10200834072)) (node (lf 12013723795) (lf 47834057990151) (lf 62129722695761) (lf 15033811040)) (node (lf 122056126677134) (lf 62127843434513) (lf 3350935) (lf 1876058)) (node (lf 8633859947400709554314) (lf 136903762026649) (lf 3539297) (lf 8633859947400709554314))) (node (node (lf 2885902347) (lf 1116994424628740248) (lf 66528037642313) (lf 138548666662936)) (node (lf 10268893319) (lf 14564270279) (lf 8389599349) (lf 15436529766)) (node (lf 1859747) (lf 5704933395) (lf 3309861) (lf 16108003440)) (node (lf 96218744414351) (lf 68725718605909) (lf 3285391) (lf 96218744414351))) (node (node (lf 1171471) (lf 4094074909) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 10330573028832560988168) (lf 113263389532298) (lf 1693419987324829752) (lf 16912957564)) (node (lf 100616656707719) (lf 14832803989) (lf 3522881) (lf 100616656707719)) (node (lf 132503030800529) (lf 15101321431) (lf 3375481) (lf 132503030800529)))) (node (node (node (lf 1138823) (lf 12685090997) (lf 1876069) (lf 9664225296)) (node (lf 10035389090457605750792) (lf 11953940565911115726914) (lf 132507057873101) (lf 15436374118)) (node (lf 10478164998020038606860) (lf 114912858300615) (lf 1139548161054572732) (lf 138552290541646)) (node (lf 15637749897) (lf 48934106505241) (lf 3391835) (lf 15637749897))) (node (node (lf 13355901063) (lf 3825639449) (lf 127008828350631) (lf 12483493912)) (node (lf 14161436819) (lf 127008023060679) (lf 132507057856689) (lf 15704899690)) (node (lf 1253521) (lf 114912858316945) (lf 3547567) (lf 16643981402)) (node (lf 7315234859) (lf 8265118743802991411352) (lf 3424615) (lf 7315234859))) (node (node (lf 11476787339) (lf 138001394393267) (lf 132506789404873) (lf 12215091228)) (node (lf 118209782161559) (lf 15638077641) (lf 8389566517) (lf 16912924796)) (node (lf 1482915) (lf 14363033811) (lf 3326247) (lf 131956831289446)) (node (lf 96768768655502) (lf 68725718605853) (lf 3457393) (lf 96768768655502))) (node (node (lf 9731956875) (lf 68723570745373) (lf 138004481728683) (lf 1490979)) (node (lf 14564139161) (lf 6241755211) (lf 136905574121656) (lf 15033172035)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 3260741) (lf 127005338427527)) (node (lf 1080961228892078224) (lf 1827031) (lf 3187075) (lf 1080961228892078224)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 958565) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 1745101) (lf 139104396091597) (lf 16644333688)) (node (lf 1269911) (lf 999913480378695822) (lf 2048222) (lf 15369683030)) (node (lf 96218878664843) (lf 136903762043093) (lf 3539291) (lf 96218878664843))) (node (node (lf 22541666230281) (lf 101717107974297) (lf 127558852591782) (lf 10201284632)) (node (lf 46731190542357) (lf 127008023044231) (lf 132506990739632) (lf 1523894)) (node (lf 1335331) (lf 123709085573265) (lf 3522833) (lf 128657893703776)) (node (lf 15906218155) (lf 1558296054712647706) (lf 3309929) (lf 15906218155))) (node (node (lf 13624500363) (lf 138001260109979) (lf 136905372803273) (lf 117658213859356)) (node (lf 12282159239) (lf 50033081294923) (lf 139104933028021) (lf 1523802)) (node (lf 1482925) (lf 14564368595) (lf 3195187) (lf 136355146301546)) (node (lf 3288670225) (lf 139103322218701) (lf 3359091) (lf 3288670225))) (node (node (lf 11745239183) (lf 139100906021037) (lf 1126029664986939562) (lf 1335363)) (node (lf 50029725442059) (lf 14027432139) (lf 16980598971) (lf 15704342595)) (node (lf 3825541159) (lf 119311441649815) (lf 3359055) (lf 3825541159)) (node (lf 100617462112403) (lf 193520556802128) (lf 3416479) (lf 100617462112403)))) (node (node (node (lf 1543626759) (lf 101717107859607) (lf 2007269) (lf 131951059927056)) (node (lf 5570256915) (lf 1630279) (lf 8855504637150434525356) (lf 1425475)) (node (lf 1826967) (lf 44535523155985) (lf 3227907) (lf 136353804124246)) (node (lf 102816082649227) (lf 136903762043081) (lf 3440993) (lf 102816082649227))) (node (node (lf 900812294652559497) (lf 136901614297241) (lf 62129454243913) (lf 126454038577176)) (node (lf 47830433718291) (lf 1035945575462789254) (lf 203417436569650) (lf 1491034)) (node (lf 811043) (lf 8265082710607389065360) (lf 3490077) (lf 15435874405)) (node (lf 8707709976289488486540) (lf 53332555817045) (lf 3441003) (lf 8707709976289488486540))) (node (node (lf 24740957921293) (lf 1126003273486450842) (lf 9150666052578913616040) (lf 15369207836)) (node (lf 7896026202252887867526) (lf 129206509478091) (lf 2039929) (lf 15436562534)) (node (lf 1368103) (lf 14832836821) (lf 3375425) (lf 138555109113976)) (node (lf 97318524493969) (lf 1008927826794610844) (lf 3506547) (lf 97318524493969))) (node (node (lf 113811198697611) (lf 1135011022027194524) (lf 68727060930667) (lf 14362632278)) (node (lf 12550643867) (lf 15906513101) (lf 1711436585663037532) (lf 13825163342)) (node (lf 11879653543) (lf 999917878962077846) (lf 3490127) (lf 11879653543)) (node (lf 837768498751226002) (lf 15101305041) (lf 3539325) (lf 837768498751226002))))) (node (node (node (node (lf 548875) (lf 12685058227) (lf 106993846205060452603936802) (lf 11678122000)) (node (lf 7600842263877932630150) (lf 680003) (lf 68727060930605) (lf 1335397)) (node (lf 837755303000948874) (lf 1504246261309063182) (lf 139104664527037) (lf 128656685744206)) (node (lf 15637815465) (lf 53332287348809) (lf 3490135) (lf 15637815465))) (node (node (lf 11208351879) (lf 101167352037526) (lf 1612345298024710182) (lf 10939990040)) (node (lf 14161207443) (lf 56630151012359) (lf 1657386792527921232) (lf 1425509)) (node (lf 1286297) (lf 62128917192721) (lf 3449251) (lf 15435874394)) (node (lf 8633913990596238000266) (lf 136904298930377) (lf 3342691) (lf 8633913990596238000266))) (node (node (lf 9597722763) (lf 1116994424628641944) (lf 66528037642281) (lf 10469269532)) (node (lf 12282175639) (lf 15638012103) (lf 8121131093) (lf 15704965226)) (node (lf 10773348927599370633250) (lf 6107619411) (lf 3326245) (lf 16644874360)) (node (lf 792729753094504590) (lf 51133398294557) (lf 3375473) (lf 792729753094504590))) (node (node (lf 43431850270731) (lf 4094009373) (lf 1630362445917274154) (lf 138548935098396)) (node (lf 12416393367) (lf 128656552321162) (lf 136905641238713) (lf 13825065027)) (node (lf 127005875314855) (lf 16443416725) (lf 3547567) (lf 127005875314855)) (node (lf 797232803100295312) (lf 15101321423) (lf 3408249) (lf 797232803100295312)))) (node (node (node (lf 1204359) (lf 12416622741) (lf 827491) (lf 113259361976336)) (node (lf 9731956877) (lf 1679561) (lf 132507057873069) (lf 15704342563)) (node (lf 14832345243) (lf 114912858300559) (lf 1139548160517701820) (lf 14362034262)) (node (lf 1400875) (lf 66526426882073) (lf 3440987) (lf 1400875))) (node (node (lf 13356032135) (lf 3825541145) (lf 127558852821190) (lf 10201096216)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 132507057660081) (lf 16107552880)) (node (lf 1843353) (lf 123709085573321) (lf 3383707) (lf 16912449626)) (node (lf 11879686315) (lf 9150593986187843240088) (lf 3457383) (lf 11879686315))) (node (node (lf 13624270987) (lf 138001394393243) (lf 132506789404841) (lf 12483526684)) (node (lf 12282159251) (lf 15638143177) (lf 68727329169461) (lf 1523779)) (node (lf 1417385) (lf 14228807826) (lf 3162411) (lf 136354877866086)) (node (lf 96218677297294) (lf 68725987057693) (lf 3482023) (lf 96218677297294))) (node (node (lf 96216999387275) (lf 103916399665309) (lf 1126029664987136202) (lf 1491107)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 136905573990584) (lf 827459)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 3293509) (lf 127005875298439)) (node (lf 1466419) (lf 1827023) (lf 3219847) (lf 1466419)))) (node (node (node (lf 1335443) (lf 9002857885867424759956) (lf 1876195) (lf 15369109520)) (node (lf 1204243) (lf 1876173) (lf 139104396091565) (lf 16912769148)) (node (lf 1269903) (lf 999912930287337614) (lf 3162371) (lf 126458199326806)) (node (lf 129204361732267) (lf 119311441764505) (lf 3318163) (lf 129204361732267))) (node (node (lf 40133852274697) (lf 136901614297269) (lf 127008761233574) (lf 123155503644696)) (node (lf 954862087519248530) (lf 1035945575865450695) (lf 132506990543024) (lf 1491011)) (node (lf 319523) (lf 132505178595473) (lf 3522841) (lf 131956428636256)) (node (lf 12685025453) (lf 1558296054712582170) (lf 3342697) (lf 12685025453))) (node (node (lf 7453250302387237781643) (lf 138001260044443) (lf 136905372803241) (lf 10469720092)) (node (lf 14429642887) (lf 58829979639883) (lf 1135043461982748852) (lf 15033909344)) (node (lf 1876141) (lf 14832804051) (lf 3277107) (lf 138554169589866)) (node (lf 7583703057) (lf 139103322218653) (lf 3391859) (lf 7583703057))) (node (node (lf 13892722831) (lf 139100906021021) (lf 9224435015574619766954) (lf 13825064995)) (node (lf 1270030489893355530) (lf 14832738507) (lf 16846250171) (lf 16107044931)) (node (lf 7046766631) (lf 122609976533143) (lf 3408207) (lf 7046766631)) (node (lf 102816485367955) (lf 193520556769360) (lf 3441021) (lf 102816485367955)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 1892455) (lf 136349106503696)) (node (lf 10403094675) (lf 47834058006599) (lf 9298226494919463764140) (lf 13825851470)) (node (lf 1826959) (lf 44535523123217) (lf 3260675) (lf 138552827412566)) (node (lf 129205167055019) (lf 119311441666201) (lf 3473761) (lf 129205167055019))) (node (node (lf 1138699) (lf 136901614280857) (lf 62129454243881) (lf 128653061865496)) (node (lf 47830433718279) (lf 1646665) (lf 203417436438578) (lf 15033876576)) (node (lf 1368227) (lf 8855378520966094717072) (lf 3522845) (lf 15436914790)) (node (lf 97318524510375) (lf 53332555817037) (lf 3457387) (lf 97318524510375))) (node (node (lf 95117487743115) (lf 1126003273486385306) (lf 1925227) (lf 126454307012636)) (node (lf 1253401) (lf 113813212455051) (lf 1693419988130267224) (lf 15704997994)) (node (lf 1324080283297005574) (lf 16443449557) (lf 3408193) (lf 1324080283297005574)) (node (lf 132503030849705) (lf 1135030266232471708) (lf 3539315) (lf 132503030849705))) (node (node (lf 11745222791) (lf 499769) (lf 68726792478797) (lf 737315)) (node (lf 102814874558611) (lf 15906611405) (lf 1711436585663037500) (lf 123159127523406)) (node (lf 12416524455) (lf 999917328870719638) (lf 3359063) (lf 12416524455)) (node (lf 1482805) (lf 15101272273) (lf 3383707) (lf 1482805))))) (node (node (node (node (lf 548883) (lf 12148170901) (lf 126459139874978) (lf 12214992912)) (node (lf 1187857) (lf 811075) (lf 110016382146554406048989228) (lf 1876131)) (node (lf 1286173) (lf 1504246261309030414) (lf 1139548161054703836) (lf 131955220676686)) (node (lf 12416524425) (lf 66526963769431) (lf 3539287) (lf 12416524425))) (node (node (lf 13355835527) (lf 100617260679318) (lf 128108608643239) (lf 11678187544)) (node (lf 12013756563) (lf 118211393167559) (lf 1657386792527724592) (lf 1876142)) (node (lf 1286289) (lf 123709085573325) (lf 3482023) (lf 15704342618)) (node (lf 1417261) (lf 136903761928345) (lf 3359079) (lf 1417261))) (node (node (lf 13624254603) (lf 1116994424494424216) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 14429659287) (lf 13490512009) (lf 8121131061) (lf 16107618416)) (node (lf 1384611) (lf 6107586579) (lf 3211559) (lf 16913309820)) (node (lf 96768768688294) (lf 68725718605901) (lf 3408241) (lf 96768768688294))) (node (node (lf 43431850270727) (lf 8389107741) (lf 1630361895557480490) (lf 1425443)) (node (lf 14563877015) (lf 128656686538890) (lf 136904835801273) (lf 14362001475)) (node (lf 100617059360903) (lf 9003002018649834406036) (lf 3178821) (lf 100617059360903)) (node (lf 1080961229026328720) (lf 1843423) (lf 3424633) (lf 1080961229026328720)))) (node (node (node (lf 1335431) (lf 16443187381) (lf 860261) (lf 117657408552976)) (node (lf 14026940559) (lf 1745097) (lf 139104127639757) (lf 15704809578)) (node (lf 12684861581) (lf 999913480378728646) (lf 1139544861982818492) (lf 123159664394326)) (node (lf 1342096881098178570) (lf 66526963769369) (lf 3473755) (lf 1342096881098178570))) (node (node (lf 7305658333200028598407) (lf 8120639513) (lf 127558852821158) (lf 113259898847256)) (node (lf 15944596496403) (lf 118211393151111) (lf 132506789224625) (lf 16644423800)) (node (lf 1843345) (lf 132505178595529) (lf 3211535) (lf 15369764960)) (node (lf 12684992683) (lf 9150593986187843141784) (lf 3506535) (lf 12684992683))) (node (node (lf 11476885643) (lf 102816351084699) (lf 136904835915977) (lf 10469531676)) (node (lf 14429642899) (lf 15638012041) (lf 112434676557187076642734132) (lf 13825949774)) (node (lf 1482921) (lf 1744981) (lf 3309867) (lf 138553901154406)) (node (lf 1450033) (lf 139103322218709) (lf 3506545) (lf 1450033))) (node (node (lf 9731956871) (lf 139100906021045) (lf 1126029664987136170) (lf 1523747)) (node (lf 1269787) (lf 7315529805) (lf 136904768684216) (lf 1876035)) (node (lf 8486285992611741450374) (lf 1540279456911376406) (lf 3342661) (lf 8486285992611741450374)) (node (lf 1378130076700524562) (lf 1843297) (lf 3375485) (lf 1378130076700524562)))) (node (node (node (lf 89070240874630) (lf 101717107957927) (lf 1908965) (lf 126453501706256)) (node (lf 1812127763) (lf 1876181) (lf 132507057627309) (lf 1491118)) (node (lf 1826971) (lf 1712209) (lf 3187075) (lf 128657222615126)) (node (lf 102815948431499) (lf 136904298930391) (lf 3375457) (lf 102815948431499))) (node (node (lf 900812294115631238) (lf 101717107875993) (lf 1908841) (lf 10201374744)) (node (lf 954862087519273109) (lf 963883583378350214) (lf 132506722107568) (lf 13825917006)) (node (lf 352291) (lf 132506252353741) (lf 3244315) (lf 136354475212896)) (node (lf 15906250925) (lf 1558295504352788506) (lf 3359083) (lf 15906250925))) (node (node (lf 15944059559947) (lf 846779546229620890) (lf 8855486620552901755048) (lf 123155772080156)) (node (lf 14429905047) (lf 50033081278475) (lf 1117027413064843444) (lf 1523813)) (node (lf 1876149) (lf 16443416787) (lf 3211577) (lf 136355548954736)) (node (lf 97318524526737) (lf 139103053717661) (lf 3424627) (lf 97318524526737))) (node (node (lf 11745222795) (lf 139100905971869) (lf 1126029114627145898) (lf 13825761358)) (node (lf 10537361555) (lf 15906480331) (lf 138555311341754) (lf 16643981379)) (node (lf 7046897705) (lf 999917878962176198) (lf 3440975) (lf 7046897705)) (node (lf 102816619585683) (lf 1585320401323098192) (lf 3473789) (lf 102816619585683)))) (node (node (node (lf 11208302727) (lf 828762948696850582) (lf 1612345848116297798) (lf 138548129792016)) (node (lf 12013707411) (lf 56630151028807) (lf 9298240007367613317292) (lf 14362722390)) (node (lf 10403111055) (lf 62128917192783) (lf 3293443) (lf 15033172058)) (node (lf 129204361715851) (lf 136903762043033) (lf 3490145) (lf 129204361715851))) (node (node (lf 1812062219) (lf 136901614182553) (lf 66527500755017) (lf 131951596797976)) (node (lf 10268893331) (lf 7047028745) (lf 203416228479026) (lf 1491045)) (node (lf 1400995) (lf 8855446076609772716176) (lf 3178789) (lf 15704342629)) (node (lf 97318524510351) (lf 68725987057755) (lf 3506539) (lf 97318524510351))) (node (node (lf 95118293049483) (lf 1126002723126591642) (lf 59930565173323) (lf 128653330300956)) (node (lf 48929945346069) (lf 129206509461643) (lf 1693419988130267192) (lf 16107651184)) (node (lf 100617059377319) (lf 14564368533) (lf 3473729) (lf 100617059377319)) (node (lf 132503030849681) (lf 1135030266232406172) (lf 3277173) (lf 132503030849681))) (node (node (lf 13892706439) (lf 175925887434800) (lf 68726792478765) (lf 1335386)) (node (lf 102814874558603) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 13825253454)) (node (lf 11342766217) (lf 1777753) (lf 3408215) (lf 11342766217)) (node (lf 7852171315) (lf 1013431976714764496) (lf 83572547584016) (lf 7852171315))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 128658163130530) (lf 12483428368)) (node (lf 10035389090457605750796) (lf 598083) (lf 139104396091627) (lf 15435874339)) (node (lf 10478164998020038606868) (lf 1504245711217672206) (lf 1139548161054703804) (lf 136353267253326)) (node (lf 15637881001) (lf 53332287348761) (lf 3359067) (lf 15637881001))) (node (node (lf 11208417415) (lf 1515577) (lf 128108608413863) (lf 12215058456)) (node (lf 14161240211) (lf 127007486189767) (lf 1657386792259289136) (lf 15436464230)) (node (lf 1843357) (lf 132505178595533) (lf 3514795) (lf 16107044954)) (node (lf 4094009387) (lf 9150593986187843240136) (lf 3408231) (lf 4094009387))) (node (node (lf 10403045515) (lf 103916399648939) (lf 136905372803303) (lf 11678220316)) (node (lf 100615582834823) (lf 14564335817) (lf 8389566549) (lf 16644489336)) (node (lf 1417379) (lf 118211795902611) (lf 3309863) (lf 128658296356966)) (node (lf 96768768688270) (lf 51133398229021) (lf 3441009) (lf 96768768688270))) (node (node (lf 1215980696489771014) (lf 68723570810909) (lf 130307900334251) (lf 1425571)) (node (lf 12416393353) (lf 5436448843) (lf 136905574121688) (lf 737347)) (node (lf 127005875364007) (lf 1761367) (lf 3195205) (lf 127005875364007)) (node (lf 1080961229026295952) (lf 14967038159) (lf 3449251) (lf 1080961229026295952)))) (node (node (node (lf 1204363) (lf 12685058197) (lf 893029) (lf 9664413712)) (node (lf 14027202705) (lf 1876169) (lf 139104127639725) (lf 16107462768)) (node (lf 8117414155484147122316) (lf 999913480378728590) (lf 2056415) (lf 14362124374)) (node (lf 102816082665643) (lf 123709622509781) (lf 3490139) (lf 102816082665643))) (node (node (lf 13745036271623) (lf 11511308765289616048152) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 29139004497941) (lf 127007486173319) (lf 132506990739664) (lf 16912859260)) (node (lf 123155772539024) (lf 132506252353743) (lf 3326223) (lf 126458870415456)) (node (lf 11611234445) (lf 1558296054712647754) (lf 3539303) (lf 11611234445))) (node (node (lf 13624369291) (lf 138001260109995) (lf 136904835915945) (lf 113260167282716)) (node (lf 118209782145171) (lf 1663051) (lf 139104933028053) (lf 14362820694)) (node (lf 1876137) (lf 7852433491) (lf 3162419) (lf 131957099724906)) (node (lf 3288702993) (lf 123709890928797) (lf 3539313) (lf 3288702993))) (node (node (lf 96216999387271) (lf 103916399599773) (lf 1062978719843958954) (lf 1523875)) (node (lf 50029725442067) (lf 100344827939109294114947084) (lf 16980599019) (lf 15435874371)) (node (lf 8486322021408760414342) (lf 1540278906820018198) (lf 3440973) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 193520556802136) (lf 3391869) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 1941733) (lf 128652524994576)) (node (lf 3422740499) (lf 125358554317000) (lf 9298240007368016167116) (lf 1523886)) (node (lf 1237135) (lf 53331750412365) (lf 3195139) (lf 131955757547606)) (node (lf 129205167038635) (lf 123709622509721) (lf 3408225) (lf 129205167038635))) (node (node (lf 900812294652502150) (lf 136901614297257) (lf 66528037642343) (lf 15369175064)) (node (lf 1237015) (lf 1035941177416278150) (lf 203417436569682) (lf 14362787926)) (node (lf 417827) (lf 132506252353737) (lf 3277083) (lf 138553498501216)) (node (lf 15906349229) (lf 1810525) (lf 3391851) (lf 15906349229))) (node (node (lf 24740957888523) (lf 1126003273486450858) (lf 9150634525732254580904) (lf 10469810204)) (node (lf 118209782145159) (lf 58829174300683) (lf 1135041811574325428) (lf 1876154)) (node (lf 1026919682631073954) (lf 14295916693) (lf 3350935) (lf 138554572243056)) (node (lf 132503030849709) (lf 139103053652125) (lf 3473779) (lf 132503030849709))) (node (node (lf 13892706443) (lf 139100905906333) (lf 1941613) (lf 14362001443)) (node (lf 10537361547) (lf 14832771277) (lf 2072701) (lf 117661569302606)) (node (lf 7046766601) (lf 999917878962176150) (lf 3457359) (lf 7046766601)) (node (lf 819754100241744018) (lf 15101305049) (lf 3506557) (lf 819754100241744018)))) (node (node (node (lf 13355786375) (lf 101167352135846) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 10403111059) (lf 56630687948871) (lf 1974385) (lf 1425498)) (node (lf 14966546575) (lf 53331750412305) (lf 3326211) (lf 827482)) (node (lf 129205167022219) (lf 136904298930389) (lf 3514795) (lf 129205167022219))) (node (node (lf 2885804043) (lf 833265998702641304) (lf 66527500754985) (lf 136349643374616)) (node (lf 100615582834835) (lf 14027399367) (lf 2007157) (lf 1876150)) (node (lf 1466531) (lf 1728595) (lf 3195173) (lf 15705350250)) (node (lf 97318524477583) (lf 53332555816989) (lf 3309933) (lf 97318524477583))) (node (node (lf 918828892453732493) (lf 1548349) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 10330573028832560988180) (lf 128656686547147) (lf 1693419988130136120) (lf 16644522104)) (node (lf 127005338443943) (lf 16443482325) (lf 3506497) (lf 127005338443943)) (node (lf 132503030833297) (lf 1135028616360984732) (lf 3252619) (lf 132503030833297))) (node (node (lf 113811198697607) (lf 581699) (lf 59930564993069) (lf 15033720928)) (node (lf 12550627475) (lf 1695823) (lf 1711436585126035516) (lf 15369617486)) (node (lf 15637749927) (lf 53332287348821) (lf 3424599) (lf 15637749927)) (node (lf 7852204085) (lf 1859683) (lf 9663963152) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10723adc1d30c05 0xa5a3aec27f050a 0xafc187475f858e 0x17ec2d247618626) (w 0x1cbc21b87348ec7 0x14a629485608ecb 0x171a2b0c5e70bc9 0x129c2e3c5e50bce)) (q (w 0xe6e1cd82968ecf 0x17943b4c5e70b31 0x137c3b6c3f30ed7 0x1dc621b84da8edf) (w 0x16aa3b9c7630bc1 0x1dd621185ab8a4a 0x8943bbc17b0441 0x1dee0bf84588ef3))) (q (q (w 0xc443bec2f10ebd 0x1e062fd85c28eff 0x1dc23c1c19b0395 0x10dc0e983230ece) (w 0x1e1619183f28ecf 0xc4a3c3c0810d2d 0x48c328477f8efe 0xe34385862f077e)) (q (w 0x1e261f983f1070a 0x4822a7c5e90a9d 0x1e042d2478b81aa 0xadc19382968b4b) (w 0x6c4283478d857e 0x121c257478f835a 0x1e4e22384b08f23 0x10b23bec3510ef9)))) (q (q (q (w 0x17c42cb479582ce 0x19e400a47978bde 0x1a5404086b48f33 0x1e7603a80148f37) (w 0x1aba3cfc6950cd6 0x17b23cec6930f3a 0x167c2ce47a18a56 0x15de2e585768f47)) (q (w 0x161a2bcc59f0af1 0x1e9e2ca87a58bf6 0x17b233ec67d0029 0x1a4c00a47a98f4a) (w 0x19fe33f80148f57 0x15b2337c66f0029 0x1eb62a182890a42 0x1ebe1e883cd052d))) (q (q (w 0x7121c9c3930735 0x204350439b82ce 0xc9414b47b18df6 0x1a1634280148f67) (w 0x1ed620b84190a09 0x15ea3dbc5e70afd 0x1ee62f0857b8bf6 0x15d2335c66b0029)) (q (w 0x59c11247bb8f6e 0x1adc1c286c68f7b 0x15ec2ca47bf8d76 0x1f0e2f885ee8f83) (w 0x14fa3e2c39d09d5 0x15560a185550bd6 0x149e293859d07e1 0x55a3e3c081038d))))) (q (q (q (q (w 0xa2233cc7110cf2 0x1a4c0ab47118aca 0xf9428846938e8a 0x50c29085428f93) (w 0x150e02381ca8a43 0x1a6a3e5c4f10a21 0x8923e6c07700ea 0x19f23e7c13b027e)) (q (w 0x4823e8c10101fe 0x1f5608087d380ea 0x1f5e279819b08e1 0x1f6604083eb0241) (w 0x14423edc79707e9 0x17ec2b847dd87c6 0xc143f0c5950fbf 0x16262f885888fc7))) (q (q (w 0x1f9e1d887e58afa 0x1fa63a684470ead 0x10843f5c5ab0b01 0x179c2ba47ed86da) (w 0x1fc60b384308fdf 0x1443f9c1670395 0x1e4188830f0572 0x1fde1a187228feb)) (q (w 0x1aba3fcc1990395 0x10823fdc64704ca 0x155411747fd886e 0x6642a1825a845f) (w 0x199c00a45438a1e 0x199e3e780148aab 0x1cc233ac6750029 0x81405947cf8802)))) (q (q (q (w 0x1ffe0cc81c6840b 0x4ec0b6480180f2 0x12c4164845682db 0x106427448038966) (w 0x7d41104805882a 0x12d2404c0bf100f 0x1722405c2c70596 0xe1435645258a4a)) (q (w 0xf2438e45c98d3a 0x11c2406c6550e6e 0x1272407c1ad036e 0x16d224ec41705f2) (w 0x53412045b58bf6 0x179c2ea42418486 0x175617882e28487 0x1742408c3110626))) (q (q (w 0x11dc25845fb8bf6 0x205626084fc9027 0x174240bc00b0205 0x178427047a18f42) (w 0x13f429185f29033 0x105c24d45238bca 0x80410482588937 0x206e3e185e28bcb)) (q (w 0x14f440ec5e90a25 0x137a40fc143000e 0x17c42e944c38986 0x208e260874c9043) (w 0x174e2e985f10b4d 0x1a412c4bd0846 0xae2289c5150a26 0x1f0c2e24515857e)))))) (q (q (q (q (q (w 0x20a60148310904f 0x14561898515061d 0x72c0e481ab0345 0x4ec09e81ca9057) (w 0xcb414b482b9056 0x20be05b8120905b 0x10160a084130809 0x20c61fa876b09c1)) (q (w 0x15c2419c48708d9 0xc8c25345718f02 0x121c2824781886e 0xedc25f8508906b) (w 0x20e62e585ba906f 0x20ee0d681b3038d 0x72a41ec179038d 0x16da41fc82b009a))) (q (q (w 0x11dc25745b78be2 0x210e1af850a9083 0x20c619184371061 0xff2422c4c10e11) (w 0x2042aa4847865e 0x7340e4484980fa 0x21363ad86aa9097 0x170a427c47909fd)) (q (w 0xd7405a48518af6 0xa5a105c0ab0416 0xdec1bb82a5071e 0xd7616082b6854b) (w 0x1292429c37b06ee 0x179c2d4485588f2 0x1dde3bb816c8bcf 0xdea42bc2ab0625)))) (q (q (q (w 0xc3a42cc0270056 0x1df41bc485b8102 0x12cc0c184568efb 0x13c171485d895e) (w 0x2186156837a90bf 0x912431c3a3052d 0x174425b48658296 0x83426b45d18a56)) (q (w 0x137a433c4e709da 0x21ae26088698716 0x7960f3814b03c9 0x139c275818708a9) (w 0x129c2d2842083cf 0x21b60ce81ca8b4b 0xc4a195c32b0f65 0x13cc23547b38102))) (q (q (w 0x21c60bd816c90df 0x52439c7770449 0x17b427f46238c46 0x20742b2452b8a56) (w 0xbc2b2c289000e 0x38405880ad0066 0x51400a402f81be 0x51619b82968067)) (q (w 0xde419bc3510695 0x9443ac37b103b 0x21e621a84e890ef 0x14123d6c7ad0285) (w 0xb0415a487b86b6 0xf6c14883dc90fb 0xf762cf85cc87b7 0x21fe273818709d5))))) (q (q (q (q (w 0x1012440c5090d5d 0x7c411044298852 0xb4416a85649107 0xebc29585868acb) (w 0x1ae41a186b68a57 0x11e422f458787d2 0x7c1628036910b 0x111c25a401f830a)) (q (w 0xdb43e083f2910f 0x218e1cf88629113 0x16320a2c3350289 0x11941d785bb0b96) (w 0xe343b684e0866b 0xaac1bd45bb886e 0x20f40e545cb87ce 0x13c023830e8edb))) (q (q (w 0x222e3d383ee907b 0x167c2ec488d8762 0x1672447c58f096e 0x1f8418043dd87ba) (w 0x1da41f7459d87e6 0x112c216457f8afe 0xe341f7476982c6 0x224e0bc816c9123)) (q (w 0x56c28e85930a8d 0x108c20e800702e6 0x1abc13986468a8f 0x220444ac3bd077e) (w 0xa22440c3b7077a 0x167c2c1456d8ada 0xdd401483768b07 0xc3c012830c912f)))) (q (q (q (w 0x17c42f784fe9133 0x4ac31245ef8792 0x225c15b83748be3 0xc3444c82b8912f) (w 0x226e3d383f09133 0x10720f3c35503cd 0x604111489d886e 0x16643db836a913f)) (q (w 0x10cc01482249143 0x10b40bd84ec9147 0x58c21648a5889e 0xad2454c44f114f) (w 0x22ae215842d0056 0x1dee215877b0865 0x11c2456c44709cd 0x5fc22a48af859e))) (q (q (w 0x15ae2b582889163 0x1112459c76b09b5 0x22d620e842302e6 0xfc244bc395112d) (w 0xfca45bc3030fc2 0x167c2c747e38fc6 0x11ac02882e08b1f 0x35434a48b988da)) (q (w 0x1a9c44e86aa9177 0x16a63f785a8917b 0x211a3f7c29f0601 0xaac1ba43e387c6) (w 0x22fe22384ae908f 0xc12460c159083d 0x27410248c38532 0x7e609f81f8840b))))))) (q (q (q (q (q (q (w 0x135a26ac41909a9 0x50420344d78832 0x7de09f81f6880f 0x6820d1c13d0345) (w 0x4ec0b741a1827a 0x134e20c84d282df 0x115224cc4170931 0x105422c4455882a)) (q (w 0x125e20b849688b3 0x216a22bc41508ad 0x1dc424485b87d6 0x1ece1f587b29093) (w 0x1332222c40d0889 0x4dc0f644cd8822 0x56e099815a826f 0x6320f6c40f0909))) (q (q (w 0x4e4201418d826a 0x12161f388608807 0x1592430c07510d9 0x147400345658502) (w 0x147e28f80068a3b 0x1a28bc517000d 0x146c00345198a32 0x146e29e8142800f)) (q (w 0x50a29ec53f0285 0x159c14441438a82 0xa262b482888a7f 0x14e2177c56f05dd) (w 0x158c29845398b3e 0x14ce2b185328a63 0x152a29dc5630a75 0x17ac2a845418bd2)))) (q (q (q (w 0x145e2f585168a97 0x14fa29ec5eb0a79 0x177c28c453f8bd6 0x1e2e080068a33) (w 0x1472144c5c10511 0x164c2b5451d8b26 0x14be2ab852e8aa3 0x147a2a4c5570a91)) (q (w 0x4ec00a451f8aae 0x5260a480148277 0x520a0c1410029 0x4f400a41318262) (w 0x4fe09f8014827b 0x520a3c1470029 0x1a0c00a45578ce2 0x159e34480148ac7))) (q (q (w 0x522b4c68f0029 0x1a4400a456b8c8a 0x164e34680148adf 0x55a00ac6010029) (w 0x440ab400d801a 0x4e00981568023 0x55e20582850805 0x1fd2201c413080d)) (q (w 0xf8415244078012 0x167e1c585f0854b 0x15ca2e0c2d30fdd 0x170434d45df8b12) (w 0x4fa2f4c315065e 0x1eb22f5c011001a 0x21ca21ec43d087e 0x6822f8c00b0146))))) (q (q (q (q (w 0x29c12e8259035a 0x1eec1834601801e 0x19c63f283b48c8b 0xc44186804b05c5) (w 0x12d40da849a861b 0x74c2524683895e 0x1a3607c82588d13 0xc54198875b0949)) (q (w 0x34406581408663 0x4c0068554894b 0xac41bd468f8022 0x12dc3d084f88d23) (w 0x1e86260840108f2 0x15d23f7c0cd0279 0x21b625b87f58486 0x231603282a30609))) (q (q (w 0x17a4463c5df075d 0xcbc34d82d30686 0x23263e185a68bd3 0x100423c88bd09f2) (w 0x232e3d483b0917b 0x96c12b80ff03ed 0x11e4169852a919b 0xebc2c785ac919f)) (q (w 0x2346169829f083a 0x234e35484f30d2d 0x130445e47a18f42 0xa6446986a70d56) (w 0x1e841a1869d06ea 0x1e86355850f0d4e 0x17b42bd859f06d1 0x11e43bd84f90532)))) (q (q (q (w 0x1a5c27986a90806 0x1ab426086a50686 0x11e4469477b8d56 0x22ec1bb48bd89f2) (w 0x1dec46ac69d11a7 0xedc356850f0f42 0x1f2434f835306b2 0x1a9414b83cd0d5e)) (q (w 0x12dc22e84f88ef7 0x17ec22ec7c3075e 0x13042f085e30f4a 0x1e842cf84da8f43) (w 0x1aa41fc8683086a 0x1a741a1869709e6 0x13043e4869f076e 0xa5c1e686af0d5a))) (q (q (w 0xc1a2cfc77b0d4a 0x234c2cf477b8aee 0x1f24287835306b2 0x9f22cfc6a5052e) (w 0x1d6c3d0c5f90a52 0x1abc3fd812d09fe 0x13cc3548479044e 0x1abc1db86ab0d2e)) (q (w 0x2415c831091af 0x226417188d98096 0x10042f488d10d36 0x1a9c34b84f30d52) (w 0x1a741a188d7115a 0x1a7c1e783cd076e 0x139c21a84eb0a1e 0xd643e4835f0b3e)))))) (q (q (q (q (q (w 0xd4c46986a5052e 0xa5c1ac87c90a1e 0x32c2aa43cf8d4a 0x8c09d459f81a2) (w 0x148e29184de9133 0x234e26083c904ca 0xa8446bc29b0ac9 0x237624388b891b7)) (q (w 0x7b60f685510b7d 0x16022dfc1270c8d 0x10041b4845f1072 0x237e1a182d3053e) (w 0x234c35784f10d2d 0x18941c5822d0b7e 0x143c46a85bf8256 0xf24463830091ab))) (q (q (w 0x1aa4357829905a6 0x22ec27984f106f2 0x191c470c50f0d2e 0xff418a869b024e) (w 0x1a7446a833f0a1e 0xf3c35687c90b7e 0xf2446588bc91c7 0x48435780ed0982)) (q (w 0x143c34b88bb09e2 0x1aac42481270c8e 0x1a741a388e307c6 0xa5c46a833f0b7e) (w 0x1f241e786ad0d4a 0x130435748bd8d3e 0x120c24087ac9197 0x1a742df869e8f5b)))) (q (q (q (w 0x1a9414b88bd071e 0x128a2dfc7c90d5a 0xd0c34e48bd88f2 0x238e22388aa91ab) (w 0x17a61b385e90d4e 0x238445d833f06ed 0x191c1e485e90d3a 0x1aa420186af024e)) (q (w 0x4b427984f10676 0x1a9414b839f0d2e 0xff434d83150a1e 0xa5c1cf87c90a1e) (w 0x17a62df83cf0d4a 0x171432387fb0bdd 0x1abc23c8331024e 0x1a5c27984f10d52))) (q (q (w 0xff42f483e30d56 0xe7c1e787c90a1e 0x1a7c2df86a5052e 0xe7e10884d48663) (w 0x142a1e7c88f075d 0x1a3a1cfc505073e 0x225428545bf8d4a 0xfa428845c5876e)) (q (w 0xfa406283768bd3 0xf541eb82968bdf 0xe7c1ac887a87ab 0x1a3e23c84f887af) (w 0xde41ba80a30695 0xc7c094860290f7 0x10d4420488f87e2 0x238627985109083))))) (q (q (q (q (w 0x10aa472c1230ff5 0xaa421548e78806 0x12cc16484b08553 0xbac174830091d3) (w 0x35e06b869085d3 0x13f4175c79707dd 0x1e5e01d85128d23 0xc0a347c4c10d1d)) (q (w 0xb0c21648eb859e 0x22841f748ed8866 0xac615883789143 0x97412d820303ed) (w 0xb1c165879091df 0x23ce052822091e3 0xda247ac1270d41 0x2a430048f7853e))) (q (q (w 0x23e60cb825a8c03 0x23ee14682bf10f5 0x112614584490d05 0x7e247ec2710b7d) (w 0x23fe11282230402 0x13aa480c0d102d6 0x184461490386fa 0xa5a461c12106f2)) (q (w 0xe4414b490588a2 0x113421543918732 0xaa622682a88733 0x241e21582c11155) (w 0xe861d283a1052d 0x1d7e1ac82f70ebd 0x2426146845110cd 0x13a2388c7970e21)))) (q (q (q (w 0x142a3cbc4d10466 0x1422485c48f04e2 0x219a486c4d104da 0x632487c28d0592) (w 0x10aa2a0c51b0a82 0x16544474911886a 0x244e18e83f0911f 0x96248ac1f50449)) (q (w 0x144248bc26b03de 0x8dc276491989de 0x13b248ec44f1237 0x121c22984b10302) (w 0x24860d581e2923f 0x248e14682910661 0x21ea2e2c4f10b89 0x7d42aa492587c2))) (q (q (w 0xfbc3d383b2924f 0x24ae18e83f29253 0x12ca496c34311ed 0xf741f8492f862a) (w 0x22f618e88bc9263 0x23f2499c4930a0d 0xaac21548fd8412 0x12f40fe84cc926b)) (q (w 0x133c14b44cd896e 0x24e619183f0926f 0x13bc14b848d073d 0x20d62778834891b) (w 0x174249dc049061d 0x1dac1f745d187fe 0x24f640a86ae8ed7 0xc3a49fc4350861)))))))) (q (q (q (q (q (q (q (w 0xbd4257494185ba 0x20b6193882c9287 0x8824a1c9430d05 0x154c09b49458186) (w 0x128c1ee83f28aa7 0xde405188468947 0xfca423c2ab07ce 0x160c2ec48b39166)) (q (w 0x252625f84ba928f 0x13b24a5c3eb0621 0xe6211ec44f047a 0xf7425342a7854e) (w 0x253619187850733 0xda24a7c34306d5 0x1f941b749518686 0x25561a18953875e))) (q (q (w 0x12324abc38b0d59 0x23c4186448d8f5e 0x13aa186c28b0582 0x231c2e048f189a2) (w 0x15e42de495985a6 0x2576223842a92b7 0x13a24afc35b09ad 0x32c0fc49618422)) (q (w 0x1a424b1c21f0446 0xd0409b46918796 0x153c0ab84b70972 0x1eb4290851b0b46) (w 0x9a413384430882 0x1a3c27c84db0ee2 0x16542fd84c109fa 0x16642b085970f86)))) (q (q (q (w 0x99e1c3869c82af 0x28e01380a30275 0x1922134c2ad06f1 0xef41df86c904e6) (w 0x11060cc825a8683 0x1b1a221c3431119 0x66c12e44db845a 0x14860cf825c89f3)) (q (w 0x9722d1c4c10d8d 0x19aa347c25b0406 0x1dc635f80130022 0x22324b2c31f0c09) (w 0x343b84967877e 0x24461ff89108ee3 0x71a037c06f0391 0x66c12d496983ba))) (q (q (w 0x12ac0e3496b89e6 0x25b60eb81c68957 0x34c4b7c0cd0cd5 0xc4e03c831292e3) (w 0x5be3b6816f0395 0x1f9a4b9c2030a11 0x142a3f3c9510686 0x7740e4497589e2)) (q (w 0x25e6040831092ef 0x167240cc57b1031 0x1e9c1d7497b863e 0x191449647a787de) (w 0x19c44964645853e 0x3fc33546718686 0xbd4170497d8202 0x1aea4bfc47508da))))) (q (q (q (q (w 0xa341d649818256 0x1afc3b843ab8756 0x13843b98420875b 0x7123b8c22d086e) (w 0x29412b477382be 0x1c44b2498384b6 0x17da4b2c6950f36 0x149e26084fd0a4e)) (q (w 0xe24c2c4030865 0x1f6c4274039830a 0x174c25b41858646 0x261e10381f68fb7) (w 0x28e1ba80a306f1 0x26260a581d71005 0x9e22e9c5d30971 0xcf24c5c1b30406))) (q (q (w 0x28409f433d85b6 0x1ecc2ea8310931b 0x1ecc3be83108bab 0x23ba156c2ad090a) (w 0x59c11144858332 0x4f409d81ca8efb 0x20406982ac91df 0x263e074812e855b)) (q (w 0xc3c155805102dd 0xbd418749918622 0x10c23c6c78d10ba 0xa64211485d8596) (w 0x5ec0fc82209327 0x265647f816d029a 0xfd642a83dd07e9 0x142428382fb07b1)))) (q (q (q (w 0x26664028742932f 0x139a4cdc40508dd 0x10d420f499d86fa 0x268616d830e933f) (w 0x268e16582c306f1 0x108c23285b70b4d 0xddc012835c934b 0x267c27449a786f6)) (q (w 0x8c0128432933f 0x34406587989353 0x2400780d89357 0x26b64d5812081b3) (w 0x88c10f80d11319 0x206e40d84fa935f 0xcb434182c30621 0xcb619682b88d07))) (q (q (w 0x95a4d8c40108c1 0xb0c15c41f783ee 0xfec4d088629367 0x26de16082b8936b) (w 0xe8e1d183df07f9 0x72c4dcc24d0449 0x15402c881e9377 0x3bc056810680ab)) (q (w 0x207e27787dc80b3 0x11d225cc4010971 0xc1217ac46d05ea 0xc7430549bd853e) (w 0x270619084a6937f 0x11b2251c31d0945 0x42c1ef49c38916 0x226c1d9410b87fa)))))) (q (q (q (q (q (w 0x14742a6489b877e 0x3433749c5831a 0x19f24e3c6d70022 0xc0a4e4c011001a) (w 0x4ec0e245df8bbe 0x272e008800d027a 0x22624e6c3851119 0x22660e381c5008e)) (q (w 0x4f24e7c013138d 0x40412d49d18332 0x27564c1889893a7 0x96a4e5c0131395) (w 0x15c418149d593aa 0x15c619082d310aa 0x9941e487a1109d 0x141c1af84d493af))) (q (q (w 0x101423649d98a16 0x206e40d84dc93b7 0x8924eec1d71131 0x206a4efc165018e) (w 0x206e2608479086e 0x12c425a82f90935 0x2f407f81208937 0xb4c18f889a93c3)) (q (w 0x484287825893c7 0x279e052822493cb 0x7240c8807b0279 0x17ba4f4c1d7038a) (w 0xd742f749eb81d2 0x1dac26f435d86f6 0x8c040816c93db 0x9740d6825893df)))) (q (q (q (w 0xc7c16988b693e3 0x27ce47682b4916f 0x7124fac20904ad 0x24c24fbc18102f6) (w 0xd0c4e649f9877e 0x27ee3ba858c939b 0x27f603088b70f35 0x13524ffc2711199)) (q (w 0x1fc436c48439086 0x138414c829f086a 0x16643ef8561060a 0x1b3c1c283f30b2a) (w 0x1b4c2f786cd063e 0x3a403080810c0e 0x89c09081290256 0x280634b82390dbe))) (q (q (w 0x280e0e581931055 0xc1418184c311b5 0x16542cc87df0ac2 0x1c4303831f07e6) (w 0x1b441c28a0300c2 0xfac36786d30d9a 0x4c50083e907ca 0x1b5433686df0d2e)) (q (w 0x89c0fa80a90dae 0x3c11a82390462 0x172246dc2250126 0x20c2608691108e) (w 0x13c409086af0ff6 0x1a5c007800b0a1e 0x1802500c6470d5a 0x2802300c25d032e))))) (q (q (q (q (w 0x1a8409180e90252 0x16fc0b689f10256 0x8d411c82310d2e 0x27c646d82150016) (w 0x105c13c83d90a09 0x48c20c8293052a 0x97412c818f0026 0xc7c38245058256)) (q (w 0x1e8c13e83f103a6 0x13f42fc85f70a52 0xf2c1de86529403 0x22da500c4c11402) (w 0x1c243a98a05877e 0x15c2503c72b0cc6 0x1d54394857183a6 0x281c50087510e0e))) (q (q (w 0x185440d86169403 0x206e30e861b0c32 0x1ec438e85710e65 0x206c50087370e62) (w 0x9e40a981b71312 0x704040825504be 0x484091812900c2 0x141428784f109e6)) (q (w 0xf2c29345058256 0x124c4c4452784ca 0x1ec6247846c8927 0x1b6c40dc4ef0326) (w 0x170c3b1841f0802 0x1b7421b81d3094e 0x149c37084050926 0x1b6436f86d7063e)))) (q (q (q (w 0xfac3c381208a4f 0x192c29386068f0f 0xf9409181290da6 0x26263c386cd0242) (w 0x1b4a500c31f0fc5 0x48c095864b0a4e 0x1b344c480710c0e 0x141436b80130f0e)) (q (w 0x56410a89f102ce 0x8e4118822711b6 0x20c436e4505846a 0x192c0eb8385077e) (w 0x71c36786d30da2 0x181c1f483e50246 0x1d40c881290242 0x59403d8a028a4f))) (q (q (w 0x1fcc36c47878cde 0x1e1c03a81910a4e 0x96a293c6df138e 0x72a3c3c18f1076) (w 0xaca46dc25d042a 0x104c1478415085a 0x23bc0b2800d005a 0x39c3c388db0332)) (q (w 0x48428783e907d6 0x199a073c2350462 0x149c073807b00ea 0x8d411c8231044e) (w 0x24fc27040e78a0a 0x17241f985990ac2 0x1f8a158c6ad0562 0x149e34e85c9053e))))))) (q (q (q (q (q (q (w 0x9415886a706f2 0xd2a158c0610046 0x1f8e1bc82b7051a 0x184353852706ba) (w 0x1a6c09586a1063e 0xd7609486031092 0x1e7249fc3bf0d3d 0x96c12f88fd102a)) (q (w 0x15540ca82390d5a 0x8d411885bf0d2e 0x262427988e69313 0xa642e484e1086a) (w 0x1f0c2b083051186 0x16542cb85990fbe 0xac41ae893f07e2 0x191c30186a1063e))) (q (q (w 0x48c094812b01d2 0x8e43568697044e 0x1414424869b00c2 0x5ac4c442b181ce) (w 0x10d425f84311102 0xc1427084df0532 0x16643ef87c30ac2 0xfcc35385950b2e)) (q (w 0x18434b82270a4e 0x1a741c288490d36 0x180c18f82390d5a 0xf94350869f0252) (w 0x1a6c158850f07d2 0xac607385051092 0x96c12f88fd1279 0x23940c286aa86bb)))) (q (q (q (w 0x1e3c35484b10d5e 0xd740cb81ab0362 0x138426f8435097e 0x165c2cc87c30ac2) (w 0xe141df831f07e2 0x1a6c34f86470c06 0x48c094869d0d42 0x143c1f483e507d6)) (q (w 0x16fc35682b10242 0x8e411a80e70d2e 0x1812073c2270462 0x1c43618185916e) (w 0x7140e4819b00c2 0x1ac434a818102f6 0xac635c83eb0d6a 0x16543eb87df11d5))) (q (q (w 0x18144fe83f10d86 0x1840388965036e 0xeb40c7878704b6 0xfac35a86950562) (w 0x1ac428785e50d72 0xefc091864886bb 0xd7607386b906ba 0xefc4fe88e10d85)) (q (w 0x192430286b90d62 0xd7409081230252 0x38c073898101ce 0x39e10089f481c7) (w 0x278c44d88af0d85 0x75436286050642 0x39c1d689dd036a 0x3fc34a80ed1132))))) (q (q (q (q (w 0xac41f586b50a1e 0x1ae407c8649077e 0xf9435d80e30d62 0xecc3df888a86bb) (w 0x1b0c1d682d30476 0xac41ae819b031e 0xfac35d86b5077e 0x1a5407683e907ca)) (q (w 0x1ac407c86490d72 0x94c28842b181c6 0x38c35882b106bb 0x28c4e686b68a0b) (w 0x8ec36381cb0056 0x3a403d810101da 0xac409586bb077e 0x3e4324897d0d2a))) (q (q (w 0x141407186b10d72 0x6040bd81c28563 0x1b2427881f68a4f 0x14a413e825f04ca) (w 0x74c19183f10b42 0x149c1d689dd0d8a 0x1aec1df85050562 0x1924094812b0c0a)) (q (w 0x3fc07c807b0d72 0x89c34a86b112fa 0x210c26941f781c6 0xc7c19187048563) (w 0xef41df866289a7 0x198e0b281ca8a0b 0x278c368478f83ee 0x1b6c36686070c96)))) (q (q (q (w 0x220607681011087 0x210e07680ff1085 0x15ac33789e30fa1 0x210c00a85930cea) (w 0x19fa421c0ed1102 0x2206369810101fe 0xc8c1df8931094d 0x181c32586d1086e)) (q (w 0x3d436f86dd0db2 0x27e4368488b81fe 0xc8c07b84a70c96 0x1b64303866f086e) (w 0x22be44586df0dba 0x222c457810111dd 0x7540b3812b1102 0x71c0e581cd03ae))) (q (q (w 0x7dc11c80e30f1e 0x54c24588028f1f 0x74c19085a49007 0xa7c40186dd086e) (w 0x6fc36c89a70d9e 0x1b7c112815902ce 0x124c36e45a58d9a 0x10841e484370dc2)) (q (w 0x15d42c485e70766 0x1b3c14f83070ae6 0x5640b386d9134e 0x1840a980c301da) (w 0x8e436f80e3023e 0x89404086cd03ee 0x1b442d286db05a6 0x29c30386cd0c96)))))) (q (q (q (q (q (w 0x8e407f80f5014a 0x47c0408071046a 0x38c3c781f70186 0x1e3c03d8075028e) (w 0x35e06b89a6828f 0x16961d887a5111d 0x1a7c19f89eb11a9 0x1a6c1f482688f1f)) (q (w 0x22342d2837d0b92 0x4ac35083bf0f1e 0x3fc07c85550c8e 0x51c34b869f0202) (w 0x30c11c80e301da 0x198c333414783ee 0x27ac05389c70202 0x9a606182350462))) (q (q (w 0x169607f86d70025 0x30c134807b0ccd 0x8d42d289c70202 0xefc4e642698462) (w 0x196439687211007 0x222e006812b0e86 0x199a447c13b0449 0x3e413486791116)) (q (w 0x16fc2d289c70202 0x8c407180ed028e 0x7dc06182350472 0x271c07c888a828f) (w 0x3b42d28679027a 0x17244464269809a 0x4ac3c786a1077e 0x3e4323869f01da)))) (q (q (q (w 0x8d40a38269031e 0x38c0fb82310472 0x59403d883e8f1f 0x9a43c786970326) (w 0x7dc1188239046a 0x22023c7c14701c6 0x1b7c076812b1006 0x192c0fb82390d9e)) (q (w 0x1e3c33786d101ea 0x200e0718147009a 0x200c07f818f0aa9 0x8e411882690f1e) (w 0x51c02681f7046a 0x3a4051426981c6 0x93409e82250056 0x30c1f4804d01fe))) (q (q (w 0x2c0fc89de8147 0x29c4f5478f8462 0x28c34b878f0cce 0x30c0a3804d04d2) (w 0x912051c0e303ee 0x5ec071c12f072a 0x51e0a880d5044a 0x24412283290721)) (q (w 0x5440a981af028e 0xadc0dd801f02f6 0xb0406a822502ce 0x246446986e0803f) (w 0x4c0d182330dbe 0x1b5c32586d1003e 0x28c11381130d2e 0x294112817b01ea))))) (q (q (q (q (w 0x29c1bd837706fa 0x7e06a83e90cce 0x263c152838f0f19 0x1b7c3b886dd03ba) (w 0x18a436c85a50466 0x56407a80a30dae 0xadc14c837d02f6 0xb04052822502ce)) (q (w 0xfa4053837b06ee 0x754071414781aa 0x28c0e3814702a2 0x294112817b01ea) (w 0x7c33380a706ee 0xfca00fc3e901aa 0x1a5a0a3c785137e 0x59c041401f803e))) (q (q (w 0x172c4f741f7934e 0x7e089801e84d3 0x3c152c3370fc5 0x1a5c0b38853003e) (w 0xcaa194c3e901aa 0x5440a9824503ce 0xfec197837703d2 0x1d8444c808f025e)) (q (w 0x1a5c0b38329107a 0x13c026800f0146 0x35400f804701ee 0x3c47f817b07d2) (w 0x219a00fc0d5003e 0x268c1fe84e70a02 0x38c1bc82b711f6 0x1b5c0f3c245025e)))) (q (q (q (w 0x5ec1a380710146 0x269c05482250a22 0x35403a86670102 0xca61f4801f0f16) (w 0x12d222bc9a308ad 0xc402a45a5828a 0x1f7c0438089118a 0x129c2e785c30a62)) (q (w 0x1b7419081d3086e 0x4bc36f84570b4a 0x18419481fb0466 0x1b5436b86cb0126) (w 0x1b3405186290cda 0x1b6432580710c0e 0x8940df817b068e 0x199c04089a70152))) (q (q (w 0x7c3c580d500ea 0x1e8440a403187d2 0xe3c2468402810f 0x1304369842d0dc2) (w 0x138426f8147086a 0x15d43ef85610b2a 0x1b3436b8321060a 0x22636f837d0c0e)) (q (w 0x9140c081870b49 0x22436e4329871e 0x280436983950652 0xdec1be82c10532) (w 0x89410080a906ee 0x184051822702ce 0x20436686d701aa 0xfa43c580710c0e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc079888c8113 0xb542b280070772 0xa8c14e87df0606 0xc7c1f98a010b2a) (w 0x1b84247846e8653 0xfc420083bd0db6 0x165400982e10846 0x1f7c119828b0bce)) (q (w 0x1b7c14c82b70aea 0xdf41c683791186 0x5ec0e0831f0652 0x101411286d302b2) (w 0x2a408281270da2 0x269c36c8031067e 0x18a436686070112 0x1b2c36b86d50cda))) (q (q (w 0x20403880610146 0x1e2c03a86670126 0x7e1f480d5003e 0x16ea018c0a903f1) (w 0xe3e35580898646 0x240200fc01f0d2d 0xe3c35044578016 0x1ab431286030d4e)) (q (w 0x12360b288fe871f 0x35400f800b0d2e 0x1ad40c286ba803f 0xefc32541858d86) (w 0xa64500448f8da6 0x129e1bb837b06fa 0xc02298c4870961 0x7c358453785a6)))) (q (q (q (w 0x1c403a8014803f 0x82412a45a580f6 0x172e293823f0402 0x354088866b0332) (w 0x169400f80a301a6 0x1e3e015881c8f1b 0xfa40e587a190b2 0x404335835d0fc7)) (q (w 0x16941f4878d0242 0x94c2f4435d803e 0x20fe0b289ba9007 0x4041ae88678cce) (w 0xfa42d2878d0242 0x9bc009435d803e 0x9741a3820903ce 0x59c0e081f704aa))) (q (q (w 0x2c0fa822502f6 0x82c1bb41e7801e 0x184c0f386048417 0x334090808100e2) (w 0xfa4051835d01fe 0x1ec090435d803e 0x82a309c3e901a6 0xfa405185e9049e)) (q (w 0x664309813d019a 0x28c120478d803e 0xe5443f823e9117 0x28c26b888b025e) (w 0x21fe00f84f1010a 0x1ae436485710d89 0x268c15b88ad0d86 0x4bc1ca84e706f2))))) (q (q (q (q (w 0x2141f480a30f36 0x16322b8c20d00c2 0x1dee1d782990ef6 0x13c443f85710481) (w 0x7c0cd835d0146 0x8942888081019a 0xfa406681210382 0x4f43c683470152)) (q (w 0x15c600f81990c26 0x1e3607f866712f9 0x15c243fc1650449 0x26922b8c01f1006) (w 0x25bc09048038802 0x1b22445c3e90f16 0x1aec35c8185077a 0x18404284f1122a))) (q (q (w 0x45c0e0813d0a22 0x3e4309888b0102 0xd741f48571024e 0x61600f819b0332) (w 0x25fa2b8c07b0f3d 0x1e2c2e5479f89e6 0x172e1f4810100ea 0x95408887e30f19)) (q (w 0x149c11f82010412 0x7c0c285cb0ae2 0x1ec33145278146 0x172c29380d50cce) (w 0x149e051801f030a 0x28c39081e70d71 0x1e6c25386ba8ae3 0x2452253c06107d2)))) (q (q (q (w 0x129a3c6c00b03ee 0xddc3c68241072a 0x6142e5835d010a 0x7c07f81210102) (w 0x28c29380cd07d2 0xdf4194872c8483 0x9e42738105024e 0x1a0437686ff0e76)) (q (w 0x59c0a98409082a 0x8fc122891503ce 0x13c410484d713ee 0x2a41a3825d04aa) (w 0x2042b88241067e 0x3fc066812100c2 0x2140c285270126 0x7c1f480a306ba))) (q (q (w 0x211c2728934830b 0x82c1a3829683cf 0xf6c0a981b705fa 0x4b4045808d04f2) (w 0x79c04182e5024a 0x5b409082550552 0x13c4005800f01fe 0x9141f484f30806)) (q (w 0x109c273408b82f6 0xd2c1aa835106f2 0x1a407183768483 0x8c0b6813b0482) (w 0xfa4125826f0242 0x199a120c17b048a 0xca6080824b8f42 0x22c2df824104aa)))))) (q (q (q (q (q (w 0x5ec06a80a307d2 0x7c0c28695042a 0x40407f824a8117 0xfa4045820904aa) (w 0x1a5410a80d5003e 0x2254446408b830a 0xdf41ca869f0d42 0x2164015833f06f2)) (q (w 0x3b408080ff0cce 0x39c12e8257048a 0xfa40bd82150116 0x1a5406a80a3003e) (w 0x1b4333408b830a 0x1442036c0d500d2 0x89400f83e90492 0x9060c2869501aa))) (q (q (w 0x269c07181870859 0x61c12240e386ee 0xadc19d842d115a 0xd441a9837907fa) (w 0xd2c146829106aa 0xfa4004807701c6 0x9440e80d681c7 0x100c071866700fa)) (q (w 0x44c093825b09e6 0x904112820107d2 0x354045891500da 0x61434a801f0146) (w 0x38e128851081af 0x1a5406a83e9044a 0x7c1f480d70f16 0x35e04581850d2a)))) (q (q (q (w 0x7c1f480e30f15 0x1a5406a808b044a 0x43c09740e3830a 0x9433381010086) (w 0xd441ab835306f2 0xd2c03680d507d2 0x61c27282448087 0x269c2798403085a)) (q (w 0x199c080807704b6 0x10c1bb837b004a 0x80412080d701c6 0x7c0458225122a) (w 0x1a5406a83e90146 0x943334043830a 0x2164112408b8092 0x1e2c080824d0cce))) (q (q (w 0xfa406a837b0116 0x9a409281f681af 0x2454105812102f6 0x2c00780ff03ea) (w 0x35e06a83e901ae 0x7d430085e50b7d 0xf6c17e40e38d2a 0xb94092812d011a)) (q (w 0xa5c0d781e70106 0x54c0d882450552 0x13cc20181a102a2 0x4840bd80e309e2) (w 0x7d448a83470be2 0xfa4005800f01fe 0x1a5402180d701aa 0x20e051801f030a))))) (q (q (q (q (w 0x2072046c5fb0975 0x3541f481210116 0x61434a804301ae 0x22e04180a3003e) (w 0x934333878f0449 0x35c041808b0202 0x28c34a80d50086 0x7e0c2801f07d2)) (q (w 0x1caa021c8c7060d 0x20e28286530796 0x17a2045c4c10c39 0x15fc4a740d789e2) (w 0x61620086c081c7 0x72a0d0c34312cd 0x12620d7c51104a6 0xa7c50041e785f6))) (q (q (w 0x82e0cd879e83ef 0x90614784151155 0xa341ef424b8826 0x20c40642538516) (w 0x141c0f385088107 0x26a40b481c883cf 0x8401381c884d3 0xf62172c98d0553)) (q (w 0xd7c1ea82f70f5e 0x13ac16588b085ef 0x22c427642fd89d2 0xbf426b835b051a) (w 0xd4e1488338868f 0x27dc0e480490345 0xd760c0817b0296 0xf561b487bb0601)))) (q (q (q (w 0x51614681450891 0xbde28382f70a15 0x225a1edc2d30765 0x1f6c20e43df87c2) (w 0x21ec00582b687c3 0x113c21644098696 0x129e2a7851a8893 0xa5a272c3b70a15)) (q (w 0x17243504527889a 0x1b7c1c586288a9f 0x1b1c1c586268ae3 0x204038833a8aff) (w 0x172e16484588b93 0x1ec06881650059 0x17c609d89ae805b 0x180639683851331))) (q (q (w 0x1a061c2838b0c65 0x1a0431f83870e69 0x1c341c6862e8d03 0x115425681c68ddb) (w 0x5744b1478d8592 0xa4419d478f829a 0x1e7e1fe833b851a 0x10041a1886d0b81)) (q (w 0x1a0437687188f43 0x1bb6103821e8d03 0x18ea3edc8c9083d 0x199a3f1c731070e) (w 0xddc11080750152 0x3541f4878b0c26 0x12602481c48c27 0x26421aac3550695))))))) (q (q (q (q (q (q (w 0x1240e4480d80f2 0x20763f5841e8093 0xd0c4a789470979 0x60c0bf81c8908f) (w 0x40407f866690b3 0xc42436c0d50f16 0x1a0a3c6c9b30f1a 0xb8c3b046838516)) (q (w 0x32c40342e38516 0x1ffe03a87fe900f 0x21ee090850f0bc9 0x222e07f81f313c9) (w 0x664090850f04b5 0x6ec12d48978202 0x22c614f8888915b 0xdac1b6829f0fed))) (q (q (w 0xdf427686809187 0x57c12089ca918f 0x40407f813a9193 0xa7c169880291ab) (w 0x1b0c401c6b70d6a 0x71c360818b0336 0x7cc1d6817902be 0x4ec1f583e902b2)) (q (w 0x1efc1f748e78d72 0xd443d284eb0b2a 0x2ac19f8349075e 0x1b02107c211041e) (w 0xb4c10788c91006 0xfa40ac83410d6a 0x1ae41f286bb07d6 0x1b0c0dd818b04b2)))) (q (q (q (w 0x201c287825d0336 0x239c12e819b0806 0x143c3c3813b100e 0x1fac211420f822a) (w 0x1cfc14f892d0802 0x18040b3846d0e76 0x104c20b87210dfe 0x5e42f58679075a)) (q (w 0x225c3ff825d0406 0x1e1c107800f0332 0xf941f483eb022a 0xed2107c1590a1e) (w 0xd46169840113f6 0xa5420a83a909cd 0x272c300c28f0832 0xeb412288db0376))) (q (q (w 0x1e1c051817b10f6 0x143c1f283e9041e 0x2632107c8d50242 0x200e12c825b0332) (w 0x232605e80c10cd5 0x26aa46dc4f11219 0xfa43c548e781aa 0x215e1f388568f17)) (q (w 0x242a464c0c31191 0x4c2f548eb89de 0x124e0a984928bd7 0x23ea480c19312d9) (w 0xa3c48448fb858e 0xc36163830c9213 0x26b2156c3e70559 0x143c43a490b8f16))))) (q (q (q (q (w 0x2036004880c921b 0xbf2498c1351389 0x103c3d642fd900a 0x251e1f585d48f5b) (w 0x2032206c40d0879 0x3c24243e787ce 0x12161f4886c887b 0x275a406c081128d)) (q (w 0x1db43c6486d83a6 0x251e0d884988f1b 0x5ba4b2c6d7139d 0x18441742ab8556) (w 0x25be2bd8950905f 0x205a4c0c8150d8d 0xc7c34d48178012 0x1c2418f861c9313))) (q (q (w 0x264614f8420931f 0xb82441c0cb1105 0xb4c322499985e2 0x26ae1de89cc9347) (w 0xcb642d832d0f65 0x26b614984171171 0x2a442949bb8826 0x26fe00f82210cce)) (q (w 0x100a4e2c4c10d21 0xa7c3a649c78326 0x59c17e49cd8e12 0x203417182b885fb) (w 0x51c269861885c7 0x13444c414787e6 0x11a62348402901b 0x116621688ed08b1)))) (q (q (q (w 0x186a44cc0cb0279 0x20641b641f783ee 0x4a40cc29f086e 0x10dc3ac48839106) (w 0xfa44df48ed8e9a 0x273e0b18962937f 0x1ab24ebc4f50a21 0x111c27449dd902a)) (q (w 0x26bc0b2813a93bf 0x24a61df892893c7 0x279606580d111dd 0x184630883210df5) (w 0xff2414c07f1051 0x81c11049eb8582 0x15ec4a749ef89d2 0x4c47749f18b2a))) (q (q (w 0x594068821c93eb 0x27e606888fe843b 0x23ca4f9c9f30865 0xb7428a48f38196) (w 0x23cc3ec49fb8012 0x23ce04089e313ca 0x7a24b7c96f0b29 0xa6444449fd9152)) (q (w 0x281e260871a9113 0x22c2504c2d308c9 0x7c11048b1863e 0x27560cd89d49417) (w 0xda3b5c76b09c1 0x26ac3d54037859a 0x283623384b09357 0x12da4ecc4f113b1)))))) (q (q (q (q (q (w 0x249c1104a0f8686 0x10043ed84fa924f 0x4c0a044fb88f2 0x1f6e209800d0022) (w 0x4ea508c1ef0bd5 0x2342f64a138026 0x28562608756811b 0x1ada0d3c1a70a81)) (q (w 0x100444e4a178afe 0x275627989d4913b 0x41c05680af00a9 0x209c42a40558212) (w 0x7bc12a4109909e 0x55c1f7482784d6 0x3ee07d825490ab 0x88250cc0290445))) (q (q (w 0x58601381611422 0x141a50dc7d70805 0x13cc2364a1d89e2 0xac61588a1c943f) (w 0x88a510c38b129d 0x135a011c0230042 0x3f441344d783de 0x174e2e9841e81fb)) (q (w 0x882511c1b30091 0x28960fa8255013e 0x13ee260843709f5 0x882468c34311a1) (w 0x58c5084a27819e 0x13b2514c2210446 0x1df2515c4e912be 0x8dc3ed4a2d81aa)))) (q (q (q (w 0x9b412c4a2f8466 0x3443114a3189e2 0x4c3114a338196 0x18dc00686370022) (w 0x8d40ae8222946b 0x28e60c78982946f 0x28ee009800d0279 0x894110820902f6)) (q (w 0x440068674947b 0xce251fc6ff0026 0x290625884b50922 0x20ca468c40111a1) (w 0x268c367483389de 0x268e36d86d90da2 0x290e37d82d30e39 0x15ac33f83bf0cf9))) (q (q (w 0x4c006867e948b 0x159a523c72d0022 0x1cec0088013001a 0x1ec60cb87b08e77) (w 0x278a524c1610445 0xb4c3a34a4b8196 0x29361828303053e 0x1ffc527c80713c5)) (q (w 0x294e038896894a3 0x1162432c15110c9 0x4da52ac42d10b2 0x64c51744a7894e) (w 0x29660ce81c694af 0x251252dc9a913e5 0x70411249458146 0x83a485c8e71216))))) (q (q (q (q (w 0x57c2244a5d8382 0x76c0eb86788893 0x29861db83e294bf 0x298e05b80ed0fb1) (w 0x2702532c0ed0241 0x1e043064a6783a6 0x61c298835c8f03 0x29a61de84fc86bb)) (q (w 0x2672416c4cf1059 0x6d4238499d886a 0x12544824a6b8356 0xb9224ac4b3096a) (w 0x59c3be821f0092 0x2416104850685cb 0x24121aec1db06b9 0x100425e4905841a))) (q (q (w 0xbde47482f694db 0x229a474c0bf0f31 0xfac28848a7830e 0x80c104821e94df) (w 0x230621a88c094e3 0x17ec26085870975 0x9640f586c90b2a 0x29ce1f786c70a1e)) (q (w 0x165c3e188150d91 0x29cc12f86c707de 0x29ce04183670f7e 0x165c3e188e51279) (w 0xd9c2a786ad07de 0x9e445648e58106 0x7bc472878714a2 0x46453982210446)))) (q (q (q (w 0x22b6287811b022a 0x2396135826f0759 0x223a456c1231159 0x2844009800d0022) (w 0x22b605188ac911f 0x96412e81ad04f1 0x96a539c50f127b 0x29de0db8a758362)) (q (w 0x13041a1808d1029 0x21ec110408d83d6 0x1c7435d808d14e6 0x46c08a81190106) (w 0x1cd4091865504ca 0xdba046c8ad0e6e 0x1db239ac27f0506 0xdf4348473780f2))) (q (q (w 0x22b627484ed097e 0x141628283cb0ca5 0x1a5436181590f05 0x1b042e0829f0842) (w 0x10d453386c5088e 0x181418f8265115a 0x1f7c3b185250146 0xc7c1f885950b36)) (q (w 0x4a435a86b90c0a 0x1414324811b07d6 0x1e4a456c123011a 0x1b2253cc1b70366) (w 0x39427548ad915a 0x29cc12c82210422 0x2842539c2390a1e 0x28de2878787146e)))))))) (q (q (q (q (q (q (q (w 0xffc23b886f0d51 0x12f427f82cf05a6 0x1e942fd87c3075e 0xc7c1f885950b2e) (w 0x1a6c34f86030686 0x4a42828a370ff6 0x7ac08d83eb0232 0x8e4402811514e6)) (q (w 0x46451b86ae8a0b 0x29cc11c88050236 0x48c4568505022a 0x1fc0e54505811a) (w 0x22b628286ba90df 0x4643508a3714e5 0x22b408d8123022a 0x23604685050e5a))) (q (q (w 0x141636084470d89 0x134c305831d0c31 0xf2c0ab893889a7 0x24e62278430915b) (w 0xea251bc35f09ad 0x13ac27483590596 0x29ee0ea81c694e7 0x234a26dc4db0c4d)) (q (w 0x8ac0a14a7d845a 0x7640ae81c894ff 0x57444f81c89503 0x28ee0088a3a9507) (w 0x2a1620c84171439 0x8ee268823b09d5 0xac2543c0b301d5 0x17aa544ca1d040e)))) (q (q (q (w 0x23e20efc1df03c2 0x29d20f0c50f04e2 0x125247cc50f04e2 0x24cc0d584cf05ee) (w 0x143c13888f904b6 0xac647c82b085ef 0x1256287815104e2 0x8e440280c71491)) (q (w 0xa344058a86818f 0xac42f549339482 0xac62878a8504b2 0xa4c14a83d90f69) (w 0x9c41584a498a1e 0x1aa42e086a68563 0x16543ef869f0d36 0xdf453ac4d3028e))) (q (q (w 0x4fc00e816b01d6 0x6541af80b305ee 0x78412d850b143a 0x2024287827111f2) (w 0x8840f782231492 0x7635086950146 0x15540cf82f50741 0xdf41d28a4114ea)) (q (w 0x5e40bf840509da 0x742df80c71452 0x88c52488090a1e 0x1a54051822103de) (w 0x52c158401d8d42 0xac61b3854e818f 0x1a7c34d892d0d4d 0xd7e2ca857b05ef))))) (q (q (q (q (w 0x5fc49982b1028e 0x16fc514817d02f2 0x7bc350801d018e 0x4a452482210446) (w 0x202409181150232 0xfac04680a30d2a 0xc741cc8912803b 0x1d5c1de8726811b)) (q (w 0x18741de860e818f 0xac62878a76828f 0xe662f58a3b04b9 0x741d2c3e90d39) (w 0x111c276401d8d2e 0x23e628789168c3b 0x245e0088a111461 0x143c13682710731))) (q (q (w 0x24ce10385ea8733 0x10b2520c4d709d5 0x1be253ac18702f6 0x145c2964a7787d6) (w 0x146429a80f28a5b 0x25fa04cc09901e7 0x143c54445198a1e 0x2a161ff84228a6b)) (q (w 0x28fa28cc7db0a31 0x1462543c64f04d6 0x14661f58a3b0022 0x9d613b827512c9) (w 0x4400680130ad1 0xa7c200882484ef 0x2a160ac8a84904b 0x22fa236c1b708d9)))) (q (q (q (w 0x6ac51d44918922 0x26b2545c1831513 0x142228cc5190fb6 0x4c4e449ad94e6) (w 0x9de3a082769393 0x1b7a4e4c7211391 0x8cc4784a73871a 0x29ce5398628951b)) (q (w 0x96a547c3870c71 0x55c3934a9181f2 0x1ca4329872b0cf6 0x281c27e41578dce) (w 0x23e2373c71b0e32 0xac4294a9381f2 0x273a1bdc22306f6 0x3450949cf829a))) (q (q (w 0x2243034a138022 0x2a5636f86d90dba 0x21f2247c48f0da1 0x1c521b8c02906e2) (w 0xe1c36747e38fc6 0xe1c328487d8c52 0x5ac4d74a978c3e 0x2a543144a998be2)) (q (w 0x239c071867c952b 0x48254dc0cb016e 0xbcc42f4a9d80ee 0xde0c4803690bf) (w 0x28ca0c4c0d51415 0x9cc13a4a0b8186 0x516147814484eb 0x27ba4bcc3eb12f1)))))) (q (q (q (q (q (w 0x1d444b49ef8466 0x243e147890e912f 0x15024dfc0d5137d 0x4d40d34541826a) (w 0x7b620781ec834f 0xd1a207c1ad1479 0xfac1714347900a 0x55e38f815685c7)) (q (w 0x1eaa163c2c7121d 0x243e2b5856f138a 0xd4a519c31f0605 0x34444c4353851a) (w 0x9fc4a886e49133 0x2a7e09f825c947b 0x28ea194c0d50651 0x110c3cc41b18362))) (q (q (w 0x3b41f687d1148a 0x10dc4a644438202 0x192c0d086d09543 0x2a961a186d09547) (w 0xc6110803106f5 0x1bec38e8a430c89 0x1624410845c8df7 0x290e200884688bb)) (q (w 0x1b3a553c1eb04a9 0xf2432545718ae2 0xc844de4aa98da2 0x1cd639a86e49557) (w 0x44009813b13e5 0x288434f4aad801a 0x2ac61de80e2955f 0x208a559c1f5027d)))) (q (q (q (w 0x27b40458a151062 0x138426088ec9047 0xc8c2cc876f0ac2 0x51c06387858f0a) (w 0x59c22c40c79046 0x181c55086d29047 0x1b4a418c6dd0db2 0x20c4476c6cf070a)) (q (w 0x1e00385529543 0x154e389838b0c71 0x1abc35089c50c8d 0x27ee03c89fa956b) (w 0x1dae36f876b0da5 0x278c0b280750909 0x62400f81f50446 0xc8c4594ab781aa))) (q (q (w 0x181c2608437071a 0x22ce36c86290da6 0x1e061c287810e25 0x289a476c8ed0dbd) (w 0xf2c42a4ab983ea 0x21560c78a3a8797 0x85402481c50d0a 0x22cc36e468583ea)) (q (w 0x12255dc6df0dc2 0x1ac52c4abd82ba 0x2afe116862294b3 0x18941f6822d071d) (w 0x4943fd8ab4871f 0x5b255ac3ed071e 0x1a0455a4ac182fa 0x9bc12a4ac387da))))) (q (q (q (q (w 0x1db40e581e90436 0x40403a81990ffe 0x404090812f158b 0x1a040638abf00ea) (w 0x1902063cac307da 0x2b1e116827b102a 0x2b1c26f894f140d 0x55c2bd87c30ac2)) (q (w 0xfbc2ca85970b32 0x48405b81250106 0x110a0abc3ed0d02 0x1a040ab844381f2) (w 0x2b0c063807107da 0x22c3c28a14818f 0x1f6403884d30ede 0x32c07f82270242))) (q (q (w 0xfb434080c7100e 0x49432540c79586 0x19b455d81578796 0x1b8436e86d50d96) (w 0x31e06383ed0d02 0x2adc312838d1569 0x33c43940c7818e 0x55c45940cf83ea)) (q (w 0x1b54365866d14e6 0x55e1f686e10dba 0x266c18781b50939 0x67416e8079038e) (w 0x31e0638156893b 0x199434c88ad0d55 0x180c32386af0d46 0x15aa0abc1290246)))) (q (q (q (w 0x155c3d583cb0246 0x201c3ea85630262 0xf2e0ab80a30186 0x1e1640387d50ad1) (w 0xf2c456c0a30186 0x1e020abc0c702ae 0x134c2f7878907ba 0x2cc3ad807706ae)) (q (w 0x3ac09481210246 0x15540f78ac10202 0x28c40482210446 0x2ce35580c306fa) (w 0x30c40387d50ccd 0x31c05181570166 0x202443889148167 0x32433340bf817e))) (q (q (w 0xf2e059869682af 0x2a84457837d0c25 0x4a430381d30ece 0x1b8436e86d90982) (w 0x29a21eec3ed0146 0xf2a175c3bd05d6 0x2ce05980c707ba 0x31e30381d31061)) (q (w 0xf2e0fa87771229 0x110a1eec0b7155d 0x1a741ee812101fe 0x15ec34d8073090a) (w 0x13842dd85e1063a 0x10dc312822d071e 0x2534301438f8d4e 0x10dc1c781290eb6))))))) (q (q (q (q (q (q (w 0x24fc323438f8d4e 0x48c3ad808d07bb 0x121433381290f9a 0x153c31280bf0192) (w 0x1a9c21b838f071a 0x9c448b40bf87da 0x38a1c7c4f104b6 0x86c0e545ef877e)) (q (w 0x1f54080807504ba 0x23ba333c4f10332 0x2afc2b380890b4a 0x1c409740898c46) (w 0x96409082730b4b 0x7d4065875b81fe 0x13c41f686670112 0x10dc0e9894c8113))) (q (q (w 0x1f540948567002a 0x22405180c3100e 0x201c3ea8798802b 0xe1434080a30186) (w 0x54044cab707da 0x123a00ac0b3017e 0x4f444c87d901ea 0x1dc40ac81cb00a2)) (q (w 0x1b344bc885b0532 0x16ec0388315063a 0x18a41168a950ed6 0x2fe36c843707da) (w 0xfb405f8129018d 0x22ba05fc0150d2e 0x184c094860703a6 0xdf453988ed0146)))) (q (q (q (w 0x5434b80bf07da 0x4bc0ec81c2802b 0x9741c782730436 0x66408080751006) (w 0x13c43a080cb0ad2 0x15a40fa875a817f 0x1aac45680bf0faa 0xfb400a86dd09e2)) (q (w 0x65448b40158166 0x7d409e40b3871e 0x23a205fc25b04b2 0x3e42b540c78192) (w 0x15a2064c10101fe 0x1b3a1c7c10101fe 0x199e1be838506ee 0x31e04f80c70c45))) (q (q (w 0x9720abc1570c45 0x9123adc19b03ea 0x17c4019814901b6 0x9cc05f403382ae) (w 0x1f844de415789e2 0x1d9e00a86ac8be3 0x2dc06186810bdd 0xfb455b87d50e32)) (q (w 0x2b123b5c767002a 0x1dac33087d5024a 0x543948767002a 0x18403881f68cc3) (w 0x1f6409086810e0e 0x201c06587190146 0x15bc0fbc3ed156e 0x1d9c00a874b0cc2))))) (q (q (q (q (w 0x1dae03a878a8ecf 0x1f6215bc2bf056d 0x1d9c36f47718196 0x198436f4767802a) (w 0x3fc2b74661802a 0x1b7c3b380150cc2 0xdb434e4015802a 0x1654188857b0532)) (q (w 0x1a0409783ef0666 0x1dc09080b70186 0xd7c1f7431187da 0xc441f6854f0d3a) (w 0xd7e061812e8623 0x19860cc87d514a6 0xfb433083dd0621 0x211c44a8aa68623))) (q (q (w 0x1aa434e840101c6 0x48c05b86810d4e 0x1dc28a812100a2 0xb4c4bd43dd87da) (w 0x1a7434d8603053e 0xfb4353854f0d52 0x43e1b1810e8a9f 0x9741de84f10d25)) (q (w 0x3f433c821b01c6 0x1cdc0eb80b70396 0xf743ff812100a2 0x48c34080770a2a) (w 0xd8e1f680150622 0x105420b8339095d 0x75c008828f0526 0x1d43ff80fd0eda)))) (q (q (q (w 0x4941b1854f0332 0x23841f680150622 0x3f40eb89c88673 0x66403a87ff0eda) (w 0x5418883390d3e 0x1dc15289a68623 0xc44007878b01aa 0x17e193805e8623)) (q (w 0x1dd219cc0511275 0x1ac4b4436382b2 0x155406583ca87bb 0x19861a18a6c8a9f) (w 0x243a2a7c3110a9d 0x201c3d5856b04ca 0x484038812f0146 0x1a4e1f680831536))) (q (q (w 0x2114045831f1499 0x1c456389ed140e 0x1f643ef87c300c2 0x2a6c2ca85970242) (w 0x184500408b87de 0x4840a38709139a 0x1eac06581250ee2 0x48c04583bd0e36)) (q (w 0x19d2045c0890d26 0x201c2b38799125a 0x15ec038812f0146 0x2a6c2ca81210fb2) (w 0x16920a3c3ed07de 0x32c40381210146 0x55c1f68147148a 0x2242a783110116)))))) (q (q (q (q (q (w 0x22e2a78ab70a9e 0x13cc3ad819b153d 0x22e188854f0116 0x1840388a010c1d) (w 0x1c2c37c8121053e 0x2adc04487710196 0xc4433e87230d3e 0x69c4d840898116)) (q (w 0x12bc13e86db08ee 0x103418a81cf106a 0x12fc2628435087e 0x137c27087890c0e) (w 0x16542f081250dc2 0xef411685291072 0xedc1dc848f0776 0x18a42c285810af6))) (q (q (w 0x2dc061836b1142 0x1b3c47681210686 0x19b436c876b00ea 0xfb434b86d50d96) (w 0x22e00a80890076 0x51e00780d51329 0x420abc2a510a5 0xd40eb80eb0462)) (q (w 0x11ba0d3c3dd038e 0xb7403c830f0956 0x76c55e4079833a 0xa9604486968463) (w 0xef4175827b13d9 0x268a13dc6e10982 0x32c09086cd00c2 0x1b3c1c2866f0ee2)))) (q (q (q (w 0xb76044808b054a 0x48436680610c89 0x11ac16787710196 0x1b6433784ef090e) (w 0xb741c2840504f6 0x1b3c04582a5002a 0x1dc44df42dd8112 0x22c15282dd0066)) (q (w 0x76c0ae81c48117 0x22404586d0854b 0x22e22080be8113 0x3aa05fc20712e5) (w 0x22c2162c2c1058a 0x22216ec607016e 0x26ac3cc42eb8202 0xc4607680ff0cfa))) (q (q (w 0xbac18880ff0065 0x9ec36842eb8112 0xc4617589d684f7 0x9ea1b5c0d502ad) (w 0x1e41b5427b85d6 0xe140a386ce80f3 0x1b3c03c82eb04f6 0x1014007827b070a)) (q (w 0x1e617580150622 0x31c33380a70065 0x9ec1c2838d0d9e 0x1e6175808900f2) (w 0x22408080330885 0x1e62063c08901fe 0x22408080338066 0x22407f80c7070a))))) (q (q (q (w 0xc4c3b18992818f 0xfbc42181590b2a 0x123c1ee81cb0802 0xfb434b86d90db6) (w 0x40c0268047009e 0x51e06380150112 0x2240a380f70cdd 0x69c0974147818e)) (q (w 0x1d841ee829506ae 0x13407b834b02ba 0x55c4ca804f008e 0x354019866711fe) (w 0xe14367837d07da 0x31c00a8089028e 0x51e55186ce8067 0x3a40d18969025d))) (q (w 0x21cc1bb84930102 0x2940078a2710a6 0x51c07a80a7013e 0x3b400a83ed01ea) (w 0x27c053866700f2 0x246406380890066 0x3380f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,74962256289212361784475745),(14,123160269013145),(15,1761465),(17,101167351849095),(22,891813343278465159),(23,3122240455364105195389349438561857214248787978),(24,4665503919204690606965307525726358),(25,74961887318280646809296993),(27,128103306305670),(28,900821640501395593),(33,27808651527896491276943374),(36,96768768655499),(42,3166841946425577600608726120151796729356886022),(44,85837127803408787347546131),(47,72845492303143909704466573),(54,968374534997680271),(55,792729752825897095),(65,138553498763357),(67,4612231004563861602352),(69,75564800543959785588080774),(70,4169432588352093806640),(76,25087645880359067341373446),(81,1515673),(89,76472970648196653763477643),(95,1139548159443640499),(100,102814740168732),(103,69521167570066619963170950),(107,16980304059),(108,963870386017198219),(113,3579082731499056455702),(115,1126002723596443818),(121,19948530528354027813552134),(125,6936818042713054355603),(126,6899906541816393212043),(132,37783101309053563100954672),(133,623989790068512244248981635227),(135,74054823978158554413744268),(152,80273610948643),(155,168228769128466),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,14905419600110310195234),(162,9298244509318174744777),(164,99515601338502),(171,69521425950597084236365958),(173,161630893957126),(176,68915671629080378624761991),(182,1035923583082487942),(183,8486322025257252274310),(194,126456051884131),(196,14429905074),(198,163830185680906),(208,3579078226250094059546),(215,8191196638075767971982),(216,1067478468093370536),(239,8892357563211104788625),(240,9335110969817562456218),(242,131953275027600),(243,76473782561672416254722220),(246,277331515939597768003812868140),(251,41210571027309292236885788218608115809),(252,102266662445202),(258,116560246309013),(261,8670987641421523443850),(263,6899870505321450553478),(270,828762948696924295),(279,297135834677144667480610062360),(280,1085468127255666827),(285,1139547609419391129),(286,1121523315305160857),(288,1040457423172321486),(289,3449203),(293,127008962691278),(297,138553297805468),(307,963865984279191577),(308,1040455770549117063),(314,139100905865373),(315,1080962878159519856),(324,14794739153262386675778),(338,1085468127255675049),(339,1121523315976560841),(340,96768768532615),(341,532376786146502467953674535046),(342,1026938926433427591),(344,1067475719784079514),(347,1035942827086372998),(354,7416487435122425118868),(355,138555176919241),(366,460559336876978131836009635919),(369,579425459516324614717687545990),(370,1040432681274704047),(372,1504253408134668358),(375,126941195970631135958482956),(378,1126029114627170474),(379,12618608887593003843671),(382,75264635363083714307678375),(390,9335137990867584409801),(404,67103315930837361144062098),(405,1026944424327389391),(406,72846267097939447437975686),(408,123708749971630),(410,32342381650910976496189482),(411,14564352146),(412,999913480378474635),(413,1080981022584717456),(414,594278926414552330732674613387),(416,6973711533054597242971),(419,76171514195260712118812839),(424,264950301604603215549651271706),(425,1008923428546789520),(426,16443400338),(430,9335137971074227364009),(431,1008906932315152528),(433,1914121657766395974),(440,119310837670039),(445,569519521387309359251695526038),(455,1080966725309087856),(456,1121521666105204940),(457,1026940026482163865),(460,76472970810329540158881946),(461,1040432131049119914),(463,9335178537559157080276),(464,1121521666105114777),(465,5111783782270053728780709109768348),(466,14966702166),(469,1117015867454570648),(470,100067639132328),(485,69520134534379144305860742),(487,4280086028447740739658),(490,26599578134329822517215302),(491,9335178537559157080281),(493,12765628834750780792858),(495,75264118786712700272099528),(496,4280113056093288677446),(497,1085491220020134095),(499,7933036814229268979851),(506,309519165923789313520106602544),(513,1917155),(514,1884387),(515,549710062648836114465542234251),(516,569519521424225368697598492872),(518,2454431560583041301546289728946210),(519,68915745411550324989280394),(532,15235342503),(542,9224214310052397531275),(546,13282196226605859799080),(548,1121523315976298665),(554,1080992019110232232),(555,127006076756103),(556,9150666051479267508390),(558,126035128903319905672847442),(564,16846184619),(566,9224430507024706805930),(578,968376736503939206),(582,6863013050369096958087),(583,123157785837661),(584,9335174030110903369933),(586,9335169516612718272666),(587,1135039063399416012),(588,1080994218401956012),(589,9298244509318241452204),(590,623994324020014200917109104779),(593,4169450606599229603919),(594,124806851911818),(595,30225064181457168097361938),(604,1666395640982986802),(609,1693419986251063352),(614,112443752373287389384835154),(617,1080977169931051089),(618,136355885252788),(619,9298262511619103187123),(621,136351656902713),(626,1139548160517439581),(636,9224430485583491883162),(637,37783396483988588098715686),(642,1121524412534620262),(649,14351864145614343323654),(650,69521425946094037854437510),(651,14499438098204019736582),(652,75566534700044945590681768),(653,14315123789751604543522),(654,14942159955973048975366),(655,15089733908562725388294),(656,9224430485583491711115),(657,37783396497491139636985912),(658,3481969),(659,9187528014429429596364),(660,3547457),(661,37782916774058281973399612),(662,9998432544218889142278),(663,3350799),(664,1139543212648366256),(665,3547417),(666,76473708738657975461699763),(667,12322906976431257542726),(668,3514653),(669,3547421),(670,14499591230488700059682),(671,14499591248083033849922),(672,3689583026114675408906),(673,8228094636420488282251),(675,7261357683376656222094747609677830),(676,3350823),(677,3219763),(680,14942313105852063088706),(681,8486466127797655748697),(682,95667310641286),(683,80273610948675),(688,3449209),(689,80273610948709),(690,2028466290842674116885172300431366),(691,1035908187906162790),(692,1080944184179867760),(693,702641815480746012),(694,15052993570294320398402),(695,1116972981198831736),(696,1117010367815549017),(699,3481935),(700,3514703),(701,3383639),(703,1116992773347287127),(705,3514711),(707,14966767699),(708,3416411),(711,3514715),(713,1053922586415644778),(718,3579064711052628934726),(719,100616992120970),(721,136351656681589),(722,1008902534268649615),(724,2941263),(725,3481959),(730,3383659),(731,3416427),(733,36574175471427284195803161),(735,98967724851368),(736,100949254004974105169363023),(738,76473265796096880548749403),(739,3088753),(740,8855378519866314449039),(741,1117024664621293736),(744,227064385798226),(745,4280113056093288415270),(746,70730351734178520023285898),(751,1562793056464879630),(754,1126002723596443802),(755,3449191),(756,2048215),(757,1026919683100868776),(759,3579078226250094059542),(760,13023865234634687766542),(765,3383667),(768,1121522216330772632),(776,8265069165717538734161),(777,7969961814929763066010),(782,1121528813870317752),(785,684627416971264024),(802,31133197558862717653696526),(816,13651072556336153288754),(817,824254950485901447),(821,100065357152390),(823,102264380407942),(824,31133197558862717653696538),(826,927821796849270862),(828,963869287847886934),(830,80273610948698),(831,1008886590141939808),(832,1117015867252736089),(833,76171219020329538498928782),(834,3793268689012395841456770915827846),(836,1657386792527724561),(838,1126003273486450845),(839,1126002723327918234),(840,4612208489316382900253),(883,114857251139413282717876284),(886,1103483076057931942),(893,554659401227627671875232653326),(904,2819502548305685706285523610517510),(922,188030850195478),(925,1035926881885814886),(941,75566534537902714285932691),(942,196819561537603),(943,125359158403281),(944,999912930287362190),(945,3383655),(946,9150621011627119288416),(948,1085494518957400233),(949,968374536943911051),(950,96218677321870),(951,4464634536726706651192),(953,1040428282691272873),(956,100617260703894),(957,60147454136610015368790030),(958,1040432681274695830),(959,68916963049800271264268430),(961,1058448728514674830),(962,4868328006777914903647383695966320),(963,9224214306203972616334),(965,118209782169742),(966,4726370957172189611122971573862534),(967,837770698043023529),(968,1139543212648366288),(969,1121528814205984944),(970,1044962122311065775),(971,1139547610493149365),(972,963850593868234838),(973,12214984782),(974,1134987380043858044),(975,594279229125681134249270952080),(976,35062796835976815147876431),(977,3514721),(978,3383643),(979,3579082731499056414794),(980,3121499),(982,2535581007851665260734022372622370),(983,1139536065151606984),(984,9335178530411660140717),(985,113813011087535),(986,139105000005852),(987,3449175),(988,3088727),(989,2810191),(990,1040432131183337622),(991,1117015867252981849),(992,2892119),(993,3416445),(994,1121530462063755417),(995,113811266068650),(996,2048225),(997,16980361403),(998,9597706318),(999,1053965465020031072),(1000,102814740168794),(1001,999895334879674507),(1002,999901933358727307),(1003,1062978718233223343),(1004,113811198787734),(1005,124806650757288),(1006,16779059407),(1007,3383631),(1008,2892111),(1009,8634085150470546735193),(1010,2842967),(1011,3394610785512998879258),(1012,9298280537558256320614),(1013,2941271),(1014,31435871735624143372337174),(1015,968367938263400582),(1016,1044962120432017583),(1017,1040432130981970062),(1018,3039567),(1019,126450683011155),(1020,842269348726947979),(1021,138550143320125),(1022,13208413754460270542886),(1023,102816149790859),(1024,932347939015483531),(1026,16711983288),(1027,102816686727315),(1028,842274297670213779),(1029,132505715417264),(1030,792729752087707787),(1031,1126029113016426669),(1032,8634076139426088599690),(1033,132506721845357),(1034,1711436585998450748),(1035,102265051635847),(1036,299615645461891783585207615510),(1037,1139539913509036205),(1038,1544791853705740326),(1039,139103993340111),(1040,3416435),(1041,74962256293718160435437736),(1042,32342566095828767451004966),(1043,6899906541816393212058),(1044,8191291231260732743815),(1045,8633913992245169733770),(1046,76473745672688417816322255),(1047,122056125636623),(1049,1139543212648317098),(1051,1139548157295632477),(1052,3481963),(1053,103915594293390),(1054,999913480378343563),(1055,56524034363530048621887623),(1056,132505110683753),(1057,70729761208660938741301345),(1058,1135020363916157006),(1059,3615971714397513334806),(1060,13892731023),(1061,96218408665137),(1062,131953073455153),(1063,14020088508102268911676),(1064,3023191),(1066,8412557569709665771688),(1067,1040449725315760270),(1068,128104850071694),(1069,114363102478511),(1070,1040450824424702118),(1071,128657693171867),(1072,129204361674891),(1073,1121521666642092236),(1074,136351858401432),(1075,463044889506038158310771900554),(1076,13872496542762007986201),(1077,13872514559909296537625),(1078,37783101309053011734274065),(1079,932341341542989959),(1080,1035929630799093894),(1081,8486326530506415587462),(1082,999917328065020050),(1083,8191322725120096723079),(1084,136905573728361),(1085,6899915549014574153870),(1086,963872585040011353),(1087,824256600088952967),(1088,123155705282656),(1089,8412544060559849750675),(1090,13356005721448725102666),(1091,1121528813870252208),(1092,7342241038884607229974),(1093,6936818044360979538062),(1094,3579082731499056414746),(1095,68915671624575129729958038),(1096,1585333595798208537),(1097,1035925232752582790),(1098,6973711528656550731867),(1099,846779546028130443),(1100,100616790794378),(1101,3579078221851175133210),(1102,13208413754460539248710),(1103,824256049930616982),(1105,8523413676186859257991),(1106,1121523315976634537),(1107,1040455771153162409),(1108,1121523315976364201),(1109,8560329705974331457736),(1114,7302553858654636807934968194465862),(1115,32342344757422828875292686),(1116,9224435015574619799756),(1117,14429831319),(1118,111225787599529900205940815),(1119,1121528814205984976),(1120,1612416770911297634),(1121,12618608822715979259926),(1122,12322888955985366491143),(1123,8560298174177856389209),(1124,10268893322),(1125,138550143033461),(1126,9224218816401273946282),(1127,309519165923766794971811274812),(1128,32342603061380007271784527),(1129,4612231004015984836637),(1130,102815545647238),(1131,16617195862012337906097615151594356742),(1132,569519521350406864456052703371),(1133,1139547609687875765),(1134,76473782548158868056817868),(1135,32644945196747556865630287),(1136,15772401851),(1137,75264524642109967228846280),(1138,851283146125410461),(1139,100615448510550),(1141,1139539913106481325),(1142,1117015867253014617),(1143,788210208669253766),(1144,1139547609419415733),(1145,932346290217803914),(1146,11678228576),(1147,12618036865563303231567),(1148,8228090130622240235674),(1149,122060220801225),(1150,9334903784443359903912),(1151,837770147146154130),(1152,1085496714558021774),(1153,136905573728345),(1154,1139548160517415093),(1155,8560329705974532849870),(1156,1135044011470029001),(1157,549700692366785325533924245590),(1158,1130521717258764434),(1160,127006881423459),(1161,1585329197751697487),(1162,842273746773524627),(1164,16980467934),(1165,1121523865061089449),(1166,1121523315305275561),(1167,9335174030111171870889),(1168,797232803033186448),(1169,15101239470),(1170,1013428677844304070),(1171,56524071293057438420385926),(1172,3579078226249221644314),(1173,1585329197751664719),(1174,12618036867212637823055),(1175,132506990280785),(1176,2435168399753973153798),(1177,1103507265045233832),(1178,1044962122311327951),(1179,9335174032309725266120),(1180,1121523314097201318),(1182,76171550850030591093735578),(1184,8670969628123867496587),(1185,9298244509318241714379),(1186,12282380441),(1187,1080994218401956011),(1188,203426093482034),(1189,114363102445710),(1190,4169432588351825117201),(1191,1540281106246066198),(1192,1540281106246066246),(1193,27808651550416138681237526),(1194,3394610784962370650134),(1195,1116988371072901145),(1196,264950301641537240492568870991),(1197,2974031),(1198,1121528813870399686),(1199,138554908549300),(1200,1121523863249158325),(1201,837770698043064486),(1202,102266662387880),(1203,3579078226249758515226),(1205,1058449279075868826),(1206,1085463729074946190),(1207,1589820702147141702),(1208,118209715036298),(1210,1139540462862303419),(1211,1085463728604979342),(1212,114363102445743),(1214,102816552280198),(1215,9224430507025847632010),(1216,14020642488790794600508),(1217,1126003273486385299),(1218,128658364219558),(1219,134702389682322),(1220,927837187260162065),(1221,1135011021960126620),(1222,98416425255046),(1223,9298086833846011830353),(1224,13208337187767973437478),(1227,76473782561663618685304988),(1228,114912791191690),(1229,1062978720112394410),(1230,136905573081177),(1231,108208048433037489554079782),(1232,8191291231262745936011),(1233,70730646913602293858951182),(1234,32342566145363964701524006),(1235,69521425950599287017750671),(1236,127008760782983),(1238,5132068675008150598438717417259160),(1239,101167352037514),(1241,1049465171377447046),(1242,616563056637872162360200904843),(1243,1035947225669755014),(1244,6899906536318566621334),(1245,137454725931214),(1246,12322888959833724805134),(1247,8486470661088258113670),(1248,13577312602188029493265),(1249,9224457533572756381866),(1250,4612231007314519752733),(1251,124806315221163),(1253,8412526042313250930856),(1254,9298194954321929101383),(1255,1040433780853498025),(1256,842269349062525062),(1257,1126003273486385291),(1258,1058449279075877039),(1260,9335169523759611076788),(1261,1126029664987168938),(1262,14020642484392748089404),(1263,1121530463808970936),(1264,999901931882307726),(1265,828762948495360138),(1266,824254949210833034),(1267,824250001677009043),(1268,1085463729074913426),(1269,8302034753246813823175),(1271,1121523862846480534),(1272,1589820702147141654),(1273,8523413693231168536710),(1274,564555066033151200969620537478),(1275,101716571013289),(1276,837770147146121351),(1277,71032878404550149321121931),(1278,616566683636709930837038432400),(1279,76473782304935348033396906),(1281,6862977020473640075402),(1282,32342344752912628822712334),(1284,13355924648408021327914),(1285,100615448510488),(1286,8892389116999019921579),(1287,1666395640378908759),(1288,8412557571359201657000),(1289,1026919682631073959),(1291,1117010367547113561),(1292,896317493198766215),(1293,1062974320186712239),(1294,1139544861982556347),(1295,1062978719843836074),(1296,12618117932005862875158),(1297,851276548451647627),(1298,6936818046012461760659),(1300,69823878640316744065187990),(1301,1135044010865787060),(1302,1040449723772100783),(1303,1121521114201645228),(1304,1139513522210095258),(1305,12322861933837510909966),(1306,810742502202212376),(1307,9298262516566905512115),(1308,9224218816400804126867),(1309,1026919682631098536),(1310,1540348726412509251),(1311,927840490828922958),(1312,623997043402050974995499638963),(1313,32342566113846465032241174),(1315,1008905284121591904),(1316,1139536614840328348),(1317,828762948495401098),(1318,827014676888993628745944915982),(1319,842274297670393994),(1320,842274297670402223),(1321,132502896590993),(1322,74962256293718159898493070),(1323,75264303263144142135746731),(1324,1058442681200550027),(1325,8523413693231168536719),(1326,6899870507521614725254),(1327,8892294512816187367510),(1328,1085491219751624797),(1329,113811197747223),(1330,122055858176027),(1331,1657386792259280913),(1333,1126029113016328365),(1335,2048207),(1336,103916131229862),(1338,127008761127081),(1339,14966014030),(1340,1121528813870096557),(1341,788225053955334286),(1342,4612231004015984615449),(1343,122105197386626057571155993),(1344,824254950418817166),(1345,824254950418858126),(1346,1612413472376414278),(1347,62266653421680964301078556),(1348,1026919682966642856),(1349,1049464069583937707),(1350,1139547609419407541),(1351,8486186877131357364311),(1352,1126003273486385309),(1353,1004405533523222685),(1355,7895909108658951888924),(1356,1040432681274458250),(1358,999912927065718923),(1362,12482961491),(1364,102265051390045),(1365,100949475365900790123339790),(1366,571997215260455925765106925736),(1368,4612122917624928198678),(1369,842273747645841542),(1371,118210050842799),(1372,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e602780470a29 0x1ab2044c30b05c1 0x2cc36f409f8066 0x1d0c07183bd0eb2) (w 0x2dc06186810462 0x27c3b587d30e32 0x1ca400a83ed0ade 0x7dc36f40c78066)) (q (w 0x31c04f80330e96 0x72c0c08854813f 0x2c43b40c78392 0x51e0cc825c81d3) (w 0x273a0d1c0771281 0x1d40e541a7914e 0x4260e9810883ef 0x1b1213dc265109d))) (q (q (w 0xa5635a860514ce 0x422175c19902dd 0x114c48d410984ca 0x22f414c89108617) (w 0x16d4292853708be 0xc742f685f50fbe 0xc46169884f08f2 0xc4e37c831d0e4d)) (q (w 0x4221a5c2d31109 0x19404c43578642 0xc0c1d783db007a 0xfc42ca87df0f4a) (w 0x1ba01ec2d3063e 0xcfc3bd406f82d2 0x24e204cc37706f2 0xbcc3eb436b82be)))) (q (q (q (w 0x169409042fb85f6 0xb4c2ef83ae871b 0x10fe422870687bb 0x223c50880e70441) (w 0x27dc11140e78a1e 0x72a073c0e702ba 0x7d410d813f0042 0x110e01086628883)) (q (w 0x97223cca230a85 0x143c08f8a510d0a 0x7140b2815d038e 0x12ae0158a188927) (w 0x137e1698a4d0e29 0x150e39189bd0e15 0xeba2a7c2d30d85 0x84074456f859e))) (q (q (w 0x169627889fe81d3 0x27f22efc20d047d 0x13aa234c1ab08d2 0x27ca331c2330dda) (w 0x75403781c5138e 0x12c50d89f280df 0x6d43f984430882 0xb9410f89630356)) (q (w 0x2612333c1670efa 0x115c0b582af11c2 0x12423487f2855f 0x7d407d446982ce) (w 0x1a161148a7e81f7 0x221a349c4f11285 0x1eb2376c8bf036a 0x3c41d9434f869e))))) (q (q (q (q (w 0x1d0e03a896c8e6f 0x148608084f30a41 0x2223acc00f1019 0x1f544f1408985e2) (w 0x1d9e05180c31012 0xfc23b8c3e511c1 0x17c0294775863e 0x7d409d405f861e)) (q (w 0xc3e111822102ca 0x21a207dc26f01f5 0x262c0e147778f72 0x288426087768ef7) (w 0x1e0647084028eef 0x7a227cc4f309f1 0x1db40084789825a 0xeba3d5c1990f0e))) (q (q (w 0x129a3d6c57d0b12 0x129e25e84b703fa 0x28ca3dcc2370441 0x1f5e18f83f10fc2) (w 0x1eee4de87bb1259 0x83a3f0c1670865 0x6bc090480382d2 0x203627889829013)) (q (w 0x1752418c11b0a21 0x175647081af0056 0x2ae1a480b50155 0x10a05ac165041d) (w 0x7f42a0483585a6 0xca411148458352 0x34e06980ff07d2 0xeba429c16b1145)))) (q (q (q (w 0x160c4a848558686 0x22161a183b490ef 0x27d2170c2f305c1 0x2404179c011001a) (w 0x2286095823e911f 0x228e2de858f07b5 0x253a453c3450769 0x56405b841f0fd6)) (q (w 0x80e1018a710442 0x1914338806114c9 0x22b61a1836e8c8b 0xd22457c0bb0ac9) (w 0x238c30a43498812 0x229448f84028813 0x22c62788a6e914b 0x1b42459c1010165))) (q (q (w 0x205c3ec48bd92aa 0x20b620c882c91c7 0x22e2474c00b13f1 0x10aa178c46b05e2) (w 0xb82235c8ab057e 0x29ac47581e1009e 0x216421642e18a1e 0x29ea45cc45914b6)) (q (w 0x137c18148eb8326 0x1fe03f85d489bf 0x25822eac44b0969 0x9415a49018412) (w 0x139c2ef84ec856b 0x243e1f2801c8bbf 0x79a488c8030395 0x10b20f3c15109a2)))))) (q (q (q (q (q (w 0xafc15a49178952 0x57c2ea81c9085e 0x200c0e442b58896 0x27643af88a4857f) (w 0x53424384f30a16 0x100c202844b0f22 0x277c4af861c885f 0x1aec3df89c4890f)) (q (w 0x1d7e32486c90d8e 0x9ae137826b1395 0xdfe1bf83830ad9 0x1e0c27c80271319) (w 0xe1c4f883f2804f 0x9f411580548707 0x523c8c3c904ca 0x563be822302ca))) (q (q (w 0x594278838f0115 0x9b41388276914b 0x882452c15d114a 0x1d0450882770412) (w 0x5941c7491b82ba 0xf241a18834923f 0x1843828727053e 0x124c09087d90e2e)) (q (w 0x101450f874f156e 0x6b4137865f123e 0x246c0a881b3036e 0x22943ab81670e92) (w 0x95410a8784835b 0x594045850f031e 0x7040904493835a 0x1d042498a1104aa)))) (q (q (q (w 0x594045850f02ba 0x6b60b2838f035a 0x6cc13b44938446 0x197e10481c513ee) (w 0x225c2498199035a 0x191616986448927 0x15a40f7807b018d 0x1d041118915044a)) (q (w 0x1fca0d6c493035a 0xe3c0a344939352 0x6b406580d10ad2 0x3443ff8568828f) (w 0x6043a7c1ad0196 0x1ac0f4478584ee 0x1ae0cc80490396 0x95241ac0cb0359))) (q (q (w 0x20d40a48199008e 0x8240d682170042 0x11e0a6806a8043 0x8402388990395) (w 0x860d682190f0a 0x31c32f811d04a9 0x6b410b82190e82 0x86010818f02a2)) (q (w 0x86c0e580750881 0x952023c1ad028e 0x110c0e5821b071e 0x28942b48075035a) (w 0x1ae0d684430042 0x1ccc3a781b30f11 0x87c0b3815d0066 0x143c221806b0492))))) (q (q (q (q (w 0x1d5401081ad008e 0xcc0cc88988067 0x292c0d64033835a 0x84417e40478042) (w 0x57412a80b3068e 0x840d687410436 0x1fcc004838f0066 0x72c023819900ea)) (q (w 0x86023819900ea 0xce4a883430f59 0x215c2568051038d 0x1d406a83e7126a) (w 0x1ae0ed8772808f 0x1bc20a3c0cb1229 0x6b6140828508be 0x66c0e381790f05))) (q (q (w 0x9261398a90838f 0x1a32044c04b0111 0x67c4e942fd84e6 0xe3e18a8888868f) (w 0x115414682cb1481 0x17aa165c1ef1456 0x7bc15281c503ae 0x28dc3cf84d6854b)) (q (w 0x11e4333839509d6 0xa940f785eb0596 0x86c0cc8217100a 0x11063e7872e8597) (w 0x110e38688470e39 0x11c22b4c29f1159 0x344559465f832e 0x1a3641684ae8ccf)))) (q (q (q (w 0x270a152c1990549 0x12e4392474189e6 0x28dc08784d68973 0xcce19982de821f) (w 0x1aa43538a430d3d 0x1d561be874f8d3a 0x1d523c2c05b025d 0x86c15280b703d6)) (q (w 0x199c0ca874101aa 0x201451584530bd6 0x85c0f78487080a 0x189413386a08eab) (w 0x9bc02e810e84cf 0x2441998052821f 0x4040ef806900b6 0x65400480c3006e))) (q (q (w 0xd7a02dc1ef0bd6 0xa44087805b1246 0x1d043aa84eb09ae 0x114c20285eb032a) (w 0xa940f78a2b090e 0x40410d8217100a 0x20cc3a7405b8cce 0x1a341b88431080a)) (q (w 0x35405b825b0a06 0x1d3a087c37d09e2 0x91c0cf842f0ed2 0xc2c274837d021e) (w 0x40402d88b308a6 0x7ac40282a501aa 0x199c10d8217016e 0x43e220844280b7))))))) (q (q (q (q (q (q (w 0x1d3a0efc0770ff1 0x86c33381df01aa 0x252a123c1eb016e 0x13b419589b300ee) (w 0x1a741c386a11246 0x91c1be86a50c4a 0x30c06a8009042e 0x91e10d866703be)) (q (w 0x85c275892309ad 0x77c03b83eb136a 0x10b420a88a91166 0x199c10d82470806) (w 0x1a74019869e854b 0x794092808304ce 0xb6c24b81b90617 0x1160ca82cf008a))) (q (q (w 0x24202ec05d0f09 0x2401b812f0616 0xde0808053059e 0x1054459826f0089) (w 0x1dc080805d00a6 0x14c1848037032a 0x17ac0ca82a500ba 0x22a414c84151166)) (q (w 0x77c1238433085a 0x16c10d81ef00ee 0x199c08080c301aa 0x99c3a740378806) (w 0x2405b840313e6 0x199c01b80c301aa 0x7da022c1eb0436 0x86c022805d8332)))) (q (q (q (w 0x214453340458cce 0x1c8c3808615129e 0x1074200861680ef 0x160429285ab14ce) (w 0x1c0a048c8c3053e 0x1dc04886f91486 0x12ec1a184b88123 0xf943e58a2a8373)) (q (w 0x13ac2fd894883ef 0x1dc533837d0b86 0x1d2438086150fee 0x60c45982ca80ef) (w 0x4b410d81990386 0x60e10b88050cce 0x60c3018a670d35 0x6e408b85d70a4a))) (q (q (w 0x7dc21a812d097e 0x7bc10b8037008a 0xdf404841b983d6 0x10d403b81b909d6) (w 0x11409681ef03ee 0x2dc10b805b006e 0x84355407783d6 0x244f9805b00ee)) (q (w 0x199c06a80370806 0x60c34e40778436 0x170c3ef830300c2 0x18341698a670642) (w 0x1c5438b86f70e16 0x4b40fb843500ee 0x85c0f78037008a 0x1a8201bc0d500b6))))) (q (q (q (q (w 0x180c19083830ee2 0x99c44a80e2808b 0x1a6a03bc69d0d42 0x1dc3ee812d008a) (w 0xd1c34e86250d3e 0xdc43086ab09e6 0x35402d821b016e 0x13aa01bc6670186)) (q (w 0xdcc2194045872a 0xd54275405b93e6 0x18443994091866e 0x66c50f418389a6) (w 0x7de19083048373 0x27cc00489a91405 0xaac06c424782ce 0x4ea06cc0290332))) (q (q (w 0x2040e488010552 0x3fc03f88ee854b 0xaae40187828553 0x191a165c8b10d2d) (w 0x1a5c07680f90342 0xb2e165869a8613 0x944112802b1021 0x15544248a6f09e6)) (q (w 0x1a5c08080ff0b3e 0x2122185c3eb0d2a 0xfac090807d0796 0x1aac27d86ac80fb) (w 0x95424d8a2b04be 0x86c0a6814b02fe 0x564449816d10e2 0x1a5c27986a90d5e)))) (q (q (q (w 0xcac1d143338d4e 0x248c19881270d5a 0x87c11380770eee 0x1a7c35786a504aa) (w 0x30c312869d016e 0x1454028833305b6 0x32c42483eb01aa 0x1a5c03e80d10b3e)) (q (w 0xdc4ab884680ef 0x189403b833383d6 0x2dc06a80c30d3a 0x1aa4353840100fa) (w 0x1de34b869f09e6 0x1894356822d0eed 0x2dc06180370d3a 0x4fc4248a9d0f16))) (q (q (w 0x1f61f5869703ea 0xcde09383bd0d41 0x234c2f1864708ba 0xd0c1c5822d10d2) (w 0x4ba1aac6af1196 0xfd21afc0ab1246 0x99c355884d0646 0x24840d883bd0f26)) (q (w 0xd7c09380fb0d42 0xd5435682330026 0x1a7c35786a50d2e 0x180c31281890d3a) (w 0x8942aa807302f6 0x1aa454e81210442 0xabc03e894509e6 0x1a5c34f83eb00ee)))))) (q (q (q (q (q (w 0xcac4d040738d5e 0xc8e35289230662 0xc8c35082671561 0x21241aa86ad054e) (w 0x1cc05b80cb0b3e 0x62434e89450c4a 0x1a7c03b82af00fa 0x1a5c27986a90806)) (q (w 0xc2c53786af07d6 0x1ce34a869b0596 0x223203bc7cb0d61 0xe1c1a180e314c6) (w 0x23ec023833c80fb 0xf9c0b787b3011e 0x19ac152819901b2 0xab44be87d9019a))) (q (q (w 0x1afc06d807d0d6e 0xfb447084030f36 0x1ae427886c9077a 0x1ad41f580730a22) (w 0x83c40440478d62 0x1f61f580c5055a 0x1f643ea807f12f9 0x20ec0f4407f87d6)) (q (w 0x261c30e82a784aa 0x664275816f0eda 0x232406080e5054a 0x1924132807d0ebe) (w 0x28c094812313c2 0x1afc1f680470c4e 0x144427886c90f36 0x1ad403f811107d6)))) (q (q (q (w 0x1b12023c0730d62 0x1f618a832f0212 0x255433580cd0d6d 0x20a4167829901b2) (w 0xf2403e885b12f2 0x4b409386050c92 0x2dc02386bb0256 0x13c436486b900fe)) (q (w 0xfac47085110d86 0x1cc35886b50f36 0x101c12989ea808f 0xfac03ec0d513ca) (w 0x26da03fc9790102 0x2941f181670312 0x40c40b86dd1056 0x17b413d82a90102))) (q (q (w 0x20f442f83b30f4a 0xfac03f87d901da 0x25e408284f70102 0x30622d885b059e) (w 0x1f440b289b910dd 0x1f406cc6d10fb2 0x13dc04083eb0182 0x1f4203ec979020a)) (q (w 0x1b443ec878302ca 0xfac39281a313ca 0x2d43c140c18102 0xae4146810a816b) (w 0x2940c487bd136e 0x1f6405a8103102e 0xfac0d182d913ca 0x25e408284f70102))))) (q (q (q (q (w 0x7443c840e590b6 0x14a429d805580aa 0xecc4778591002e 0x4ac07680ff0c76) (w 0x1bc403f87d50fb2 0x39436d873d0d16 0x41427b808107d6 0x30442d82cf04ca)) (q (w 0x279405a407f80fa 0x1fc30b86070346 0x1f604083eb00fa 0x27944fd819d0fe5) (w 0x1fe04083eb01aa 0xfac43081670939 0x1ef4052813c8183 0x2041f587f3055e))) (q (q (w 0x1ea41da40e58fb2 0x12fc1a182cf09fa 0x6241b286cf0a2a 0x205c05280a70136) (w 0x30407286d10206 0xfec1fc86d70656 0x1fc3ec80b501da 0xcbc27b808107d6)) (q (w 0x2940c482e28137 0x2044f287d911de 0x7a40c0821c814f 0x724415818f049a) (w 0x27943ec816510de 0x2943de40c18102 0x1f6406088ef014e 0x1b72060c08113ca)))) (q (q (q (w 0x42630386db0212 0x77c3b6821b054d 0x1f5415281010332 0x30400781090217) (w 0x1f418a832f0136 0x1cc04083eb008e 0x42a03ec265020a 0x26e007808107d6)) (q (w 0x11c039832f1552 0x26dc1f1809a8183 0xce406a87f30da2 0x24060897901b2) (w 0x1cc04083eb008e 0x279406c40c1876e 0x1cc04080470182 0x1f6082807d0792))) (q (q (w 0xcbc196868311b1 0x192c0cc809b0fe6 0x3544f2807f024e 0x13dc04083eb01a2) (w 0x306039804700fa 0x3fc2b58165035d 0x1f64093864b0faa 0x2041f5807d0182)) (q (w 0xaa203ec073008e 0x30604087d907d6 0x29a06cc12711c5 0x1b8407280d9103e) (w 0x5440fc40a78182 0xcbc15c81e90312 0x1ecc3b0876d0fe6 0x13c3ac804d107a)))))))) (q (q (q (q (q (q (q (w 0x29c004800f0faa 0x29e04083eb0fb2 0x1f740d3846908b1 0x207451040c182ce) (w 0x218c27640d9886e 0x86406c86df01cb 0x72c3c686d102b2 0x1454200805105b6)) (q (w 0xfac36e80c10db2 0x2044f280d1016e 0x1b3c06186290dae 0x1fc20186db01aa) (w 0xc3453088bc8183 0x25e420382cf0532 0x1b3c060832f10b6 0x35405b83eb0dc2))) (q (q (w 0x30604080a713ca 0xcbc02f86930fb9 0x26c0eb87f30f1a 0x49c08087ff0332) (w 0x3544f2807f0182 0x11c03e80a701a2 0x17e039808107d6 0x13c4515809f148d)) (q (w 0x864097825d01fa 0x1db43f9878d0436 0x6640ef809b03ae 0x17c1f581010ffe) (w 0x279406180d501a2 0x1f60398081008e 0x13a44db835b0efd 0x1e3410c809f09da)))) (q (q (q (w 0x13c02881cb0fe6 0x279406a80d107d6 0xe3c42d404f8102 0x1b3c43e804f0f66) (w 0x30c03e86d70da6 0x1cc02380b701aa 0x2403c404f80be 0x1f64051877d11e6)) (q (w 0x1234477407d87d6 0x1f409780f701ea 0x5203ec0810fb2 0xddc1c9839d064e) (w 0x16543d283b1067e 0x123c097831507e2 0x23cc07b883d0da2 0x1b5c369807d003e))) (q (q (w 0x561f587d901da 0x21bc051824d0439 0x3e4477812f02ca 0x1f6400a87d501fe) (w 0x2041f58047009e 0x1e200ac05f00e6 0x722026c04d0fe6 0x1fcc0b38339011e)) (q (w 0x1ccc3b287ec809f 0x1a0404f870d0e5e 0x25e414c89b709da 0x294c04781590432) (w 0x1443e381cb0f1a 0x134096804f0a2a 0x34406a80c313ca 0x13604083eb016e))))) (q (q (q (q (w 0x13e3ac808f1079 0x294494818910f9 0x4ec440864b0da2 0x1460768165041e) (w 0x40a02fc9e711dd 0x17c00581cb1372 0x2043ec82cf00a2 0x4a4096808f10b6)) (q (w 0x1343ec804f024a 0x62428a405f87d6 0x4ec02880a5059e 0x17c0e4816702ca) (w 0x4b40948125009e 0x20400a804d0fb2 0x56023807307d6 0x11c36680ff10cd))) (q (q (w 0x28fa026c01500e6 0x2a0c3c3830f10f6 0x1cc02681210a1e 0x13600a86cd008e) (w 0x208413e81d1094d 0x107c2d785a70a52 0xd0c38284b1086a 0x1be40d281b710da)) (q (w 0x10043278a3f0e12 0x97c135820909e2 0x6fc0e0825504ba 0x1bfc37e815902ba) (w 0x11c55b86f70ce6 0x1c0c11380710c16 0x54366807309f2 0x12c42e483fc809f)))) (q (q (q (w 0x146148828d07ae 0x1ef4380804f0449 0x7d40498073100e 0x11c00a86cd01fe) (w 0x54026807b0cea 0x11e4073404d80e6 0x1f343ea8199041e 0x11c039804d0012)) (q (w 0x13600a86cd0dfe 0x19d43e687f90d99 0x11c02680d10196 0x1c1a027c01500e6) (w 0x17e1be838b09d6 0x10d422e8901087d 0x17c4a782030afa 0x2a1c1a182110792))) (q (q (w 0x20ec20086f9147e 0x13e412a87090e06 0x57410d82190166 0x6643f98701009e) (w 0x19d431687cd0202 0x2dc06880cb0186 0x1b3455b86f7009a 0x1cc02380150dfe)) (q (w 0x11e01b8222802b 0xfba026c1510b49 0x77425a404f870a 0x11e023821e80bf) (w 0x922039c4170361 0x13c417e407989e2 0x1fe279834680fb 0x33a04dc8fd0d2d)))))) (q (q (q (q (q (w 0x13cc3ad40a58016 0x2ce0c88742814f 0x52060ca050029 0x2c1e540438086) (w 0x3663eb8014819f 0x5207ec5c50d2d 0x22dc00a41038f42 0x42e40c80148213)) (q (w 0x520b7c4ef11b9 0xfa419441a386a2 0x6be08087aa834f 0xe7a0d8c1db0569) (w 0x1094237405180a2 0x25b4025899b0962 0x75c0c981c50916 0x69e07f81a683bf))) (q (q (w 0xc420d7c075035d 0xf0c2a84203877a 0x137c2a1421d878e 0x1c9c55587228493) (w 0x1462129c70b0c1e 0x2244cd427b8a1e 0x2fe05f85ea8113 0x75c259899908e1)) (q (w 0x77e245819303be 0xbc42598a8b095d 0x1b7a152c2f50912 0xeba153c629045a) (w 0x5e444f42a98f4a 0x5be152816e82f3 0xc1a152c22d0b75 0x1b82156ca0912b6)))) (q (q (q (w 0x1ff2157c64b04ca 0x1ef215ac3050b52 0xffc20284bd03d6 0xb2e09286068573) (w 0x23da166c2cd01d5 0x115216cc92b0f82 0x91a16dc2c9095a 0x52c16d84e3145a)) (q (w 0x1b4408186d8848f 0xf7c081c6cf0db6 0x1ac412387950692 0x100c25f897503ca) (w 0x1354145808f062a 0xc940a8850d0522 0x142c277850f07fa 0x172a123c1b3036a))) (q (q (w 0x54c0a582c9126e 0xb6e17f80148593 0xff404782e38676 0x6cc0da850b0a1e) (w 0x135445080e485e3 0x54c0a5815105e2 0x143c1fe82470592 0x6cc0da850d0a16)) (q (w 0xa5c47d810281cb 0xb8c18a84bf02a6 0xb2407281e50f2a 0x100c2868975048e) (w 0x143c1fe808f09de 0x23e0d981b50a16 0x25d404781d70d2d 0x149a047c1b3036a))))) (q (q (q (q (w 0x23c1e883cd02a6 0x2704096861481cb 0x16342928749039a 0x5416988d1075e) (w 0x3943d78451086a 0xd0c0a9808f076e 0x4044f186a88207 0x2874406825b09c6)) (q (w 0x40c36186db09e2 0x40e0d981b50356 0x7ac2d388210971 0x287412b841d097e) (w 0x54368829f09e2 0x40c39287230802 0x6d407284350356 0x5642e941038366))) (q (q (w 0x138c12b804703d6 0x13c450e8401097e 0x1b3c38987150d6e 0xb0c0818925086a) (w 0x6ac0a980e50f5e 0x23c0d981b5079a 0x1ebc22689da81cb 0x6ac0a980e509de)) (q (w 0x1f22072c08f036a 0x39404784e70a02 0x3961698302811f 0x1eba081c29f1139) (w 0x1a220d5c3d30cb2 0xf943e541b38642 0x6c2968066836b 0x16543ef83030a6e)))) (q (q (q (w 0x226c1f880f101de 0x234430a401b85a6 0x91e25788bf086a 0xc5416389590811) (w 0x17b440a861b048e 0xebc29587a508ee 0x13dc17f84030686 0x91e30682d308b6)) (q (w 0x91c30c8343119d 0x181c3018ab70c1a 0x91e13283c90c0a 0x95e17382ed08bd) (w 0x5c60ba8171083d 0x5d63c982f9110d 0xb0e36d84010db1 0x11120c2c1850d85))) (q (q (w 0x15e407242c78b66 0x118c25a85bd062a 0xf3402884770932 0x62c0de81870522) (w 0x28c412e82450156 0x2194469874d09e2 0x4ac55b84d90aa6 0x89c0fa81270cb6)) (q (w 0xf940908061100e 0x29c3a3801505a6 0x1b6436086a701fe 0xf74497874880a3) (w 0x1d340db83c910da 0x6fc0e081b504aa 0x8dc11989150e76 0x541a180510e96))))))) (q (q (q (q (q (q (w 0x4b430a8ab70e26 0x89c0fa81270cb6 0xf940908061100e 0x1a9c07f80a70e8e) (w 0x159c39186d90d82 0x1b6435383e50faa 0x3960da86d880a3 0x1561e4826500a9)) (q (w 0x14ec02a80e50e99 0xb4c1da85910a52 0x1c8c3fb874701da 0x5c03d80b50242) (w 0x1854093865b00a2 0x1a1c3778739025a 0x2adc38983e5002a 0x1b64353812b0c72))) (q (q (w 0x99432d40518d82 0x283c38740e58e9a 0x6f6208840b0e3e 0x7f404bc097000d) (w 0x8940c38a108593 0x1232171c4150446 0x122c23842e78016 0x26a40b48a5485db)) (q (w 0xbd62f2893c85e3 0xbe606580d10ad5 0x1cba17ec12b0c3d 0x136c4694303951e) (w 0x111c363857f0617 0x5417f8649052a 0x29f43564295886a 0x2772186c6470c4a)))) (q (q (q (w 0x1aac3d284470bda 0xb4c1e488cf075e 0x13dc35486470ff6 0xa440484568623) (w 0x59c3f089f3004a 0xf2415485c2804b 0x1b0c324829505a6 0xd0c2018311004a)) (q (w 0xa561b3801505fe 0x2a22154c01f1459 0x124c42c83238402 0x296c13488530956) (w 0x1e54154841513e6 0x5417f81670fc2 0xb8c0cb897e864b 0xc44004802909e6))) (q (q (w 0xbfc219842d13e6 0x1a741a18697002a 0x1a041864327864a 0x22ac3558909028a) (w 0x1aa418888cf120e 0xf2434e834305fe 0xca627b87fb0c8e 0x14842aa80ff05e9)) (q (w 0x85419484f305eb 0x1a5c051832702d6 0xc9e00a84f7064a 0x2842195c59f124d) (w 0x148403f819f08da 0x1a940b1816b0656 0x12ac4f9432d89e6 0xcbe00a82ff0866))))) (q (q (q (q (w 0x251414682050589 0xca4455842b0186 0xc9c197832d0622 0x5417f869d0686) (w 0xc32102c3250d2e 0x1a841be8395072e 0x5416981090132 0xb161f486470792)) (q (w 0x180c162832d0d51 0x5ac242806100da 0x7c06a8ab90446 0x1b61928697040a) (w 0x2ae4111842910e9 0x81600f80d507d2 0x1764407858f0add 0x7ac19584bd00fe))) (q (q (w 0x88c1108a2902d6 0x85417a42c589e6 0x5ae34b84f302d6 0x1ab423b865f145d) (w 0xebc43584ff059e 0x17ec2c785e10bda 0x8940f584bd0bb2 0x89c051862502d6)) (q (w 0x1fec20983ff058a 0x100c27986470792 0x1a5c102869d0686 0x14820b5c4f700da) (w 0x30c2cf86250666 0x81434e816b016e 0x1b420183ff0d2e 0x1b7c52b81c482d7)))) (q (q (q (w 0x178413e886b039a 0xae42ed85fb0a52 0xabc36786290686 0x218425280a3044e) (w 0x502102c4f70806 0x8143c1891500f6 0xaa443089af094a 0x1b4201816b02ce)) (q (w 0x46c08c891080db 0x5ae279819b0a22 0xbfc35b82951155 0x514095811b0806) (w 0x1b1403081090d76 0xf24038860506ae 0x1a540b586c30c92 0x1b400a84f70d62))) (q (q (w 0xe5418586c6828b 0x4ac0a2809906fa 0x46c30281090d76 0x19241e4806100e2) (w 0x1a540b586c305a6 0x51600a806d0d62 0x1adc28287bf0065 0x161c1f483e5119e)) (q (w 0x10cc21688090532 0xf2420d81451006 0xb4c201864904ca 0x1ac434a816b0d86) (w 0x27ca0a2c01500da 0x72c01481990fde 0x136c04340298866 0xdc42ef40878d8e)))))) (q (q (q (q (q (w 0xe5435d42058856 0x109c28283750406 0x7340438091040a 0x334062866b0ffe) (w 0x9941e4841b003e 0x5a408c86c30c92 0x51408b802902be 0xbfc358816b0806)) (q (w 0xa60368695002a 0x1e944ae85ed1301 0x233c1d782990d8a 0xa435b834312a6) (w 0x100c1698145016e 0xf24132816b0d86 0x1b435886950c92 0xf43614029802a))) (q (q (w 0x1aec302816b077a 0x19a43598127024a 0x41400a86b10d2a 0x100c192406d8052) (w 0x1e0c03d813e810f 0x29e27c80a710c2 0x3160b380f9010e 0x3cc15080bb06dd)) (q (w 0x163c1d783b105aa 0xae404985d90b06 0x115c1a184a50282 0x26bc0518629064a) (w 0x1b2c367808710c2 0x59c15480c50cda 0x3ca066c105002a 0x223405c80bb05aa)))) (q (q (q (w 0x3ce1a180e30f4e 0xf9409fc6a104ce 0x5447083a507d2 0x189433286990d2e) (w 0x1a8413387a6828b 0xb4c34e8343024e 0x3643014203802a 0x49c09280610d42)) (q (w 0x1aa416982030f16 0x48c0828015028a 0x336066869701f2 0x41400a8127027d) (w 0x48c31286650d32 0x4fc00a40d98d3a 0x1a7431286650d32 0x1b40668028827f))) (q (q (w 0x51609386d2819b 0x3341de88f5018a 0xc8a014c02900da 0x1b64f1822502f2) (w 0x1b5c062c1cb0392 0x19bc068807b02ca 0x312066c0f501ee 0x1b5c337816501a2)) (q (w 0xef443e80f2818b 0x18a409083e50da6 0x1b3c06281230196 0x19b408280150f16) (w 0xfc2062c0cd0d96 0x541de831f0be2 0x26fc367814501eb 0x184038807b0c0e))))) (q (q (q (q (w 0x1b6400a82ff018a 0xb72062c6b10052 0x48c3e9812510fa 0x1b4c3b586cf002a) (w 0x1d8c54240f7824e 0xb3c430819d08ea 0xfbc2ce86db0b2a 0x181c43e831f007a)) (q (w 0x19b408281250246 0x143c367829f0d96 0x49c36983bd01ee 0x1ac406680c50ed6) (w 0x31601480150db2 0x9740e5821b041d 0x66403a80090a1e 0x1a0404f810e819b))) (q (q (w 0x7ac10d8037014e 0xa4c16f4037816e 0x72c3b680531426 0x148412a826f021a) (w 0x33409187d3006e 0x1d40cc8127104e 0x3e400a82ff0012 0x49c33f4037956e)) (q (w 0xd0c1698953077a 0x3444738593053e 0x14e00a80b70196 0x8cc0e080fb1425) (w 0x201c48a86810f72 0x1c3439686fb03ea 0x1ec030867f0e62 0x29e1c380f2813f)))) (q (q (q (w 0x3d42fe85ff0c12 0x1832079c3bd002a 0xef407987150212 0x4840308127013e) (w 0xbfc2798053024a 0x48c55b8105002a 0x31401b851101f2 0xef405340538052)) (q (w 0x4c42ab867f013f 0x32c0688a0b11ce 0x14bc03340f3802a 0xc7c01f801906fe) (w 0x10c0198335062e 0xb4c200895912aa 0xa7c2ab85630b26 0x912033c343002a))) (q (q (w 0x2a0c05180c70c02 0x2c0b2807b13c6 0x97207ac3e5156e 0x3de0fa891514ba) (w 0x1e6433f83bd00cd 0x101410580f501ee 0x143c47c83e501e6 0xbfc55b803700a6)) (q (w 0x3e40828029002a 0x46c3b64037818a 0x66c4b5851111ca 0xef401e86c309e6) (w 0x49c09286bb0c0a 0x41400a86690d66 0x1cba01ec0c501f2 0x1bbc3898015013e))))))))) (q (q (q (q (q (q (q (q (w 0x18e409380290d0e 0xf455b80370246 0xde0148105018a 0x1c4201ec3870f4d) (w 0x25542b3829b0542 0x14405b80cb01a2 0x13f4263803d0e5e 0x1e9429d85ed00b2)) (q (w 0x14ac1d7847b0b22 0x1d9c1e482d30c72 0x39432d87470fee 0x1c4c37787390d0e) (w 0x2adc01b8029002a 0xf6279850f09ee 0x14e021882f12a5 0x143c033c2d30686))) (q (q (w 0x5401e829f0792 0x1d4443c8420813f 0x20540ac8219097e 0x16ac3e181cb09fa) (w 0x16042be80750332 0x32c068836f0b26 0x31600a829f016e 0x7dc27f838903d9)) (q (w 0x14cc2bb87c3005e 0xdbc2c285810afa 0xc6c3dd40e5802a 0x39405d85650712) (w 0x2ac509834d034a 0x5740e082550412 0x164c04981f5122a 0x18403d8617044e)))) (q (q (q (w 0x1f54090812d061e 0x14c16882d5018a 0x1bc439e873f0686 0x5414f809f0d16) (w 0x13cc2878ab7006e 0x36c13283c9007a 0x5c40e8827c8127 0x90c1238059094e)) (q (w 0x294c294853b0b56 0x6a42c8858d0b16 0xebc29580210316 0x9941e488cf066a) (w 0x27e00a82d30802 0x2ae0e288c10961 0x8443738159133d 0x9543e18a710412))) (q (q (w 0x297c13e81ef0ab6 0x117c23b80ab039a 0x2adc20085ab1072 0x144c15189a48157) (w 0x71428d854102b2 0x7340e880f10992 0x17d413e83db09fa 0x994055855d0b1a)) (q (w 0x100433b86e50e1e 0xd5c01082d3007a 0x13dc55b87150792 0x242a05dc01509e6) (w 0x3962878199049e 0x2ec2ae81cf04f9 0xb4c132803d0156 0xf241ab802101ca))))) (q (q (q (q (w 0x13cc27b8ab70e2a 0x11f42a040ab802a 0x169c2db8a0908be 0x9544808435083e) (w 0x11c01d81ef02b2 0x294438c89e314be 0x8b4114822b100e 0xd5c01080ab044e)) (q (w 0x5416984010792 0x13cc38a809f068a 0x39401e870f0cee 0x18343b3862f156e) (w 0x18ea01dc50f156e 0x187a055c01500ce 0x22d2055c0ab0792 0x16c42db85e70696))) (q (q (w 0xc1c2a885730aea 0x191403083890716 0xf041e284010242 0xb4c14f834300a6) (w 0xd8c2c040bb802a 0x45c1b781990396 0x100405d80b705f2 0x197432b864d0686)) (q (w 0x5414f80ab0126 0x4ac01e84f3006e 0xec32840938a1e 0x2adc01b812d0126) (w 0x6c18e87168127 0xec072808514a6 0x1b9433b87150e1a 0x13cc55b80150ca2)))) (q (q (q (w 0xdc27b80930106 0xd0c062838c8077 0xf4279850f0ece 0xdc27b80930106) (w 0x143c13280670076 0xdc27b80930106 0x5401e803b053e 0x2ac033865c8157)) (q (w 0x24c041803b053e 0x143c01b84f7002a 0x21fa01dc03d09e6 0x19e08080c905f2) (w 0x24e112816511a9 0x239c055c29f12a9 0x2dc068859305a6 0x94403383c90126))) (q (q (w 0xf401d80ff0202 0xee01b801509e6 0x82c2c98343013d 0x239c50581310ac6) (w 0x5417f8567094a 0xf606880cb0052 0x22c12e821b0ef5 0x34403a81990202)) (q (w 0x19c01e82f880cf 0xf601d803709ee 0xb4c2ec858f075d 0x1e642c986610686) (w 0x19e0f581f50ace 0x24f412c8155081d 0x1014105806704ba 0x22e55b801505fe)))))) (q (q (q (q (q (w 0x50410580670125 0x5417f808b01fe 0x13dc55b80370052 0xee1e4803d0076) (w 0xf401d807b107d 0x3d40f7822480cf 0x59403d80670242 0x1f4a01dc03d0076)) (q (w 0x20a033c101019a 0x13dc02980bb05fa 0xd0c14f864d0cae 0xca045c01505a6) (w 0x20c32a80a3152e 0xb4c04583e5061e 0xbfc202820b0cba 0x2adc328829f00ce))) (q (q (w 0x20e00a865b09ee 0x12f401f84c9012d 0xc1c504836f096e 0x15dc41c87b70486) (w 0x10041da858d0b16 0x2d432e834305a6 0x3b4064801700f6 0x1934328829f0106)) (q (w 0x19c01d865b0c86 0xa400a8ab7007a 0xa7c35b403b806e 0x5640158423121a) (w 0x16342d585111012 0x82c361818507b6 0x1b0400a82ff080a 0xdc32483c90052)))) (q (q (q (w 0x4544be80ff01da 0x168a015c03b0226 0x1e9c46884bf133a 0x161c35b86bb079e) (w 0xa436083e907ca 0xf3a01ec01505a6 0x26419f83950b46 0x189c05d86b7134e)) (q (w 0x181406086bb0256 0xf4090806100e2 0x82c361818505a6 0x5417f802b080a) (w 0xa436086b30d7a 0xdc01d86490792 0x66410781ca8057 0xae015800900ea))) (q (q (w 0xf608b800905d5 0xb4c05589710d6d 0x45c01e80270d86 0xf2401580b70222) (w 0x5401d86c10c92 0x22f2013c0370052 0x2dc06a86cf053e 0x23b2015c6b1002a)) (q (w 0x2344019843513de 0x1f4c36783e5053e 0x1f2201dc2d30ed6 0x77442186d309ea) (w 0x2cc179803b0eb2 0xbfc00480750462 0x116c36b86b1002a 0x13fc18a88408077))))) (q (q (q (q (w 0x16ac2f685c10842 0xa7c2c687a50aee 0x26fc3678855002a 0xbfc415815902ca) (w 0x116c00a82d30db2 0xa7c1a18042807b 0x18403d89bf0d9e 0xbfc015803b007a)) (q (w 0xabc55486b10db2 0xb4c01b84f7004e 0x1b4a015c029002a 0x181c3d1812d1226) (w 0x1b7442783570bee 0x2aa432580150056 0xdc27b8027055e 0x50c078851c8057))) (q (q (w 0x10ec24180550452 0x6cc02c88c504fa 0x18a419081d31382 0x1b4c096812b0c0e) (w 0x1f7c29287a31226 0x17d42fb85290a76 0x19b400a85f90bda 0x50a01dc6cb0daa)) (q (w 0x10e421d856d0996 0x14a4342827c807b 0x147c01e8a670b9e 0xf60e980150a3a) (w 0x231401e82d50e6d 0x14e42bc858f00b2 0xa9a01ec0150642 0x9f44e0822710f2)))) (q (q (q (w 0x74c01e855f0b9a 0x4b409586070c52 0x1b2c36a866d002a 0x12fc27f84830902) (w 0x8ba01ec03b09fa 0x9f421b843b03fe 0x4bc0e989c101b6 0x1b5433680150c0e)) (q (w 0x10ec1a783ae8087 0x266c04682cf0872 0x278c52c819d039a 0xa9436f82331106) (w 0x2a044b2862903f6 0x10c03888eb0252 0x166c29487a50a4a 0x244c18e85a10b2a))) (q (q (w 0x11dc241803d0da6 0x5401d84ff09fa 0x19b435880290db2 0x2aa432586d70d96) (w 0x1b6c01b84f7055e 0xfba01dc0270056 0x21f401ec29f12de 0x6740b289bf0d9e)) (q (w 0x294c4bb81290da6 0x5417f8071025a 0x7c02240438db2 0x22640dd806c808b) (w 0x75c2378883033a 0xcc24484b3059e 0x13ac1be886307f6 0x22425940558f1e))))))) (q (q (q (q (q (q (w 0x223c0c981d70916 0x154119823712ca 0x1b7c02286cf053e 0x1b6400a84050982) (w 0x2aa436b86b10052 0x1b7401586db006e 0x11625f80270076 0x13a436784351321)) (q (w 0x15605180150f8a 0x56402a84c10dbd 0x28c25f86d90446 0xfc42ca87630186) (w 0x114369812f063e 0xa400a80430c0e 0x1b6c01b8aa90d62 0x9c01d86dd0056))) (q (q (w 0x10e09585708057 0x4a436987750c0d 0x205c15b40458256 0x3543098379096a) (w 0xdf421a83e5003e 0x137436981cd0d9e 0x224413e88690a46 0x5417f86df054e)) (q (w 0x13dc1578aa90d62 0x2a404840558c52 0x7c06a818906f6 0xeba036c01505fe) (w 0xe041c4836f115e 0x1b3c14f892d0686 0x1ac436c801500da 0x1a42036c6d50cda)))) (q (q (q (w 0xf9436786d3070e 0x16402a806d07d2 0x1e8c2b080450c52 0x14a429d857b0f4a) (w 0x17e42f685f70be6 0xec36e802b09fa 0x2aa43258029002a 0xdc27b8027055e)) (q (w 0x41c06e836e804f 0x16442c5853b0f6e 0xae1a187e70762 0xdec34e403781da) (w 0x5417f833f0686 0xa7403083048077 0x3b407785650242 0x131c01d83b1075e))) (q (q (w 0x1e943e188c509fa 0xfc42ca85970fbe 0x4a43508603063e 0x28c061890f0256) (w 0xa43538695002a 0x13dc3fd86650d46 0x11601386470792 0x9e4412807f0d51)) (q (w 0x15540ab814b0d3a 0x7ac0f7815902da 0x88411180cf0046 0x5417f81210076) (w 0x8e34b86a70d2a 0x67c27f847708e5 0x15f435487c309e6 0x14c1b782cf05a6))))) (q (q (q (q (w 0x167c34e829f0686 0x1a5400a80b71176 0x13dc3fd86970d4e 0x101401386470792) (w 0x2384354403b8052 0x8c00f869d0176 0x1a5c01486a70076 0x189427b86990d46)) (q (w 0xf2011c027008a 0xfa41f286a104ce 0x1a9c00a8023074a 0x191c02283c90052) (w 0xa7c0154023804e 0x7c069402b802a 0x4042aa802b0d3a 0x189401180ed01fe))) (q (q (w 0x191c3fd83c9008a 0xa4353869509ee 0x1e2a011c0270d2e 0x354052815701d2) (w 0x5417f869d074a 0xcda015c6970d2a 0xd9c06c8023004e 0x1a5c01180f90056)) (q (w 0x1a2a011c029004e 0x9e09a81391412 0xa6116838b0215 0x4ba01dc3b71145) (w 0x13cc466403d92ee 0x1ac2258a0c808b 0x6ec21640558362 0x143c4b5825b0806)))) (q (q (q (w 0x1bb4223846a80b3 0x1560ed805480d7 0x1df2036c2010f79 0x8c31840838186) (w 0x20c40e440898c82 0x23608a85e48117 0x1ca2048c18f0099 0xdbc1a186310716)) (q (w 0x1064499409786da 0x27e01186e08133 0x2960ec81d505e5 0x59c0c9811b0395) (w 0x5f409480348153 0x28404e800b01d6 0x2741664035842a 0x2a3427681f9006a))) (q (q (w 0x280c00940358472 0x88c48a82370466 0x1b22007c0cb001e 0x1d4a009c6b90046) (w 0x4a04ec7250046 0x2adc050c5e909e2 0x2ce0cd86b08157 0x12a419a80590309)) (q (w 0x261c05f8a1d076e 0x46c12c81c91116 0x1f2c1368119022a 0x5435882d309e2) (w 0x5340a880b30d86 0x1adc1a1818b0d7e 0x7240ed83ac80b3 0x46c0c780ab00b2)))))) (q (q (q (q (q (w 0x269202cc6b10f96 0x200c0c286c1053e 0x1b0c169805902b2 0x66c35b81190236) (w 0x5435880ab0f96 0x8c34f40598316 0x2ee27880b38d5e 0x13a04fc09f0da1)) (q (w 0x13e1df838512de 0x1ac2060c31d0b39 0x153c1d740c581ae 0x1ae41ec834305f6) (w 0x1a541db86b1002a 0x16543d280c50d6e 0xd641fb86bb07de 0x1e9a062c37d076e))) (q (q (w 0x1aec0e383bf0a9e 0x45408d878705e6 0x1ae41a1807707ca 0xdf435f86b70d2a) (w 0x28435884f1002a 0x1ac432480c511b6 0xaac36140c58026 0x1e9c14f82d30d82)) (q (w 0x46c35d804f077e 0xd0c03b83e50232 0x1ac41be80130d72 0x1a5435b86c7002a) (w 0x192435880c50142 0x24604883ac80ef 0x722062c12700ed 0x3260af81d900e2)))) (q (q (q (w 0x229a003c1fd000d 0xb0442e40cd81de 0x48c05083aa81a7 0x28603b86b1018a) (w 0x25ac02c894709c9 0x1a5407c8079014e 0xe441d086b70c4e 0x1ac427882730142)) (q (w 0x1acc33480150026 0x1aec03b81050d7e 0xea2050c6b9018a 0x1dc35881230156) (w 0x284148828b018a 0x216417940778d2a 0x100c01e88b88143 0xfac1f482ab1006))) (q (q (w 0xf608c811b07ca 0x296a053c0a30c51 0x3160e481c5138e 0x100a06bc1671396) (w 0x60453a87730336 0x236287808c81b3 0x3763de824d0fe5 0xbb2072c0d90c49)) (q (w 0x100c03f81971332 0x143c376806b14f2 0x2752035c3eb07d2 0x1894043827105c2) (w 0x39411f8a350112 0xfac05380a3011a 0x6bc51c89e2811b 0x54431b86250c4e))))) (q (q (q (q (w 0x234287808904e2 0x23c42278a34814f 0x3a61be88c701cb 0x1892072c0e509d9) (w 0x28d41d480d302be 0x3944d684d1099e 0x260c54c40d38a1e 0x100c233807f008a)) (q (w 0x276426a828d1156 0x1161f583e90a1e 0x1f407689670c3d 0x81c02240eb84b2) (w 0x2dc5148626808b 0x18f2071c63701c6 0x11421a844b0946 0x38c1db8509017e))) (q (q (w 0x1a04075853508ee 0x18dc319850f01a6 0x29c31786310686 0x2341f5862d0112) (w 0x130a022c3e907ca 0x28a42b088d709b6 0x2dc04a85990542 0x22341f787a7009e)) (q (w 0x18dc340863f0bde 0x18bc1a186350c42 0x1742027c633077e 0x13a44838595097e) (w 0x3a4072844f07de 0x187c51a83bf009e 0x224022827304da 0x18c43178343014e)))) (q (q (q (w 0xfac1f486330c5a 0x23c2022c08d07ca 0xdac1d6801300ee 0x16542bd89510532) (w 0x236c009404f87de 0x13341ff84331426 0xa6c1b582890bba 0x254451e81bd0532)) (q (w 0xd0c26c857b0bf6 0xee41de83b70d6e 0x17c3ab40898776 0x17e18a898f0fd2) (w 0x12443ed80c90305 0xfa427683a1120e 0x20141f2801d07d6 0x113c13b4095862a))) (q (q (w 0x17c46d8095088e 0x2242ca892b07e6 0x106c02783b7077a 0x7404186b707d6) (w 0x13e40283e907ca 0x13c0c7804d0025 0x1aec1f2801d0106 0x1ae41f2801d0106)) (q (w 0x1361f2801d0106 0x8f400984d10121 0x20c026837d09d6 0x13600a83e5003a) (w 0x13e02a84030361 0x54404c81151461 0x84c1b0899680ab 0x143c28483e500fa)))))))) (q (q (q (q (q (w 0x40421e405f84da 0x74041801280fb 0x245c134408987ca 0x17c0f9814902d2) (w 0x2241368055143a 0x13c287808300fa 0xfa41f583e5003a 0x5a44f440558806)) (q (w 0x25b2005c00b001a 0x27cc509818f0236 0x100c12080550016 0xfac1f2801d009e) (w 0x5a43c1400b87d2 0x1a3c08f80ff11de 0x2c0ef819b04f6 0x1f41f583e9009e))) (q (q (w 0x143c1f2801d0106 0x363c184028017 0x13e03d82f102d2 0xf9400e811b0f05) (w 0x284c08d878680ab 0x3fc347805502be 0x26ec0cd820b0282 0xf9400e83eb0a1e)) (q (w 0x2f408d820e80ab 0x15420188b90276 0xfac026800b009e 0x74041807d07d2) (w 0x234022850f07ca 0x7404186b08017 0x36c005808d07ca 0x27cc0ce84028017)))) (q (q (q (w 0x5d414b401d91de 0x2c0974045874e 0x31451d404d87ca 0x99c0b3839b0cc6) (w 0x13e1258681123a 0x89202ac24b01ad 0xe6c02482011132 0x1b7202fc16705ca)) (q (w 0x17c4e5809f06ba 0xe6c04380c50336 0xfac125816705ca 0x36402a407d87d2) (w 0x1b3c549869d05ca 0x20e02683eb07d2 0xfac1f4805f00a9 0x1544c4860280ab))) (q (q (w 0x17e1f583150baa 0x9cc11688370edd 0x2cc34f86ad027e 0x1f4044c6970c4a) (w 0x41400583e90a1e 0x17e24f805f07ca 0xa641a1830514ed 0x226403087f10572)) (q (w 0x72402a88b9030e 0x59c172839b0092 0x17ec04483eb07d2 0x60c1f985950fbe) (w 0xfac1f4850f00be 0x17e1f281050016 0x17c35081670115 0x3f202fc3e50a1e))))) (q (q (q (w 0x4fc03c8a8d00e6 0x2cc34f86a10d2e 0x13c02f891d00aa 0x2c1f583e90106) (w 0x136026810507ca 0x1ac408d8119057d 0x13434a804d009f 0xc544438182809b)) (q (w 0x1ce03b804c80bf 0x202c44383530089 0xb9411b8054808b 0x58c0f08a1280ab) (w 0x241c3cb84310806 0xc244a68299086a 0x1a7c30186ab12a2 0x15442686970166))) (q (w 0x15ec039824b008a 0x17c1be83f30b2a 0x2c1f4804d0756 0x15434e83eb07ca) (w 0xfa4026800b0756 0x15435083e500e6 0xfa402683ab00e6 0x22c3e50016))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,35363515423647906922577926),(5,15503974553),(6,1022419931495710862),(7,75264044810563227898503310),(8,1026919682631073931),(9,2064566),(10,78),(13,17780392065163277254860618160043958288),(14,4685766519046486851475478257188998),(15,1761465),(16,1080966727188471920),(17,1024091),(18,69823805010982930402959535),(19,1630431714076123171),(20,4464621029226291863574),(21,126455515398230),(22,891813343278465159),(23,3122240455364105195389349438561857214248787978),(24,4665503919204690606965307525726358),(25,3394610785512998912070),(26,5132066189152294008878099034480790),(27,383789220830018294759400120345),(28,900821640501395593),(29,13393331551860762992666),(30,74961924216274595630776472),(33,1117016417008828505),(34,127008559726736),(35,1121499123901980838),(36,96768768655499),(39,1040454121684336815),(40,126458937917542),(41,549691924481374790241344897094),(44,9335137968874532986971),(45,69823805015482129299202182),(46,102816082608267),(51,842273747377504395),(53,9187564043226112811181),(54,8523229028602338467990),(55,69823362217046124644319377),(63,129205234262155),(67,128658364096687),(71,9335174021313803460781),(73,6899906540167461298326),(75,12618689922693643943958),(77,1139514621990125736),(78,16913350762),(79,2064570),(80,8597209658031483486350),(81,1515673),(82,8412526042863006523534),(84,8671010168765240697005),(85,14429937839),(89,2064558),(90,8670811988390866763918),(93,16845856942),(96,4169401058206027432006),(99,68915671633582329186009230),(100,127005338443921),(102,1558295503815548947),(103,8486344547653704138899),(110,69822365989283351690920078),(115,564568062428483459448483168406),(122,552177781555665661646884388999),(126,9335115446473114493019),(129,108203325476540737525571663),(133,36574175471422336863240214),(152,80273610948643),(155,168228769128466),(158,94018043199622),(159,67707741888592685692575772),(160,124804368777350),(163,102816619479187),(171,69521425950597084236365958),(173,161630893957126),(176,68915671629080378624761991),(181,129208119943343),(182,1035923583082487942),(183,626473226634517448222305796276),(188,100617193595030),(196,14429905074),(198,163830185680906),(208,3579078226250094059546),(209,32342566113843165356408858),(211,968376736504144027),(213,1139534415615557660),(214,199027308986435),(218,16980385979),(220,1062978719843836079),(222,24832032869),(227,1058448728514699406),(240,9335110969817562456218),(242,131953275027600),(243,76473782584190414391574709),(251,12322933991431280402446),(261,8670987641421523443850),(263,6899870505321450553478),(270,122407429003680743806222365),(280,1085468127255666827),(285,1139547609419391129),(289,3449203),(292,100953940049993599566864398),(293,127008962691278),(297,827016490278277024780626026510),(299,1630361895557537869),(307,1008923975953350745),(309,68915745429563624255717533),(314,139100905865373),(339,136351925338169),(341,8671010148973494321294),(342,264948790447315183715521740814),(344,1067475719784079514),(346,299615645461855750389538013198),(348,13651613032277540520018),(353,128658297012323),(355,15053083657681976754216),(356,35363515423647907258122246),(357,12483534864),(364,34155954870290006558785615),(365,207),(368,76473229064755917941514413),(369,8597025012095827361942),(371,837770147750133895),(372,1504253408134668358),(375,126941195970631135958482956),(377,8412526041763293757582),(379,12618608887593003843671),(385,8486511163792654278743),(388,6420165048925587963991),(391,6899911046515867697290),(393,1080977166776877137),(416,6973711533054597242971),(430,9335137971074227364009),(449,3579078225699868450838),(454,67708037041003667857277078),(460,76472970810329540158881946),(466,14966702166),(470,100067639132328),(490,26599578134329822517215302),(496,4280113056093288677446),(513,1917155),(514,1884387),(518,2454431560583041301546289728946210),(548,1121523315976298665),(583,123157785837661),(586,9335169516612718272666),(594,124806851911818),(609,1693419986251063352),(636,1058448728716075162),(651,14499438098204019736582),(656,129205167079563),(664,1139543212648366256),(665,3547417),(670,14499591230488700059682),(671,14499591248083033849922),(675,7261357683376656222094747609677830),(676,3350823),(677,3219763),(682,95667310641286),(688,3449209),(690,2028466290842674116885172300431366),(691,1035908187906162790),(692,12618036867212570648598),(696,1117010367815549017),(699,3481935),(700,3514703),(701,3383639),(705,3514711),(708,3416411),(713,1053922586415644778),(718,3579064711052628934726),(719,100616992120970),(725,3481959),(730,3383659),(735,98967724851368),(739,3088753),(754,1126002723596443802),(757,1026919683100868776),(785,684627416971264024),(802,549690716109011543218411200591),(816,13651072556336153288754),(823,102264380407942),(824,31133197558862717653696538),(826,927821796849270862),(828,963869287847886934),(830,80273610948698),(839,1126002723327918234),(922,188030850195478),(925,1035926881885814886),(942,196819561537603),(945,3383655),(947,999901933895803033),(952,15772426427),(956,100617260703894),(960,15235530939),(961,1058448728514674830),(963,9224214306203972616334),(967,837770698043023529),(970,1044962122311065775),(972,963850593868234838),(974,1134987380043858044),(984,9335178530411660140717),(986,139105000005852),(987,3449175),(990,1040432131183337622),(991,1117015867252981849),(997,16980361403),(1000,102814740168794),(1007,3383631),(1009,8634085150470546735193),(1010,2842967),(1011,3394610785512998879258),(1013,2941271),(1018,3039567),(1025,8523238031402606968974),(1027,102816686727315),(1028,8191196638075767931022),(1033,132506721845357),(1037,1139539913509036205),(1040,3416435),(1041,74962256293718160435437736),(1042,32342566095828767451004966),(1049,1139543212648317098),(1052,3481963),(1053,103915594293390),(1058,35365102064323975211974666),(1061,96218408665137),(1072,129204361674891),(1077,13872514559909296537625),(1081,8486326530506415587462),(1083,1932094273827299398),(1085,6899915549014574153870),(1086,963872585040011353),(1090,1558295504688332826),(1100,100616790794378),(1113,9335079424828693086347),(1116,614090803558139187331616596134),(1121,12618608822715979259926),(1135,32644945196747556865630287),(1136,15772401851),(1139,100615448510550),(1140,102266863665287),(1142,1117015867253014617),(1151,837770147146154130),(1153,136905573728345),(1154,1139548160517415093),(1159,14966702233),(1162,842273746773524627),(1164,16980467934),(1172,3579078226249221644314),(1174,12618036867212637823055),(1176,2435168399753973153798),(1186,12282380441),(1202,102266662387880),(1210,1139540462862303419),(1211,1085463728604979342),(1233,70730646913602293858951182),(1234,32342566145363964701524006),(1239,101167352037514),(1254,9298194954321929101383),(1255,1040433780853498025),(1256,842269349062525062),(1265,828762948495360138),(1266,824254949210833034),(1273,8523413693231168536710),(1275,101716571013289),(1284,13355924648408021327914),(1289,1026919682631073959),(1291,1117010367547113561),(1300,69823878640316744065187990),(1303,1121521114201645228),(1316,1139536614840328348),(1319,842274297670393994),(1321,132502896590993),(1322,74962256293718159898493070),(1331,1657386792259280913),(1338,127008761127081),(1350,1139547609419407541),(1356,1040432681274458250),(1362,12482961491),(1366,571997215260455925765106925736),(1369,842273747645841542),(1371,118210050842799),(1372,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872408 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x66c17088e701cd 0x8c043871b10c2 0x1c2c367869d02ce 0xfa41f5824b0d6e) (w 0x129402d404d808a 0x17aa02ac3eb01a2 0x1543de82010152 0x59c43089af0302)) (q (w 0xfa41f5824b010e 0x1ac24a4055808a 0xe0c05b817903c6 0x1a7c3018309063e) (w 0x1a5c31286a10166 0xfa402a81e504ce 0x5402283e50016 0x11240f4404d809a))) (q (q (w 0x1e1c20180591172 0x4640b588030396 0x4c35c811b022a 0x11402686950d62) (w 0x1161f583e90a1e 0x7741cc81e70079 0xaac08a8125014a 0x143c3588013009e)) (q (w 0x2c1f483eb0496 0x46402280c900e2 0x28bc556403d8d2a 0x13612582370466) (w 0x1344f180090039 0xfac037824b001e 0xf40b381cb07d2 0x1b200ec04500e2)))) (q (q (q (w 0x100c0ce89af13ca 0x72c179801d1046 0x1c4064806f12ee 0xfa41f5824b02ce) (w 0x4fa00ec03d008a 0x3f4354831d0036 0x1ac15881e10d56 0x5434b8045010a)) (q (w 0xc2433286990166 0xfa413383a50d3e 0xf94005801d0d42 0x58c459859e8037) (w 0x6c02680471452 0x1a5c1f483eb0496 0x6e00e80b3007a 0x12f414c88770bb1))) (q (q (w 0x1de41ff843103d6 0x16fc0b18a75030e 0x125408c8a290bca 0x1a7c1a183090036) (w 0xe9434b86a10166 0x2c01e801d04ce 0xfa41f583e50496 0x6e3e5800b8a1e)) (q (w 0x7652a808113e5 0x22142c982d30ce9 0xf607680ff0fa2 0xb6c005878113e5) (w 0x59c009404580f6 0x4a022c01b008a 0x34012404d8036 0xb6c022804d02ce))))) (q (q (q (q (w 0x3600d80b30016 0x8c3a287cb0dad 0x292413a85068037 0x8c3a284f10036) (w 0x105c20c814f0e42 0xdc029401b8dae 0x6ac28383b704be 0xb4c3a284f10f6a)) (q (w 0x18dc39080230686 0xa7c00d83e50ece 0x6e439d86790e7e 0x16fc36b8795156e) (w 0xa3c2098015075a 0x53c20b84150832 0x4400dc15302aa 0xde00d81608023))) (q (q (w 0x31a022c01b1451 0x6c179404d8036 0x15600d88b2809f 0x284a02dc01b04d5) (w 0x6c0b7405f8036 0x3e00d800e80d7 0x11a00dc01b0141 0x1b60a88233006e)) (q (w 0x30c037c067061d 0x1b2c1c3862b0146 0x1bc2039c6b30d32 0x294c0c5819b08ca) (w 0x160437986091072 0xf541b480c1063e 0x1a6455b86e500e6 0xa0413f80150d96)))) (q (q (q (w 0x1ba43598283050a 0x4da03bc12b00e7 0x56c26285450a96 0x1d7425b84bd02e6) (w 0x15f42d588210846 0x18ac1c583690b02 0x1b2c55b86e500ee 0x4142827f0dde)) (q (w 0x1a643598283000a 0x1dc436540058dea 0x1acc34c8073010e 0x56a002c00500ef) (w 0x9fc211875d02e6 0xb1a000c001050a 0x6b40b985490942 0x20e418084230002))) (q (q (w 0x12dc2eb85770b56 0xa14140827f07c2 0x2112000c2870506 0x6b423284bd02e6) (w 0x20e441084230eba 0x9fc2c0857d0b56 0xc37582850502 0x482001c6f10506)) (q (w 0xc1c0f580610126 0x16b42eb8579097a 0x139c21a841d0b56 0x1cd41b480b706fa) (w 0x238400084bf0006 0x2adc1f286ef0dca 0xa14140827f00ee 0x136434c80730506)))))) (q (q (q (q (q (w 0x1b8c00286cb0d66 0x8436e400185b6 0x1e1c347804e8007 0x1aaa002c19b038e) (w 0x246404340038006 0x24c2010c6970d62 0x237c50480cd0352 0x268c032806305a6)) (q (w 0x192c30386db0586 0xf94093812d1232 0x160441c809f06ce 0x54496857d0b12) (w 0x123a031c0010db2 0xfcc1f7831f0596 0x15ec2ca80630da6 0x18e36c8015125a))) (q (q (w 0x10dc27085c714cd 0x19600a86df054e 0x55a031c0630da1 0xfa4173803103e2) (w 0xbfc06a8189003e 0xc634b86b1002a 0x70a021c04311d9 0x32c08b866f0322)) (q (w 0xc1a039c6970d62 0x7ac03086610fea 0x1cc47f8225001e 0x1ac414f869711d2) (w 0x1532007c01505a6 0x1040c68053043a 0x5640d189a501da 0x192c3148389001e)))) (q (q (q (w 0xf94093812b011e 0xd0c1be829f0daa 0x400a82d3034a 0x30c01a8222801f) (w 0x1b4c43e89450472 0x206c36d82c3001e 0x1b4404f8a8d12ca 0x1b3c031837d0086)) (q (w 0x1a5c35884050062 0x8404f400f8db2 0x1ac2007c00f0016 0x1b3a010c697010e) (w 0x26bc018c01f154a 0x3c0ae802110c2 0x1e3a010c6b10d2e 0x1a5c358800f046e))) (q (q (w 0x15c40858002806b 0x35411882a70d9e 0x88c4d780b70186 0x1a5c358800f02ba) (w 0xc436c80418dbe 0x7da010c021006a 0xae414c85d70aee 0x19436c801d0862)) (q (w 0x1ec03888990c0e 0x27dc0e4804900c2 0x7c0c081870ae2 0x57400a8237046a) (w 0x1ac40018697001e 0x1ac44e7800e803b 0x1b6401a80408063 0x8400e80318062))))) (q (q (q (q (w 0xc41ae809e803b 0x3e0078697003a 0x3a00ec0550165 0x52c00e4021801a) (w 0x2ac55c80451532 0x76007802101aa 0x2ac11181a70055 0x74007836701aa)) (q (w 0x13a415a86ac8043 0x180c23883210a06 0x5403080690096 0x3c03f819f09e2) (w 0x1a8413382d88057 0xac09083e5121e 0x1aa40cf88330006 0xa7c34f8343104a))) (q (q (w 0x5435380210d3a 0x7ac0078101080a 0x2cc004801d10e6 0x160c2b4869e8057) (w 0x1aa420084230b5a 0xac05b821b0a42 0x3c004816d02fe 0x1a9c010869d053e)) (q (w 0xae0ac8015003a 0xd0c41287b10d51 0x7ac059869f09e2 0x167c2aa8221006e) (w 0x3c00a81590056 0x101435380210d3a 0x67c419402b803a 0x1aa4330869e8063)))) (q (q (q (w 0x178443586af0062 0xdb42be857b1042 0xa4116838b0006 0x2dc06181eb0c4a) (w 0x88c4d7821f0d5a 0x3c202802b008e 0x1a9c010869d053e 0x2822014c015003a)) (q (w 0xae2c0869f1072 0x3c01480cb019d 0x3c0378029803a 0x108c3f585688063) (w 0x3c5278028806b 0x1d342008034806f 0xbfc011871b139a 0x240c04b4035802a))) (q (q (w 0x108c2d6858306da 0x1c8c3858401053e 0x20ec0278211006a 0x1d402a8255013a) (w 0x5427c80370332 0x2dc010801d001e 0xa40ae81590186 0x278a00ec0310436)) (q (w 0xa4403801d0202 0x17401b401d801e 0x76014800f003a 0x1e0c2b487e50079) (w 0x34410c811d0fa2 0x7400a82ff016e 0x1a010c00f0202 0x12dc00c803f0172))))))) (q (q (q (q (q (q (w 0xc1c504836f0cc2 0x15dc41c87b70486 0xb4c200858d0b16 0x188c2c9803d0686) (w 0x40417f87d10262 0x5414f800f01fe 0xfc16440078002 0x28243308307096e)) (q (w 0x5414f82d30802 0x1f8a00cc0010686 0x7c007809d036a 0x62014c01d0146) (w 0x162c2bb88390486 0x68c44281330b1a 0xd0c00a829f05a6 0xacc01c802c8033))) (q (q (w 0x159439882bb025a 0x1f9c33881a10786 0x18ec32e80290172 0x7c00c873d0d16) (w 0x5c14f80f901da 0x106c202820b000e 0x5417f800f0202 0x1cc200cc01d0146)) (q (w 0xbc1df8617025a 0xb5431d865d0052 0xec40de82d105a6 0x16244108027076a) (w 0x16042be85331072 0xd0c00c85690b0a 0x3e4076801f044e 0x40420d84050416)))) (q (q (q (w 0x28c00a82ff001e 0xbba00cc001003a 0xb5c174825708fe 0x145c29f853d00ae) (w 0x2b415e815b0a8a 0x10740bb80af0162 0x20e407080df0846 0x1edc29985770b56)) (q (w 0x106c46185850b02 0x42008015053e 0x1c741f28808804f 0x18c40b2807b070e) (w 0xa6007801d0146 0xb60b2807b1095 0x9f413281b50e55 0x3c00e8227005a))) (q (q (w 0xb5c3b18546805f 0x1c741f9859d0b2a 0x19ec00b8015005e 0xbe00087250802) (w 0xc7c18989770c1d 0x1032018c01505fe 0x16e42b084e10986 0x62c394847708c2)) (q (w 0x72c278806d120a 0x994131872b009a 0xb418c827d04c2 0xc438e812d0c1e) (w 0x741138015005e 0x19ec007816500f6 0xb600087250802 0xb5c183803f08c9))))) (q (q (q (q (w 0x5cc0ad85450a2e 0x1d8c2da8423083a 0x2e401685590fbe 0x1c942008029004e) (w 0x19ec38f86530c62 0x82c00380170032 0x28c11382ff080a 0x3c07c8101003a)) (q (w 0x8400a829f0836 0x6d435040018002 0x5e00780078342 0x7c00781b504cd) (w 0x5c00cc01d0146 0x4059869f0c8e 0x600780f901da 0x1a7c3238019000d))) (q (q (w 0x3c07c80ed0166 0xb4c494872e800f 0x1d1c391865b00a2 0x34403d80b501ba) (w 0x3c07c80ed002a 0x159c0058024802f 0x7c00a82ff0282 0x3c07f8101003a)) (q (w 0x37402883028043 0x84068807b002e 0x74051800f000e 0xec50440018002) (w 0x9b4106818b0a12 0x13c400a804d0396 0x1c543898401001e 0x8c05a80dd0e36)))) (q (q (q (w 0x239c385807b02ca 0x3fc000869d0f32 0x7c00780ed0202 0x21ec07a4001803a) (w 0x24068807b0242 0x1e000801d001e 0x83c004c9150f31 0x1a74003800f00ce)) (q (w 0x72a00bc01d003e 0x5c065821913a2 0x7c34e8007001e 0x1c0044017803a) (w 0x1a7400b807511ce 0x2600e800f003e 0x1c2c27880230e35 0x1d4559800104ba))) (q (q (w 0x1a74003800f002e 0x22010c01d003e 0x1a7400b80210382 0xab2004c01d003e) (w 0x4f200bc01505a6 0x3c0cc8007028e 0x8e011867c8043 0x3c00e801f0019)) (q (w 0x17843b18102804b 0x89c00a843709c2 0x9e004838b003a 0xbfc17b84010055) (w 0xa63538009002a 0x62c004838b004a 0x1aa400e80a30c4a 0xae010800f033e)))))) (q (q (q (q (q (w 0x1ab411b82330021 0x7400781950056 0x1ac35440118042 0x101416c80290006) (w 0xd0c35082670d4e 0x1a7c28783e50016 0x167c090887b0166 0x3c00a82ff0022)) (q (w 0x400e80a3003e 0x46010818b0012 0xc2f0843709c1 0x2cc17b85310af6) (w 0x74113801505fe 0x1ab4014c6a70012 0x16fc11b8181030e 0xae007801d032e))) (q (q (w 0x1aa420080170d3d 0x8400880610316 0x4600a8009053e 0x16fc1c582370d59) (w 0x1a9c00881970056 0x28c3128009001e 0x179200bc021003a 0x1a9c00b801109e6)) (q (w 0x740078021004a 0xe2c01440118002 0xb8c11b81810d5a 0x2405186250b7e) (w 0x13cc12e82170bca 0x7400780010022 0x8613880b2802f 0x44279825b002e)))) (q (q (q (w 0x191200bc001001e 0x54059869f0032 0x96a00cc6a90012 0x4007850f0042) (w 0x204c46f40198032 0xe2c01380030d3e 0xb8c11b81810d5a 0x8940f780190b7e)) (q (w 0x3c0088009002a 0x1a9c00e80a30c4a 0x972001c0170d52 0xa00bc00f0176) (w 0x7c00b8217001a 0x3c00e80010022 0x85c0338ab28007 0x3c008801d04ba))) (q (q (w 0x5e00180070002 0x1d40a380230f39 0x1c00b84f10396 0xe00780110006) (w 0xb4c18a84b304a5 0x16b42bc83070492 0x14414f84010846 0x27402f838d036e)) (q (w 0x143c278820900b6 0x7040df825d04aa 0x83c27c806100e2 0x7c00a800702ce) (w 0x5ec0ac80090146 0x740018219042a 0x962003c001001e 0x400784f10136))))) (q (q (q (w 0x74001821502f6 0x600380b3000e 0x400787cb0025 0x285c09587be8007) (w 0x3c00086950156 0x181402c8a52800f 0x3042ce86c5063e 0x2ac35b86c1053e)) (q (w 0xb4c1f286bb000e 0x45408d80050d86 0x4c27886950006 0x435c8015001e) (w 0x434a80ab001a 0xd044ba4007801e 0xa7c0198477076e 0x1b0c36082d311be))) (q (q (w 0x45435d80050016 0x1adc00a83e50236 0x13c435c86950156 0x144400780010026) (w 0x3c000801309e2 0x8ec00d84ec800b 0x1e1c1c386270146 0xf9408d81150d76)) (q (w 0x1c002837d0006 0x2ac35b801309e2 0x780010d2a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1316 82),(R u57 Z2499 57),Z3899⟩,⟨(R u79 Z346 79),(R u34 (R u1 Z1666 1) 34),Z2767,Z4002⟩,⟨(R u79 Z658 79),(R (R Z1979 u47 47) u55 55),Z3209,Z4108⟩,⟨(R u82 Z1007 82),Z2227,Z3721,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3920⟩,⟨(R u65 Z446 65),Z1764,Z2871,(R Z4025 u23 23)⟩,⟨(R (R u79 Z776 79) u95 95),Z2021,Z3328,(R Z4126 u109 109)⟩,⟨Z1072,Z2265,Z3764,Z1072⟩⟩,⟨⟨(R u1 Z211 1),(R Z1443 u96 96),Z2664,Z3939⟩,⟨(R u79 Z543 79),(R u98 Z1827 98),(R u57 Z2966 57),(R Z4044 u27 27)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u57 Z2074 57),Z3495,Z4146⟩,⟨Z1167,Z2335,Z3823,Z1167⟩⟩,⟨⟨Z300,(R u32 Z1512 32),(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨(R Z590 u16 16),(R (R Z1900 u97 97) u109 109),(R (R Z3096 u59 59) u64 64),(R Z4064 u29 29)⟩,⟨Z951,(R u98 Z2161 98),Z3619,Z951⟩,⟨Z1227,(R u127 Z2414 127),Z3858,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),Z2541,Z3904⟩,⟨(R Z378 u16 16),(R u34 (R Z1729 u2 2) 34),Z2782,Z4006⟩,⟨(R Z695 u16 16),Z1985,(R Z3226 u128 128),Z4113⟩,⟨(R u82 Z1012 82),Z2232,Z3735,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1406 32),Z2636,(R Z3924 u29 29)⟩,⟨(R u65 Z452 65),Z1780,Z2898,(R Z4029 u23 23)⟩,⟨(R u80 (R u79 Z808 79) 80),Z2041,Z3339,(R Z4131 u109 109)⟩,⟨(R u18 Z1083 18),Z2271,Z3787,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1480,Z2679,(R Z3944 u27 27)⟩,⟨Z548,(R u98 Z1837 98),(R u57 Z2972 57),(R Z4049 u27 27)⟩,⟨(R u82 Z903 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3506,Z4154⟩,⟨(R (R Z1180 u95 95) u119 119),Z2339,Z3829,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),Z1520,Z2744,(R Z3983 u27 27)⟩,⟨(R u80 Z610 80),(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),Z4085⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z3637,Z962⟩,⟨(R Z1234 u96 96),(R u127 (R u79 Z2427 79) 127),Z3866,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z402,(R u98 Z1739 98),Z2793,Z4014⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2009 u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4117⟩,⟨Z1052,Z2252,Z3741,Z1052⟩⟩,⟨⟨Z158,Z1423,(R (R Z2645 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨Z472,Z1792,(R (R Z2907 u119 119) u128 128),(R (R Z4034 u27 27) u29 29)⟩,⟨Z830,Z2046,Z3399,Z4136⟩,⟨(R u82 Z1109 82),(R (R Z2299 u47 47) u61 61),Z3799,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1492,Z2690,Z3950⟩,⟨(R u79 Z555 79),Z1854,Z3004,(R (R Z4055 u29 29) u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3555,Z4160⟩,⟨(R u32 Z1199 32),Z2369,Z3833,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1535,(R Z2750 u119 119),Z3991⟩,⟨Z627,(R u98 Z1932 98),(R u127 Z3154 127),Z4093⟩,⟨(R u18 Z972 18),Z2205,Z3680,(R u18 Z972 18)⟩,⟨Z1264,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3875,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1375,(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨(R u1 Z424 1),Z1746,Z2802,(R Z4020 u23 23)⟩,⟨(R u80 (R u79 Z757 79) 80),Z2015,Z3321,Z4122⟩,⟨Z1063,Z2257,Z3760,Z1063⟩⟩,⟨⟨(R Z193 u66 66),Z1430,Z2653,Z3934⟩,⟨Z516,(R Z1796 u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4040 u27 27) u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2059,Z3456,Z4141⟩,⟨Z1126,Z2330,Z3805,Z1126⟩⟩,⟨⟨Z261,(R Z1496 u95 95),Z2699,Z3954⟩,⟨Z562,Z1881,Z3071,(R Z4059 u29 29)⟩,⟨Z917,(R u98 Z2154 98),Z3614,Z4167⟩,⟨Z1214,(R Z2377 u109 109),Z3840,Z1214⟩⟩,⟨⟨Z342,(R Z1552 u96 96),Z2755,Z3996⟩,⟨(R u79 Z647 79),(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),(R Z4104 u109 109)⟩,⟨(R u82 Z997 82),(R Z2221 u123 123),Z3686,(R u82 Z997 82)⟩,⟨(R Z1286 u121 121),(R u80 Z2476 80),Z3879,(R Z1286 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u82 Z1319 82),Z2511,(R Z3900 u23 23)⟩,⟨Z349,(R u34 (R u1 Z1668 1) 34),Z2768,Z4003⟩,⟨(R Z669 u109 109),(R (R Z1982 u47 47) u55 55),Z3221,Z4109⟩,⟨(R u82 Z1009 82),Z2228,Z3722,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨(R u65 Z447 65),Z1765,(R (R Z2880 u55 55) u64 64),(R Z4026 u23 23)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2031,Z3333,(R Z4127 u109 109)⟩,⟨Z1074,Z2266,Z3774,Z1074⟩⟩,⟨⟨(R u65 Z221 65),(R Z1445 u96 96),Z2665,Z3941⟩,⟨(R u79 Z544 79),(R u98 Z1828 98),(R u57 Z2968 57),(R Z4045 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 Z2076 57),Z3496,Z4150⟩,⟨(R Z1176 u95 95),Z2336,Z3826,(R Z1176 u95 95)⟩⟩,⟨⟨Z304,(R u32 Z1514 32),(R (R Z2724 u55 55) u61 61),Z3960⟩,⟨(R u80 Z597 80),(R (R Z1903 u97 97) u109 109),Z3112,Z4079⟩,⟨Z952,(R u98 Z2163 98),Z3620,Z952⟩,⟨(R Z1229 u96 96),(R u127 Z2416 127),Z3859,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u80 Z381 80),(R u98 Z1735 98),Z2783,Z4007⟩,⟨(R u80 Z701 80),Z1988,(R Z3227 u128 128),(R Z4114 u109 109)⟩,⟨Z1023,Z2233,Z3737,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1411 32),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z455,Z1789,Z2901,(R Z4030 u23 23)⟩,⟨(R u80 (R u79 Z810 79) 80),Z2042,Z3341,(R Z4132 u109 109)⟩,⟨(R u82 Z1103 82),Z2272,Z3789,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1483,Z2680,(R Z3945 u29 29)⟩,⟨(R u79 Z550 79),(R u98 Z1839 98),Z2984,(R Z4051 u29 29)⟩,⟨(R u82 Z906 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3517,Z4156⟩,⟨(R (R Z1181 u95 95) u119 119),Z2345,Z3830,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1532,(R Z2747 u119 119),(R Z3984 u27 27)⟩,⟨Z615,(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128),Z4087⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z3639,Z963⟩,⟨Z1235,(R u127 (R u79 Z2428 79) 127),Z3868,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1337,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨Z406,(R u98 Z1740 98),Z2794,Z4016⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2010 u119 119),Z3317,Z4118⟩,⟨Z1053,Z2253,Z3756,Z1053⟩⟩,⟨⟨Z159,Z1424,(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨(R Z510 u66 66),(R Z1793 u97 97),(R (R Z2909 u119 119) u128 128),(R Z4036 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2047,Z3439,Z4137⟩,⟨(R u82 Z1113 82),(R (R Z2300 u47 47) u61 61),Z3800,(R u82 Z1113 82)⟩⟩,⟨⟨Z244,Z1493,Z2691,(R Z3951 u109 109)⟩,⟨(R u79 Z556 79),Z1866,(R Z3013 u121 121),(R Z4056 u29 29)⟩,⟨(R u82 Z912 82),(R u98 Z2148 98),Z3559,Z4161⟩,⟨(R u32 Z1202 32),Z2371,Z3835,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z335 79),Z1536,Z2751,Z3993⟩,⟨(R (R Z639 u15 15) u29 29),(R u98 Z1936 98),(R u127 Z3165 127),Z4095⟩,⟨(R u18 Z974 18),Z2214,Z3682,(R u18 Z974 18)⟩,⟨Z1267,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3876,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,Z2594,Z3916⟩,⟨(R u65 Z437 65),Z1751,Z2804,(R Z4022 u23 23)⟩,⟨(R u80 (R u79 Z759 79) 80),Z2018,Z3323,Z4123⟩,⟨Z1064,Z2258,Z3761,Z1064⟩⟩,⟨⟨Z194,Z1436,Z2654,Z3935⟩,⟨Z521,Z1799,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4041 u27 27)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2060,Z3458,Z4142⟩,⟨Z1156,Z2331,Z3806,Z1156⟩⟩,⟨⟨Z276,(R Z1497 u95 95),Z2700,Z3955⟩,⟨Z565,Z1882,(R (R Z3092 u59 59) u64 64),(R Z4060 u29 29)⟩,⟨(R (R Z938 u23 23) u27 27),(R u98 Z2157 98),Z3615,(R (R Z938 u23 23) u27 27)⟩,⟨Z1215,(R Z2378 u109 109),Z3841,Z1215⟩⟩,⟨⟨(R u79 Z343 79),(R u32 (R u31 Z1607 31) 32),Z2761,(R Z3997 u109 109)⟩,⟨Z650,(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4105⟩,⟨(R u82 Z998 82),(R Z2222 u123 123),Z3716,(R u82 Z998 82)⟩,⟨Z1288,(R u80 Z2479 80),Z3881,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u82 Z1322 82),(R (R Z2538 u97 97) u121 121),(R Z3901 u27 27)⟩,⟨Z353,(R u34 (R u1 Z1669 1) 34),Z2776,Z4004⟩,⟨Z671,(R (R Z1983 u47 47) u55 55),(R Z3224 u128 128),Z4110⟩,⟨(R u82 Z1010 82),Z2229,Z3724,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z2624,(R Z3922 u23 23)⟩,⟨(R u65 Z449 65),Z1777,(R (R Z2883 u55 55) u64 64),(R Z4027 u23 23)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2039,Z3335,(R Z4128 u109 109)⟩,⟨Z1076,Z2269,Z3784,Z1076⟩⟩,⟨⟨(R u65 Z227 65),(R Z1446 u96 96),Z2673,Z3942⟩,⟨(R u79 Z545 79),(R u98 Z1829 98),(R u57 Z2969 57),(R Z4046 u27 27)⟩,⟨(R u82 Z901 82),(R u57 Z2083 57),Z3500,Z4152⟩,⟨(R (R Z1177 u95 95) u119 119),Z2337,Z3827,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u32 Z1516 32),(R (R Z2726 u55 55) u61 61),(R Z3981 u23 23)⟩,⟨(R u80 Z598 80),(R (R Z1904 u97 97) u109 109),Z3117,Z4081⟩,⟨Z960,Z2166,Z3632,Z960⟩,⟨(R Z1232 u96 96),(R u127 (R u79 Z2418 79) 127),Z3860,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u80 Z388 80),(R u98 Z1736 98),Z2787,Z4008⟩,⟨(R u80 Z711 80),(R Z2005 u119 119),(R Z3229 u128 128),Z4115⟩,⟨(R (R Z1044 u23 23) u29 29),Z2242,Z3738,(R (R Z1044 u23 23) u29 29)⟩⟩,⟨⟨Z139,(R u32 Z1413 32),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z460,Z1790,Z2904,(R Z4032 u23 23)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2043,Z3384,Z4134⟩,⟨(R u82 Z1107 82),Z2274,Z3791,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1490,Z2681,Z3947⟩,⟨(R u79 Z551 79),(R u98 Z1841 98),Z2991,(R Z4053 u29 29)⟩,⟨(R u82 Z907 82),Z2117,Z3524,Z4157⟩,⟨Z1182,Z2367,Z3831,Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1533,(R Z2748 u119 119),(R Z3985 u29 29)⟩,⟨Z618,(R u34 Z1917 34),(R (R Z3122 u123 123) u128 128),Z4088⟩,⟨Z966,(R (R Z2195 u47 47) u59 59),Z3641,Z966⟩,⟨(R (R Z1256 u27 27) u29 29),Z2435,Z3873,(R (R Z1256 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1369,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R u1 Z417 1),(R u98 Z1742 98),Z2795,(R (R Z4017 u23 23) u27 27)⟩,⟨(R u80 (R u79 Z754 79) 80),Z2011,Z3318,Z4119⟩,⟨Z1057,Z2255,Z3758,Z1057⟩⟩,⟨⟨(R Z190 u66 66),Z1428,Z2647,Z3932⟩,⟨(R Z511 u66 66),(R Z1794 u97 97),(R (R Z2910 u119 119) u128 128),(R Z4038 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,Z3445,Z4139⟩,⟨(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z3801,(R u82 Z1115 82)⟩⟩,⟨⟨Z249,(R Z1494 u95 95),Z2696,Z3952⟩,⟨(R u79 Z557 79),Z1867,(R Z3015 u121 121),(R Z4057 u29 29)⟩,⟨(R u82 Z914 82),(R u98 Z2151 98),Z3582,Z4163⟩,⟨Z1211,Z2374,Z3837,Z1211⟩⟩,⟨⟨(R u79 Z340 79),Z1545,(R Z2752 u119 119),Z3994⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),(R (R Z3175 u109 109) u121 121),Z4099⟩,⟨(R u18 Z985 18),(R Z2217 u123 123),Z3683,(R u18 Z985 18)⟩,⟨Z1273,(R (R Z2461 u16 16) u64 64),Z3877,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z3917⟩,⟨(R u65 Z440 65),Z1752,Z2805,(R Z4023 u23 23)⟩,⟨(R u79 Z761 79),Z2019,Z3325,(R Z4124 u109 109)⟩,⟨Z1065,Z2259,Z3762,Z1065⟩⟩,⟨⟨(R u1 Z205 1),Z1440,Z2655,Z3936⟩,⟨(R u79 Z539 79),(R u34 Z1815 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4042 u27 27)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2063,Z3488,Z4143⟩,⟨Z1158,Z2332,Z3808,Z1158⟩⟩,⟨⟨Z281,(R Z1499 u95 95),Z2706,Z3956⟩,⟨Z569,Z1894,(R (R Z3093 u59 59) u64 64),(R Z4061 u29 29)⟩,⟨Z948,(R u98 Z2158 98),Z3617,Z948⟩,⟨Z1218,(R Z2379 u109 109),Z3847,Z1218⟩⟩,⟨⟨(R u79 Z344 79),(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2762,(R Z3998 u109 109)⟩,⟨Z652,Z1955,(R (R Z3200 u61 61) u64 64),Z4106⟩,⟨(R u82 Z999 82),Z2223,Z3718,(R u82 Z999 82)⟩,⟨(R u18 Z1297 18),(R Z2482 u128 128),Z3895,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R (R Z2539 u97 97) u121 121),(R Z3902 u29 29)⟩,⟨(R Z377 u16 16),(R u34 Z1714 34),Z2781,Z4005⟩,⟨(R Z694 u16 16),(R (R Z1984 u47 47) u55 55),(R Z3225 u128 128),Z4112⟩,⟨(R u82 Z1011 82),Z2230,Z3733,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1394,Z2630,(R Z3923 u27 27)⟩,⟨(R u65 Z450 65),Z1778,(R (R Z2884 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2040,Z3337,(R Z4129 u109 109)⟩,⟨(R u18 Z1081 18),Z2270,Z3786,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1478,Z2678,(R Z3943 u23 23)⟩,⟨Z546,(R u98 Z1836 98),(R u57 Z2971 57),(R Z4048 u27 27)⟩,⟨(R u82 Z902 82),Z2094,Z3505,Z4153⟩,⟨(R (R Z1179 u95 95) u119 119),Z2338,Z3828,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1519,Z2733,(R Z3982 u23 23)⟩,⟨(R u80 Z608 80),(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨Z961,Z2170,Z3633,Z961⟩,⟨(R Z1233 u96 96),(R u127 Z2425 127),Z3861,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1331 82),(R u34 (R u18 Z2560 18) 34),(R Z3908 u109 109)⟩,⟨(R u80 Z399 80),(R u98 Z1737 98),Z2788,Z4010⟩,⟨Z722,(R Z2008 u119 119),(R u127 Z3255 127),Z4116⟩,⟨Z1051,Z2250,Z3739,Z1051⟩⟩,⟨⟨Z146,(R Z1418 u27 27),(R Z2643 u119 119),Z3929⟩,⟨Z471,Z1791,(R (R Z2906 u119 119) u128 128),(R Z4033 u23 23)⟩,⟨(R (R u80 Z829 80) u96 96),Z2045,Z3390,Z4135⟩,⟨(R u82 Z1108 82),(R (R Z2297 u47 47) u61 61),Z3792,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1491,Z2682,Z3949⟩,⟨Z554,Z1852,Z3003,(R Z4054 u29 29)⟩,⟨(R u82 Z909 82),(R u34 Z2125 34),Z3553,Z4158⟩,⟨(R u32 Z1196 32),Z2368,Z3832,(R u32 Z1196 32)⟩⟩,⟨⟨Z332,Z1534,(R Z2749 u119 119),(R Z3986 u29 29)⟩,⟨Z625,Z1929,(R u127 Z3152 127),Z4091⟩,⟨Z967,(R (R Z2196 u47 47) u59 59),Z3674,Z967⟩,⟨Z1262,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3874,Z1262⟩⟩⟩,⟨⟨⟨Z88,Z1370,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨(R u1 Z420 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2800,(R (R Z4018 u23 23) u29 29)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2013,Z3319,Z4120⟩,⟨Z1058,Z2256,Z3759,Z1058⟩⟩,⟨⟨(R Z191 u66 66),Z1429,Z2652,Z3933⟩,⟨Z512,(R Z1795 u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4039 u27 27)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2054,Z3446,Z4140⟩,⟨(R u82 Z1120 82),Z2329,Z3803,(R u82 Z1120 82)⟩⟩,⟨⟨Z255,(R Z1495 u95 95),Z2697,Z3953⟩,⟨Z558,Z1868,(R Z3016 u121 121),(R Z4058 u29 29)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2152 98),Z3613,Z4164⟩,⟨Z1212,Z2375,Z3839,Z1212⟩⟩,⟨⟨(R u79 Z341 79),Z1546,Z2753,Z3995⟩,⟨(R u79 Z646 79),(R u98 Z1942 98),Z3177,Z4103⟩,⟨(R u18 Z986 18),(R Z2219 u123 123),Z3684,(R u18 Z986 18)⟩,⟨(R Z1285 u121 121),(R u80 Z2474 80),Z3878,(R Z1285 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R u65 Z443 65),Z1763,Z2859,(R (R Z4024 u23 23) u109 109)⟩,⟨(R u79 Z765 79),Z2020,Z3327,(R Z4125 u109 109)⟩,⟨Z1069,Z2261,Z3763,Z1069⟩⟩,⟨⟨(R u1 Z206 1),(R Z1441 u96 96),Z2656,Z3938⟩,⟨Z541,(R u98 Z1826 98),Z2965,(R Z4043 u27 27)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3489,Z4144⟩,⟨Z1161,Z2333,Z3816,Z1161⟩⟩,⟨⟨(R Z299 u66 66),Z1500,(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨(R Z588 u16 16),(R (R Z1899 u97 97) u109 109),(R (R Z3094 u59 59) u64 64),(R Z4063 u29 29)⟩,⟨Z950,(R u98 Z2160 98),Z3618,Z950⟩,⟨Z1224,(R Z2380 u109 109),Z3854,Z1224⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),Z2763,Z4000⟩,⟨(R u79 Z656 79),Z1958,(R (R Z3201 u61 61) u64 64),Z4107⟩,⟨(R u82 Z1000 82),Z2224,Z3719,(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),Z2488,Z3898,(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
