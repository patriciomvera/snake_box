import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1864026 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1071953480082833550) (lf 106993846205060452603936802) (lf 126455514972206)) (node (lf 7600842271574581174410) (lf 1531963) (lf 1974385) (lf 7600842271574581174410)) (node (lf 32437539397651) (lf 14564335817) (lf 3309861) (lf 32437539397651)) (node (lf 127005875314855) (lf 14295916693) (lf 86871082516496) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 16174686377) (lf 9076870068535266394278) (lf 138550679928886)) (node (lf 10134659219) (lf 12685107381) (lf 8389599349) (lf 10134659219)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3424599) (lf 85837127663781805736280084)) (node (lf 12416589993) (lf 1777753) (lf 15369175064) (lf 12416589993))) (node (node (lf 11476885643) (lf 12685058227) (lf 130307900137643) (lf 14362280022)) (node (lf 47830836387863) (lf 450591) (lf 1693419987324829752) (lf 47830836387863)) (node (lf 18144022470681) (lf 1071971074416656526) (lf 3441003) (lf 18144022470681)) (node (lf 129205167022219) (lf 14832787611) (lf 117658348077086) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 828762948696850582) (lf 139104127639725) (lf 96216999387275)) (node (lf 118209782145159) (lf 1630279) (lf 3416479) (lf 118209782145159)) (node (lf 1859747) (lf 123709085524113) (lf 3449251) (lf 1859747)) (node (lf 15906349229) (lf 16980353229) (lf 14362632278) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 62125695672337) (lf 827491) (lf 138550143057966)) (node (lf 82209907429036952849072140) (lf 103916399583387) (lf 1657386792527724592) (lf 82209907429036952849072140)) (node (lf 10671595675) (lf 14564270217) (lf 3277107) (lf 10671595675)) (node (lf 127005875298439) (lf 16443482325) (lf 102264245534736) (lf 127005875298439))) (node (node (lf 110510650499207) (lf 92484965266054652776169490) (lf 9076870067985174806694) (lf 123157785346106)) (node (lf 14161207443) (lf 139100906021045) (lf 68727597867061) (lf 14161207443)) (node (lf 121506572230805) (lf 15906480331) (lf 3408225) (lf 121506572230805)) (node (lf 15637881001) (lf 66526963769369) (lf 95667980976156) (lf 15637881001))) (node (node (lf 15944059559947) (lf 12685058197) (lf 1071986469458493610) (lf 131956428636256)) (node (lf 100615582834835) (lf 1540280) (lf 1711436585662906428) (lf 100615582834835)) (node (lf 53328528793625) (lf 44535523155985) (lf 3441009) (lf 53328528793625)) (node (lf 1417261) (lf 14765670554) (lf 126454441230366) (lf 1417261))) (node (node (lf 113809185431687) (lf 1107986125593821334) (lf 9298226494919463764140) (lf 113809185431687)) (node (lf 31337759301641) (lf 47834057990151) (lf 3375377) (lf 31337759301641)) (node (lf 1482915) (lf 8855446076609906933904) (lf 3187075) (lf 1482915)) (node (lf 3288719399) (lf 1843297) (lf 15704809578) (lf 3288719399)))) (node (node (node (lf 9597689991) (lf 11879702697) (lf 1941733) (lf 117659958689846)) (node (lf 97316511015049) (lf 103366643826842) (lf 1085498367919587504) (lf 97316511015049)) (node (lf 10671579283) (lf 12175328511995280900106) (lf 3293509) (lf 10671579283)) (node (lf 3288670247) (lf 1540279456911474710) (lf 85772107743256) (lf 3288670247))) (node (node (lf 5033271307) (lf 819754100241744018) (lf 66528037642313) (lf 128655343566906)) (node (lf 1220629) (lf 12684992669) (lf 16577781943) (lf 1220629)) (node (lf 990895282651873420) (lf 15906611405) (lf 3514795) (lf 990895282651873420)) (node (lf 102816082665643) (lf 123709622509721) (lf 15369207836) (lf 102816082665643))) (node (node (lf 918828891648401546) (lf 3825655859) (lf 68727060930667) (lf 15705350250)) (node (lf 100615582834823) (lf 811075) (lf 139104597278908) (lf 100615582834823)) (node (lf 53328528777233) (lf 62128917192777) (lf 3539313) (lf 53328528777233)) (node (lf 11879686315) (lf 68725987057693) (lf 138549069316126) (lf 11879686315))) (node (node (lf 113810124955787) (lf 66524279021593) (lf 16175194319) (lf 113810124955787)) (node (lf 84628054252200188107210760) (lf 127007486173319) (lf 3408153) (lf 84628054252200188107210760)) (node (lf 1482925) (lf 5704933395) (lf 3416479) (lf 1482925)) (node (lf 131403519221931) (lf 1585320401054597152) (lf 100067235512366) (lf 131403519221931)))) (node (node (node (lf 13355835527) (lf 16174686383) (lf 1612345848116297766) (lf 126456051843126)) (node (lf 936845489248256136) (lf 33539064438813) (lf 203417436569682) (lf 936845489248256136)) (node (lf 12550627475) (lf 129206509461643) (lf 3359055) (lf 12550627475)) (node (lf 11879653543) (lf 972895731106496662) (lf 100065759117336) (lf 11879653543))) (node (node (lf 10403029131) (lf 4094074931) (lf 1630362445917470794) (lf 123159127523406)) (node (lf 954862087250813074) (lf 483383) (lf 66528306077753) (lf 954862087250813074)) (node (lf 10671571094) (lf 1504246261309063182) (lf 3359079) (lf 10671571094)) (node (lf 129205167038635) (lf 977398781112287384) (lf 100066161770526) (lf 129205167038635))) (node (node (lf 43431850270731) (lf 135802102669479) (lf 68727060930605) (lf 43431850270731)) (node (lf 118209782145171) (lf 1876169) (lf 2015470) (lf 118209782145171)) (node (lf 811043) (lf 132506252353743) (lf 3506547) (lf 811043)) (node (lf 12685025453) (lf 15101305037) (lf 12215148598) (lf 12685025453))) (node (node (lf 113811198697607) (lf 12416639129) (lf 16040943791) (lf 113811198697607)) (node (lf 972878684850667668) (lf 5973352521) (lf 3522845) (lf 972878684850667668)) (node (lf 1368103) (lf 5973385299) (lf 3539325) (lf 1368103)) (node (lf 131403384971431) (lf 15101296848) (lf 117659421818926) (lf 131403384971431))))) (node (node (node (node (lf 1138823) (lf 1071952929991475342) (lf 1053968771944571042) (lf 128654538260526)) (node (lf 7600842271574581174406) (lf 4094124083) (lf 62129722695729) (lf 7600842271574581174406)) (node (lf 87421711769747) (lf 15638077641) (lf 3326245) (lf 87421711769747)) (node (lf 100617059360903) (lf 14832836821) (lf 10939924496) (lf 100617059360903))) (node (node (lf 13745036271623) (lf 16174686353) (lf 8781695141208057757862) (lf 12482797626)) (node (lf 10403094675) (lf 12685107373) (lf 8121131093) (lf 10403094675)) (node (lf 85837127663781805736280076) (lf 100344827939109294114947084) (lf 3473751) (lf 85837127663781805736280076)) (node (lf 11879653513) (lf 66526963769431) (lf 10201530392) (lf 11879653513))) (node (node (lf 13624369291) (lf 16443154611) (lf 1071986469458690250) (lf 15369764960)) (node (lf 47830433718279) (lf 385055) (lf 2072701) (lf 47830433718279)) (node (lf 18144022470673) (lf 1071971074416623758) (lf 3285391) (lf 18144022470673)) (node (lf 6862972516324592599178) (lf 14832722075) (lf 123155906297886) (lf 6862972516324592599178))) (node (node (lf 113809185431691) (lf 1107986675685277862) (lf 139104396091597) (lf 113809185431691)) (node (lf 7896026202252887867526) (lf 47834058006599) (lf 3449251) (lf 7896026202252887867526)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 3473785) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 16980353181) (lf 15033720928) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 11879702701) (lf 893029) (lf 102266795671606)) (node (lf 82209907429036952849072136) (lf 102816351084699) (lf 1657386792259289136) (lf 82209907429036952849072136)) (node (lf 102814874558603) (lf 15638012041) (lf 3211577) (lf 102814874558603)) (node (lf 8486285992611741450374) (lf 14832803989) (lf 113259361976336) (lf 8486285992611741450374))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 1908841) (lf 12483076154)) (node (lf 12013756563) (lf 139100906021037) (lf 138554908639412) (lf 12013756563)) (node (lf 121508719730837) (lf 14832771277) (lf 3440993) (lf 121508719730837)) (node (lf 15637749897) (lf 123709622509781) (lf 100066027552796) (lf 15637749897))) (node (node (lf 24740957921293) (lf 16443220149) (lf 1062978719843958954) (lf 15033368672)) (node (lf 87421443301511) (lf 1540272) (lf 1711436585126035516) (lf 87421443301511)) (node (lf 53328528793617) (lf 62128917192783) (lf 3457393) (lf 53328528793617)) (node (lf 4094009387) (lf 14765605018) (lf 128653464518686) (lf 4094009387))) (node (node (lf 96217938927759) (lf 1515577) (lf 9298240007367613317292) (lf 96217938927759)) (node (lf 48932092846089) (lf 56630687883271) (lf 3457297) (lf 48932092846089)) (node (lf 1417385) (lf 1728595) (lf 3219847) (lf 1417385)) (node (lf 3154468903) (lf 1585320401323098192) (lf 16107462768) (lf 3154468903)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 2007269) (lf 123157516910646)) (node (lf 792713258540826760) (lf 103366643761306) (lf 1085498367919390896) (lf 792713258540826760)) (node (lf 102815008776331) (lf 15772262603) (lf 3342661) (lf 102815008776331)) (node (lf 3825541159) (lf 1540279456911376406) (lf 86871619387416) (lf 3825541159))) (node (node (lf 5033287691) (lf 837768498751226002) (lf 66528037642281) (lf 131953878499386)) (node (lf 15944596496403) (lf 16980091053) (lf 16577650871) (lf 15944596496403)) (node (lf 990895282651824268) (lf 1695823) (lf 3539297) (lf 990895282651824268)) (node (lf 96218878664843) (lf 123709622493337) (lf 10603487262) (lf 96218878664843))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 62129722712141) (lf 16108003440)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 139104060407996) (lf 118209782161559)) (node (lf 53328528744465) (lf 62128917192721) (lf 3359091) (lf 53328528744465)) (node (lf 12684992683) (lf 68725718556701) (lf 11677319203) (lf 12684992683))) (node (node (lf 113811198697611) (lf 11511308765289750364200) (lf 16175194287) (lf 113811198697611)) (node (lf 119309428007061) (lf 963883583378350214) (lf 3473689) (lf 119309428007061)) (node (lf 1876141) (lf 5839151123) (lf 3441021) (lf 1876141)) (node (lf 97318524477583) (lf 12986944727638820388896) (lf 102266258800686) (lf 97318524477583)))) (node (node (node (lf 11208417415) (lf 11879686289) (lf 1612345848116068390) (lf 128655075131446)) (node (lf 936845489248239752) (lf 68723570860061) (lf 203417436569650) (lf 936845489248239752)) (node (lf 12550627467) (lf 15772246155) (lf 3440975) (lf 12550627467)) (node (lf 12416524455) (lf 1108004270019068054) (lf 102264782405656) (lf 12416524455))) (node (node (lf 10403045515) (lf 4094107701) (lf 1630362445917470762) (lf 15369617486)) (node (lf 954862087519248530) (lf 483375) (lf 1693419988130267224) (lf 954862087519248530)) (node (lf 10671571086) (lf 1504246261309030414) (lf 3408231) (lf 10671571086)) (node (lf 102816082649227) (lf 1008925627905540248) (lf 102265185058846) (lf 102816082649227))) (node (node (lf 43431850270727) (lf 135802102669463) (lf 139104396091627) (lf 43431850270727)) (node (lf 100615985488007) (lf 1745101) (lf 3162371) (lf 100615985488007)) (node (lf 1368227) (lf 132506252353741) (lf 3375481) (lf 1368227)) (node (lf 11879686285) (lf 16980386013) (lf 12482723875) (lf 11879686285))) (node (node (lf 113811198828687) (lf 12416622745) (lf 16040911055) (lf 113811198828687)) (node (lf 972878684850667656) (lf 14027399367) (lf 3178789) (lf 972878684850667656)) (node (lf 100617059377319) (lf 5704933397) (lf 3383707) (lf 100617059377319)) (node (lf 792729753094504590) (lf 15101264080) (lf 123156980039726) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 126459139874978) (lf 131953073193006)) (node (lf 1187857) (lf 103916399648939) (lf 1657386792527921232) (lf 1187857)) (node (lf 87421711769739) (lf 14027399305) (lf 3162411) (lf 87421711769739)) (node (lf 127005875364007) (lf 16443449557) (lf 95667175669776) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 9076843046387410583718) (lf 113262180548666)) (node (lf 10403111059) (lf 12685107357) (lf 8121131061) (lf 10403111059)) (node (lf 85837127663781805736230924) (lf 14027432139) (lf 3318163) (lf 85837127663781805736230924)) (node (lf 15637815465) (lf 53332287348761) (lf 86871887822876) (lf 15637815465))) (node (node (lf 13624500363) (lf 12685090997) (lf 1071986469458690218) (lf 126458870415456)) (node (lf 47832447000599) (lf 12685090993) (lf 1711436585663037532) (lf 47832447000599)) (node (lf 53328528793629) (lf 1071970524325265550) (lf 3375473) (lf 53328528793629)) (node (lf 8633859947400709554314) (lf 14765670602) (lf 10604027934) (lf 8633859947400709554314))) (node (node (lf 87420906365063) (lf 1107986675685277846) (lf 139104396091565) (lf 87420906365063)) (node (lf 1253401) (lf 56630687899719) (lf 3482023) (lf 1253401)) (node (lf 1384611) (lf 8855378520966094717072) (lf 3506553) (lf 1384611)) (node (lf 1433647) (lf 139103322218709) (lf 1876131) (lf 1433647)))) (node (node (node (lf 1335443) (lf 97318524526737) (lf 1876195) (lf 12214362166)) (node (lf 82209907429036952849055752) (lf 846779546229620890) (lf 132507057660081) (lf 82209907429036952849055752)) (node (lf 12550643867) (lf 8560262142083443769480) (lf 3547567) (lf 12550643867)) (node (lf 8486322021408760414342) (lf 1761367) (lf 123154966773776) (lf 8486322021408760414342))) (node (node (lf 900812294652502150) (lf 100617462112403) (lf 66528037642343) (lf 15369453626)) (node (lf 14161240211) (lf 12685058205) (lf 134705476960436) (lf 14161240211)) (node (lf 846763051944411276) (lf 15906513101) (lf 3473761) (lf 846763051944411276)) (node (lf 1400875) (lf 119311441764505) (lf 102265050841116) (lf 1400875))) (node (node (lf 42333143965709) (lf 9002857885867424759956) (lf 1071985919098699946) (lf 138553498501216)) (node (lf 100615985504407) (lf 1507504) (lf 139104597410012) (lf 100615985504407)) (node (lf 18143888220177) (lf 53331750412305) (lf 3482023) (lf 18143888220177)) (node (lf 4094042157) (lf 14094516378) (lf 131951999451166) (lf 4094042157))) (node (node (lf 113810124972175) (lf 66524279136281) (lf 16175194347) (lf 113810124972175)) (node (lf 84628054144109948558278664) (lf 127008023060679) (lf 3490065) (lf 84628054144109948558278664)) (node (lf 1482921) (lf 5839167571) (lf 3375485) (lf 1482921)) (node (lf 3154436111) (lf 1585320401323098144) (lf 1335416) (lf 3154436111)))) (node (node (node (lf 10134610055) (lf 132503030849705) (lf 1892455) (lf 12214640694)) (node (lf 936828446616682632) (lf 102816283967642) (lf 1085498367650955440) (lf 936828446616682632)) (node (lf 10671579275) (lf 15772278987) (lf 3162443) (lf 10671579275)) (node (lf 3825606697) (lf 119311441649815) (lf 10939990040) (lf 3825606697))) (node (node (lf 5033517067) (lf 837769598262853778) (lf 1049465172316979368) (lf 12483231802)) (node (lf 29139004497941) (lf 16980091037) (lf 135805122822326) (lf 29139004497941)) (node (lf 1302559) (lf 44535523139655) (lf 3162467) (lf 1302559)) (node (lf 129204361732267) (lf 123709622395033) (lf 10940039198) (lf 129204361732267))) (node (node (lf 918828892453732493) (lf 135802102669491) (lf 62129722712109) (lf 1876088)) (node (lf 100615985488019) (lf 1679561) (lf 1139544861982818492) (lf 100615985488019)) (node (lf 352291) (lf 123709085573325) (lf 3391859) (lf 352291)) (node (lf 11611234445) (lf 68725718491165) (lf 11678277678) (lf 11611234445))) (node (node (lf 96217938911367) (lf 12416639157) (lf 16040943847) (lf 96217938911367)) (node (lf 828746454143238280) (lf 1035945575462789254) (lf 3522841) (lf 828746454143238280)) (node (lf 1876149) (lf 14430134419) (lf 3473789) (lf 1876149)) (node (lf 131403519221927) (lf 123709823844560) (lf 11677491246) (lf 131403519221927)))) (node (node (node (lf 13355901063) (lf 16174686381) (lf 135805190037671) (lf 131953610063926)) (node (lf 1204243) (lf 68723570810909) (lf 203417436438578) (lf 1204243)) (node (lf 85835946946058649289785356) (lf 1053955576194228362) (lf 3539279) (lf 85835946946058649289785356)) (node (lf 11342766217) (lf 1108004270018969750) (lf 117657945423896) (lf 11342766217))) (node (node (lf 11476787339) (lf 3825639445) (lf 1630362445917274154) (lf 123159664394326)) (node (lf 1237015) (lf 483359) (lf 1693419988130267192) (lf 1237015)) (node (lf 10671538318) (lf 131405666967755) (lf 3457383) (lf 10671538318)) (node (lf 129205167055019) (lf 1008925627771322520) (lf 10603749406) (lf 129205167055019))) (node (node (lf 43432789811215) (lf 100617327796375) (lf 132507057873101) (lf 43432789811215)) (node (lf 118208171532423) (lf 1876181) (lf 3187075) (lf 118208171532423)) (node (lf 1400995) (lf 123709085556881) (lf 3408249) (lf 1400995)) (node (lf 15906250925) (lf 15101304989) (lf 12483584058) (lf 15906250925))) (node (node (lf 7600770206283894702214) (lf 12416524441) (lf 16040911023) (lf 7600770206283894702214)) (node (lf 972878684850651272) (lf 14564270279) (lf 3195173) (lf 972878684850651272)) (node (lf 127005338443943) (lf 14564368595) (lf 83572547584016) (lf 127005338443943)) (node (lf 1071953480082866342) (lf 1859683) (lf 11677769774) (lf 1071953480082866342))))) (node (node (node (node (lf 1335431) (lf 62125695688721) (lf 128658163130530) (lf 11677925422)) (node (lf 9346855575561) (lf 103916399648923) (lf 1657386792527921200) (lf 9346855575561)) (node (lf 102815008792731) (lf 15638143177) (lf 3162419) (lf 102815008792731)) (node (lf 127005338427527) (lf 14564368533) (lf 100065222246416) (lf 127005338427527))) (node (node (lf 40133852274697) (lf 1466419) (lf 9076870068535266164902) (lf 117660227125306)) (node (lf 12013723795) (lf 16980091067) (lf 68727597867093) (lf 12013723795)) (node (lf 103914386186389) (lf 14832738507) (lf 3375457) (lf 103914386186389)) (node (lf 12416524425) (lf 66526426882073) (lf 10940022812) (lf 12416524425))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 8781713157805590528170) (lf 128657893703776)) (node (lf 87421443301523) (lf 12617973936) (lf 1711436585663037500) (lf 87421443301523)) (node (lf 18144022437905) (lf 1712209) (lf 3408241) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 120960373571738) (lf 15369224222) (lf 8633913990596238000266))) (node (node (lf 96216999387271) (lf 1107986675685179542) (lf 8855504637150434525356) (lf 96216999387271)) (node (lf 31337759301653) (lf 56630687948871) (lf 3383707) (lf 31337759301653)) (node (lf 1417379) (lf 8855446076609906966672) (lf 3539321) (lf 1417379)) (node (lf 3288719403) (lf 139103322218701) (lf 15436374118) (lf 3288719403)))) (node (node (node (lf 89070240874630) (lf 132503030849709) (lf 1908965) (lf 113261912113206)) (node (lf 97316511015053) (lf 103366643826858) (lf 1085498367919587536) (lf 97316511015053)) (node (lf 102815008776339) (lf 1663051) (lf 3178821) (lf 102815008776339)) (node (lf 1384489) (lf 1540279456911474758) (lf 15369109520) (lf 1384489))) (node (node (lf 1138699) (lf 102816619585683) (lf 66527500754985) (lf 126456320278586)) (node (lf 14161436819) (lf 16980091061) (lf 16577781975) (lf 14161436819)) (node (lf 990878240020267148) (lf 14027432077) (lf 3490145) (lf 990878240020267148)) (node (lf 90067113590792198824411146) (lf 123709622509769) (lf 123155772080156) (lf 90067113590792198824411146))) (node (node (lf 95118293082253) (lf 1499191) (lf 1941613) (lf 15436914790)) (node (lf 118208171548823) (lf 614467) (lf 139104597409980) (lf 118208171548823)) (node (lf 53328528777241) (lf 62127843434513) (lf 3506545) (lf 53328528777241)) (node (lf 7315234829) (lf 1810525) (lf 10604183582) (lf 7315234829))) (node (node (lf 96217938911371) (lf 66524279119897) (lf 16175194343) (lf 96217938911371)) (node (lf 84628054252200188107210772) (lf 127008023109831) (lf 3522833) (lf 84628054252200188107210772)) (node (lf 1876137) (lf 47834460741651) (lf 3391869) (lf 1876137)) (node (lf 97318524510351) (lf 1585320401323032608) (lf 16912769148) (lf 97318524510351)))) (node (node (node (lf 11208351879) (lf 11879702673) (lf 1612345848116297798) (lf 15369420854)) (node (lf 936845489248256140) (lf 1548349) (lf 1085497268139327664) (lf 936845489248256140)) (node (lf 12550660251) (lf 13893197963) (lf 3375437) (lf 12550660251)) (node (lf 7046766601) (lf 1108004270019068102) (lf 95667712540696) (lf 7046766601))) (node (node (lf 9597722763) (lf 1482805) (lf 1080992018976014504) (lf 138550948364346)) (node (lf 46731190542357) (lf 9298010295745849426076) (lf 66528306077785) (lf 46731190542357)) (node (lf 87421577519247) (lf 1504246261309063238) (lf 3342691) (lf 87421577519247)) (node (lf 102815948431499) (lf 1008925627905638552) (lf 95668115193886) (lf 102815948431499))) (node (node (lf 1171471) (lf 101717107859607) (lf 68727060930637) (lf 16913309820)) (node (lf 118208171532435) (lf 1745097) (lf 2023663) (lf 118208171532435)) (node (lf 417827) (lf 123709085573321) (lf 3424627) (lf 417827)) (node (lf 15906218155) (lf 15101305045) (lf 12214255651) (lf 15906218155))) (node (node (lf 113810124955783) (lf 12416639145) (lf 16040943823) (lf 113810124955783)) (node (lf 972861642219094152) (lf 7047028807) (lf 3391773) (lf 972861642219094152)) (node (lf 1026919682631073954) (lf 117661972979858) (lf 3506557) (lf 1026919682631073954)) (node (lf 131403519221903) (lf 15101296856) (lf 113261375242286) (lf 131403519221903)))) (node (node (node (lf 13356032135) (lf 11879653521) (lf 9076870068535266394310) (lf 12214796342)) (node (lf 5570453523) (lf 68723570745373) (lf 2007157) (lf 5570453523)) (node (lf 85837127537679366701088780) (lf 1679437) (lf 3359063) (lf 85837127537679366701088780)) (node (lf 15637749927) (lf 1108003719927611542) (lf 123155503644696) (lf 15637749927))) (node (node (lf 13624270987) (lf 12416622771) (lf 130307900334251) (lf 15369683030)) (node (lf 47830433718291) (lf 450607) (lf 1693419988130136120) (lf 47830433718291)) (node (lf 87421510402190) (lf 1071971074416656582) (lf 3359083) (lf 87421510402190)) (node (lf 129204361715851) (lf 14832787659) (lf 113260301500446) (lf 129204361715851))) (node (node (lf 87420906365067) (lf 135801968320663) (lf 132507057873069) (lf 87420906365067)) (node (lf 118209782210711) (lf 125358554317000) (lf 3350935) (lf 118209782210711)) (node (lf 1466531) (lf 132506252353737) (lf 3424633) (lf 1466531)) (node (lf 12684992653) (lf 16980353237) (lf 13825761358) (lf 12684992653))) (node (node (lf 7600842263877932630150) (lf 833265998702641304) (lf 16040714415) (lf 7600842263877932630150)) (node (lf 1269787) (lf 15638012103) (lf 3260709) (lf 1269787)) (node (lf 100616656707719) (lf 14832804051) (lf 85771570872336) (lf 100616656707719)) (node (lf 1071953480082866318) (lf 7181492323) (lf 15369355310) (lf 1071953480082866318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e232cc30105bd 0x10b4325465b8af6 0x15842af465d8c8a 0x157c2b085488cbf) (w 0x14aa331c48b0cc3 0xfc4332c55f0ac2 0x12ea334c4bf0ccf 0x15ec2ad466b885a)) (q (w 0x138c2af84be8cdb 0x14f6272853c8cdf 0x10da338c3150789 0xc9432c4673833e) (w 0x19de2bd85448ceb 0x19aa276c53109d9 0x6f42dd46638cc6 0x32c09e46798b6e))) (q (q (w 0xd4c0a983f08cf7 0x141e2b485068cfb 0xb233fc0df027d 0xc041ce46818026) (w 0x19dc29c468385f6 0x130433084868a73 0x133a33bc451085a 0x123a342c1d303ae)) (q (w 0xad4098468788b6 0xfe41be86748d13 0x1a2e1e583c907ee 0x5da346c4b309b1) (w 0x864166468f84f6 0x15bc2b885288d23 0x1a5625784d88d27 0x4f234bc0cf0271)))) (q (q (q (w 0x1a5c2fc4699819e 0x1ec09d46978b6e 0x1a762f0800e8d37 0x1a7e2f8807b0c1d) (w 0x17c42ec806f001d 0x139e273856c8d43 0x14ba351c2b50ba1 0x88416646a58a62)) (q (w 0x1aa61af83fa8d4f 0x3a355c2b90b75 0x178c00746ad8bde 0x1abe2ee800e8bc7) (w 0x144a358c1d9056d 0x1ace28182d309be 0xb7a35ac2ef067d 0xb2a1f2c3e707ca))) (q (q (w 0xacc26986b783ba 0x1a3e13e868e8d73 0xb7a35dc18503f9 0x1794007435586aa) (w 0x1af608a800e8bcb 0x133235fc4b304c9 0x1482360c4110826 0x15ec28f45218ac2)) (q (w 0xe4c361c55b0a3f 0xcb426646c5897e 0x3a363c2df095a 0x33407a46c98bb2) (w 0x1b1c1fc46cb84f2 0x82c16546cd8d82 0xb7a368c2b30d9f 0xe8c30f46d387c2))))) (q (q (q (q (w 0x149a36ac6130c22 0x15c42b746d78a3e 0x1b6e03d813e8db3 0x1b76150821102ed) (w 0x17c236fc3d705bd 0x182c30b85d90dba 0x1b742fc46e183b2 0x764313863f0bc2)) (q (w 0x1b8e10581768dbb 0x1b9632b85ef0c12 0x185c2ec82a30d1d 0x82c2f945d98c16) (w 0x18b4305868f057e 0x844304468f8bba 0x17840bb46e58dca 0x143c16945e18c7e))) (q (q (w 0x104420984ce8dcf 0x195c2f781768dd3 0x1bae12f82028bdf 0x137e0b184df0a05) (w 0x4ea281c0a90791 0x31c09c46ed80de 0x1b8a378c10f0ddf 0x74414746e38422)) (q (w 0xa4a379c2a3058e 0x1bc2fb46f5854e 0x57c13446f780e2 0x6f40fe46f982b6) (w 0x1bf6037813e8df7 0x136237fc5210725 0x44409c470188fe 0x3a382c0d50e07)))) (q (q (q (w 0xf6c1e447078222 0x1c2e2bd85188e13 0x14f4291470d8a4e 0xb2a29ec3930836) (w 0x1c46159870f843a 0x1c4e0ad815f04c5 0x9241c5812b0175 0x1c5612082628257)) (q (w 0x1c5e38986e303ea 0xfdc095c0a10255 0x17ca38cc0fd01f6 0x16ea38dc5b7057a) (w 0x1c6e38d82c30576 0x1c4c0c287150dc5 0x28c09380ba8dc7 0x1c6409c83870492))) (q (q (w 0x9e416480cd0d96 0x61423e84268e27 0x1c760c282028e33 0x173438fc42d0835) (w 0x14e424547218b92 0x17242e6842d0e42 0x17562ea800e8e43 0x1be625986f9001d)) (q (w 0x28c1c581290175 0x177e2ef800e8253 0x173a391c3ff0b95 0x56c0c547218e42) (w 0x124418184348317 0x8ac14747258926 0x8bc13247278542 0x13942a547298192)))))) (q (q (q (q (q (w 0x10c224840689cb 0x17e41d186068a97 0x157c25084be8e57 0x12242a4872d89c6) (w 0x14fe2bd853e8e5f 0x198426047318ab6 0xbc617883428e67 0x1cd60b5817104fd)) (q (w 0x11a22abc5610aad 0x158624a84910656 0xc722bdc57b0aa5 0x1cde1e483cd064e) (w 0x1284264473980f6 0x1386270856f0e77 0x154a2b7c57b0a89 0x19941f944e789ce))) (q (q (w 0x154e12282b687e7 0x15ca39ec55b0981 0x138e2af84c909c6 0x11a22afc1170275) (w 0x37435e473f8822 0x1af609e813b014a 0x1d0611f82450521 0x1c0a3a1c6d90ab9)) (q (w 0x15a426d474581ae 0x58c00084fb0e8f 0x1d2e25184be8e93 0x173a3a6c3a9097d) (w 0x35c09c474f8942 0x126c2bd855a8ea3 0x1d5606a81388ea7 0x15562aa85710a75)))) (q (q (q (w 0x1a723abc3090055 0x1d3c2e847598222 0x137426d80008e9f 0x1376337857289b7) (w 0x71a337c1090275 0x1d6e10082030416 0xb223aec6d90a8d 0x140c09f475f852e)) (q (w 0x7440e345038222 0x56c0ae82028ec3 0x135c3ad476389ae 0xadc163475b8ec6) (w 0xfcc136874c8ecb 0x103420243f38752 0x1dc09e474d82c2 0x1da61e884c48ecf))) (q (q (w 0x1dae02080430899 0x1332399c7330915 0xf409d476d88b6 0x12c4202476f8082) (w 0x1b4e1ef86d2880b 0x17323b8c3850959 0x90c26847738432 0x1dd608c83c88487)) (q (w 0x6323bbc19903fd 0x7fc10181990036 0x104101477989ae 0x1d6e26b875b0ef7) (w 0xb1a2eec5dd0d79 0x123423346bd84ee 0x1df608b8294891b 0x14523bfc38909a5))))) (q (q (q (q (w 0x1ec2ea45158ad2 0xc541e6478180ee 0x1de03b867a8f07 0x1d3a33dc42b0981) (w 0x1144265478587b6 0x135612384d48f0f 0x1ad23c4c4510911 0xf6416f46b588f6)) (q (w 0x1e361c182de8f17 0x1e3e19586830736 0x1e4603d847f0681 0x14623c9c111027d) (w 0xebc16f45198cda 0xbf416f466d8756 0x112c23a874c8f2b 0x12841d384be8f2f))) (q (q (w 0x1e6e0e981fa8f33 0xcfa3cec1bf0405 0xd5c1aa479f862a 0x11fc03d834486ab) (w 0x1e860cd818a86af 0xb2a2cac595001d 0x2523d1c2cd048a 0x17c04b821f005a)) (q (w 0x43a3850e8f4b 0x9c011800185a6 0x3bc07880b70166 0x11e4201450f829a) (w 0x594007440388fa 0x1d1e1af82de82cb 0xfda3d3c05f0275 0xee43d4c3fb0656)))) (q (q (q (w 0x4f23d5c2d505b6 0x1ebe09d87ad814a 0x1ec61fc867507ed 0x58a3d9c2a30525) (w 0x76416446b38d66 0xddc1e647b5859a 0xfe418083f68f6f 0x1eee1c284cc8f73)) (q (w 0xfc23dec30307f5 0x14c42a747bf86a6 0x1f0623b879e8a63 0x9923e1c3db09a1) (w 0xd741fc47c5845a 0x9413880f08f8f 0xf14021831c8f93 0xcc423447cb8792))) (q (q (w 0x1f36110849088d3 0xfc23e7c4510871 0xb7a36bc3930dae 0x1d1a3e8c3b50766) (w 0x774234435b86b6 0x111a234c495091e 0xc0433a82df065a 0xea433384c08e8f)) (q (w 0xb23e9c42d0ccf 0x1f5604d80970022 0x80a3ebc2ef073d 0x1f6623f87778eee) (w 0x1f6e021803b0681 0xfb2297c5310a5d 0x87c16645318752 0x1f7e0cc818a8fbb))))))) (q (q (q (q (q (q (w 0xb223f0c2b50591 0x144c16947e3854a 0x1f9616085f08a27 0x14e62428539082d) (w 0x10b433586610909 0x4ea3f3c6010c0a 0x741cd47e9807e 0x6419f47eb872e)) (q (w 0x9ac16647ed8682 0x99400d818a8fdf 0x45c2db47f184c6 0xa9c38d47f38be6) (w 0x14ac29083908feb 0x12143ae84c48fef 0x107c33984288ff3 0xae416087f28ce7))) (q (q (w 0xb4e28882d28fe7 0x17ca288c11b0799 0x1f942db47fb8572 0x1ff614b82c68fcb) (w 0x1ffe1fc838307f5 0xa42400c3d70ce1 0xfe2401c107054a 0xbbc1cb4325864a)) (q (w 0x201e0bc8418900b 0x202609c803b0279 0x8ca0cec19d0d01 0x104c256423382be) (w 0x101e0b08406895b 0x70a118c15f0461 0x5740e341c382ba 0x7160ae81c4838f)))) (q (q (q (w 0x8d20c6c15b0319 0x104c255423582be 0x119e20884668957 0x11aa21bc40f086d) (w 0x103c21a446b8822 0x1a062588718886b 0x1dc238cc0710f01 0x5743b044138826)) (q (w 0x10160b084048ec3 0x1f5a201c1610805 0xafc3f94771895e 0xb3e16783108f03) (w 0x6ba0abc1570451 0x56420041af82aa 0x8a613c85d882b3 0x1e72188c4110919))) (q (q (w 0x9e4347440180de 0x17663b18778891b 0x1b8a347c5ed0e0d 0x135c38b46e3858a) (w 0x152e0b0854a8e0f 0x58a363c6c10d8d 0x13f40b144fb89f6 0x13fe27f816289fb)) (q (w 0xc8a0b1c50102c5 0x15c427b43238a2e 0x13ae2a684ea89ef 0x13d2277c50d09dd) (w 0x143427c44f58a1a 0x14062b4853489f3 0x13f2282c5690a09 0x150c27f44fd8ad6))))) (q (q (q (q (w 0xb4e29282d289ff 0x3a0adc15b001d 0x584007416982d2 0x5760ae800e82c3) (w 0x3a0afc15f001d 0x16d4007416782ce 0x145e2f3800e8a1b 0x3a292c5eb001d)) (q (w 0x17b400745358b4e 0x15362f4800e8a87 0x5da007c583001d 0x2c0bb4007800e) (w 0x3600681768017 0x56620482d102b1 0x100a0bbc40d080d 0xcb418842d1881a))) (q (q (w 0x100623c84008623 0x1c1a201c4b10dc5 0x1042a54407858a 0xae406f85f08813) (w 0x2c003815e8a97 0xbe617c86b28ad3 0x7122b5c7430cd5 0x1e8413445718082)) (q (w 0x12fc36183908b07 0x17fc3c0868a8b4f 0x11ec26c45b58be2 0x17a623784d88bcf) (w 0x41409d8037025d 0x10cc21886b28bd7 0x28412480b88bdb 0x4be09c812f0262)))) (q (q (q (w 0xa54151803d0389 0x131a361c13b0522 0x1c1e24486e38eba 0x2c00680070ba9) (w 0x36407085d48e2f 0x1de613c85968ec7 0x136229dc6d90a75 0x3142d3479d88ea)) (q (w 0x17cc2a5871a8b4f 0x1e862ff86de8a97 0x1c5a3ebc47709b1 0xb2c26882470342) (w 0x17fc3fa86b90592 0x36c06a85d48fe7 0x203608385f29017 0x1134407c1d708d5))) (q (q (w 0x11443f348118886 0x5c0ad47e78942 0x169e13685a69027 0x1822271c4e3097d) (w 0x136240ac4a10eda 0x206623788178962 0xfda3f3c7e70c09 0x146419b481b8f42)) (q (w 0x205a28cc2e70cd6 0x1464300881d88ea 0xf1418785f70f96 0x14661e487810be2) (w 0x180c26c84b10fcd 0x128428c8671067a 0x1e042f883c50c0a 0x4f219ec3470792)))))) (q (q (q (q (q (w 0x36c1b2851980ca 0x44423385d51002 0x18243f984cd0d72 0xe141d083f9067a) (w 0xf1402183ab0bf2 0xdf41e487810be2 0x1e842ff82df1036 0x19ac39887ce867b)) (q (w 0x181a35cc4a107fe 0x30437f433d867a 0x45c19b85b70a36 0x1bfe1e283c9061e) (w 0x3a416682050115 0x205425f40e984d6 0x53409e805701d2 0x17542d4839301b6))) (q (q (w 0x42427785210cbe 0x1c6c28e851b0222 0x161417386ff066e 0xd641b185f70f96) (w 0x206430083f9068e 0xf14021830f0b6a 0xe142fc85970792 0xe841d5837d0766)) (q (w 0x17fc16f833d07ee 0xfe2074c6070f42 0x115c359433d868e 0x814245436388b2) (w 0xe1613584b9059a 0xb3416481d90449 0x156c1c284c08a3b 0xe162ad84bb0a8a)))) (q (q (q (w 0x16d608a81110ba9 0x87437fc2a30595 0x1e8622884848e63 0x8923e5c3151021) (w 0x92c26947e784ee 0x92e12584ac8fe7 0xa94400c2790591 0x4d4160871b0be2)) (q (w 0x7640d182249023 0x1c4c13c82c9059a 0x133412584d2902b 0x1c5e2ff87168497) (w 0x92c3ddc3830f75 0x207e22884c49037 0x1242410c1590935 0x1d7a411c4930606))) (q (q (w 0xca418e482584d6 0xcdc01982ce863b 0x11b434340338676 0xcde34983ec859f) (w 0x128440f46878992 0x209e08b8138903f 0x20a608d831b0795 0xbfe21482ff0841)) (q (w 0x133a3fbc7f707d9 0x904118482b855e 0xb3a416c2950526 0xa4a167c301060e) (w 0x2b41bb410b8216 0x2ac13243018796 0x20c61ad83f8905f 0x4ac07e48338bfe))))) (q (q (q (q (w 0xa4a095c2c901f6 0xfda41ac2a30372 0x2ea41bc8310756 0x28607d80fd0142) (w 0x110c2268331101d 0x20e623684d8901f 0xa6c1f786930995 0x8fc11944cb87a2)) (q (w 0x624349c26904ce 0xcac32c483b81b6 0xc041e246598706 0x118415584d28603) (w 0xa4c0558230907b 0xd1c1fd483f851e 0x13ec28281ae9083 0xc0433a83f8835f))) (q (q (w 0xb5c16d80e88a0b 0x210e22784ce8ceb 0x1e82195c32b05bd 0x119426747a18696) (w 0x211e1e1844a908b 0xb1a424c3fd0895 0x1b409d484b8546 0x203c16d8300909b)) (q (w 0xbbc20f47cb8f96 0x424426480f88f6 0x19c61be8670909b 0x18e03480630ba9) (w 0x17da034c461099d 0x5441f7484f8bce 0xc543e5485186a6 0x214e29784888f97)))) (q (q (q (w 0x19c242ac1510b09 0x19941f646718706 0xacc157871690af 0x216e153828e90b3) (w 0x109a42ec3270f19 0xc641a0485f8856 0x18e23b80630baa 0x116c16787bb05bd)) (q (w 0xd14021813a859f 0x2b405287708633 0x107c18386728ee3 0xb6c231824a8ce7) (w 0x118e16d84668497 0x1efc297c52f0915 0x89c131486186a6 0x219642c82c890c7))) (q (q (w 0x4ea433c247099d 0x21ae02f8869822a 0x13861f684e10a51 0x214e1a988530f7d) (w 0x98c13380d50465 0x21be1e8868690db 0x1a1e1e881510d0d 0xae40cc886d0be1)) (q (w 0xab42f9871b0e2e 0x4f2436c1d9054a 0x1b4438c5f1019a 0x1c6c2fb85970572) (w 0xa841a5814f0be6 0x1a9438b83eb07da 0x13242c28577043e 0x21b42d483d10d0e)))))))) (q (q (q (q (q (q (q (w 0xe840ec82970942 0x10b43314577859a 0x161425883530c02 0x1c5c15c821f0be2) (w 0x81415282ad0be6 0xae42f8466383b2 0xa8430085f30962 0x87c32f87170cd6)) (q (w 0x1a1c26485850ae6 0x128433185a907a2 0xb342bb81d9052e 0x181c2fd82c90742) (w 0xdc412881568aef 0x141c0ac84990936 0xd8c26f84fb0a6e 0x9462bb860482b3))) (q (q (w 0x19f438b821b0b09 0x20442f8859704ea 0x17ca1b8c1a10582 0x8fc2f882b91006) (w 0x3cc099450784ea 0x19f41f58597079e 0x86c0ed858506a6 0xdc42db85070e2e)) (q (w 0x3ce16581a10742 0x16141b8884d0b6d 0xd2c1a985a90bee 0x114440f848907a2) (w 0x13942ae86d9040a 0x12fc2b286a50ac6 0x18a099c26b0942 0x165c2fb86f100ee)))) (q (q (q (w 0xd2c2f985850b6e 0x5440a2814f068e 0x13241f683eb0536 0x180c07985a907a2) (w 0x159436c86a50266 0xe8425084bf0aba 0x17c2031c2cb04d6 0x17cc38b82b904ee)) (q (w 0x1de12282a50562 0xf44079c4a109c5 0x18c14b80770b52 0x14aa031c26b0742) (w 0x18c12841338e5a 0x17ec30486050c0e 0xc1c0d2843680c7 0x12a4253836284a3))) (q (q (w 0x10cc21881588953 0x19ac14f829d0536 0x207c26284bf0976 0x149c2bd84a10992) (w 0x14ac32f85290db2 0x141e438859682b3 0x14de21982710981 0xb040a487790be1)) (q (w 0x15de25086068293 0xd461a884310915 0x14a436c85770991 0x141a331c2c9052e) (w 0x16a415c806d029e 0xa8415685f30e36 0x17dc2c2821f0e2e 0xfb41f5834b06a6))))) (q (q (q (q (w 0xb2416681d90cc6 0x2e41c083c68a0f 0x542ea85eb007e 0x17c409c8755019a) (w 0x1c6c15c866f0212 0x16a415282ad0be6 0x181a331c3cf07a2 0x1b6424584c9096e)) (q (w 0xfbc296852909ca 0x87c0a2858506a6 0xa8415287170b52 0x76410285b70e36) (w 0x198c2838297059a 0x24428e44b78592 0x1cb607d813d0346 0x1cac1d48597019e))) (q (q (w 0x198c28384b70c0e 0x182430282cd0592 0x214a25bc0630bf6 0xd4425f85850952) (w 0x139432f821b0a6e 0x14b429587170b2e 0x17c41f6827504f2 0x17d42fe82c10292)) (q (w 0x684102826b0ba6 0xae440685a886a3 0x9d42cb85f1029e 0x86c09d871704f6) (w 0xd4c2fb858500da 0x4cc1f683eb0696 0x68430383510b6e 0x25a1a8c26b0596)))) (q (q (q (w 0x9f4036871703be 0x16dc2c285970bee 0x5440a783470696 0x4cc1f683eb0292) (w 0x91403b85a90c0e 0x1b61358351058a 0x4c40ed808f0449 0xdc42db81090cde)) (q (w 0xb2c0d086070266 0xf3c1e886630b52 0x1b6135860500da 0xe6407b83810175) (w 0x44c2ea80190022 0x1a5c378813d020e 0xb042f985b7019e 0x9ec13c85f10572))) (q (q (w 0x1cac1d483a30b2e 0x182425b806d0c0e 0x56a00cc0630bf6 0x1662031c01b0152) (w 0x187c36a83a9019e 0x10cc1b1406d87d2 0x45c1e640778862 0xa4c1208294811f)) (q (w 0x3400586c8819f 0x43414940f78c2e 0x4ce00380f6820f 0x80a033c0670401) (w 0x1e2a0a4c7d9031a 0x1d8410141db8706 0x2b41e243518402 0x1ec1a143718796)))))) (q (q (q (q (q (w 0xe6628f873c8703 0xede1db82d70775 0xb32099c6170265 0xab407b43bb84fa) (w 0x9ec16440f78562 0x1e52283c2ad096f 0x135c1a08343064e 0x1a5e15682c88cc7)) (q (w 0x1b5615882ad0265 0x26c0d5830b0fa9 0xc2e32f866a8357 0x4ca395c17d03f9) (w 0xa3a39ec2a30542 0x161a3bcc2930156 0x1b223c5c61d069e 0x4ca3cac0a50fb6))) (q (q (w 0x1bea3ecc27b04fa 0x5442d2480389ae 0x204621685ce901b 0x21361cb80630739) (w 0x21b6053801502bd 0x83e0b5820f0e49 0xf322aac5550935 0x35c3c948718222)) (q (w 0x21ce053815e8f27 0xf341e5837f0655 0x1041a8432b85f6 0x6ec41648758406) (w 0x21e623984d890ef 0x80a43dc18306a1 0xc6243ec15d02b6 0x160c35f407180e2)))) (q (q (q (w 0xbc623d82f08633 0xd022c1c2ef0851 0x992195c3450656 0x62c0b6819b0466) (w 0x81c2c4487f8d26 0x220e22784489103 0x1034207880f0c9d 0x221e10e884a910b)) (q (w 0x21fe43f80170d25 0x128e25184a50d65 0x222608880a9027d 0x222e06d80d50d39) (w 0x14441e5837f06ed 0xc00480e28a23 0x98c06d8872911b 0x1d0c263488f84ce))) (q (q (w 0x5ac0cc87648e87 0x98c06d818b02da 0x21741fc489184ca 0x137626e881e90bb) (w 0xbd2449c2410465 0x1c4020888d0e3a 0x4ec09e847f0006 0x1240258748912b)) (q (w 0x1114194844c8093 0x11361a7848a8653 0x225e16182bf0b71 0xf6618983d90795) (w 0x196c19d81ed0835 0x1a44cc2e70e16 0x15a244dc2110416 0x71a44ec2110416))))) (q (q (q (q (w 0x1c357489f83a6 0x1aba450c62d0016 0x1bc35088a38572 0x79409c813b0196) (w 0x229e03a813c914b 0x228c36448a98196 0x22a4455c1151147 0x1aac2dc48ad914a)) (q (w 0x22be08886ee8d57 0xafc3fd48b1915a 0x8a415d85f08ff7 0x632114c2790ff6) (w 0x22ce0ff81fb08fa 0x1c0ae815b03f9 0x1bc2e348b58016 0x22de0dd800b1166))) (q (q (w 0x22e600388a90b8d 0x14340ae815f0ef9 0x4cc16088b9116e 0x3437885c6916f) (w 0x22de09982c1116e 0x20fa2acc6a50ab1 0xec409483f8362 0x20fa409c1ff03fa)) (q (w 0x9ec13c88b70546 0xafc38b483f84fa 0x20fc165873d0546 0x20fe13e827b04f2) (w 0x8a641f82290595 0x22de16082bd0c15 0x229445b86ef0d55 0x1aaa377c8b70d56)))) (q (q (q (w 0x20fc11488b7115a 0x8a4377811104f2 0x9e441f88b70d56 0x1bbe00688a08453) (w 0xaec3ec820b0be1 0xa3241fc2790572 0x4ec0f7806f02be 0x229608b86f11152)) (q (w 0x226c005800d0a19 0x4cc16088a50b8e 0x9f413d82790416 0x8a441f848d058a) (w 0x1f9644b87e4914b 0xa3608b82310519 0x1c5c0e886f10fca 0x1bc414648978fca))) (q (q (w 0x225c15f87d903a2 0x20fc24688a50fca 0x9ec13c8229058a 0x22dc355422984fa) (w 0xa363bc881284f7 0xa4a246c00d1169 0x4342d2428d851a 0x1c005850c8ef3)) (q (w 0x1f662e3800d0b8e 0xe2626783890959 0x225e2e8883f89a6 0x12f2452c1190529) (w 0x1c8c3a787538ea6 0x12f245ac5cf044e 0xa5c3a788b98e86 0x174422888b5051e))))))) (q (q (q (q (q (q (w 0x22d62e7842d0b96 0x22e229cc2e70a71 0x83a45cc451085a 0x128445c420f88e6) (w 0x22f623981fc9177 0x124424a832d0e7d 0x1bc03a8168865b 0x215e42b84be8e7f)) (q (w 0x1d5245fc2ff05e5 0xa3a460c2690156 0x66c0fe48c3848a 0xe2441e48c58342) (w 0x13621c4c2ab08c2 0x1dfc256483d84b2 0x231e05582688eff 0x4fa464c465041d))) (q (q (w 0x8fc46148cb80ea 0x6840cd81fa9187 0x12ae3bf84aa919b 0x323bfc1150d5d) (w 0x1be2467c10f0c5a 0x214a468c0df0222 0x53c2cb48d3840e 0x53c2d648d58b52)) (q (w 0x45446848d78b36 0x236623e84d891a3 0x4e23e9c3530fa5 0x1f4a468c0df11a2) (w 0x17ec30287d382a6 0x181c2cb85850c02 0x2344002869291b7 0x4f246ec0df0966)))) (q (q (q (w 0x234406f88dd002e 0x1bc3bd813e91a3 0x1d403788a291bb 0x228415c813291bf) (w 0x4cc15c862c9143 0x37445548e1801a 0x4f409d80d71157 0x116c24848e391a2)) (q (w 0x1d43a286a091cb 0x234415d85f111c6 0x158441b46a18572 0x1d6c09d45618432) (w 0x228c02085d8906f 0x4f409d80d701ba 0x238e3a288de8bb3 0x9443de45d98bb2))) (q (q (w 0x9141658219086e 0x1772128c1a904fe 0x234430587fb11c6 0x43c3a845dd8d42) (w 0x1ac037800e8d43 0x374465475180ea 0xdd439c87928f7b 0x6ec08b87bd02ba)) (q (w 0xf441f94375837a 0x37c37c43f3869a 0x1e4e1ba85dc8e73 0x22cc1628873051d) (w 0x233406e80df0226 0x17743c9813d0276 0x22ce08b85dc8ff7 0x22cc09c88730529))))) (q (q (q (q (w 0x1e4c3fd807500de 0x45c3de47938bba 0x17c03286f88f7b 0x11d4213406581be) (w 0x175415f86c88ff7 0x232e06e88269167 0xa4a39cc7391165 0xa4e089813b007a)) (q (w 0xa52465c8cb0bb9 0x4ec01e87410462 0x1ce4089813901be 0x177435087931196) (w 0x184415f85f88463 0x4ec43682908e73 0x8a4446811710db 0xcbc02948cb8462))) (q (q (w 0x1f9204cc0930132 0xf3c079432f822e 0x238e1d38775119b 0x38c31080a90c3e) (w 0x232c00a8297054e 0x9ac19781390276 0x16643f282310e72 0x1e063c088e78452)) (q (w 0x181c30480a911c5 0x5414b82a701c6 0x1e0409c813b1196 0x1ce447382bf0b2e) (w 0x1f9413582290462 0x22cc01e882c8e73 0xc543ee807e8f03 0x2a405383cd0d86)))) (q (q (q (w 0x5439c87810012 0x1c5c3f281390276 0x21b23eec2a10546 0x243c0486d8526) (w 0x1f9409c813b002a 0x2a43c186c28f03 0x1e04364887300fe 0xafc39e82cd043e)) (q (w 0x4ec00a886d0fba 0x1b0e39c87e50272 0x153c19d82f70915 0x22c27484ed0e16) (w 0x1b0a276c34f004e 0x1d42af432f865e 0x1b2615082c88d87 0x230a361c6c3065d))) (q (q (w 0xcc4233473983e2 0x134426781bd08cf 0x1e06123873d9186 0x1b8616486e10599) (w 0xa043c1c5990452 0x226a3eec32f03ca 0x8a416685c70d92 0x1b0c3ee82c10b26)) (q (w 0x8a416646c3865e 0x82c36487d88fbb 0x164c11487dd0422 0xb043c147dd865e) (w 0xcbc0f282810fba 0x1f76089813a8f07 0x7bc436c15f0529 0x45c459c2cd00de)))))) (q (q (q (q (q (w 0x157c378832f0452 0x4e405487368abf 0x232e14a81bd0de3 0x238e087807b00de) (w 0x43c47188730271 0x157c197806f0b2a 0x4ea471c6c30f06 0x1f742ca48e7821e)) (q (w 0x238c36187830abe 0x157e3c188e311ce 0x1b0e3ec82c10265 0x4e407187931165) (w 0x157c072832f00ea 0x12d23c1c1170276 0x12323c9c1770846 0x1f7615182a1118a))) (q (q (w 0x232a459c8e70f05 0x1ec3c1810f0012 0xee2459c32f1166 0x2437847bb8f76) (w 0xfdc3dc87ba8de3 0x22cc05381388f77 0x17323c1c783021e 0x1382459c61d0582)) (q (w 0x157c0a082970752 0x16ac153862107a2 0x138616582a50582 0x18642b088b91165) (w 0x135c30f8621096a 0xe9c36245618c36 0x108c30882e10182 0x5dc2508561095e)))) (q (q (q (w 0x187c31086c302de 0xcbc40184d70582 0x9ac2af82a7052e 0x184c16681a90336) (w 0x1b0c160861f09c2 0x1e0c16582a30542 0x15861e7877489c3 0x186423c88bb0c35)) (q (w 0x1364239847d1166 0x187c166826b09c2 0xa5c19782c10c42 0x13863c182cb054e) (w 0x1724362c8b90b95 0x11cc23e84791166 0x12fc1d385c08eeb 0x15cc210865f095e))) (q (q (w 0x114445c84c70b92 0x172c0bb832d1166 0x1d3c3ba88c5037a 0x16e42e7826d0ba2) (w 0xcbc196c1a90336 0x1b0c15382970abe 0x1e0c16582a30542 0x14ba2dcc2cd09c2)) (q (w 0x214c33e84a700ee 0x1de0a683530d0e 0xa8416481190e81 0x16e410582110d86) (w 0x1342253c783065e 0x91c233c4cf08ce 0x46608c82908a5f 0xcbc0f282810dc1))))) (q (q (q (q (w 0xea442945b98582 0xd3c178860e8dc3 0x19dc30c872f068e 0x10b43fc42f188a2) (w 0xd1c1e786190942 0x13641fd83f7095e 0xbc41d083a70c22 0x186c22886e10c26)) (q (w 0x6f40dd81ef02ba 0x9ac253855f1186 0x161c39c82050c3e 0xcbc10c88b3042e) (w 0xf3c26e42f18f06 0x12841fd83f90742 0x186e1d083f689bb 0x51c178873d0c41))) (q (q (w 0xcbc10b82190b0e 0x91c0b882c10abe 0xa8416582a10b72 0xb061e7868a828f) (w 0x138410582110d85 0x51e3c1832f028e 0xbc615087810591 0xd1c1a787ed0b7d)) (q (w 0x139421e8489061e 0x13862b685750a7e 0xe842448661097d 0x114426e83f7068e) (w 0xea40a988528b73 0x207c1e785b88cc3 0x6ec0ae84e10e9e 0x1ce413584a7035a)))) (q (q (q (w 0x172c22886610b86 0xb242e782f10ba2 0x82c10886c30542 0x85c2c082191166) (w 0x51c2af8205065e 0xb2411f828f0f06 0x82c10886c30542 0xa3a0ddc783065e)) (q (w 0xb2411f81bb0cf2 0xa840a381e50502 0xcbc10582110d86 0x171c16041bb8f06) (w 0xa8419687d8847f 0xb3414b82a3054e 0x1e0c0a381bb0596 0xb7a0ddc32f0abe))) (q (q (w 0x802160c35d06c2 0xbe2178c0150036 0x7340ca823b0642 0x121c26384c5090a) (w 0x13241e78828832b 0x8cc24e857b0ada 0x736057836b0b96 0xbe6286801301f5)) (q (w 0x99413380af039a 0xe842e084b301a6 0xb541b441cd8b26 0xf40e3432186ce) (w 0x5ac462832d8402 0x121a197c1a10336 0xa9c163435d885a 0x116c3f9876c86c3))))))))) (q (q (q (q (q (q (q (q (w 0x125c237843486cf 0xe5c2e043698926 0x9f40a78592894f 0x1a8c15987d90b4a) (w 0x130c16682cb048a 0x157e1d385a689c3 0x1aca269c3cf09a5 0x14322d3c027004a)) (q (w 0x1cc03c83d706e2 0x171c3cf834506aa 0x1cd41664345862a 0x19e611480f88b73) (w 0x1a8e31a83a70b35 0x12cc30383a70bf1 0x1a3a361c5f10b2e 0x4f409c807500de))) (q (q (w 0x1652347c3a70b9e 0x4f401d80750222 0xaf434785930272 0x1a3e15d82b90d86) (w 0x4e403a806f0eb1 0x20da370c4b3027a 0x222c397c40100de 0x12cc2e086e104be)) (q (w 0x9ec25785d88dc3 0x16622ecc6e10c22 0x150a370c61f074e 0x35406d825f0e5e) (w 0x1b841d385cf0d1e 0xaf415d86c30bb2 0x165239cc2b90502 0x35406d825f0e5e)))) (q (q (q (w 0x1b8439c85930d1e 0x1b0c15e82810bb2 0x18422ecc2bb0572 0xc0c21b45dd8bba) (w 0x9ec37085dc8d1f 0x7ea2eec2b90502 0xd92370c2cd04ae 0x1043708219042e)) (q (w 0x234431f86de8e5f 0x225443e463f8502 0xe9c2a146df88fe 0x1b7c39787398b2a) (w 0x4f409d80d501b6 0x1b7e1d087a907f6 0x1ec035887906c9 0xe843d483fb0dbe))) (q (q (w 0x176414088d10c7e 0xe841fb87a90bba 0x1f640bc87148c7f 0x8640ec84030e42) (w 0x171c16482cd040a 0x6ce0d986e08dbf 0x1b8610580d90a1a 0x18445e807306c9)) (q (w 0x95c0b381d30dc2 0x82c165839b01b2 0xb8436f82750fb2 0xe9c2e083970fd6) (w 0x164c16f837f0b9e 0x176415e863f0b8e 0xd1c1fb87a90bba 0x1b121bfc3a107f6))))) (q (q (q (q (w 0xefc3a6844b0942 0x7842e085d1072e 0x1f641d382b303a6 0x9ac13a82970b9e) (w 0x17241d082cd0596 0xb2420384d88c7f 0x82c3ec86c584ea 0xb642c985cd0c7e)) (q (w 0xb64362463f8d02 0x178400687388d03 0x764340889b0016 0x1b1616c82c9059a) (w 0x1d406d81830041 0x4f410581b28043 0x1a720d9c06f0016 0x8438281b30e72))) (q (q (w 0x18fc46886c504ea 0xd7c18182fb060a 0xfec1fb837f05b2 0x176415e82810742) (w 0xe9c2cf40218bba 0xe9432543038746 0x1902181c3030b46 0x16721bfc5cf11a2)) (q (w 0x164a2cec63d0752 0x167446885c30752 0xa04010830306fe 0xb32010c5dd057a) (w 0x167e108837f84ee 0x2302010c5dd0042 0x11e426c45a381aa 0x44408a815a8c7f)))) (q (q (q (w 0xc0c2ce86408d8b 0x167637c869c8607 0x7ea320c47d0e39 0x131a34ec17b0422) (w 0x14ec20c44e789ce 0x82c15982c68a77 0x1b860f0848c8dbf 0x8ca38ac03d03f9)) (q (w 0x1c761338263014e 0x1a0a390c17b0fb1 0x181c1d385f901be 0x19d43d483fb05be) (w 0x181a397c5ff0742 0x165c39785fb0752 0x17642ee80210e36 0x1c5a010c2bb0502))) (q (q (w 0xb340ec82490346 0x33433c80fb0592 0x176611483a10be2 0x4cc124806d0cf1) (w 0x2ea036c3a10c26 0xac051812705ae 0x19e407d81390492 0x85c454806d019a)) (q (w 0xb2416682110416 0xae415d83a10bb2 0xaa036c0210452 0x84410b80fb860a) (w 0xfec1fb82cd0256 0xfea093c2291152 0x1c4c16f8133860a 0x17fc2f886750f52)))))) (q (q (q (q (q (w 0xaec1d0806d024e 0xaa036c0210572 0x19e407e80d10266 0x82c10b87d90492) (w 0x8a416482cd0422 0x17041d185ce8267 0x19e42ecc0d305bf 0x84410587d90492)) (q (w 0x170c11482c9059a 0xb7a099c3a10266 0x4cc01042df8966 0x1b438d82bd0d56) (w 0x34c2e040218502 0xac415687d880db 0x177638a82008267 0x19e616a87d10d51))) (q (q (w 0x1aae110821d0fb1 0x123238ac2e70dad 0xf3c1e4472f82fa 0x1cf61ee868a8e73) (w 0xb061ad82c10449 0xc42202c40d0809 0x51c45b431183ba 0x1d06257880e828f)) (q (w 0x15a23acc0df1115 0x11f43954569801a 0x32e06585188e57 0x9ea3b6c1731191) (w 0x11b4472477591be 0x160e23d85828f03 0x10223c1c8e11141 0x5c41c44409881a)))) (q (q (q (w 0x1e7e002883a8713 0xc620a4c47f0291 0xe0c33143198966 0x1bc608886f08cc7) (w 0xd8a3d2c0030f49 0x11dc3e543638816 0x102e20584a88f97 0x20a1f9c14d07e5)) (q (w 0x2012040c0810006 0x12bc2c14083895e 0x160e258879e8953 0x83a32cc6590cc5) (w 0x2443b420f82e6 0x1bbe31686ee8cc7 0x128431083db06e1 0x17c43ba8021097e))) (q (q (w 0xdc618782b90576 0x9ec1c8836b10e1 0x122444187928f3f 0xb3410281ef03e6) (w 0xe14215837104d6 0x8426b838d0c3e 0xb8415c82bb0be2 0x1e4e2ad8545061e)) (q (w 0x187c30c842d0709 0xae40108611095e 0x1c0a3c9c7930fd7 0x146c2908393017a) (w 0x1a423f6c27b0676 0x1e4c1b8861d04d6 0x1dd43f6861f0ab6 0x1a7c01080570be2))))) (q (q (q (q (w 0xdc615c827b0576 0x128419787810c41 0x1cd412284bf091a 0xb2c135822904a2) (w 0x17c40108219059a 0x94615c86170576 0x58c1e7832305a5 0x10fc10484830f76)) (q (w 0x53402484230112 0x16ac197819b0e56 0xb2c12282b5091a 0x18542eb860d0c2e) (w 0x166421584d709d2 0xb1442184888413 0x12943108209040a 0x12fc3a5849f0942))) (q (q (w 0x151413582290e6a 0x10cc0358587013a 0x135c128861d070a 0xe3425a83710ab6) (w 0x1fb417482e305c2 0x8402b85f10eea 0xae413d82bb0d3e 0x1cec1e983628413)) (q (w 0xc8e15785ab0c42 0x122400686d5046e 0x8141058211052e 0xb8c10482cd0592) (w 0x175c30686170fda 0x1a7c02b856d0a8a 0x10cc15d85f10eea 0x135c128861d070a)))) (q (q (q (w 0x8415c827b0ab6 0xae4128861d0fd6 0xae430f84d70ab6 0x7cc42f848a8413) (w 0x1cba171c47d040a 0x109c1148735048a 0xb8c21582cd0596 0x11f4128861d070a)) (q (w 0x1fb417082e70c32 0x8430f87450c22 0x15c2ad85450c2e 0xa0413d87750d3e) (w 0x94615c82bb0be2 0xb34164821101ed 0x5442cc85ab0452 0x1d401083f102a6))) (q (q (w 0xaec2f8806b0b0e 0x3de15c828104f6 0x3dc309820904a1 0x82614085270572) (w 0x183414b82ad0645 0x1882128c2370bae 0x91c25f84cf0942 0x10cc12882c904d6)) (q (w 0x113c15c80210862 0x6c07142518c3e 0xb8e16682010452 0x11cc10c82cd0462) (w 0xc8e09e813b014a 0x6c23c889f03f5 0x8c4071888d05c6 0x29416682cb0452))))))) (q (q (q (q (q (q (w 0x9ec171c13d0276 0x15b42ad825086e3 0x82c10887830912 0x18741b882050916) (w 0xaec2f882090646 0x151415c828104f6 0x17c4458827a8413 0x94614082b90576)) (q (w 0x16ac31080770c3d 0x183414b86d5055e 0x1e0c11b86150bae 0x8142cc820b0422) (w 0x187410b85870042 0xa0415d85f10432 0x133c31040778572 0x10c421984bf0816))) (q (q (w 0xb2413582470c3e 0x139432f848b00ee 0x214c296852b089e 0x9442cc81530cfa) (w 0x8442c3861d0f06 0x81410b82190416 0x183415d85f10042 0xb8c15c82810bae)) (q (w 0xa0413d82bb0be2 0xc3436940778572 0x1f343108321099a 0x12fc21f849f0942) (w 0xcbc30f83b70846 0x6a40cd81a70e56 0x9ac17086170042 0xb9c30c847d0452)))) (q (q (q (w 0xa0413d82310c22 0x17c4104870b0676 0x1e0a0d3c2b90576 0x8a412281a70b72) (w 0x1ac03d82cd0596 0xaec34f80570be2 0x14ac32f828104f6 0xae4309807701ee)) (q (w 0xc40e78748834f 0x2240118031832e 0x122c11b81530116 0x18743c185990912) (w 0x864105821104a2 0x13bc27281a7040a 0x2742c385330a5a 0x1dd403580f70672))) (q (q (w 0x184c03b80570d3e 0xaec2f8828104f6 0xae430a85d70c1a 0x222011c2090e16) (w 0x1e7a018c08b0062 0xce4187851f0042 0x184405e82090e16 0xae4140827b01ae)) (q (w 0xa0413d870300ef 0xa0413d87af00ae 0x1b9c18f83648113 0xf3c05b87b907f2) (w 0x234091811d004e 0x2760a684ef09f2 0x188415788670591 0x1544244844f08b2))))) (q (q (q (q (w 0x13ec0248299013a 0x81430a85d70c1a 0x86430e82170b0e 0x82c1088783046e) (w 0x1dd409d80ff0666 0xae415d85f10112 0x276140827b0046 0x842b385370c3d)) (q (w 0xaec2f882190c3a 0x1f2430f40d78572 0x136c04e80d709ea 0x2f42eb860d0042) (w 0x9ec0448775027a 0x161c0a6805900b6 0xaec2f88281042e 0x13d407640598572))) (q (q (w 0x161c010802501ae 0xae415d85f1042e 0x9ac3af811c804b 0x13e407680ef010e) (w 0x9ca04ec14d09ea 0xf4c28584c90816 0x188422c836309fa 0x9ac1648297055e)) (q (w 0x187430a85d70c1a 0x8443c182370432 0xae415d85f10416 0x135431040d78502) (w 0xf3c14b829b0592 0x13c427b811f023a 0x9c04380d701de 0x53410582110f06)))) (q (q (q (w 0x85c2c3809d0af2 0xa0415c82bb0be2 0xb4a013c44f0042 0x187c1c8843106de) (w 0x9ec01082310c22 0x86430e86150c1a 0xa0415c82bb0be2 0xcc17b8512810f)) (q (w 0x484310878907a6 0x21c1648297055e 0x13ec0b184df0a2a 0x13dc046804d0096) (w 0x3b427984f109d6 0x1544244848b004e 0x1640598025013a 0x175c3068021029a))) (q (q (w 0x82428f870b0c2a 0x187410b8587040a 0x8443c182370432 0x3fc09e80bd0416) (w 0x17c404487750276 0xa0413d82b90576 0xa04337827a804b 0xce14d80f2804f)) (q (w 0x1f0c1e28621079e 0x184430f839106d6 0xb241358231048e 0x82c10887830042) (w 0x16ac13d813d017a 0x17c41408775004e 0xd8a025c2b90576 0xdb4079870704e2)))))) (q (q (q (q (q (w 0xdac1e283cf0942 0x175c30680210722 0x9ec09e80bd046e 0x85c2c3814d09da) (w 0xa5c10c861d040a 0xc3c02582af0c42 0x9c2d580250672 0x1664044870b0eea)) (q (w 0x1e0c104851f0046 0xaec2f8820b0422 0x9615c861f0502 0x4f401288ab0c21) (w 0x2243ba827b0276 0xae414082bb0be2 0xd5c18a8350804b 0x38c44682e10036))) (q (q (w 0x11fc010838d0726 0x1ebc15c82bb0be2 0xa0413d813d017a 0x1041778148804f) (w 0x184406e88a300e2 0x4f409d87af004e 0x94307869f08fe 0x147c15c82bb0be2)) (q (w 0x96140827b0412 0x92407a80c71159 0x22a416483b50056 0x1e0c0128229024e) (w 0x17c410b820b0422 0x9ec01182b90576 0x1dc3ba40238502 0x8c1b8869f00ae)))) (q (q (q (w 0xaec2f8828104f6 0xdc43ba87030572 0x9ec15d85f10046 0xcea011c2b90502) (w 0x1a52012c05b05d2 0x19641fc402788fa 0x13641a9861307f6 0x85c10c85870c3a)) (q (w 0xd1c30b847f0402 0x85c10c878a8097 0x183c02cc371009b 0xa0415d85f10096) (w 0x8a025c0230572 0xa0415d85f100b2 0x1e5409d40598572 0x11fc1a1801f027a))) (q (q (w 0x9ec02580590c1e 0xae415d85f10502 0x1b82025c023068e 0x11cc24984950352) (w 0x187416682cb0f46 0x1ac0268587069e 0x8c1a3804b0d3e 0xa0413d85f10c2e)) (q (w 0x1c5a011c2b90576 0x124c20781e1091a 0xd342fd404b892a 0x6ac183858507f6) (w 0x77c0f0849706d2 0x11cc23887170bee 0x1e8c11482770096 0x8c15d82cd0596))))) (q (q (q (q (w 0x75c0e3404d868e 0xb1a02cc1fd0bba 0x123202dc48d04ea 0x1f12038c27704ea) (w 0x60c362407781aa 0x4ec23982010046 0x9ac2608606810f 0x119426586088113)) (q (w 0x9d438b408d889e 0xb2c158809d84ee 0x36c2da40b3859a 0xaec09d8087027a) (w 0x197c33d40878046 0xfc4046852b0922 0x8a404e88d50c0e 0x134011802104d6))) (q (q (w 0x1a1a046c2bb0b52 0x140c540c78942 0x23416640d78466 0x103c2088490811b) (w 0x208c0c2843481bb 0x74c0f081fd0922 0x3743d1848d0046 0x3b60da817681c7)) (q (w 0x12c40c281fd0852 0x3de411820f05e6 0x3dc22f883d00b1 0x123407182c70462) (w 0x37401182810f46 0xdfc043807500f6 0x2cc04640598046 0x23615d80590046)))) (q (q (q (w 0x12c3d5835f01d1 0x1e8c114823104ee 0x8c15d82cd0596 0x2342fd404b80b2) (w 0x12e15d80590096 0x1400485b50e6d 0xe4c1b580bd10fe 0xcec28d8521071e)) (q (w 0xb3411885f905ce 0x11b423886010bee 0x12c26b846f08e6 0xaec140808700ae) (w 0x12e02680230042 0x6140fe81d30595 0x1c940f082ca809b 0x9dc2e3847300e2))) (q (q (w 0xaf4011804b0e36 0x11cc038804d0502 0x12c38d82bd0b8e 0x83a025c0230502) (w 0x11cc0f081d30d76 0x6140bd8724809b 0x224c130405988e6 0xb32043c005002a)) (q (w 0x40c3aa404b8096 0x2ce228843a811b 0x99c13180a71125 0x38e25888d8814f) (w 0x3de21082ff086d 0x3dc20680ed00e1 0x12c4025826704ee 0x47623e81fd0046)))))))) (q (q (q (q (q (q (q (w 0x9d43ec80ed01ed 0x57413180d504ee 0x177408e801510e6 0x12c423e820103fa) (w 0x3b60258023057a 0x1c43ec80750bc9 0x177a08ec27504ee 0x3543ac839305ce)) (q (w 0x2cc2e8411f817a 0x12ac2ad86850a7e 0x75c26087230b96 0x1f6421681b503a6) (w 0xaf42e685cf0b92 0x2ce0d6804b0042 0x4e40e981110239 0x9d412d80b30596))) (q (q (w 0x1364166826b04ee 0xaf410081fd0bba 0x2a059c0ed0046 0x36c292806f0f36) (w 0x1e8c2d182770d26 0xa0432982cd0596 0x12c05984d70046 0x202403a8524823b)) (q (w 0x1040fd4123827a 0xe4a093c06f0276 0x526173842d0732 0x1d642ef85430a2e) (w 0x8c01080bd01b6 0x168c13581270d26 0x3b40118281059a 0x474059847f09ae)))) (q (q (q (w 0x49e1e7833c823b 0x1e843c384850b86 0x1b6427285d108a2 0x1f642ae85630566) (w 0x9ac13b82970982 0x10b416682cb0f46 0x173c2e485cb0b7e 0x11e423f811d0b9a)) (q (w 0x8415e80ed0166 0x1f52059c04b0046 0xb2c1ce81df075e 0xd2c1a785c30b02) (w 0x217422340ed868e 0x11442e584790e8e 0xacc1d783ab0ba2 0x171c165839d03a6))) (q (q (w 0x6d40f1411d889e 0x1144099804f0b96 0x13840a785d10b4a 0x170c33e83f10b02) (w 0x3b4242844f023a 0x139401082e70b82 0xff42b286a50ac6 0x196c20d82e10832)) (q (w 0x173c21681790ab6 0x6142e4804b0b9a 0x8a42c9825904ae 0x2cc0bd82750fb2) (w 0x16fa027c2bd0046 0x130412c804f0e02 0x17342e7842d0042 0x2cc0c285c90096))))) (q (q (q (q (w 0x1fbc16682bd0046 0x3b603b800c809f 0x47606a882f0ea9 0x4e409e803b02b5) (w 0xb3412b81830e06 0x13e02780230166 0x2ce010829b018d 0x62063c68d0b81)) (q (w 0x13c15d84c30096 0x3a446687b88097 0x8a411882970f56 0x8402582cd0596) (w 0x13c30382810e36 0xacc04e404b8576 0x180a099c2cd0596 0x4cc30441638f3a))) (q (q (w 0xaec02780230096 0x13e0c0871c8097 0x111422180450385 0x12e3f7804a8267) (w 0x8ec27d85011041 0x1e2422c84c90506 0x105415d85fd0ba6 0x65e02582050912)) (q (w 0x165c11e80b70d65 0x99c0a880cd0242 0x16a410f81990b0a 0x174c16482b510b2) (w 0x2de13585f50bfa 0x1614012826f0061 0x165c46a83390202 0x16a410f85f90dee)))) (q (q (q (w 0x152c40580cd00ae 0x4e409d82b510b2 0x12c10280230592 0x17f42e982810e36) (w 0x3fc15d826b0bea 0x1c6c2298455016e 0x13bc01184b10502 0xaec304853309f2)) (q (w 0x15ec36c8197104a 0x122421984310972 0x12c102852d09ca 0xfac29485270e16) (w 0x12c415d81630042 0xbc28740258046 0x1b2c05e880b0b2e 0x66405d858504ce))) (q (q (w 0x114c08e821f0346 0x180c157885907be 0x136423a84cf099a 0x12c42fa85fd0ba6) (w 0x133a018c5a9089e 0x1c6c0118031058a 0x113c29984f50502 0x12fc2058609093e)) (q (w 0x1394244852b0cbe 0x81401083eb0a5a 0xaec2fa85d30096 0xc415a84ce8063) (w 0x12fc24f840b0c12 0x174c2198431004a 0x14ac32f82bb0bea 0x14b42728489089e)))))) (q (q (q (q (q (w 0x12c102802107d6 0xb22012c2bb0c0e 0x86c42c8031813a 0x3fe00c80b7843e) (w 0xfa424083530b0a 0x3fe1f480fe8203 0x5b4090c1990e39 0x12c404e822502c7)) (q (w 0x8c02582810902 0x134c00c41978576 0x3fc0cb81d903ba 0x8c1f48101004a) (w 0x9624082bb0096 0x151c0cbc6d9103d 0x12c10281a78f12 0x6d640e80228357))) (q (q (w 0x180c0d5834709b9 0xf3c303826b036a 0x8c43d580e90f72 0xa0438d82bb0452) (w 0x6ac1ed86088357 0x8c43d580e90f72 0x12c0ec82c90452 0x942fd82810e36)) (q (w 0xabc09041ab8576 0x8c258804b10b2 0x48615d82810592 0x5dc20f82fd03b5) (w 0x1e9c01c8094836b 0xee42c2830900be 0x17dc2a580cd069e 0x17540da847b1012)))) (q (q (q (w 0xd1c1fd83f90b06 0x1e1c2ba84e50912 0x12c102860308a2 0x12c408e86750bfe) (w 0xa0438d82c9052e 0x8c04e81210c12 0x8c258879d0576 0xfe40b182c080bf)) (q (w 0x6ac04e805f079e 0x12c01285fb0cea 0x12c415d85ff0502 0x8a012c42b0046) (w 0x9430280959032 0x2cc30340258576 0xc1c01c87a48167 0xada01cc05f0f4e))) (q (q (w 0x12c16481d90242 0x40424541218502 0xaec02582050046 0x840444163804a) (w 0x3fc42a40898576 0x58c2a786a507e2 0x8c01086050202 0x17ec2f482bb0096)) (q (w 0xaec01184b10b52 0x181401c822481ff 0xfec1fc83cf012a 0x99440580cd0582) (w 0x3fc33a82c90482 0x12c090816d02e2 0xaec2ff82810e36 0x213a01cc0230962))))) (q (q (q (q (w 0x161430284e5089a 0x22410d821d0ac6 0x12c1028039013a 0xaec01280230962) (w 0x152432f80888073 0x17ec00c81630fc2 0xaec3028039004a 0xf3c2f5880a804b)) (q (w 0x1c4c02f82670172 0x1c5c0d181a50332 0x1a5c08e82c903b2 0xe401184b10096) (w 0x19d4140871b0c0a 0x1ee202fc2bb004a 0x8c43d580e907ba 0xe4012805f0452))) (q (q (w 0x9615d82810e36 0x88404e86970e2d 0x8c01c8025043a 0x20c2012c2bb0096) (w 0x20ca01cc5ff079e 0x124092405f8cea 0xe4c05f80e70186 0x1f040a685f705ce)) (q (w 0x3a43e882fd0b2e 0xfec247846908ba 0x10ac217805f0582 0x13e428f865f0976) (w 0x3cc2bc856d0ae6 0x17e425080390992 0x224426b84b30c0e 0xb2430482970482)))) (q (q (q (w 0x17fc010867510ca 0x18042fa85fd0ba6 0x8dc1118585004a 0x88438b86970b52) (w 0x8c025821d013a 0xe615d82810e36 0x161443280b30c11 0x1c5c34b85a90446)) (q (w 0x12c10e809d0442 0xaec01c85fb0046 0x9ac11488da8073 0x181a024c0250576) (w 0x14b4272848b085a 0x1f842d481510f7e 0x2dc2c283530092 0x8c01085fb0032))) (q (q (w 0x94300804b040a 0x12615d80390c0a 0xabc1fc87b90d8d 0xdc03f405f87b6) (w 0x1d540978719010e 0xf74084866f0e26 0xadc10f81a30332 0x1cea044c1d90e2e)) (q (w 0xfe41e784a10ad6 0x181c044816d0582 0xa5c0ec805f0c12 0x181430085ff0592) (w 0x16a4019860880bf 0x1ee41e783dd07b6 0x8c43d5860701d2 0x19d402f826b0452))))))) (q (q (q (q (q (w 0x8c01080390092 0x94140871b0096 0x60c0ad40258576 0xe618b8033911e) (w 0x11436d82570405 0x21f2024c7910fb6 0xc54281875b0306 0x21f202fc6db0786)) (q (w 0x1b6a044c0d501b6 0x1ec3ed80450dd6 0x17a04ac79108fe 0x8c14080950112) (w 0x16043c8847f00f6 0x9415e804b042e 0x8c076803880bf 0x162c2c782110416))) (q (q (w 0x9402582170b02 0x22409e4039857a 0x17c01c80490113 0x162c03d847f0f22) (w 0xd4c1a582170b02 0x940258023057a 0x11fc0444039868e 0x36c007404980f6)) (q (w 0x168a02fc13d0f5e 0x25602f875103e6 0x1ec0f985a30bbd 0x36c2ef40b380ea) (w 0x2de024813d0f5e 0x2da05fc0ed0065 0x8c04a834f0166 0x12c10b80250096)))) (q (q (q (w 0x1a041dc4095804a 0xd3c2c740b38706 0x1e4405981b30c76 0x234409d80cd0086) (w 0xa0409e83fb07f2 0x85c03783470046 0x12c01280950422 0x5e432e853c8167)) (q (w 0x80c05e863d0c8a 0x11436d867f0c82 0xe043c887db05c2 0x16341a7863908fe) (w 0x25403782170166 0x9402580230042 0x1dea04ac039068e 0x1bc09e813b04be))) (q (q (w 0x25426b80250046 0x17c1a780b6812b 0xd3c382800e80bf 0x2de13a82608167) (w 0x3543aa800d0156 0x2cc31d85df0187 0x12402f807503e6 0x82c10b80950046)) (q (w 0x12602580250422 0xfd42ad87850cd5 0xbd420d82fd0cb6 0x5e40f9834305c2) (w 0x84002822d04c2 0x82c3ec8275068e 0xd3c2df847f0422 0x9402582170b02))))) (w 0x10b425980390b86 0x8c25885c90b9e 0x2fc2bd0092 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028448957264014187361744988487686),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1135039062526509102),(16,729147),(17,1491003),(18,1425467),(19,15503909039),(24,846777346937946158),(25,74355727132373769107161226),(28,62128917192763),(36,87418758373435),(37,1441851),(38,8892181924474703437997),(39,74357461139832446100340905),(44,72846488521905530851418279),(45,589328374408359071930310295720),(47,9113367193178312679483),(49,116009685147786),(50,7932924197847889485967),(51,8781442908838572466311),(52,1139544861915447469),(54,6752219983841594097694),(56,71939498815634595640631468),(59,9076626847213997514899),(64,927837191354318991),(65,1040450275608510671),(67,57128607994349596349423751),(68,8781474434035494273162),(70,100615985537171),(71,115462278439071),(76,53199082445646305766228104),(78,833266548055834670),(80,65289816507438526236926088),(83,9076649366861603332262),(91,824258249557852310),(95,4990037318773565056524801614798986),(97,68915524001076346679976083),(99,1071957327232024606),(101,87421443252359),(103,102816485294234),(107,69520097627382948394500263),(110,132507124932784),(113,15503646895),(116,1013422079767593006),(121,4612231004565740683320),(123,74357793415438794904371366),(125,941344690761965702),(131,103366643761309),(133,846779545692643467),(140,103366643826835),(142,1107986675685122195),(143,6937094171059279853767361787912280),(145,8855225372736616546416),(147,15100256337),(148,121508115734677),(149,995414277253963912),(153,71939794188743396533059756),(163,1490975),(164,299615645461891783585207615510),(171,11289668611578937106450),(172,58654720914825514701912814031623962653),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,1917155),(197,1035923583082487942),(198,1035927981128999046),(202,34714767393885933500583382057903757640672481845282),(203,15385147573955225018460),(206,109962371203209),(211,37783396483988587360682032),(215,2028384577127457100133599765872650),(221,1532086),(225,837765199746654346),(226,1053937981860438154),(230,157905754193724624667463420554467457087853672249147416),(237,1026944424931434696),(276,1515673),(280,14429921439),(281,102266662445202),(282,102266796662930),(287,1013396787912482846),(289,1139531664621740211),(293,139104395952333),(317,12483739806),(326,8781496958631842013354),(329,103366643671179),(359,9335137998015148269772),(360,16040878255),(367,9113515818012256182302),(376,1071953480082710663),(380,4381456086801700660685045576581150),(384,120960642089162),(385,123159664853081),(389,15532703509397612847192),(392,130307833077937),(396,69521167552049472674644102),(398,1067481768373346442),(402,123709823754443),(404,1071985919098724522),(405,8781677113613797769358),(406,589330187723269991831885406374),(407,8781704123665549222057),(411,1715924790516842528),(414,15101296721),(418,589330491393710557471557533726),(424,71939720181062681064751242),(426,1026944424327389391),(427,932356186829086879),(429,1085492869623087313),(430,13577348635934797389872),(432,139100771778736),(433,2535581007851665260734022372622370),(435,1139543212648267957),(442,968376735967305887),(447,12282364073),(450,15200662114420969373776),(452,139103993028781),(477,11812544665),(492,129207717437594),(498,1139536065151606984),(505,2535600817008393658009086796701713),(512,1058442130840871051),(513,8523422686684984516783),(514,16577749175),(515,8818570591864337342639),(516,1071986468921237643),(521,16443449524),(550,13577312602188029493265),(561,1080994218402029740),(563,9335151511563211866284),(565,1135039063399170220),(582,71939498793112749145948328),(593,2454461270236994620042337027686434),(595,74356907845604320773586974),(596,1040455773166624934),(597,134706013634740),(598,16443408564),(603,12617949337),(622,68009751761874035709665336),(625,37783396497491139636985912),(626,3481969),(627,1670904189016703036),(631,3547409),(634,3547417),(639,14794739135668052885538),(641,120956950569102),(642,8412728728488557330644),(643,12147990681),(646,711649014735487006),(648,7896116293487090090123),(651,1035908187906162790),(652,87421241925767),(654,1080965077316993168),(655,3383639),(658,1080944184179867760),(663,76473413581726355199271084),(664,12987052816778924392473),(666,702641815480746012),(668,279807093713012229090033926223),(669,1715928639545819174),(670,31435871735624143372337174),(671,3383659),(673,80273610948728),(678,1053922586415644778),(681,9298010295746184970396),(682,197370122616882),(683,3449203),(684,3039585),(687,4464634531228745654297),(688,115461271478365),(692,1026919683100868776),(695,3039601),(696,1053937981860438171),(699,95665901183022),(701,3383667),(705,1040433780786192519),(714,684627416971264024),(718,6752183951195412414550),(719,12282355881),(721,1107986124788457619),(723,16617053857904990317674203731435069449),(746,783706608773414958),(748,55314186107630339586990110),(752,963869287847886934),(753,1008886590141939808),(755,16510673103),(756,16510755047),(757,990879339733221515),(758,20106865608529699711243525526577840162),(759,1135006073687965820),(781,15101296729),(799,16510705839),(813,3383655),(814,1035951067181686880),(815,3449209),(816,36574175493945280184918033),(817,842273197621723275),(818,3088737),(819,36573843403003012200005657),(820,36574286124865180886564896),(821,13872496542763753201752),(822,1026944424662982860),(823,10671595662),(824,129207180632271),(825,609139043659274608960014590150),(826,123709353738286),(827,309521583996834513706558095408),(828,1085492869622997145),(833,1108003719860527254),(835,37783211944479808718872593),(836,1139531662541144204),(837,125359426863258),(839,131957033410728),(840,16174743727),(841,9076635854412245549202),(843,12349513885),(844,118208171548814),(845,113811198828698),(846,824254950486122638),(848,118210050646163),(849,837753099548024890),(850,3514721),(851,16174743721),(852,132506252411081),(853,1085466478122352670),(854,1134987379708313724),(855,837749804301860922),(856,9298010295745849467036),(858,1040449725382910154),(859,15906341037),(860,37783396483988588098945098),(862,103366375375017),(863,968375087236792470),(864,16980418780),(865,9113475282316537806894),(868,12550865077),(869,824246153252077704),(870,9335065932173699252404),(871,12617900205),(872,16979976365),(875,29319698144468883111936022),(876,3416445),(877,932341340804694166),(878,7896057741189812011054),(879,139100570378413),(881,1661896989761962044),(882,1135006074023149614),(884,16980418748),(886,96217939001483),(887,837768498281513018),(888,128656686178451),(889,102816686686381),(890,139100771664026),(892,7932924192900087103622),(893,8781708627814328426662),(894,788217356300238987),(895,12550799533),(898,12282224787),(900,139103322128538),(901,3383631),(902,2892111),(903,16174776493),(904,16980517037),(905,1013410532143865992),(906,255044967790932805512935505942),(907,810743601982406702),(909,12483674270),(910,9076635854963142459558),(911,13208413754460270542886),(912,55314997863460324179689502),(913,1053929181136314398),(914,72846562344936464721510568),(915,102816619602090),(916,9076640358562769608851),(917,1040428282691272873),(918,594276507640440773854356512918),(920,16174768301),(921,36574175475925936020848688),(922,101717040799896),(923,1053957775351300234),(924,14094123101),(925,1711436585998450748),(926,125359426347162),(927,815247750492995727),(928,1044962122311327951),(929,1697925786780926012),(934,1884387),(935,138549069258782),(937,4464634540575668240434),(938,100615985512595),(939,977373487780929670),(942,3121521),(943,1507389),(944,1053944579265749130),(945,7932924206094562181166),(946,76169189653278357254930588),(947,113810125013127),(948,14020088509751603503133),(949,1071985919098314891),(950,1139543212312354989),(951,11476918411),(952,1040449725315375251),(953,797233351916126238),(954,837769597994287247),(955,1071952929991499918),(956,842260002138996764),(958,102816283967647),(959,6862904952982655254586),(960,1139543212648366256),(961,837769598330044584),(963,14020088508102268911676),(964,13577366650333239574576),(966,1026942225639637192),(967,74357350617011035043405974),(971,1076490069085864106),(972,13872514559909296537625),(974,16510705895),(977,1482928),(979,87421510361227),(980,15101264077),(981,123709421101208),(982,87421577486478),(984,1026944424864284875),(985,102815948423322),(986,1507501),(987,963886882047082642),(988,15101296841),(990,968376735967207559),(995,123709823754385),(997,9298240006267967553743),(999,13356005721448725102666),(1000,1026944424662892697),(1001,36574175471427282584936465),(1002,62871522110316104501043340),(1003,16510705871),(1004,810742502202261534),(1006,589328374445270579424108339370),(1007,1035925232752582790),(1008,16980050077),(1009,12550865053),(1010,12215238814),(1011,72542375296441073282678928),(1012,111611101790347),(1015,1441849),(1016,74357424237336549335089320),(1018,139100905914526),(1019,29319845722928921511723030),(1021,9076856557736384053414),(1022,12349472829),(1023,15101239504),(1024,12617965721),(1027,1612380482799722594),(1030,5829873742162616893457),(1032,711630870578782238),(1033,8781442908838840983698),(1034,72543851035965319772577936),(1035,15973802167),(1036,16175128759),(1037,139104060408025),(1038,15772475575),(1039,14020088512500718198876),(1043,12550660246),(1045,139104597409973),(1046,842273197286178962),(1047,9076626847212252610707),(1050,129205167038618),(1051,74659803275195596707979406),(1052,16510755051),(1055,139104060145844),(1056,15101263953),(1058,1139544862318100653),(1059,8707921672962986819739),(1060,1062978718233084003),(1061,102816686669997),(1062,9076770979995400331402),(1064,12987016787981905403921),(1067,36574286124867380446691360),(1069,139100771729578),(1072,34155991763778151360233489),(1073,1107986675685179443),(1076,10671472779),(1077,10671497355),(1078,6899847980176219652230),(1079,37783211944479808718897181),(1082,71939720181062681064857742),(1084,16510754991),(1085,589330187723301517027263463559),(1086,8781438389294415822982),(1087,609136019426047986247255867535),(1088,6862837375892594237487),(1090,1108011416844623974),(1091,132503702012077),(1092,116009148244110),(1094,963870386017198219),(1096,41875671909495988218507295858005106844),(1097,103916332540050),(1099,8707709978487504732190),(1100,124825428261896389619474479),(1101,1026919682966675591),(1102,8412526043962652614802),(1106,102816283967635),(1107,96217938968711),(1108,96217938993287),(1111,10671562899),(1114,5111746632582161176403205723455518),(1116,309521584107542001946609549368),(1118,1085464278964977830),(1119,4990062091780815740251610667073670),(1121,102816753819818),(1122,1071958427885191337),(1123,9076622334266776404115),(1127,54408008319311827923263546),(1129,34156139337730740969537553),(1131,6862891440531216744481),(1132,16510673071),(1134,8781438400290673049739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864026,get4 s1864026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c18a887b0a19 0x143204ac47f0682 0x254039c07900e6 0xd3c2df83470502) (w 0x9402582170b02 0x1e615e80490046 0x113c24f882b0e9d 0x13942ad84870cd6)) (q (w 0x81401085230a3e 0x94108820b0fb2 0x17242e7842d0096 0xaf402480230962) (w 0xf6c35c85d0812b 0xcfc1e485cb061e 0x2541c982e1068a 0x17c05e80a50152))) (q (q (w 0x17242e785c100f2 0x8c01084b10966 0xd3c2df847f068e 0x9402582170b02) (w 0xaf401c80490b86 0xd3c2df847f09b2 0xaf402482170b02 0x1d8201cc0250096)) (q (w 0x1261018045062a 0x9d42e384030591 0x8c15e820b0fb2 0x17e02580250422) (w 0x1d3c03cc2af0591 0x122c2a4865f0976 0x8402f85c9085a 0x1f6413a8039040a)))) (q (q (q (w 0x12c01282110416 0x17e15e85cf0046 0x22204ac2750591 0x22626b81ef037e) (w 0x2ce222832908d5 0x39e20284d70112 0x3b609e825f106d 0x3b403d86f10e7d)) (q (w 0xb24157817101ce 0x12c01184810502 0x982073c05f004a 0x1d403d81f3023e) (w 0x12c011802100de 0x3443e40ed804a 0x82c108889b0016 0x10b428f838481ff))) (q (q (w 0x3fc28b854301da 0x226c0058569001a 0x135c02f80390042 0x82c07380230962) (w 0x3b602580250422 0xf3c1f583db0c85 0x19ac25086e50d82 0x153c2a486a50cbe)) (q (w 0x193c32a842d0916 0x81401082bb01da 0x8c25880390096 0x2ac13040e781ce) (w 0x2c00685168157 0x3b6108820b1136 0x145c2a1842d0e65 0xe402582050042))))) (q (q (q (q (w 0x96c46e826b0962 0x39c12c84d7004a 0x96c453805f0046 0x17c01180e7004a) (w 0x81401087328203 0x3b2010c0390096 0x8201cc64f04ea 0x39c01c826b085a)) (q (w 0x8c02580250962 0x82c13a800c823f 0x684080811f0caa 0x94025802301ce) (w 0x2c006854281cf 0x9d4080c655000e 0x4fa08fc1a10416 0x3540fb81f5118e))) (q (q (w 0x49645f84288243 0x94025811f0045 0x58e06a882e825f 0x21a20d5c0e709b1) (w 0x6ce02f802500de 0x8c0d98655017d 0x82c09780e700be 0x2fe02580250422)) (q (w 0x940378115027d 0x10342b4412f80be 0x11f40c282690842 0x84215842d0072) (w 0x2fc073802304d6 0x12c01282110416 0x7cc0b1813e8367 0x8c0d982670066)))) (q (q (q (w 0x12c01280e700be 0x9d403b8032827f 0x17c011812f027e 0x6aa03bc02501ce) (w 0x4be012804b03ea 0x9ac13188930591 0x2fc07382810042 0x17c011807701aa)) (q (w 0x101c1644021825e 0x8c23e80390c9e 0x84216804b004a 0x110a010c1ab017e) (w 0x17e1b3845b0786 0x2da03bc6ed0049 0x149205bc00d045a 0x4ec03a81f30186))) (q (q (w 0x844105802300ee 0x12c01282190ca6 0x2dc29240778042 0x82c03a81f3026e) (w 0x2de10c86530422 0x86403b81110a49 0x2fe02580250042 0xcc101808906a1)) (q (w 0x9d405f80050306 0x8c14080b701fe 0x12c01282190ca6 0x1dc08a80770042) (w 0x149404a800a8067 0x1a7426b812101b6 0x194c20381f703e2 0x84025820b0046)))))) (q (q (q (q (q (w 0x48c012803308e6 0xcc26b84730242 0x84012804b0046 0x12c01280210ee6) (w 0xf443bc4021857a 0xb3439880708047 0x11cc10c80dd0376 0x1c2012c0210b76)) (q (w 0xb341658147009a 0x94239821901ba 0xce1a68666804b 0x1c5a025c03b00f9) (w 0x1432026c6ab0586 0x15c414840778586 0x1f615081710e4e 0x25203bc0770ba9))) (q (q (w 0x1f9438d80898542 0x88435e40b7804a 0x30e06986be817f 0x9410e82210099) (w 0x3403b404d816e 0x99a03bc0070016 0x164a073c4b30ec6 0x21bc1d483a300da)) (q (w 0x173c2d285c30e9e 0xb0c3ec406d8ba2 0xb343988277013a 0x2dc01287e50e36) (w 0xb0c3004025809a 0xb0c304404d8b92 0x12ac42240b78ba2 0xf4442b412188ca)))) (q (q (q (w 0xd1c3c441238752 0xf0c3d8412f89ba 0x17fc09786030896 0x89c24d83fd0cea) (w 0x9430287b3051e 0xb2c0ee81d1040a 0x1f9404e871b0546 0x158c272855b0af6)) (q (w 0x1a0c129828e825f 0x17e41fd87a901d2 0x12fc1d083a70d86 0xa8c16581d1025e) (w 0x93c05b871b013a 0xe5a097c0e50fca 0x20417d8047077e 0x3a40738287050a))) (q (q (w 0x17e4131835500aa 0x1b0c1fd87a907ee 0x17fc38d83a1074e 0x3943f2824f0cea) (w 0xee408d80e6808f 0xf3c3dc83f70d16 0x66410f804701e6 0x76415082a50e2e)) (q (w 0x1c6c16682c9052e 0x19d42ff80b70fca 0xa742f6405581ca 0x131c24383d307aa) (w 0x46c14a4081898a 0x156097805481cf 0x3cc1e783250601 0x2841d083b10fa2))))) (q (q (q (q (w 0xa8415287170346 0xb34164829703b2 0x4be33a85ff0452 0x1c6c09780550b2d) (w 0x1b2438b4055816e 0xffc29d84c6825f 0xb9c29e413788a2 0x11ac225413f874e)) (q (w 0x10920a3c31b07b2 0xcec24282e10856 0x15b42ba870b09ca 0x11441a7805d098e) (w 0x11ec30181770bee 0x1520b1c4d908ea 0x16120d5c6070fde 0x1c5c0cc821f02c6))) (q (q (w 0x1c6c14b81d90542 0x12c42db80250c0a 0x122a0b1c2c90fca 0x1b6427284c9024e) (w 0x49e335855d0ac6 0xa5c15280a10742 0x28621686750592 0xa5c1528047024d)) (q (w 0x58c026842d040a 0x181c02a826b0356 0x94302871b016e 0x68c05085970592) (w 0x8140b6816b0332 0x58c0428605009a 0x181c02a826b0356 0x147405b80250e36)))) (q (q (q (w 0x94303805504d6 0x86c0974047810a 0x6ac0238585043e 0x1c6c303805504d6) (w 0x3fa023c0b70aee 0x136165828f03de 0x15620682d100e1 0x21632a84a10cad)) (q (w 0x342a184a10d59 0x21604280070016 0x9d4042820b0dfd 0x11a050c04704ee) (w 0x1c205bc2a30d9e 0x132097c655023e 0x13613a8071058a 0x153414782971171))) (q (q (w 0x150c28b852502ba 0x15a4005800d0d5a 0x340b04071800e 0x58e20680070016) (w 0x2dc02385690099 0xa3a026c27504ee 0xffc14b843b035a 0x1f2c32884511172)) (q (w 0xe9c06081490c76 0x9542ad85e10a7e 0x10b426c84bd0966 0x1f64050826b0c9e) (w 0x4bc13a827702c6 0x16840128653016e 0x13432b80470452 0x12c40c280f6809b))))))) (q (q (q (q (q (q (w 0x58c0238025009a 0x13613a8277016e 0x105c3e783350909 0x158c32d853f09ca) (w 0xffc21684bd0ab6 0x195432b864f08a2 0x1c4328863b0ca6 0x13423e847908fe)) (q (w 0x9d413b80a1016e 0x11e023802504d6 0x212a026c22b0ad1 0x84416640718416) (w 0x126c2b784868143 0x6ba05bc3ff085a 0x10b425e412f8396 0x6f423c828c8357))) (q (q (w 0x41e15281068367 0x1e1a0dac1bb04f5 0x8a429486d90ebe 0xa8410f87d8838f) (w 0x72e16482cd0546 0x71c42881cf8b02 0x71e11480210b76 0x13405981810e99)) (q (w 0x10c204844283bf 0x77c425883503ba 0x7040da85c70986 0xe6a0efc0210b76) (w 0xb1c2e08297039a 0x173c3a781990746 0x77c23c84750316 0xe8411484c30006)))) (q (q (q (w 0x16ec115822705be 0x172c0da825d0042 0x97417c85930902 0x8a416f87290742) (w 0x842dd81b50b26 0x7342ec8266839b 0x71c11481b505be 0x39a0e6c5c30b26)) (q (w 0x994068850d0382 0x6d416f8729039a 0x164c0e385cb0452 0x39e01085bb0b86) (w 0x842dd8687039d 0x7360a881ce838f 0x71a0e7c2290ebd 0x8a426181cf0e9e))) (q (q (w 0x39e2e180e70b26 0x39e07380250b99 0x71e3c3875d0f11 0x8a401087e30b75) (w 0x39e07385a50b26 0x16ea0e7c7970891 0xfb2083c021020e 0x16f40efc3a902b2)) (q (w 0x17340a785c50b66 0x77c2e741e3804a 0x16cc2de85a5029e 0x173407385c30b8a) (w 0x173a083c107004a 0x16ec15285a503c6 0x8bc08c41df8042 0x77c01085bb036a))))) (q (q (q (q (w 0x207a08cc0e70b86 0x14a20efc3a9066e 0x1f520cbc5cf032e 0xfac1a3809b0052) (w 0x75428685cb032e 0xea40db81d10372 0x9d413b85cf0fb2 0x942e680e5036a)) (q (w 0x842dd81530b02 0x53c2d282a50592 0x173a014c0210b76 0x942e685cb03be) (w 0x39c08381190052 0x1994335409b8b86 0x1d3c2e485cf07da 0x6d426184b105be))) (q (q (w 0x5fc026826481cb 0x1f5c2df41df8036 0x1fec1a985c90e2a 0x87c0d283a50b02) (w 0x7407082c70b82 0x99c142804d017a 0x6e428681df04c6 0x16ec0da809b0382)) (q (w 0xa407285c70042 0x173407381070232 0x172a04dc5c3004a 0xea40dc83ed032e) (w 0x9d413b85cf0fb2 0x41c08c80290136 0x16ec0da80250b9a 0xa607385c30042)))) (q (q (q (w 0x16ec03e86f30fb1 0xec286409b8042 0x12641bc819481c3 0x15142b684bb097a) (w 0x150429f865f0aae 0x16f4391842d0876 0x172c22885c50b66 0x17443a785cf01cb)) (q (w 0x75c25584cf01cf 0x17343ec81d30372 0x172413b802504ea 0x6b401085bb0962) (w 0x4660b8852e820f 0x65601081bb0b75 0x230c13b82a30fb1 0x65412a8107051e))) (q (q (w 0x31a083c0210b76 0x1362063c593074e 0xbf43c64197820e 0x20fa0dcc39b073e) (w 0x9d43ec82a30d6e 0x10f20efc0210b76 0xf14040830f03ce 0x1274086836b0b4a)) (q (w 0x14fc2bd86d909ca 0x16f42ad855d0ac6 0x842dd85c50b66 0x20601285cd08a2) (w 0x12fc1d4861b0b85 0x172423e85b70102 0x164c13585cb116a 0x173c01285cd0452)))))) (q (q (q (q (q (w 0x89c3d985d10392 0x16ec151874f051e 0x7a422640818042 0xb843e3871f0b02) (w 0x10b42e3839f0cda 0x2262086c0250b9a 0x10b408685c1067a 0x43632d80250b9a)) (q (w 0x16ec08680230b85 0xf3c2e881070042 0xd2c1fa85c28047 0xe6c2e08899068e) (w 0x139424e836b0046 0x12f42ad85630af6 0x16dc2e485bf085a 0x20423c847508ee))) (q (q (w 0x1734083826b079e 0x89c3d985cf004a 0xa8c3a7828f04a6 0x2262011c0210b76) (w 0xe6c1fa85c1068e 0x139424e836b021a 0x12f42ad85630af6 0xa42e485bf085a)) (q (w 0x11e423a84770b6e 0x1734083826b0102 0x89c2e885cf004a 0xa8c3a7828f04a6) (w 0x20601180210b76 0xff422788470b95 0x1b6424d84c5103e 0x12fc2ad855d0af6)))) (q (q (q (w 0x8a42c9826b074e 0x126c42485ca821b 0xef42ad857b09ba 0xbf41988327097e) (w 0x1e3c0dc83a10706 0x4342e0839b073e 0x1d3c01180810782 0x1ecc147822704a6)) (q (w 0x41c114826b0b8e 0xa8c2e780250b9a 0x8e2e880210b76 0x77c01181d10595) (w 0x9d43ec82a3032e 0x8e13b80210b76 0x119c41f84630959 0xea41a986688103))) (q (q (w 0x16ec01181ba820f 0x43616480238042 0x65e00b801504cd 0xf442d282a50215) (w 0x842dd85c30052 0x6e62aa84188217 0x22920efc11b0a19 0x842dd8195045e)) (q (w 0x9415180b283c7 0x14340c1817f0136 0x101426b80230236 0x842dd8295032a) (w 0xaac390409b83c6 0x16ec04d87f50552 0x12a04dc1950042 0x1f641098073002a))))) (q (q (q (q (w 0xaa415588130406 0x78c01085bb0fea 0x1ce00a80e08097 0x39c2e581eb026d) (w 0xa8c2e680b3085a 0x1cc10185b7004a 0x98402585d10e9e 0x12c420285c90136)) (q (w 0x173c0ca802309ae 0x16ec14a829703c6 0x6c0ef404b8042 0x654025826304ca) (w 0x16ec14a81e30046 0x2274166404b8042 0x8ac0f180230b8e 0x12c01085bb032a))) (q (q (w 0x4dc0a385ca80e7 0x17243a6810b085a 0x5e40bf81810a1a 0x17440f185cf032a) (w 0x26e01285cd0e9e 0x38617082e7094d 0x1c7c0f688410675 0x12ec1b583a101c2)) (q (w 0x196c2bd865f093a 0x10b42b685730e16 0x1cea070c0250b9a 0x16dc2e780e1047e) (w 0x73403640e18b7e 0x11dc13380e10b86 0x17243a680b309ae 0x65401180210b76)))) (q (q (q (w 0x16943a785d1004a 0x652036c195103a 0xd3c0e340e1902e 0x72c11f82050b02) (w 0x8c01085bb059a 0xa2085c0250b9a 0x11ec2df810b0e72 0x1c8c1b585c901c2)) (q (w 0x15b42bd849b093a 0x1b42e58451098e 0x1d3c2e6804d0136 0x9415282a30ba2) (w 0x89c14380730fea 0x842dd85c70096 0x4da014c297032a 0x6042e4804b885a))) (q (q (w 0xa8c15085cd0fb2 0x65401085bb004a 0x1b62508179052e 0x20fa025c4a10095) (w 0x432039c08103ba 0x77422240298052 0x114444b409b8166 0x29428640e1889e)) (q (w 0xa2c13182650036 0x8c01085bb0082 0x173a052c029032a 0x7042e585d100da) (w 0x1fd4132801b0a1a 0x842dd829103f2 0x135c1318029014a 0x4fa085c023032a)))))))) (q (q (q (q (q (q (q (w 0x11dc2df85cf1022 0x3640e285930b82 0x172408580090e52 0xa842e687d90302) (w 0x7e405e81d3004a 0x98c132829102f2 0x65401180210b76 0x2626b80a50052)) (q (w 0x24052c2850591 0x8c01085bb0052 0x138a06cc4d90013 0x16ec2e8874f0ac2) (w 0x42e2e783a70042 0xa843ec81990599 0x842dd810d03a6 0xd8a086c0290046))) (q (q (w 0xe4426382e506da 0x157428f86d90726 0x42c335826f0ab6 0x2a40648593018e) (w 0x173400485b30b7a 0x12c42e480bd004a 0x174425985c10b9e 0x1ce2085c1950e9e)) (q (w 0x1b641c8873b06d6 0x19ac2ad855d0a3e 0x42c28680d1018e 0x17443a787d9031e) (w 0xa5c14482a70542 0x942e680090052 0x16ec3798261017a 0x173c25885c90042)))) (q (q (q (w 0x43413184b30b82 0x8c16481950046 0x8c01085bb014a 0xd042df40a58052) (w 0x942e68009069e 0xa4052803d008a 0x60402640c7868e 0x42e258826504ce)) (q (w 0x8c01081cb0b75 0xcaa063c0c70b02 0x171c022803d0012 0xf601480a50082) (w 0x39413184b10b91 0xa9c2e8874f00da 0x6b40ca80230522 0x172c02080250b9a))) (q (q (w 0x842dd80a50382 0x39c2e440238052 0x17340d684b10102 0x2940db81c1004a) (w 0xa414281950456 0x492020c0210b76 0x1c8c29c406d8302 0x16fc03685c9085a)) (q (w 0x171c02680c70012 0xa1411580e102ee 0x1040e085cb0b9a 0xc0db838d0046) (w 0x6540148025014a 0x2601e80210b76 0x242e084b301b1 0x1caa004c5cf032a))))) (q (q (q (q (w 0x68c09540238422 0x8a014c2cd07ee 0x139c24d4023837a 0x840dd859a807b) (w 0x4543f483cc8083 0x2c006859480db 0x2962d080070b42 0x3400580070a99)) (q (w 0x1c0ae40c78ca2 0x842f940d9801a 0x8415f860a81c3 0x39e1f283f681cb) (w 0x178a086c0dd0919 0x46e005800d000e 0x4960a8814f0af9 0x166c2dd80c10c4d))) (q (q (w 0x3e005800e8183 0x145a08dc6430235 0x193c005800d000e 0x4de16180088257) (w 0x4fe01081bb0c49 0x4ea0a3c21b0595 0x6fc0ff417f80d6 0x63e2ac849a8307)) (q (w 0x18a0cac1050f4d 0xcb43954063862e 0x8431341ad82fa 0x3d40098756836f) (w 0x3e6122824901f2 0x6a42398781065d 0x71e1eb835a8383 0x7020e5c245099d)))) (q (q (q (w 0x16445e41c1842a 0x72e12381ca80b3 0x9040b680f904c1 0x73614b873a81f3) (w 0x5661e8815910a1 0xc7206cc00b01b1 0x98a0efc0450882 0x27c0ab415b82b6)) (q (w 0x1c006800e813f 0x55e0af815a801f 0x2c003800d0a69 0x1c006852482b7) (w 0x8842b441e38016 0x20615386e90102 0x18bc31981ab0c69 0x5140a5857e8357))) (q (q (w 0x52e15784b6828b 0x79e0b681710449 0x5160a2880d0b01 0x3820f4c8810c65) (w 0x7be0dd81ed81ca 0xb1a0a1c1430b5d 0x194c0f141f1843a 0x7ce1d4863483c7)) (q (w 0x1340fac0d910b5 0x163c00741f78dd2 0x16440a9857e801f 0xacc0a34125824a) (w 0x7ce0f9859a828f 0x2e20fcc2770d4d 0x2e609681310716 0x13a096c4b10bcd)))))) (q (q (q (q (q (w 0x4c60b6874d080a 0xbbc44286730739 0x20c03186b483f7 0x22143a086730d1e) (w 0x18e07b841505de 0x1672041c0210c69 0x7ea0c4c6930312 0x12c402741fb882a)) (q (w 0x8ac03e404f82da 0x7c615981f080fb 0x7f62b480070631 0x82611982af0485) (w 0xef2034c2b300d1 0x83e1cd839f05fa 0x18bc31987d30b11 0x12ac03442158c6a))) (q (q (w 0x132034c2b308c2 0xd8413282670332 0x7f2116c2a70dd2 0x77411241fd84ee) (w 0x5ac10f8764845f 0x35c38e416d82da 0xac438740d78fe2 0x56e2d8815a846f)) (q (w 0x36426b805f00f9 0x13442d82910fe2 0x17e15386e9110e 0x1a5c166822101ad) (w 0x8fe01086ee847b 0xb3415882218442 0x4ca121c6970592 0xb1c262821d089e)))) (q (q (q (w 0x21bc29482970db2 0x18d41e884a10a62 0x842cd86370b5a 0x12cc1818243024a) (w 0xfa40f2846d1072 0x14c2099c8190e9a 0xffc1e884a1031e 0x18c431785ad0c6a)) (q (w 0x89c010859b0c6e 0x79411e81251122 0x63e40c8133026e 0x126c24c8509013d) (w 0x9bc14f857b09fe 0x215c437852704e2 0xffc1e884a10a62 0x18c431785ad0c6a))) (q (q (w 0x166c2ed862b0c6e 0xc0c12181250042 0x2064099818f0966 0x198204fc3e9049e) (w 0xe94313413388a2 0x81c099418f8b36 0x162431886330c6a 0x1dbc0e141338b36)) (q (w 0x8409986368387 0x1c7426b81c30166 0x147415881310332 0x79434b82c9059a) (w 0x562098c09f026e 0x18ac2ed863503e6 0x16b431980210c46 0x4c401086370b12))))) (q (q (q (q (w 0x65c0ab409f813e 0x4ce06d85188263 0x6540e1c0210d5d 0x4dc04f8133011a) (w 0x4cc4358156832b 0x55e09b809f023a 0x7ce03280df0279 0x98406a886b0385)) (q (w 0x62c10d82b70482 0x55c25882c9059a 0x27c099819502da 0x4c204fc13703ca) (w 0x33409c813d0076 0x5c3ef4131811a 0x141c166823304c2 0x4f404681310962))) (q (q (w 0x3e43584131819a 0x33409882c9059a 0xec08e81c282af 0x70a0cac139027a) (w 0x654258818b0156 0x55c065813102da 0x33409c813d0076 0x27e09b81e5013e)) (q (w 0x1be2055c2150b35 0x32e01d807f0ee2 0x16002818b0b45 0x24c04b83050059) (w 0x16b42508122805b 0x842cd86370c6a 0x9d411b823e8127 0x494049409784ee)))) (q (q (q (w 0x27c13582790263 0x4e4065813c82af 0x25c0ab416d81be 0xac411f4097813e) (w 0x41409d80370172 0x4c401bc08d0386 0x9d413581370b06 0x2e604f827704f2)) (q (w 0x37c002887f0279 0x8405541318966 0x9e413580b9012e 0x235c0494097813e) (w 0x4cc01b40938042 0x9d413b80970126 0x27c1358279026e 0x25e32780ec806f))) (q (q (w 0x1a204fc2450231 0x5c043406982e2 0xa613e8028802f 0x11a043c0dd0e49) (w 0x5c40904047826e 0x2e60aa81ae8157 0x48a06ec155025d 0x54c01940ed829e)) (q (w 0x41e0a981068067 0x19e207cc24501f1 0x12bc0fd411985b2 0x18e25780628243) (w 0x1442091c34d0671 0x10442b4412f807e 0x5563938445051e 0x1da20abc0df104d))))))) (q (q (q (q (q (q (w 0x17bc042815b08a2 0x5720cac0c703c6 0x4bc43680db01aa 0x4ec09c8755002a) (w 0x4dc01b80d5822e 0x37c4138036825f 0xa3a01bc137025e 0x20fc0ee81c50102)) (q (w 0x362040c2a700fa 0x15a40fa40d983ae 0x20413b82750712 0x1ba414982c90596) (w 0xdc09b81e5054e 0x4be0f380728103 0x81c0d7c42d10c1 0x18cc31786350b12))) (q (q (w 0x13c11f41c58042 0x10cc25141c5838a 0x41c0e484530862 0x1bbc10388d310c2) (w 0x18ac31a85890b36 0x18c431986230bb6 0x87c0e241078042 0xacc15782cd0102)) (q (w 0x20411f80370592 0xdc16482b3055e 0xc0c066872c838b 0x8220ebc2cd0742) (w 0x4e413080a30252 0x68c09286cb019a 0xb343f0821f0332 0x71411f82c9055e)))) (q (q (q (w 0xb2415782b303ae 0x20401b813707d2 0x51c11f40a383ca 0xfa418181070253) (w 0x16240a9859a820f 0xad409782ca82a7 0x9e40838129024a 0x28c135827704ea)) (q (w 0x41e040803703ca 0x9dc092c275047d 0xdc08380690146 0xabc11040a38102) (w 0x41e16481f1059a 0x9dc13a8711047d 0x20401b80a3020e 0x28e10f837e8103))) (q (q (w 0x8b203cc27500f1 0xa9c37484b303fa 0xa9c03e88190156 0x1f9a083c4b31072) (w 0xb2416581dd00ca 0x1e4153883f0d42 0x21fc13b811c80cb 0x37c09e84b30262)) (q (w 0x83c16e800c8253 0x2b40a380a304f2 0x160c0c480cb023a 0x12cc1c680650252) (w 0x4e409e803b00f2 0x65c37c406581be 0x4f401d84b3023a 0x4c201dc0df0272))))) (q (q (q (q (w 0x41c01d82771032 0xdc04080df00ca 0xde0f283e9026e 0xffc21d81eb0831) (w 0xd742a2865b0a7e 0x84314406588a2 0x2b601b80d50103 0x192065c04f0a39)) (q (w 0x1ffc1dc4107885a 0x1eac1b2811d87f6 0xe1c2f58164825f 0xf741fb87b90772) (w 0x234119826101b6 0x7640f38199056e 0x205416482cd0a3a 0x2360f280d5015a))) (q (q (w 0x18ca098c02103d1 0x8431b41658042 0x18bc08386308313 0x20c09881890042) (w 0x540b3410782ca 0x4ec09c8755002b 0x7440e783c30636 0x189a098c225045e)) (q (w 0x5409c41658d46 0xf0c18d80050276 0x784222844b09ae 0x4c4165855303a6) (w 0x1f2c09787b907ba 0x7940568815020e 0x23413b874d01aa 0xb5c01f87b6800b)))) (q (q (q (w 0x3dc23d812f00fe 0x205409d813904ae 0x70a00ac2770962 0x32c2c18015022a) (w 0x20740bb870503ca 0x1605680d5000a 0x1c4c09e80910599 0x70a00ac0cd04f2)) (q (w 0x354099886b0e0a 0x540154005800a 0x464389813d0022 0x4f2008c1f9019a) (w 0x1fa00ac0db002e 0xd641dc83870bd6 0xf741fc83f70f72 0x1b40b440178cde))) (q (q (w 0xf1a015c7ff06ee 0x4ec1fb803f06fa 0x1abc1ad811507ae 0x4ec01f83c680db) (w 0xee41be8169022a 0xac1af81c707ee 0x88c00b82b702ea 0xb24166801503b2)) (q (w 0x5e382801103ca 0xfec24b83070239 0xac010806c8057 0x21fc26b80868057) (w 0xac06d8583027a 0x5cc10e82cb03c2 0x1c1400b8275047e 0x140fc801101aa)))))) (q (q (q (q (q (w 0x8fa002c1e5015a 0xa84080401184ee 0x76c28240178546 0x1600281368057) (w 0xc4201fc0370101 0x141440d812f0ce2 0xf6c1fc83f70f72 0xb34051816f007e)) (q (w 0x1b600282c9054e 0xed41d983e50d99 0xfc0b7806d0052 0x1403c82c9054e) (w 0xb2415382b3047e 0x216a01fc00500f2 0x1cc23080d9009a 0x1342036c6e9107e))) (q (q (w 0x1fe1ed83f70826 0xb2c03680370102 0x1403c803f04ee 0x2c00681c2810f) (w 0x46c1ed86c1000e 0x9dc04382a70566 0x1403c8037007e 0xdc03f811a800f)) (q (w 0x2e03c81f90e22 0x7e400582a7047d 0x1403c80070e22 0x1e0f080b2800b) (w 0xffc0bc88630079 0x180402584a108a2 0x181430386030c12 0x363a1866a8017)))) (q (q (q (w 0xf60bd84790df5 0x17bc05280ed02b5 0x11f407b403f810a 0x552025c4b1030a) (w 0x18a203fc479037a 0x18cc3178589035e 0xe8c31440878042 0x21e01080870c4e)) (q (w 0x23603f820b0365 0xe4c17387cb0c49 0x1284335855b0a3e 0x18cc31780c1074e) (w 0x18d42cd86270c6e 0x5642d640918e9a 0x188c2ed86290b12 0x8431b86330c56))) (q (q (w 0xa8c0de80b2815b 0x19ac09540b388f2 0xe9c26385730cbe 0x17bc0f180a508a2) (w 0xa8c06385e1010a 0x32060c2970542 0x18bc22886a30942 0x18c431386370c66)) (q (w 0xa5c0608021001b 0x32c00b80828197 0xa8c05987168197 0x8404840d98542) (w 0x2463a680cb01b2 0x38415082a30e2d 0x8404986288197 0x36601f811a8127))))) (q (q (q (q (w 0xb241358275023e 0x5a06dc20b0422 0x36c076c0b30182 0x40206dc74d0422) (w 0x9ac13b811b007e 0x1e8c16582cd0546 0xe8c185403f81b6 0x40404280970ae6)) (q (w 0x1b740f1811b032a 0x1c410882a10166 0xfc13c82cd0592 0xfe14080190e9a) (w 0x2340f18677018d 0x82c01c83030dca 0x9d40d0811f040a 0xb24165880104d6))) (q (q (w 0x38c3a6803f054a 0x49201fc0050032 0x20a06dc20b0422 0x2b61818217015a) (w 0x10340b184030129 0x12e10582110096 0x5142c681430b85 0x3e40668083010e)) (q (w 0x2b413c82c9056e 0x81410b820b0096 0x25623c8444810f 0xb3413582790125) (w 0xab411f4087810e 0x21c06d82c90127 0x42056c20b0422 0x1e8c16582cd0562)))) (q (q (q (w 0x6401f8087015a 0x734164403f800a 0xf3c2ae80470db2 0xe9c3dc866b01aa) (w 0x18042cb80e90942 0x181430386090bf2 0x21e01f87ab000a 0x78c2f083a70ced)) (q (w 0xe406386e5014a 0x2341358275023e 0x82c10882050592 0x1d34043821101da) (w 0x28c2c24087800a 0x17dc3da834f00ee 0x4b403e8047034e 0x3a43dc80d5079e))) (q (q (w 0x18142ff86070c12 0x21c40e80e30c06 0x81401f80050f56 0xa41da802a80ef) (w 0x142ff86750196 0xa613c82c9007e 0x31c22886e306b9 0x8143a680970166)) (q (w 0xa8410881e3052e 0x214071802b83b2 0x1b940148211002e 0x9e416481d90542) (w 0x302014c00500ee 0x15408080e30166 0xa8c13c8277013a 0xa43d182cb059a))))))))) (q (q (q (q (q (q (q (w 0x10b40934029800a 0x18cc31786a30942 0xfc01086270c6e 0x36c1648297040a) (w 0x1401480e10096 0x150c39f886880ab 0x1540488705002a 0xb241058211056e)) (q (w 0xa4070804b01b6 0x36c1648093000a 0xa4070820b0422 0xf540004015800a) (w 0xdb41b982eb05ca 0x1b641c883930e76 0x19ac2ad855d0a3e 0x16b435784a1005e))) (q (q (w 0x18cc31586230bb6 0x601086270c6e 0xbe1fd80fb01f9 0xe8400080210c5d) (w 0x2f406480d1005e 0x84415b824901f2 0xb2414b820b042e 0x84401f809304f2)) (q (w 0xa4070804b0416 0x5413c82c9000a 0x32000c0290106 0x74c3a68021012a) (w 0x20c15b829703c2 0xa407080110562 0x9e416587a3000a 0x3840718001059a)))) (q (q (q (w 0xc2000c0050052 0x1e8c086400d8196 0x7e4006821908e6 0x7840e98058801b) (w 0x87439882cb01c2 0x14000800d02e6 0x4615886ce8003 0x1934323865d00c9)) (q (w 0x5632486450c96 0x89c32d880704c5 0xec09b40298a8a 0x55c023402f8002) (w 0xba01fc0010063 0x81401b80150062 0x8ec06e40158002 0x131c25e8193006a))) (q (q (w 0x197c20c84390876 0x152432d853f0db2 0x128424385450a8e 0x180c216845107fe) (w 0x17f430386090c02 0xa0410280150c0a 0xbe1188136802b 0xde00a8001059a)) (q (w 0x6401887fd0015 0x42598015006e 0x560ab80008017 0x3ac25d4037826e) (w 0x13bc32f808b097a 0xd3c22685510a92 0x28c0a0858500ba 0x81415280cb0b52))))) (q (q (q (q (w 0xec2db82cd0592 0x18242508605085a 0x165c30085f7007e 0x1f5c01b80190c0e) (w 0xde00084b30016 0x1b9400b80850055 0xb2416682a10422 0xae01b81e500e2)) (q (w 0x29408d83a90ced 0x47c37280c703c6 0x794102820b0072 0xe613b827504d6) (w 0x36201fc0470596 0x9ac01f82a3054a 0xfe023827704ea 0xe401f80170595))) (q (q (w 0xdc0158277008e 0x12cc01b863f002a 0xffc0dc40158002 0x214026864f085a) (w 0x5ec08080c703c6 0x8ac113800b00e2 0x12cc069826702f2 0x400a82790186)) (q (w 0xeb405d80f48017 0xc00f8013109a 0x34c13381990316 0x18fc16684b304f2) (w 0x1ca43f1822b0016 0x12cc00a82790186 0x66406b400b8002 0x84411f40138e3a)))) (q (q (q (w 0x2dc014835c802b 0x12841ff842d08a2 0x18dc31986310c5e 0x2c10284b30042) (w 0xb3400580830002 0x7e118871a802f 0xa600b800b0002 0xd740c880350171)) (q (w 0x139420c84390876 0x158c11c865b0a7e 0x7240d587530ab6 0x10b422883ff1172) (w 0x18c431786ef0942 0x8431b86330c56 0x9ac005802903ca 0x20c00b827704ea))) (q (q (w 0xec38d40178016 0x90431f87f08053 0x29c0ec8199056e 0x425982c9059a) (w 0xfea015c00b002e 0x18fc00f403586ca 0xac00b80010966 0x5400940178016)) (q (w 0xb2416682b1055a 0x4259800b002e 0x1bbc008801e8027 0x400580170042) (w 0x2e009827704ea 0x12a4090819f00c5 0x62008c47b0e82 0x9dc02740138062)))))) (q (q (q (q (q (w 0xe543d48034802b 0x694085842505da 0x12cc28e816f0302 0x87c16482cd03b2) (w 0xb3416480190196 0x20740bb8011026e 0xa4000803b0016 0xbc00940118002)) (q (w 0x42009c0110002 0x9c0098001003e 0x5b2005c00b0002 0xbc01d40118b06) (w 0x4398800d004a 0x94005400d8016 0x2064000800d0252 0x425988790016))) (q (q (w 0x9dc03640018016 0xa9c16580890592 0x9d402f400b8002 0x2fc3a680ab03ee) (w 0x2e000800b054e 0x1a403f82110079 0x224039400d854e 0x34009c2a70596)) (q (w 0x36000800b0e9a 0x864239876d00b5 0x1ba4005800d017e 0x1c6a005c001054e) (w 0x2c07080050252 0x1b442cf823e801b 0x34005800100f2 0x51c01088ce8017)))) (q (q (q (w 0x37c008813903e6 0x4070800500f2 0x4c38d800b002a 0x400584b10f3a) (w 0x17a400584b111b2 0x60a000c00b0962 0x754016400580c2 0xf3c3fb400b83fe)) (q (w 0x361e683cb06d6 0x169a002c4790009 0x4607780f1016a 0xb3416587350aa5) (w 0x5613e80a08027 0x48a00bc18700cd 0x661a683ef0e1a 0x39a00fc3e70495))) (q (q (w 0x1f7416640298d52 0x11b40de8219051a 0xbe0dd81b68057 0x82c14640318002) (w 0x1d3201ac1b10546 0x6ec30540238046 0x1ddc0c640378042 0x6f404a40398406)) (q (w 0x1abc00e87668077 0x23c08a8111003b 0xf61ab8021079a 0x18b419581150039) (w 0xf444481bb0042 0x1ec1ab847f049e 0xf60628392803b 0x6ea00ec01d0011))))) (q (q (q (q (w 0x6c357403f849e 0x1a6c09e8043008f 0x11fc024807b0042 0x1eb434d404380f6) (w 0x140c021404980f6 0x11c1a8404380f6 0x11fc0108315062e 0xf0c024807b0db6)) (q (w 0x6c3b340438086 0x11410080210d5e 0x1ec23f804303fe 0x2400e803f0092) (w 0x17ca004c24f027e 0xafc12780210376 0x40f740098012 0x400480368037))) (q (q (w 0x7600081b48013 0x5a004c009026a 0xcc004401788fa 0xde00c80088067) (w 0x2a01fc1490011 0x534008400b82d6 0x2e106800a8023 0x6ea021c00104f5)) (q (w 0x1c22240458002 0x1bb403a86ae800f 0xdec07740478276 0x26c0d940498022) (w 0x1e0de8479000e 0x1074446876b0df9 0x431f8039004e 0x6fc200800308f2)))) (q (q (q (w 0xe9c01e400380de 0x7c16780288073 0x414081815c803f 0xf61f186888053) (w 0x1df2025c47d0359 0x1a026c737015e 0x57c0b0821910b6 0x11e408781131026)) (q (w 0x8c0b1404f837a 0x13c0678479006a 0x10440154023837a 0x1bd4011803b000e) (w 0x1e3de81bd009e 0xdd441686630099 0x45c34d80070002 0x8e1188042800f))) (q (q (w 0xb6c18983e10601 0x84c03582008057 0x18ba01ac17d08fa 0x18a201dc021008a) (w 0x842d6404382a6 0x1361f1814f008a 0x134027c0450101 0x106000804107b6)) (q (w 0x3e007815102b5 0xabc007801503dd 0x402082c90566 0xf6c0208229009e) (w 0x166c25083f2801f 0x16b431286290b12 0x157a00ac6350c6e 0x61c10140418942))))))) (q (q (q (q (q (w 0xb540ce404d80ea 0x2c016809900a6 0x122005c0170402 0xa7c19c814d0692) (w 0x4ec0bf80570b12 0x176c311862b0012 0xdc2c4402d8042 0x5fc02b862902a6)) (q (w 0xb42d6866f07ba 0x1b641e7830f0e76 0xf241e684f50e16 0xdac2b3855b0aba) (w 0x9b435180410f32 0x8431a859b018a 0xde4578046805b 0x3c18780190c51))) (q (q (w 0xf241e68709079e 0x162402880a9007a 0x5fc09c804700ae 0x18dc01580030276) (w 0x3840188037005a 0xfc2001c0210012 0x243148043069a 0x182a007c0210b12)) (q (w 0xe02280210006 0x10fc15781cb0499 0x61c02680ff0846 0x54058813d05e2) (w 0x3bc3ba86af046a 0x45408482e1093e 0x19a421584f50222 0xd3401985330dae)))) (q (q (q (w 0x11f42c48043001e 0x1a8c00483330c5a 0x18d42cd826d018a 0x3e01086290c16) (w 0x140ff80290015 0x85c0358035002e 0x115c262400588fa 0xa7c27a86d90022)) (q (w 0x3cc1b685670aba 0x18dc25080410f32 0xf3c08483db0b5a 0x18ac319812f0f72) (w 0x2419985db0c46 0x9b401880c50d46 0x162430586350b36 0x424009400b8042))) (q (q (w 0x3c0058219003e 0x843168031000a 0x2e088877e800b 0xc002800f9152) (w 0xe022802101c2 0x5bc0ba80450f05 0x42439e800102e6 0x5611486908023)) (q (w 0x1e8c16681c10f05 0x5e00082190e22 0x86400080110025 0x77c021800c8023) (w 0x804248810900d6 0x66c0d488c5056e 0x11cc004833302d6 0x18a4011818f004a))))) (q (q (q (q (w 0xbc062827f0042 0xb2c3d182cd0046 0x166c000860b0432 0x5401080170022) (w 0x7bc00081bb004a 0x1c00e400d8002 0x8443c140078036 0xb2416682af0023)) (q (w 0x6c009c6df0002 0x1dd200ac0070046 0x413d8699115e 0x85c2268588802f) (w 0x843198009040a 0x13941668019801a 0x10b413684bd0ac6 0x3431986350942))) (q (q (w 0x18bc2cd80010c16 0x18dc01180270042 0x1c00b8021002a 0x52c2cd40078036) (w 0x151428f86350072 0xbc01d82e70c16 0x740b880030012 0x1c022802101ca)) (q (w 0x10b431a40098002 0x8431980090032 0x5c4001803b001a 0x1140f680e5003a) (w 0xabc1658001000e 0x9b4062803e8013 0x8441dd859b02ca 0x1a400187830076)))) (q (q (q (w 0x394017801d0c6a 0x182c006863303da 0x40108007008a 0x82c00840038012) (w 0x9fa004c00103da 0x40b586df0452 0xfc025803a8023 0x166c0b2826d018a)) (q (w 0x18d400887830776 0x18cc0f6802f0012 0x1c022860b001a 0x2600180010042) (w 0x340048003013d 0x11400081ed0026 0x7b4002802c8007 0x18bc00e80030c6e))) (q (q (w 0x343198165007e 0x166c062863504da 0x43058007005e 0x61c43a40058042) (w 0x84088800b0eea 0x1401681ed08fa 0x594136803f0c5e 0x3431981ed0c6a)) (q (w 0x31400e80030c6e 0x182c003802f0b36 0xda001c0010042 0x840f68003001e) (w 0x40dd801d0002 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h80 h95 h96 h97 h109 h111 h124 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864026 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1180 u95 95),Z2511,Z4028⟩,⟨Z350,Z1447,Z2859,Z350⟩,⟨Z624,(R u98 Z1836 98),Z3495,Z624⟩,⟨Z952,(R u98 Z2152 98),Z3897,Z952⟩⟩,⟨⟨Z139,(R u96 Z1226 96),Z2642,Z4049⟩,⟨(R u65 Z434 65),(R u96 Z1527 96),(R u57 Z2966 57),(R u65 Z434 65)⟩,⟨Z694,(R u34 Z1916 34),Z3719,Z694⟩,⟨(R u82 Z1007 82),Z2223,Z3933,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),Z2736,(R Z4122 u124 124)⟩,⟨Z519,(R u63 (R u31 Z1572 31) 63),(R (R Z3096 u59 59) u64 64),Z519⟩,⟨Z778,(R Z2008 u111 111),Z3805,Z778⟩,⟨Z1069,(R u109 Z2309 109),Z3970,Z1069⟩⟩,⟨⟨Z329,(R Z1388 u95 95),Z2788,Z329⟩,⟨Z558,Z1746,Z3331,Z558⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,Z3861,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1120 82),(R u109 Z2363 109),Z3996,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1198,(R u34 (R u18 Z2551 18) 34),Z4033⟩,⟨Z377,Z1481,(R (R Z2883 u55 55) u64 64),Z377⟩,⟨(R u109 Z648 109),(R u98 Z1840 98),Z3559,(R u109 Z648 109)⟩,⟨Z963,(R u98 Z2160 98),Z3902,Z963⟩⟩,⟨⟨Z174,Z1256,Z2646,Z4056⟩,⟨(R u65 Z447 65),Z1533,Z2978,(R u65 Z447 65)⟩,⟨Z704,(R u98 Z1937 98),Z3759,Z704⟩,⟨(R u82 Z1011 82),Z2242,Z3943,(R u82 Z1011 82)⟩⟩,⟨⟨Z249,(R u82 Z1331 82),(R Z2750 u125 125),Z4137⟩,⟨Z541,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3200 u61 61) u64 64),Z541⟩,⟨Z784,Z2015,Z3828,Z784⟩,⟨Z1076,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3975,Z1076⟩⟩,⟨⟨Z333,(R Z1393 u95 95),Z2804,Z333⟩,⟨Z573,Z1764,Z3392,Z573⟩,⟨(R u82 Z903 82),Z2062,Z3866,(R u82 Z903 82)⟩,⟨(R u31 Z1134 31),Z2435,Z4008,(R u31 Z1134 31)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1213 96),(R u98 (R u82 Z2586 82) 98),Z4039⟩,⟨Z385,(R (R Z1496 u95 95) u125 125),(R Z2907 u128 128),Z385⟩,⟨(R u109 Z657 109),(R Z1877 u45 45),Z3639,(R u109 Z657 109)⟩,⟨(R u18 Z971 18),(R (R Z2193 u47 47) u59 59),Z3918,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z201 1),(R Z1285 u121 121),Z2664,Z4060⟩,⟨Z459,(R u96 Z1540 96),(R u127 Z3062 127),Z459⟩,⟨(R Z721 u80 80),(R u98 Z1948 98),Z3763,(R Z721 u80 80)⟩,⟨Z1051,Z2256,Z3954,Z1051⟩⟩,⟨⟨(R Z296 u66 66),(R u31 Z1342 31),Z2755,Z4144⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),(R (R Z3226 u125 125) u128 128),Z546⟩,⟨Z792,Z2028,Z3832,Z792⟩,⟨(R u82 Z1103 82),Z2345,Z3980,(R u82 Z1103 82)⟩⟩,⟨⟨Z341,Z1414,(R u127 Z2840 127),Z341⟩,⟨Z590,Z1791,Z3433,Z590⟩,⟨(R u82 Z910 82),(R u57 Z2074 57),Z3875,(R u82 Z910 82)⟩,⟨Z1159,(R (R Z2460 u47 47) u64 64),Z4017,Z1159⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1217 96),(R (R Z2616 u55 55) u59 59),Z4044⟩,⟨(R Z404 u80 80),Z1508,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z404 u80 80)⟩,⟨(R u109 Z663 109),Z1894,Z3680,(R u109 Z663 109)⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),Z3923,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R (R Z2721 u55 55) u61 61),Z4105⟩,⟨(R Z509 u66 66),(R u63 (R u31 Z1566 31) 63),Z3086,(R Z509 u66 66)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z1982 u47 47) u55 55),Z3784,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1058,(R Z2273 u124 124),Z3964,Z1058⟩⟩,⟨⟨Z304,Z1376,Z2768,Z304⟩,⟨Z554,(R u98 Z1737 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z554⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,Z3840,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R u109 Z2357 109),Z3984,(R u82 Z1113 82)⟩⟩,⟨⟨Z345,(R u96 Z1426 96),(R u127 Z2847 127),Z345⟩,⟨(R Z614 u80 80),(R u34 Z1810 34),Z3458,(R Z614 u80 80)⟩,⟨Z917,(R u34 Z2119 34),Z3879,Z917⟩,⟨Z1168,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4023,Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1181 u95 95),(R Z2537 u97 97),Z4029⟩,⟨Z351,(R u31 Z1448 31),Z2872,Z351⟩,⟨Z645,(R u98 Z1837 98),Z3496,Z645⟩,⟨Z960,(R u98 Z2154 98),Z3899,Z960⟩⟩,⟨⟨Z146,(R u96 Z1228 96),Z2643,Z4051⟩,⟨(R u65 Z437 65),(R u96 Z1528 96),(R u57 Z2968 57),(R u65 Z437 65)⟩,⟨Z695,Z1929,Z3721,Z695⟩,⟨(R u82 Z1008 82),Z2229,(R Z3938 u124 124),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R Z2747 u125 125),Z4134⟩,⟨Z521,(R u63 (R u31 Z1573 31) 63),Z3177,Z521⟩,⟨Z779,(R Z2009 u111 111),Z3823,Z779⟩,⟨Z1070,(R u109 Z2311 109),Z3972,Z1070⟩⟩,⟨⟨Z330,(R Z1389 u95 95),Z2793,Z330⟩,⟨Z562,Z1751,Z3333,Z562⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3862,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,(R u109 Z2365 109),Z4000,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1210 96),(R u34 (R u18 Z2560 18) 34),Z4034⟩,⟨Z378,Z1490,(R (R Z2884 u55 55) u64 64),Z378⟩,⟨Z652,(R u98 Z1841 98),Z3582,Z652⟩,⟨Z966,(R u98 Z2161 98),Z3906,Z966⟩⟩,⟨⟨(R Z190 u66 66),Z1262,Z2647,Z4057⟩,⟨(R u65 Z449 65),Z1535,(R (R Z3013 u121 121) u124 124),(R u65 Z449 65)⟩,⟨Z716,(R u98 Z1942 98),Z3760,Z716⟩,⟨(R u82 Z1012 82),Z2250,Z3944,(R u82 Z1012 82)⟩⟩,⟨⟨Z261,(R u82 Z1332 82),(R Z2751 u125 125),(R Z4139 u124 124)⟩,⟨Z543,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z3201 u61 61) u64 64),Z543⟩,⟨Z786,Z2019,Z3829,Z786⟩,⟨(R u18 Z1081 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3976,(R u18 Z1081 18)⟩⟩,⟨⟨Z334,Z1394,Z2805,Z334⟩,⟨Z585,Z1766,Z3395,Z585⟩,⟨(R u82 Z906 82),Z2064,Z3868,(R u82 Z906 82)⟩,⟨(R u31 Z1140 31),(R (R Z2456 u47 47) u64 64),Z4010,(R u31 Z1140 31)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,(R u98 (R u82 Z2587 82) 98),Z4041⟩,⟨(R Z400 u80 80),(R (R Z1497 u95 95) u125 125),(R Z2909 u128 128),(R Z400 u80 80)⟩,⟨Z658,(R u109 Z1886 109),Z3641,Z658⟩,⟨(R u18 Z972 18),(R (R Z2195 u47 47) u59 59),Z3919,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1286 u121 121),Z2665,Z4061⟩,⟨Z460,(R u96 Z1541 96),(R u127 Z3063 127),Z460⟩,⟨(R Z723 u80 80),Z1958,Z3764,(R Z723 u80 80)⟩,⟨Z1052,Z2262,Z3961,Z1052⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2756,Z4146⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R (R Z3227 u125 125) u128 128),Z548⟩,⟨Z795,Z2031,Z3833,Z795⟩,⟨(R u82 Z1107 82),Z2348,Z3981,(R u82 Z1107 82)⟩⟩,⟨⟨Z342,(R Z1416 u32 32),(R u127 Z2841 127),Z342⟩,⟨Z607,(R Z1794 u97 97),Z3436,Z607⟩,⟨(R u82 Z912 82),(R u57 Z2080 57),Z3876,(R u82 Z912 82)⟩,⟨Z1161,(R Z2461 u64 64),Z4018,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1222 96),(R (R Z2619 u55 55) u59 59),Z4045⟩,⟨(R Z405 u80 80),Z1510,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z405 u80 80)⟩,⟨(R u109 Z664 109),(R u109 Z1898 109),Z3683,(R u109 Z664 109)⟩,⟨(R u82 Z998 82),(R Z2219 u111 111),Z3924,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R (R Z2722 u55 55) u61 61),Z4107⟩,⟨(R Z510 u66 66),(R u63 (R u31 Z1568 31) 63),(R (R Z3092 u59 59) u64 64),(R Z510 u66 66)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R Z1983 u47 47) u55 55),Z3786,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1063,(R Z2274 u124 124),Z3965,Z1063⟩⟩,⟨⟨Z307,Z1377,Z2781,Z307⟩,⟨Z555,(R u98 Z1739 98),Z3317,Z555⟩,⟨(R u82 (R u65 Z859 65) 82),Z2051,Z3858,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1114 82),(R u109 Z2358 109),Z3985,(R u82 Z1114 82)⟩⟩,⟨⟨Z346,(R u96 Z1432 96),(R u127 Z2849 127),Z346⟩,⟨(R Z616 u80 80),(R u98 Z1826 98),Z3488,(R Z616 u80 80)⟩,⟨Z948,(R u34 Z2126 34),Z3881,Z948⟩,⟨(R Z1176 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4025,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R (R Z2538 u97 97) u121 121),Z4030⟩,⟨Z353,Z1478,(R (R Z2880 u55 55) u64 64),Z353⟩,⟨Z646,(R u98 Z1838 98),Z3517,Z646⟩,⟨Z961,(R u98 Z2157 98),Z3900,Z961⟩⟩,⟨⟨Z158,Z1231,Z2644,Z4053⟩,⟨(R u65 Z443 65),(R u96 Z1529 96),(R u57 Z2969 57),(R u65 Z443 65)⟩,⟨Z697,(R u98 Z1932 98),Z3756,Z697⟩,⟨(R u82 Z1009 82),Z2230,Z3940,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R Z2748 u125 125),Z4135⟩,⟨Z522,(R u96 Z1643 96),(R (R Z3198 u61 61) u64 64),Z522⟩,⟨Z781,(R Z2010 u111 111),Z3826,Z781⟩,⟨Z1072,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3973,Z1072⟩⟩,⟨⟨Z331,(R Z1390 u95 95),Z2794,Z331⟩,⟨Z565,Z1754,Z3335,Z565⟩,⟨(R u82 Z901 82),Z2060,Z3863,(R u82 Z901 82)⟩,⟨Z1129,Z2367,Z4004,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1211,(R u98 (R u82 Z2577 82) 98),Z4036⟩,⟨Z379,(R Z1494 u95 95),Z2901,Z379⟩,⟨(R u109 Z654 109),Z1850,Z3620,(R u109 Z654 109)⟩,⟨Z967,Z2170,Z3909,Z967⟩⟩,⟨⟨(R Z191 u66 66),Z1264,Z2652,Z4058⟩,⟨(R u65 Z450 65),(R u96 Z1538 96),(R (R Z3015 u121 121) u124 124),(R u65 Z450 65)⟩,⟨(R Z718 u80 80),(R u98 Z1943 98),Z3761,(R Z718 u80 80)⟩,⟨Z1023,Z2253,Z3945,Z1023⟩⟩,⟨⟨Z262,Z1337,(R Z2752 u125 125),Z4140⟩,⟨Z544,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z3224 u125 125) u128 128),Z544⟩,⟨Z788,Z2020,Z3830,Z788⟩,⟨(R u18 Z1087 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3977,(R u18 Z1087 18)⟩⟩,⟨⟨Z335,Z1404,(R u127 Z2834 127),Z335⟩,⟨Z587,Z1780,Z3397,Z587⟩,⟨(R u82 Z907 82),(R u57 Z2067 57),Z3873,(R u82 Z907 82)⟩,⟨(R u31 Z1146 31),(R (R Z2458 u47 47) u64 64),(R Z4014 u124 124),(R u31 Z1146 31)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1215,Z2594,Z4042⟩,⟨(R Z401 u80 80),(R (R Z1499 u95 95) u125 125),(R Z2910 u128 128),(R Z401 u80 80)⟩,⟨(R u109 Z659 109),(R u109 Z1892 109),Z3661,(R u109 Z659 109)⟩,⟨(R u18 Z981 18),Z2205,Z3921,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1287 u121 121),(R Z2697 u124 124),(R Z4063 u124 124)⟩,⟨Z471,(R u96 Z1542 96),(R (R Z3068 u121 121) u124 124),Z471⟩,⟨Z724,Z1959,Z3765,Z724⟩,⟨Z1053,Z2267,Z3962,Z1053⟩⟩,⟨⟨(R Z299 u66 66),Z1371,Z2757,(R Z4150 u124 124)⟩,⟨Z550,(R u98 Z1735 98),(R Z3229 u128 128),Z550⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,Z3835,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1108 82),Z2349,Z3982,(R u82 Z1108 82)⟩⟩,⟨⟨Z343,(R u96 Z1421 96),(R u127 Z2843 127),Z343⟩,⟨(R Z612 u80 80),(R Z1796 u97 97),Z3439,(R Z612 u80 80)⟩,⟨(R u82 Z914 82),(R u109 Z2103 109),Z3877,(R u82 Z914 82)⟩,⟨Z1162,(R (R Z2482 u111 111) u128 128),Z4020,Z1162⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1223 96),Z2635,Z4046⟩,⟨Z406,Z1519,(R (R (R u57 Z2935 57) u59 59) u61 61),Z406⟩,⟨Z692,(R Z1901 u97 97),Z3688,Z692⟩,⟨(R u82 Z999 82),(R Z2221 u111 111),Z3929,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1302 18),(R (R Z2724 u55 55) u61 61),Z4115⟩,⟨Z512,(R u63 (R u31 Z1569 31) 63),(R (R Z3093 u59 59) u64 64),Z512⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1987,Z3789,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1064,(R Z2275 u124 124),Z3967,Z1064⟩⟩,⟨⟨Z309,Z1381,Z2782,Z309⟩,⟨Z556,(R u98 Z1742 98),Z3318,Z556⟩,⟨(R u82 (R u65 Z862 65) 82),Z2052,Z3859,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),(R u109 Z2359 109),Z3986,(R u82 Z1115 82)⟩⟩,⟨⟨Z348,(R u96 Z1437 96),(R u127 Z2850 127),Z348⟩,⟨(R Z617 u80 80),(R u98 Z1827 98),Z3489,(R Z617 u80 80)⟩,⟨Z950,(R u98 Z2145 98),Z3895,Z950⟩,⟨(R Z1177 u95 95),Z2488,Z4026,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1192,(R (R Z2539 u97 97) u121 121),(R Z4032 u124 124)⟩,⟨Z354,Z1479,(R (R Z2881 u55 55) u64 64),Z354⟩,⟨Z647,(R u98 Z1839 98),Z3553,Z647⟩,⟨Z962,(R u98 Z2158 98),Z3901,Z962⟩⟩,⟨⟨Z159,Z1235,Z2645,Z4054⟩,⟨(R u65 Z446 65),(R u96 Z1530 96),Z2977,(R u65 Z446 65)⟩,⟨Z703,(R u98 Z1936 98),Z3758,Z703⟩,⟨(R u82 Z1010 82),Z2233,Z3942,(R u82 Z1010 82)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),Z2749,Z4136⟩,⟨Z539,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z3199 u61 61) u64 64),Z539⟩,⟨Z782,Z2011,Z3827,Z782⟩,⟨Z1074,(R (R u109 Z2324 109) u111 111),Z3974,Z1074⟩⟩,⟨⟨Z332,(R Z1392 u95 95),Z2802,Z332⟩,⟨Z568,Z1763,Z3341,Z568⟩,⟨(R u82 Z902 82),Z2061,Z3864,(R u82 Z902 82)⟩,⟨(R u31 Z1131 31),Z2369,Z4006,(R u31 Z1131 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1212,(R u98 (R u82 Z2583 82) 98),Z4038⟩,⟨Z382,(R (R Z1495 u95 95) u125 125),(R Z2906 u128 128),Z382⟩,⟨Z656,Z1852,Z3632,Z656⟩,⟨Z970,(R (R Z2191 u47 47) u59 59),Z3911,Z970⟩⟩,⟨⟨Z194,Z1273,Z2656,Z4059⟩,⟨(R u65 Z452 65),(R u96 Z1539 96),(R u127 Z3061 127),(R u65 Z452 65)⟩,⟨(R Z719 u80 80),(R u98 Z1944 98),Z3762,(R Z719 u80 80)⟩,⟨Z1044,Z2254,Z3952,Z1044⟩⟩,⟨⟨Z287,Z1341,Z2753,Z4142⟩,⟨Z545,(R u34 (R u1 Z1666 1) 34),(R (R Z3225 u125 125) u128 128),Z545⟩,⟨Z790,Z2021,Z3831,Z790⟩,⟨(R u18 Z1095 18),Z2329,(R Z3979 u124 124),(R u18 Z1095 18)⟩⟩,⟨⟨Z340,Z1410,(R u127 Z2837 127),Z340⟩,⟨Z588,Z1789,Z3399,Z588⟩,⟨(R u82 Z909 82),Z2068,Z3874,(R u82 Z909 82)⟩,⟨Z1158,(R (R Z2459 u47 47) u64 64),Z4016,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1216 96),(R (R Z2615 u55 55) u59 59),Z4043⟩,⟨(R Z403 u80 80),Z1500,(R Z2911 u128 128),(R Z403 u80 80)⟩,⟨(R u109 Z660 109),(R u109 Z1893 109),Z3671,(R u109 Z660 109)⟩,⟨(R u18 Z986 18),(R Z2217 u111 111),Z3922,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1288,(R Z2699 u124 124),Z4064⟩,⟨Z472,Z1551,Z3085,Z472⟩,⟨Z761,(R (R Z1979 u47 47) u55 55),Z3774,Z761⟩,⟨Z1057,(R Z2272 u124 124),Z3963,Z1057⟩⟩,⟨⟨Z300,Z1375,Z2767,Z4152⟩,⟨Z551,(R u98 Z1736 98),(R u127 Z3257 127),Z551⟩,⟨(R u18 (R u1 Z838 1) 18),Z2042,Z3837,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R u109 Z2356 109),Z3983,(R u82 Z1109 82)⟩⟩,⟨⟨Z344,(R u96 Z1425 96),(R u127 Z2846 127),Z344⟩,⟨(R Z613 u80 80),(R u34 Z1802 34),Z3452,(R Z613 u80 80)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2114 u97 97) u121 121),Z3878,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1165,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4022,Z1165⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1225 96),Z2641,(R Z4048 u124 124)⟩,⟨(R u1 Z426 1),Z1520,Z2965,(R u1 Z426 1)⟩,⟨Z693,Z1905,Z3716,Z693⟩,⟨(R u82 Z1000 82),(R Z2222 u111 111),Z3931,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2733,Z4117⟩,⟨Z516,(R u63 (R u31 Z1571 31) 63),(R (R Z3094 u59 59) u64 64),Z516⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2005 u111 111),Z3801,(R (R Z776 u95 95) u111 111)⟩,⟨Z1065,(R u109 Z2307 109),Z3969,Z1065⟩⟩,⟨⟨Z328,Z1387,Z2783,Z328⟩,⟨Z557,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3328,Z557⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,Z3860,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1119 82),(R u109 Z2361 109),Z3994,(R u82 Z1119 82)⟩⟩,⟨⟨Z349,(R Z1444 u124 124),(R u127 Z2852 127),Z349⟩,⟨Z618,(R u98 Z1828 98),Z3493,Z618⟩,⟨Z951,(R u98 Z2148 98),Z3896,Z951⟩,⟨(R Z1179 u95 95),(R u57 Z2499 57),Z4027,(R Z1179 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
