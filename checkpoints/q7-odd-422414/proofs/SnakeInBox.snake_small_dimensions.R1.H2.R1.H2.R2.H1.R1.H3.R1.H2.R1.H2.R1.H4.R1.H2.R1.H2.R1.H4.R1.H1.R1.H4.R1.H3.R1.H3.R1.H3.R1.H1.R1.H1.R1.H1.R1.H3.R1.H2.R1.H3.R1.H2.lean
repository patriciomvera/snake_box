import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s1863908 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 450591) (lf 1711436585126035516) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 1695823) (lf 3309923) (lf 14161240211)) (node (lf 1482915) (lf 14765605018) (lf 117658213859356) (lf 1482915)) (node (lf 16174686383) (lf 1941613) (lf 13825065018) (lf 16174686383))) (node (node (lf 13355901063) (lf 1876181) (lf 3547567) (lf 13355901063)) (node (lf 118209782210711) (lf 53331750395921) (lf 3506545) (lf 118209782210711)) (node (lf 100617059360903) (lf 193520556802136) (lf 126454441230366) (lf 100617059360903)) (node (lf 16443154611) (lf 9298240007367613317292) (lf 15369617486) (lf 16443154611))) (node (node (lf 13624369291) (lf 1035945575865442438) (lf 3522871) (lf 13624369291)) (node (lf 10478164980977407000588) (lf 1728595) (lf 3506557) (lf 10478164980977407000588)) (node (lf 129204361715851) (lf 1941733) (lf 15436374118) (lf 129204361715851)) (node (lf 66524279119897) (lf 203417436438578) (lf 138553498501216) (lf 66524279119897))) (node (node (lf 113811198697607) (lf 15772262603) (lf 3440975) (lf 113811198697607)) (node (lf 1286297) (lf 14430134471) (lf 86871619387416) (lf 1286297)) (node (lf 97318524477583) (lf 66528037642313) (lf 131953073193006) (lf 97318524477583)) (node (lf 33539064504349) (lf 1892567) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1204363) (lf 1548473) (lf 139104597409980) (lf 1204363)) (node (lf 29139004497941) (lf 1504246261309030414) (lf 3457383) (lf 29139004497941)) (node (lf 1482925) (lf 53332555767837) (lf 136349911810076) (lf 1482925)) (node (lf 16174686377) (lf 68727060930637) (lf 1876026) (lf 16174686377))) (node (node (lf 22541666230281) (lf 56630151028807) (lf 3178789) (lf 22541666230281)) (node (lf 31337759301641) (lf 123709085573325) (lf 3408249) (lf 31337759301641)) (node (lf 8486322021408760414342) (lf 15101305041) (lf 138549069316126) (lf 8486322021408760414342)) (node (lf 16443220149) (lf 1657386792527724592) (lf 138552290541646) (lf 16443220149))) (node (node (lf 42333143965709) (lf 14564270279) (lf 3162431) (lf 42333143965709)) (node (lf 14832607389) (lf 117661972979858) (lf 10939924496) (lf 14832607389)) (node (lf 7315267629) (lf 1612345848116297766) (lf 16644333688) (lf 7315267629)) (node (lf 12416639145) (lf 8121131093) (lf 16644874360) (lf 12416639145))) (node (node (lf 10035389073414974177288) (lf 6241755211) (lf 3424599) (lf 10035389073414974177288)) (node (lf 1843353) (lf 53332287348761) (lf 10201022488) (lf 1843353)) (node (lf 96768768655502) (lf 136905372803241) (lf 12214362166) (lf 96768768655502)) (node (lf 68723570745373) (lf 2039929) (lf 68723570745373) (lf 68723570745373)))) (node (node (node (lf 1105927) (lf 581699) (lf 3187075) (lf 1105927)) (node (lf 47830836387863) (lf 114363102445710) (lf 3441003) (lf 47830836387863)) (node (lf 1368103) (lf 68725718556701) (lf 100066161770526) (lf 1368103)) (node (lf 92484965266054652776169490) (lf 139104396091627) (lf 16643981370) (lf 92484965266054652776169490))) (node (node (lf 1138699) (lf 56630151012359) (lf 3326245) (lf 1138699)) (node (lf 10330573028832560971784) (lf 132506252353743) (lf 3506553) (lf 10330573028832560971784)) (node (lf 3825606697) (lf 106993846205060452603936802) (lf 12215148598) (lf 3825606697)) (node (lf 31339772796951) (lf 132506990739664) (lf 131955757547606) (lf 31339772796951))) (node (node (lf 43433863553039) (lf 15638077641) (lf 3195205) (lf 43433863553039)) (node (lf 10671579279) (lf 14832804051) (lf 113259361976336) (lf 10671579279)) (node (lf 11611234445) (lf 15504007367) (lf 11677491246) (lf 11611234445)) (node (lf 16711622825) (lf 68727597867061) (lf 138553901154406) (lf 16711622825))) (node (node (lf 5570207763) (lf 7315496973) (lf 3375457) (lf 5570207763)) (node (lf 417827) (lf 136903761928345) (lf 15369175064) (lf 417827)) (node (lf 62125695672337) (lf 1925227) (lf 12214640694) (lf 62125695672337)) (node (lf 12684992669) (lf 1693419987324829752) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 10134610055) (lf 11953940565911115726914) (lf 3350935) (lf 10134610055)) (node (lf 100615985488019) (lf 62128917192783) (lf 3375473) (lf 100615985488019)) (node (lf 100617059377319) (lf 16980353237) (lf 117658348077086) (lf 100617059377319)) (node (lf 3825639475) (lf 139104396091597) (lf 16107044931) (lf 3825639475))) (node (node (lf 10403045515) (lf 127007083520135) (lf 3211569) (lf 10403045515)) (node (lf 10671579283) (lf 8265082710607389065360) (lf 3375485) (lf 10671579283)) (node (lf 15637749927) (lf 893029) (lf 14362001443) (lf 15637749927)) (node (lf 12282290327) (lf 7852548179) (lf 15369764960) (lf 12282290327))) (node (node (lf 113810124955787) (lf 58829174317131) (lf 3490121) (lf 113810124955787)) (node (lf 1302685) (lf 1761367) (lf 126453501706256) (lf 1302685)) (node (lf 15906349229) (lf 66528037642343) (lf 11677769774) (lf 15906349229)) (node (lf 3959840811) (lf 1117027413064843444) (lf 3959840811) (lf 3959840811))) (node (node (lf 10403111059) (lf 14832771277) (lf 3490145) (lf 10403111059)) (node (lf 1466531) (lf 14832722075) (lf 95667980976156) (lf 1466531)) (node (lf 132503030849709) (lf 130307900137643) (lf 131953610063926) (lf 132503030849709)) (node (lf 483383) (lf 2072701) (lf 483383) (lf 483383))))) (node (node (node (node (lf 1138823) (lf 385055) (lf 139104664527037) (lf 1138823)) (node (lf 14161436819) (lf 43435743043599) (lf 3342691) (lf 14161436819)) (node (lf 1417385) (lf 14094516378) (lf 123155772080156) (lf 1417385)) (node (lf 11879686289) (lf 68727060930667) (lf 14362001466) (lf 11879686289))) (node (node (lf 13356032135) (lf 125358554317000) (lf 3522833) (lf 13356032135)) (node (lf 7896026202252887867526) (lf 62128917192777) (lf 3359091) (lf 7896026202252887867526)) (node (lf 127005875364007) (lf 193520556802128) (lf 128653464518686) (lf 127005875364007)) (node (lf 12685090997) (lf 1974385) (lf 126457662455886) (lf 12685090997))) (node (node (lf 13624500363) (lf 1646665) (lf 3211577) (lf 13624500363)) (node (lf 10478164998020038606868) (lf 5839167571) (lf 3383707) (lf 10478164998020038606868)) (node (lf 783720904639398026) (lf 2007269) (lf 16107044899) (lf 783720904639398026)) (node (lf 66524279021593) (lf 203416228479026) (lf 15436914790) (lf 66524279021593))) (node (node (lf 113811198828687) (lf 15772278987) (lf 3490127) (lf 113811198828687)) (node (lf 1286289) (lf 972895731106496662) (lf 10939990040) (lf 1286289)) (node (lf 96218744414351) (lf 66528037642281) (lf 136351119769646) (lf 96218744414351)) (node (lf 33539064438813) (lf 1892535) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 1335435) (lf 1548465) (lf 139104597278908) (lf 1335435)) (node (lf 46731190542357) (lf 114912858300559) (lf 3506535) (lf 46731190542357)) (node (lf 1876141) (lf 68725987057741) (lf 10603487262) (lf 1876141)) (node (lf 16174686353) (lf 68727060930605) (lf 15435874362) (lf 16174686353))) (node (node (lf 40133852274697) (lf 56630687899719) (lf 3195173) (lf 40133852274697)) (node (lf 31337759285257) (lf 132505178595533) (lf 3424633) (lf 31337759285257)) (node (lf 8486322024707295297670) (lf 15101272273) (lf 11677319203) (lf 8486322024707295297670)) (node (lf 9002857885867424759956) (lf 1657386792259289136) (lf 123159664394326) (lf 9002857885867424759956))) (node (node (lf 1171471) (lf 15638012103) (lf 3350935) (lf 1171471)) (node (lf 8117414155484147122316) (lf 1744981) (lf 95667175669776) (lf 8117414155484147122316)) (node (lf 7315365933) (lf 1612345848116068390) (lf 16912769148) (lf 7315365933)) (node (lf 12416639129) (lf 8121131061) (lf 16913309820) (lf 12416639129))) (node (node (lf 10035389090457605734408) (lf 7315497035) (lf 3473751) (lf 10035389090457605734408)) (node (lf 1843345) (lf 66526426882073) (lf 113259898847256) (lf 1843345)) (node (lf 96218677297294) (lf 132506789159081) (lf 113261912113206) (lf 96218677297294)) (node (lf 11658617006051033448476) (lf 1693419988130267224) (lf 11658617006051033448476) (lf 11658617006051033448476)))) (node (node (node (lf 4764803079) (lf 614467) (lf 3195139) (lf 4764803079)) (node (lf 47830433718279) (lf 113813011087502) (lf 3539307) (lf 47830433718279)) (node (lf 56628540203047) (lf 15101305045) (lf 10603675678) (lf 56628540203047)) (node (lf 100617462112403) (lf 132507057873101) (lf 16912449594) (lf 100617462112403))) (node (node (lf 5033271307) (lf 56630687883271) (lf 3162407) (lf 5033271307)) (node (lf 1269787) (lf 132505178595473) (lf 3539321) (lf 1269787)) (node (lf 7046897705) (lf 126459139874978) (lf 475171) (lf 7046897705)) (node (lf 11437233557518980268054) (lf 132506990739632) (lf 136353804124246) (lf 11437233557518980268054))) (node (node (lf 96217938927759) (lf 15638143177) (lf 3293509) (lf 96217938927759)) (node (lf 10671546511) (lf 16443416787) (lf 117657408552976) (lf 10671546511)) (node (lf 15906218155) (lf 15504007335) (lf 113261375242286) (lf 15906218155)) (node (lf 9150418326558640242840) (lf 139104933028021) (lf 136355146301546) (lf 9150418326558640242840))) (node (node (lf 3422740499) (lf 100344827939109294114947084) (lf 3408225) (lf 3422740499)) (node (lf 811043) (lf 8265118743802991411352) (lf 131951596797976) (lf 811043)) (node (lf 62125695639569) (lf 1630362445917470794) (lf 15369420854) (lf 62125695639569)) (node (lf 16980091053) (lf 16712114361) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 11208351879) (lf 1679561) (lf 3449251) (lf 11208351879)) (node (lf 118208171532435) (lf 53331750412305) (lf 3441009) (lf 118208171532435)) (node (lf 96218610196615) (lf 16980353229) (lf 123155906297886) (lf 96218610196615)) (node (lf 7852204085) (lf 139104396091565) (lf 16643981379) (lf 7852204085))) (node (node (lf 11476787339) (lf 127008023109831) (lf 3162419) (lf 11476787339)) (node (lf 10671579275) (lf 8855446076609906966672) (lf 3391869) (lf 10671579275)) (node (lf 8560118009301034123400) (lf 958565) (lf 14362632278) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 7852417075) (lf 126458870415456) (lf 828762948696850582))) (node (node (lf 113811198697611) (lf 43435877294091) (lf 3342667) (lf 113811198697611)) (node (lf 1302681) (lf 1540279456911474758) (lf 131951059927056) (lf 1302681)) (node (lf 8707709976289488486540) (lf 62129454243913) (lf 15369355310) (lf 8707709976289488486540)) (node (lf 3959840795) (lf 2040039) (lf 3959840795) (lf 3959840795))) (node (node (lf 12013723795) (lf 15906513101) (lf 3514795) (lf 12013723795)) (node (lf 1859747) (lf 14161633435) (lf 100066027552796) (lf 1859747)) (node (lf 11879702697) (lf 129758144512202) (lf 136351656640566) (lf 11879702697)) (node (lf 483375) (lf 1711436585663037532) (lf 483375) (lf 483375))))) (node (node (node (node (lf 1204359) (lf 1432176570965278750) (lf 139104127525053) (lf 1204359)) (node (lf 7748434236364146507923) (lf 1504246261309063238) (lf 3359079) (lf 7748434236364146507923)) (node (lf 1482921) (lf 1810525) (lf 126454307012636) (lf 1482921)) (node (lf 16174686381) (lf 62129722712141) (lf 15033172026) (lf 16174686381))) (node (node (lf 7305658333200028598407) (lf 1630279) (lf 3522841) (lf 7305658333200028598407)) (node (lf 1253401) (lf 53331750363153) (lf 3424627) (lf 1253401)) (node (lf 127005338427527) (lf 193520556769360) (lf 131951999451166) (lf 127005338427527)) (node (lf 16443187381) (lf 1657386792527921232) (lf 131955220676686) (lf 16443187381))) (node (node (lf 15944059559947) (lf 99135754527527676485877768) (lf 3522875) (lf 15944059559947)) (node (lf 10478164998020038606860) (lf 5704933395) (lf 85771570872336) (lf 10478164998020038606860)) (node (lf 1053936882281627786) (lf 1892455) (lf 16107462768) (lf 1053936882281627786)) (node (lf 11511025036863824265240) (lf 2007157) (lf 16107044965) (lf 11511025036863824265240))) (node (node (lf 7600770206283894702214) (lf 13893197963) (lf 3391829) (lf 7600770206283894702214)) (node (lf 1843357) (lf 1777753) (lf 95667712540696) (lf 1843357)) (node (lf 96768768688294) (lf 108807751488355205353373736) (lf 138550143057966) (lf 96768768688294)) (node (lf 68723570860061) (lf 1761463) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1335443) (lf 1515697) (lf 139104060407996) (lf 1335443)) (node (lf 1237015) (lf 114363102478534) (lf 3309929) (lf 1237015)) (node (lf 1876149) (lf 53332555702301) (lf 10940039198) (lf 1876149)) (node (lf 8855234388183685070992) (lf 62129722466349) (lf 15704342586) (lf 8855234388183685070992))) (node (node (lf 756688309946753158) (lf 56630687948871) (lf 3260709) (lf 756688309946753158)) (node (lf 10330573028832560988180) (lf 123709085573321) (lf 3449251) (lf 10330573028832560988180)) (node (lf 1384489) (lf 123709823844560) (lf 11678277678) (lf 1384489)) (node (lf 1499191) (lf 132507057856721) (lf 14362124374) (lf 1499191))) (node (node (lf 43431850270731) (lf 13490512009) (lf 3547567) (lf 43431850270731)) (node (lf 1302559) (lf 102762974726248130400632852) (lf 100065222246416) (lf 1302559)) (node (lf 11879686315) (lf 1612345298024710182) (lf 100067235512366) (lf 11879686315)) (node (lf 16711622839) (lf 8389566549) (lf 131956831289446) (lf 16711622839))) (node (node (lf 14026940559) (lf 5167996941) (lf 3490135) (lf 14026940559)) (node (lf 1008893188419813520) (lf 66526963769369) (lf 117657945423896) (lf 1008893188419813520)) (node (lf 1450033) (lf 9150666052579048063144) (lf 117659958689846) (lf 1450033)) (node (lf 12685058205) (lf 1693419988130267192) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 1543626759) (lf 811075) (lf 3293443) (lf 1543626759)) (node (lf 47832447000599) (lf 1712209) (lf 3342701) (lf 47832447000599)) (node (lf 88858040197222780681601030) (lf 15101305037) (lf 10603749406) (lf 88858040197222780681601030)) (node (lf 98968060313746) (lf 132507057873069) (lf 14362001475) (lf 98968060313746))) (node (node (lf 5033287691) (lf 118211393167559) (lf 3211559) (lf 5033287691)) (node (lf 32437539397651) (lf 132506252353741) (lf 3187075) (lf 32437539397651)) (node (lf 11879653543) (lf 827491) (lf 1335354) (lf 11879653543)) (node (lf 101717107859607) (lf 132506990543024) (lf 138552827412566) (lf 101717107859607))) (node (node (lf 113811198713999) (lf 8560262142083443769480) (lf 3342661) (lf 113811198713999)) (node (lf 87421577519247) (lf 16443482325) (lf 123154966773776) (lf 87421577519247)) (node (lf 12685025453) (lf 15503777959) (lf 117659421818926) (lf 12685025453)) (node (lf 4094124083) (lf 139104664330421) (lf 136355548954736) (lf 4094124083))) (node (node (lf 5570453523) (lf 14027432139) (lf 3440993) (lf 5570453523)) (node (lf 1368227) (lf 9150593986187843240088) (lf 136349643374616) (lf 1368227)) (node (lf 11215841098488869093392) (lf 1630362445917470762) (lf 126456051843126) (lf 11215841098488869093392)) (node (lf 16980091037) (lf 16712016057) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 13355835527) (lf 1745097) (lf 3482023) (lf 13355835527)) (node (lf 118209782145171) (lf 62127843434513) (lf 3457393) (lf 118209782145171)) (node (lf 127005338443943) (lf 9298167940976408625308) (lf 10604027934) (lf 127005338443943)) (node (lf 4094074901) (lf 8855504637150434525356) (lf 117661569302606) (lf 4094074901))) (node (node (lf 13624270987) (lf 118211393151111) (lf 3277107) (lf 13624270987)) (node (lf 1286173) (lf 8855446076609906933904) (lf 3416479) (lf 1286173)) (node (lf 1400875) (lf 1876195) (lf 15033172003) (lf 1400875)) (node (lf 1515577) (lf 203417436569682) (lf 131956428636256) (lf 1515577))) (node (node (lf 96217938911367) (lf 12175328511995280900106) (lf 3457357) (lf 96217938911367)) (node (lf 1302673) (lf 1540279456911474710) (lf 136349106503696) (lf 1302673)) (node (lf 1433647) (lf 62129454243881) (lf 126455514972206) (lf 1433647)) (node (lf 11584825526706189451290) (lf 2040023) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 14161207443) (lf 14027432077) (lf 3539297) (lf 14161207443)) (node (lf 10773348927599370633250) (lf 14765670602) (lf 10469457948) (lf 10773348927599370633250)) (node (lf 97318524493969) (lf 129758144512170) (lf 138550679928886) (lf 97318524493969)) (node (lf 483359) (lf 1711436585663037500) (lf 483359) (lf 483359))))) (node (node (node (node (lf 1335431) (lf 12685090993) (lf 139104597410012) (lf 1335431)) (node (lf 15944596496403) (lf 1504246261309063182) (lf 3424615) (lf 15944596496403)) (node (lf 1876137) (lf 68725987057749) (lf 131951865233436) (lf 1876137)) (node (lf 11879653521) (lf 62129722712109) (lf 827450) (lf 11879653521))) (node (node (lf 1122313) (lf 47834058006599) (lf 3522845) (lf 1122313)) (node (lf 13745439023113) (lf 62128917192721) (lf 3375481) (lf 13745439023113)) (node (lf 8486285992611741450374) (lf 1585320401323098192) (lf 136350046027806) (lf 8486285992611741450374)) (node (lf 12685058197) (lf 1657386792527921200) (lf 136353267253326) (lf 12685058197))) (node (node (lf 24740957921293) (lf 14027399367) (lf 3277117) (lf 24740957921293)) (node (lf 10478164998020038557708) (lf 5839151123) (lf 86871082516496) (lf 10478164998020038557708)) (node (lf 1417261) (lf 1612345848116297798) (lf 16643981347) (lf 1417261)) (node (lf 12416639157) (lf 8389599349) (lf 16108003440) (lf 12416639157))) (node (node (lf 9346855575561) (lf 1053955576194228362) (lf 3359063) (lf 9346855575561)) (node (lf 1253521) (lf 66526963769431) (lf 100065759117336) (lf 1253521)) (node (lf 96768768688270) (lf 132506789404841) (lf 12214288438) (lf 96768768688270)) (node (lf 68723570810909) (lf 136354878636214) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 89070240874630) (lf 12617973936) (lf 3162371) (lf 89070240874630)) (node (lf 47830433718291) (lf 114363102478478) (lf 3359083) (lf 47830433718291)) (node (lf 1026919682631073954) (lf 68725987057693) (lf 95668115193886) (lf 1026919682631073954)) (node (lf 1466419) (lf 110016824868412175078228012) (lf 16107044922) (lf 1466419))) (node (node (lf 900803498022609030) (lf 47834057990151) (lf 3309861) (lf 900803498022609030)) (node (lf 10330573028832560988168) (lf 132505178595529) (lf 3473785) (lf 10330573028832560988168)) (node (lf 3825541159) (lf 7181492323) (lf 12214255651) (lf 3825541159)) (node (lf 3825655859) (lf 132507057660081) (lf 126458199326806) (lf 3825655859))) (node (node (lf 43431850270727) (lf 14564335817) (lf 3178821) (lf 43431850270727)) (node (lf 10671579287) (lf 14564368595) (lf 9664151568) (lf 10671579287)) (node (lf 12684992683) (lf 128108608413863) (lf 11677417518) (lf 12684992683)) (node (lf 16711622837) (lf 68727597867093) (lf 136354877866086) (lf 16711622837))) (node (node (lf 1204243) (lf 6241787981) (lf 3318163) (lf 1204243)) (node (lf 319523) (lf 136903762026649) (lf 123155503644696) (lf 319523)) (node (lf 62125695688721) (lf 9150634525732254580904) (lf 123157516910646) (lf 62125695688721)) (node (lf 16980091061) (lf 1693419988130136120) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 4765048839) (lf 630857) (lf 3326211) (lf 4765048839)) (node (lf 100615582834835) (lf 62127843434573) (lf 3285391) (lf 100615582834835)) (node (lf 88859811084653856798556166) (lf 16980386013) (lf 113260301500446) (lf 88859811084653856798556166)) (node (lf 1482805) (lf 139104127639725) (lf 15033172035) (lf 1482805))) (node (node (lf 5033385995) (lf 113812943986823) (lf 3309863) (lf 5033385995)) (node (lf 10671595675) (lf 132506252353737) (lf 3219847) (lf 10671595675)) (node (lf 12416524455) (lf 860261) (lf 13825761358) (lf 12416524455)) (node (lf 12416639143) (lf 132506722107568) (lf 15033213024) (lf 12416639143))) (node (node (lf 96217938911371) (lf 1663051) (lf 3424585) (lf 96217938911371)) (node (lf 87421510402190) (lf 9003002018649834406036) (lf 15369109520) (lf 87421510402190)) (node (lf 15906250925) (lf 1908841) (lf 123156980039726) (lf 15906250925)) (node (lf 4094124059) (lf 1135043461982748852) (lf 138555109113976) (lf 4094124059))) (node (node (lf 10134659219) (lf 14832738507) (lf 3473761) (lf 10134659219)) (node (lf 1400995) (lf 9150593986187843141784) (lf 86871887822876) (lf 1400995)) (node (lf 11879702701) (lf 1630361895557480490) (lf 128655075131446) (lf 11879702701)) (node (lf 1135011022027194524) (lf 1121530463204868280) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 11208417415) (lf 1745101) (lf 3514795) (lf 11208417415)) (node (lf 100615985488007) (lf 62128917192781) (lf 3482023) (lf 100615985488007)) (node (lf 100616656707719) (lf 1843297) (lf 15369224222) (lf 100616656707719)) (node (lf 12685058227) (lf 9298226494919463764140) (lf 123159127523406) (lf 12685058227))) (node (node (lf 11476885643) (lf 1035945575462789254) (lf 3326259) (lf 11476885643)) (node (lf 10478020865789331144716) (lf 8855446076609772716176) (lf 3441021) (lf 10478020865789331144716)) (node (lf 129204361732267) (lf 1908965) (lf 15033720928) (lf 129204361732267)) (node (lf 66524279136281) (lf 203417436569650) (lf 136354475212896) (lf 66524279136281))) (node (node (lf 113810124955783) (lf 13893214411) (lf 3359055) (lf 113810124955783)) (node (lf 1843359) (lf 1540279456911376406) (lf 138548129792016) (lf 1843359)) (node (lf 97318524510375) (lf 57731273269289) (lf 128654538260526) (lf 97318524510375)) (node (lf 1548349) (lf 2039991) (lf 1548349) (lf 1548349))) (node (node (lf 12013756563) (lf 15906611405) (lf 3162467) (lf 12013756563)) (node (lf 1384611) (lf 14765670554) (lf 113260167282716) (lf 1384611)) (node (lf 11879702673) (lf 129207784521898) (lf 548922) (lf 11879702673)) (node (lf 450607) (lf 1711436585662906428) (lf 450607) (lf 450607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa121c7c339071d 0x8541a345d98532 0x3cc1a442118422 0x91c14745db81de) (w 0x130c24245dd8526 0x16ec1ac85be8bbf 0x178e25684aa8bc3 0x179625584ad0935)) (q (w 0x12b423a45e78756 0x17ae19285e98956 0xd641f545ed87de 0x17c62ef84a68bdf) (w 0x12222f9c2a7098d 0x98c17e4489883a 0x17de26184988beb 0x17ba2fcc4710649))) (q (q (w 0x89414945e78bce 0x17f615383248bf7 0x35a21dc4b50875 0xd3c1b745ff8142) (w 0x17dc24246018496 0x53c0a98408890b 0x12ec25e84728bef 0x14ee29d800e8c07)) (q (w 0x18162a680630ad5 0x118a303c47b08f1 0x7e4289446388f6 0x14fe29f800e8c13) (w 0x115229ac535001d 0x182e21882190832 0x155a306c12302c9 0x88a307c59f00c6)))) (q (q (q (w 0xd0c20342a98552 0x12b423446118682 0x119e261846688d3 0x184e1f782df094e) (w 0x88c1ec827b080d 0x14c6298800e8c2b 0x88a30bc46908c1 0x119c238431b8636)) (q (w 0x12ee25e84ba8c33 0xc8a30dc06301ad 0x43a20fc41f08f2 0x172c2a5856502ee) (w 0x152c0bd85648a97 0x113e22782188a97 0x10c22e5c1b902d5 0xbfa20cc0fd0832))) (q (q (w 0x15c06b443180fa 0x187e0c0820e8c3b 0x3a310c603064d 0xc5c17f46238172) (w 0x117e261845e8c4b 0x18a6144862788e2 0xb7c1a5848908d5 0x143c0fe854e8913)) (q (w 0x80c0fd85128c57 0xbf2315c62b0407 0xd641a5462d84ca 0x18c629085250c5f) (w 0xd6431884850755 0x3a242c5210a4a 0x14dc007452d8a5a 0x18c619785228a6f))))) (q (q (q (q (w 0x49a242c4850a4d 0x9441b7412781ea 0x5a2319c3b50766 0xeda31ac11902f6) (w 0xafa31bc24f04a6 0xa44149824f04ea 0x107620e849c849f 0xb9c2b1449d8756)) (q (w 0xf1c1f746398aaa 0x123a31dc41b0956 0x18f6253848f8986 0x18fe081810903a5) (w 0x190612b82c10605 0x128a252c4ad0949 0x9dc13344a38986 0xffa261c2ff0606))) (q (q (w 0x17a41934643878e 0x191e25383f08c8b 0x12ac1ff841b097d 0xe7e1a0839e8837) (w 0x17ea255c4bb0951 0x12d420745fb84ae 0x192607e80010852 0x149a325c2ed07dd)) (q (w 0xf842c5464d878e 0x193632685288c9f 0x1946180825706e5 0x103e208840f0001) (w 0xf8c208c247047d 0x9940518293051e 0x512329c0030012 0x19560b4816b02ee)))) (q (q (q (w 0xa42329c65301ad 0x10c406b40218042 0x2ec32944318172 0x195e05c853e8ca7) (w 0x10461498411051d 0xcbc1bb465984ca 0x5360a6814486ef 0x195407a80f702d5)) (q (w 0x6240fb820e8cab 0x88a32dc103020a 0x1084222465d855e 0x1116131837a8843) (w 0x1914325c1bf0c95 0x23406b464585da 0x3ec19e83328cbf 0xfc020837e8cc3))) (q (q (w 0x199613182928cc7 0xecc1da82510571 0xec01e837e8ccf 0x19a61ac83f0807b) (w 0x101a335c3c5080d 0xf7c2df466d8722 0xf742b6466f8ade 0xf6c199467187be)) (q (w 0xcce1f183328ce7 0x149218dc3190635 0x68420546758302 0xef41c0866a8cef) (w 0x8d418d862c8cd7 0x8d6132829305c2 0xb860a9815702cd 0x5560a7815502cd)))))) (q (q (q (q (q (w 0x59a170c2e1081a 0xfc0b54135826a 0x72410746798caa 0x19f615782908cf7) (w 0x103233fc3af0739 0xb5420646818702 0x1a161ab83f08d07 0x4ea343c0b90a69)) (q (w 0x1932126c24d0496 0xe0c2004689862e 0x17c00f80d68d17 0x1a3e1c183a88d1b) (w 0x88a243c4ad090d 0x18c1474315862a 0x1a4e05c80d68d23 0xc5234ac27705fd))) (q (q (w 0x19ac1b943158626 0x1a5e0a0816a8cd7 0xaa234cc2630519 0x18c14942a9855a) (w 0x138e271800e855b 0x88a07fc0ff001d 0x182c07e42b7856e 0x936126823e8c17)) (q (w 0x102a34dc47b0941 0x1a54181469d862e 0xa40e180ae8d2b 0xbf402082668d3f) (w 0x7ec2b346a185fe 0x1a960c483b28d47 0xc92353c38306e5 0xada354c2df0c32)))) (q (q (q (w 0x17ac1f842b5856a 0x17ae1ac82b785da 0xa3a09ac13502d5 0x11e2020c0410072) (w 0x189c14244798d36 0xbb4190469b864a 0x115622a82188d57 0x11b2356c2010a99)) (q (w 0xbc09d446d88f6 0x110622684408d5f 0xa32358c2950749 0x8fc00ec28f003a) (w 0x37c31546b3851a 0x1ade1ac83468d6b 0x1ae623a846905b9 0x86235dc2570d65))) (q (q (w 0x17a41f5445388a6 0x18a631483248d7b 0x158235fc1f90a9d 0x143a35bc55d0d6e) (w 0x101c2b246ad8d5a 0x176611685d88d83 0x652361c1cd0a99 0x3d409540f981f2)) (q (w 0x6561a183d88257 0x5120a1c0f70285 0x3d4094414581ee 0xf6619f86008253) (w 0xe721ebc34307ad 0xcfc1b6439d8682 0xe861a083a086db 0x19ca1b7c33f06dd))))) (q (q (q (q (w 0x3dc0a6460181f6 0x3ee07d8332829b 0xd92109c21304b9 0x3c40c8425d866e) (w 0x456077811481e3 0xcc2077c0ef022d 0xd0433f411781e6 0xcc602b86968323)) (q (w 0x194a199c5490c45 0x184430a436580b2 0x105620a80008c23 0x220bc4170001) (w 0x10a407e40018826 0x10a621580fc8827 0x3f2215c42d01f9 0x112410240fd885e))) (q (q (w 0x8662288218840b 0x912216c4590489 0x1174139424588ae 0x12f423282cc84e7) (w 0x9162568244859b 0x10b2139c49f04e5 0x1134211442d88f6 0x109622684248847)) (q (w 0x11fa213c44d084d 0x12d4219442f896a 0x81625a82048867 0x10a2000c4b70001) (w 0x12dc10c4429896e 0x10ae24b842a8433 0x114a20ac46f0829 0x112c21f444988de)))) (q (q (q (w 0x105e2258416887f 0x3a07ac0f5001d 0x3dc00741018202 0x112e286800e81ef) (w 0x3a226c541001d 0x152400744518a8a 0x3e264800e88a7 0x43a003c007021d)) (q (w 0x34087400b8016 0xcd410a8116801b 0x45e09c83d8821f 0x1a8a0c8c27b0321) (w 0x7e436143d983fe 0x34003852c88af 0xb0416e44598016 0x13c118828888bb))) (q (q (w 0x119610086c28463 0x156c0e781d108b1 0x115e22b854e88df 0x11ee04f80990a59) (w 0x102a23fc38106f5 0x54c1d042d385a6 0x125e1bd837f0743 0x3d224fc09505b9)) (q (w 0x106c1f744ad8036 0x1236224848c8837 0x153425ac3e30ab9 0x12f61c08444896f) (w 0xcbc2f7863d0d4d 0xf8c2a644c9878e 0x15061e385648a1b 0xe261c583890c15))))))) (q (q (q (q (q (q (w 0x14b21c5c22b08a9 0x125a296c0bb0172 0xf1c360449784c6 0x6a42064545878a) (w 0x18560d481948a93 0x10321d8c3570761 0x116230ac4070c2a 0xe0c1fd44598ab6)) (q (w 0x18f608783be8c47 0x9461da82510765 0x9be13782690509 0x105a1a6c1150699) (w 0xa241428035002a 0x194e0d880f0802b 0x6c61e081b10a19 0x9861c9826106f5))) (q (q (w 0xa2414280350425 0x6c60d882dc8727 0xf061ff86030641 0x3ba286c3c70c45) (w 0x1ae419040ef886e 0x188e0f78408886f 0x19ce18080810591 0x2404082670601)) (q (w 0xe82133c6a10592 0xe861bd837f04fe 0x83a33fc3dd0aa9 0x180c2004697839a) (w 0xc3c0f283230c07 0xb0412b866a8d47 0x1532335c2ff0602 0xb0417e46a787be)))) (q (q (q (w 0xbc417782228d73 0x19ce33982fc85df 0x88a360c2950769 0xe6c20446c384f2) (w 0xe8410f86728d8b 0x54c0a143a1892e 0x19ce1cb8408892f 0xc8a24fc2e9093d)) (q (w 0x98c1d046c7854e 0x1b2623c83a88743 0x1162365c5e90641 0x12da366c1f303de) (w 0x117225bc64b0bde 0xaac32e445d811a 0xe9423c83248cbb 0x1af635e83248d9f))) (q (q (w 0x1852368c2a306c2 0xe7230ac21f0732 0x11e41d546d3843e 0xeaa36ac2a70bfa) (w 0x1b3410746d786b2 0x1b6e16786a08db3 0xc8236ec0d90c55 0x1a9a301c30f0c06)) (q (w 0x17f236fc50f0402 0x1a9a364c2a70d92 0xf02353c54f03f2 0x1b7427c83c1861e) (w 0x7a430546e183be 0xa7c1518363079e 0xea41d383fb0802 0x11dc239841d0976))))) (q (q (q (q (w 0x116418781970642 0x61c071818309f2 0x15442ac86c90996 0x12da0c1c16d0a56) (w 0x132c27285fd0bd2 0x6c214fc0e301c2 0xe241f085550586 0xfbc0f383630aba)) (q (w 0x178c1ff83eb0bde 0x11d423384a30976 0xc3c190847108e6 0xf1c368829f09f2) (w 0x6c629585510ab2 0xb942ab820f0306 0xd642f341838ac6 0x60c1e386e0853f))) (q (q (w 0x60e2b182e50aae 0xefc16281af01e1 0x120c21d810f077a 0x6be1c484190826) (w 0x11d20c1c1830ac1 0x132c2fe82c58c76 0x10ee0de82e501c6 0xc3c162c2c50641)) (q (w 0x6f4172843b09f2 0x7ac18584008877 0x10641c4844708aa 0xf441e781470856) (w 0xfbc22c836306c2 0x178c0e381c907e2 0x11cc23a854d0976 0x143c2fe81fd0402)))) (q (q (q (w 0x2f407180d90996 0x6f429585510ab2 0x158c21d8182817b 0x155c2b285610d4e) (w 0xf441e783888307 0xd8c1b081ae83d7 0x17bc0f481e703ca 0x14341fd83ef07d6)) (q (w 0x11c425183c707fe 0x11d42f184730976 0x10bc0cc863c835f 0xd841c1844f0712) (w 0x17bc1fe83070616 0xf1c1ff83ef07d6 0x11cc25d84710946 0xfea183c4750bc6))) (q (q (w 0xfc20d8c3c70362 0xf3e1b1830b8386 0xa8e15183610755 0xf7c0d8c1b10ac5) (w 0x12ec28782010a9a 0xe221e8c32108e6 0xd6c1ae849f0586 0xffc2ae855503ce)) (q (w 0x15341e283db07ba 0x15442ac83df07ee 0x12ec23884670a56 0x13e406d84e508e6) (w 0xeac1ab86c901b2 0xf4406e84cb054e 0x5b41908477083a 0x12ec2b081b1041e)))))) (q (q (q (q (q (w 0x155c0c1832108e6 0xe842a941838aca 0x15541bd82570bb2 0xf6c1ee86010aba) (w 0x11c422f85610ab6 0xe0c2af81b10642 0x60c0ef84010702 0x158419084730976)) (q (w 0x19fa0c1c5650aae 0x1b7c06d84e505d2 0x139406d862a8363 0x60c0d8856305da) (w 0x1b7427c41838aae 0x155c2b28183061e 0x6c61dd81b28307 0x79e0de82c50ac9))) (q (q (w 0xb1606d81cb0d59 0x60c22b81e70ac5 0x11942b141e78aae 0x13e406c80bd0a1e) (w 0x60c2b081e7061e 0x158a05ec5650aae 0x139405e82ed08ae 0x2f62ab8183058a)) (q (w 0x60e16d83b9068d 0xd6424e41e78bde 0x2dc27d42c588ee 0xd8c1c440b7861e) (w 0x64420643d186c2 0x340058530885f 0xa6c266443b8ae6 0x115e0c08164888f)))) (q (q (q (w 0x15ba21dc0070875 0x4a40b54465864a 0x20417e4135826a 0x5140b240818602) (w 0x12762f183ea8907 0xfec19383810d81 0x12a425884bb0c0e 0x14360318290896f)) (q (w 0xa1a2ecc4670c8d 0x87417b45e78c4e 0x15cc21d42f585ea 0x10ee338857a85ef) (w 0x5a22f4c2ed05d2 0xd54094462780aa 0xfc42f8834a8c77 0x18f609c81288be3))) (q (q (w 0x15ba323c11d02c9 0x111a33fc4cd0536 0x111e2a6860500a6 0xa5c142826b0749) (w 0x177c24c848b08c6 0x1a9e088816a852f 0x1a2a356c31b05fd 0x59a310c2a70c42)) (q (w 0xebe1cf83af02a6 0x5e608181790c65 0x1b0a345c09b0d25 0x91c181830105a2) (w 0x4a40818144848f 0x1952168c655026a 0x3d40b546c18242 0x2ec32b46c381ee))))) (q (q (q (q (w 0xdfc24b837a8caf 0xa4c123828e892f 0x1a3c23c8326848f 0x11e613c82be864f) (w 0x85610a83350c91 0xcd61e483cb0c15 0x1a3e05c807d01ad 0x1b4600180090145)) (q (w 0x83c20481570739 0x12ae25583fc8dbb 0x1ab211bc2370cf9 0xb4e10e831905a6) (w 0xfba33ec2af047d 0xbb420d44b7896e 0xcbc1ba441b878e 0x92e125823e8dbf))) (q (q (w 0xdda370c19f01f1 0x11c32446e3891e 0x8b41444045808a 0x1b9614c84d08c93) (w 0x1b3a373c29d0755 0x179c19246cf8532 0xe541be45e78532 0x1bae14c82868dd3)) (q (w 0x1bb60bd8177000d 0x83c0b2814f0289 0x2c00385348ddf 0x7e429a46f18b12) (w 0x182428845318a62 0x18260ff86be8a23 0x1c07b80f502c9 0xe425646bf8016)))) (q (q (q (w 0x159a01cc16702ca 0x1442100c20103fa 0x12b60e5820101b6 0x1442379c00d0de1) (w 0x3435f46f58402 0x1c005844a8d7f 0x1bde28f800d0a3e 0x103420482d50329)) (q (w 0xd6425583ec8df3 0x9ec1cf43ed8706 0xfba37dc3b3076e 0x107c25843ef8d96) (w 0x1a0e3418194883f 0xf5a365c39b02f1 0xa9c2d243d78d06 0x2ec34346838536))) (q (q (w 0x17f437283248d0f 0x1bf60b786c88dcb 0x18a237fc29d0bd5 0xa9c2f547018536) (w 0x15742ab85610e07 0x1c162b184e50996 0x13340f280b70c41 0x15dc2be856f09f6)) (q (w 0x14c205bc1f90af2 0xbda310c05d00ae 0x1622378c6f103f2 0x1c1e00682f703f2) (w 0x59a384c3910765 0xf84094470b80ba 0x8343858165026e 0xf940fc81fb0a9a)))))))) (q (q (q (q (q (q (q (w 0x794187841a8e17 0x1b7c2bb441b8afa 0xd5c1d987090702 0x11d424785e307e2) (w 0x45c28646df88e2 0xa6c1db81690ad6 0x1c362a68295088e 0x1c3419286df0835)) (q (w 0xf842ba87030af2 0x15bc176870b027a 0x37406f84fb099a 0x139c2bd80d9041a) (w 0x12b40de81f903f6 0x4a220dc3dd07ca 0x59c0b2805d026e 0xd5c38485928dbf))) (q (q (w 0x178c32583f1078e 0x51414d832508ea 0x182403180570b02 0xf1c25b470b85da) (w 0xe4427e8593061e 0x18cc001814501b2 0x1c2c0b481370252 0x162c381858f0dbe)) (q (w 0x162431f81bd07c2 0xbb41f285670c12 0x106c27483dd0b22 0x1c0c3274137895a) (w 0x6f409b81810b1e 0x16441f285670c12 0x12b420d84e907ba 0x12de06f8584826f)))) (q (q (q (w 0x133a09bc41b026e 0x4de20d813701ba 0x1740298057001d 0xa6c1878644801f) (w 0xbdc0ff846e8837 0xbde0e881cf039a 0x1c02237c27f0739 0x2543544609845a)) (q (w 0x1024237840a8c9f 0x5a20d2c1a508df 0x7c0b446df824a 0x4fc374470b8032) (w 0xaec10d82bc8dd3 0x5a401d81448577 0x1c361ac83a6857b 0x185e16d86170509))) (q (q (w 0x1ce0cc80730ca5 0x6661c885490cd9 0x187a2a4c2b50659 0x1a82329c62b03de) (w 0x71c329466d8566 0x20422546538a22 0x16c03083130d43 0x147c34c82930552)) (q (w 0x18e42ab42a984c6 0x164417584e88627 0x158c17585548c73 0x153427283df07ca) (w 0x139c1f284ec8e1f 0xbb406f85aa8e23 0x1c4e1f285190b66 0x17a438ac0df0add))))) (q (q (q (q (w 0x1c4438985e98dea 0x16fc06f85268e23 0x7f438882e905d6 0x37c277471383f2) (w 0x1c4c27084f505ce 0x1c460fc81fd0e22 0x1c441ef85e909cd 0xbac27745e983f2)) (q (w 0xba42df471185ce 0x13b227ac71109ea 0x3d2388c5ab05da 0x35c389c0b90176) (w 0x13d438885b28e2f 0x177c31883488e23 0x5dc0f9820e8e33 0xee01d81648e37))) (q (q (w 0x146238ec0db0bd1 0xf7c1f2852705ce 0x14442f480e90a36 0x1bda288c71d03fa) (w 0x5a22f4c1f103da 0x7bc217403b8076 0xb840a2800702ce 0x1aa2217c6550236)) (q (w 0xc1417f471d845a 0x1a0634083a88e3f 0x1802390c3d50445 0xcf407d4601867a) (w 0x6460ab819081f7 0x1b2a19ec0230c75 0x188437a463b8216 0x1b2e38386f08c43)))) (q (q (q (w 0xb4a079c0f30429 0xce41c442158442 0xb4e19b83d08443 0x5e20f5c33903d5) (w 0x14414441798216 0x1bca028c22d0536 0x37c23243378b12 0x88219cc1f90a22)) (q (w 0x11c419c43118622 0x8bc14443898dea 0x12c32f404f809e 0x104a1e8c7010d52) (w 0x314060814b033a 0x82c333857888cb 0x15f407e8409071a 0xefc32183c50796))) (q (q (w 0xe0423281db03ae 0x1a7c227804904e6 0x1a541ed857b0586 0x14bc2b48371021e) (w 0x139c06f84a30ae2 0x13ec06e84cd01b6 0x109c212847701b2 0xce423984bb08fa)) (q (w 0x12040fc85750dea 0x14441c4846705ba 0x105404684c30e3e 0xa0c34780d7081e) (w 0x14bc2b4804b009a 0xe2422f804f0502 0x8b4113806f0012 0x37c2b780b907a2)))))) (q (q (q (q (q (w 0x1bd40fc80dd099a 0xf242bd41d78a22 0xc2404582cd07b6 0x15bc06d84e70a22) (w 0x11cc06c84fb01be 0x76e0fc86f50672 0x29c06381d50785 0x9a4136810f00d2)) (q (w 0x1054240844f04b2 0x15c42978569081e 0x133406d84e70946 0x108c06c84fb01ba) (w 0x1bd419c847d084e 0xe2422f828703f2 0x20418280c0821f 0xdc0198069014e))) (q (q (w 0x190416e81db021e 0x15d40eb828704ae 0x2e41e88227045a 0x139c233851100de) (w 0x13ec06f856f01b6 0x11f4213842301b2 0x374266804f0672 0xe2422f81f90dea)) (q (w 0x1141e7857a8067 0x1ac2bc819707b6 0x9c0b681810dda 0x14c4092802502d2) (w 0x8b406b85750176 0xb6c046808f044a 0x15a42b9851105ba 0x139c23385710a5e)))) (q (q (q (w 0x108c06c84fb01b6 0xce423a85e308fa 0x117c06e84cd009e 0x153401986210712) (w 0xde37a81f903f6 0xc6c013823904a9 0x1142be806b081a 0xe041ab83cf05a6)) (q (w 0xeac2bd82f50586 0xaec0cb83db0752 0x60410586ed0af2 0x1444092816902da) (w 0x15a42b981fb0a9a 0x139c06f85710a5e 0x13ec06e84cd01b6 0x11f421181f901b2))) (q (q (w 0x11d42f18477083a 0x43e37a82d90672 0xdec0b983910af1 0x15f4330841300d6) (w 0x1a8c0ce81e3014e 0x9ac13680c50182 0x15c41b8839304de 0x37426680db09ce)) (q (w 0x36427d80df0ade 0xce423e84270846 0x116c14282570dea 0x14bc1c4845f002a) (w 0xd2a053c1f90ad2 0x104c058812f0266 0x30c023806703c2 0x113c184808b0182))))) (q (q (q (q (w 0x103c053857704b2 0x1c043548285009a 0x14c40878575045a 0x15a428880b30176) (w 0x139c2ef85710a5e 0x13ec06f856f01b6 0x11f4213842501b2 0x133402782810672)) (q (w 0xe2422f86f501ba 0x7ec2a680330c42 0x15d2023c03703f2 0x35c11680a3021e) (w 0x36c288804707a2 0xb6414080df0ade 0x117c06e84cd009e 0x153401986210712))) (q (q (w 0xdc37a81f903f6 0xd3201bc037058e 0x43c2ba835f065e 0xe4c1e880bb0a62) (w 0x54000845b086a 0xb6c122804d011e 0xac11387010d52 0xcc3108037042e)) (q (w 0x7ec2a68511009e 0x119c22f852f0ad2 0x36c27383890bbe 0x37c2b780dd099a) (w 0x1bd419c847503f2 0x9ec15c40018502 0x15e40c083b70766 0x8a4122835706b6)))) (q (q (q (w 0x15b2019c2430502 0x15d401bc00107c2 0x36c273802b0066 0x37c19c8475099a) (w 0x153428886f501ba 0x182a015c1f903f6 0x2fc184830d0296 0xce05a80870182)) (q (w 0x10ea01bc1f9006d 0xeac01b857506b2 0x15340b681810af2 0xce423b841d03f6) (w 0xde37a81f90002 0x3ca023c31b080d 0xd241438033009a 0x112408a826b0092))) (q (q (w 0x5c420980fd0866 0x8c437386cf0792 0xf3c1ac85ef0382 0xf842bd85750dfe) (w 0x15a428881fb0ce2 0x177c22f85710a5e 0x133406d84e70712 0x13ec06f856f01ba)) (q (w 0x107423e842701b2 0xce423a85e308ee 0x7e4000856d0dea 0x18440fb402b8056) (w 0xed4082821f04f2 0x18cc0bc866704a2 0x4f4068816680cf 0x15dc19783750cd6))))))) (q (q (q (q (q (q (w 0x1a8c2be84050722 0xf842ba80670702 0x128c24785730ce2 0x37c2b780dd0712) (w 0x83c14080d909f6 0x42b68137006e 0x153401585790dea 0xd22000c1f903f6)) (q (w 0x1b5c2bc402b865e 0x18ca01bc16d0302 0x97c21780b7075e 0xab4148826305f2) (w 0x1444011811b0d1a 0x36406f80dd0ae6 0x15ec2ba803702d2 0x15ac19c8477083a))) (q (q (w 0x7ec00086050a9a 0x91a045c1f90dea 0x28e38982d104c6 0x1bd411a868b0a61) (w 0x15f40f786bf0236 0x83c0ef81550c86 0x15cc2bd83e7026e 0x5a419c84730976)) (q (w 0x42b586f50c0a 0x29e0fc81fb0a9a 0x95c13183770aed 0xd940518023055a) (w 0x59c09e80a707ba 0xe24247857302d2 0x15ac37a860501b6 0x15d40fd854d0002)))) (q (q (q (w 0xbe421740a383f2 0xab4148868d016e 0x57c19e812906fa 0x37c06e85730a22) (w 0xe040bd860501b2 0x5b40c085790752 0x36c000856b06ca 0x15d401b857b07ba)) (q (w 0x153419c8477083a 0x29e37a81f903f6 0xd9405384450ca9 0x15ec1d483dd0702) (w 0x5b40c080370af2 0x36c2ba86610146 0x181419c8477083a 0x1534000856b0dea))) (q (q (w 0x11fa01bc1f903f6 0x15e414983a906a2 0x19540b6818104c6 0xce423b841d02d2) (w 0xd940fd854d0c0a 0x36c0fc80010ad6 0x28e37a803707c2 0x65c1c383850c15)) (q (w 0x15e436582a30752 0x15a40b6818102ee 0x11dc20e85710a5e 0xab41318577023a) (w 0x36c273869f06aa 0xf6c2bd80dd099a 0xb0c19c847d084a 0x1c4c06b808d05ba))))) (q (q (q (q (w 0x153406f856f024a 0x15ac0fd86050146 0xe2423386f50002 0xdc1f0856d0a22) (w 0x18fc10740b183f2 0x2c40b38145029e 0x28c1aa82ad04c6 0xdc1f083db06ca)) (q (w 0x15ac37a860501b6 0x7e40fd854d0002 0x4941b28530806f 0xab2051c6f507c2) (w 0x14c40a2802304c6 0x8d41b240b18dea 0x59c30080a6816b 0xb8405180b10116))) (q (q (w 0x15f405a85310a9a 0x15cc06d856b061e 0x15bc06c84fb0862 0x7ec000860501be) (w 0x1bd401b830503f2 0x82c34085788117 0x22c0b4816d0302 0xdc182830f0afa)) (q (w 0x11dc20e80010c0a 0x36419c856f09f6 0x1bd40fd854d01be 0xa9c38a400183f2) (w 0x5fc0c084cd0af2 0x7ec2a68169006f 0x22e00081f90dea 0x1bd406e80df0cfd)))) (q (q (q (w 0x18f2051c00103f2 0x15ba053c023069e 0x37406f84cd054e 0xa4405383b70af2) (w 0x28c2b58001052a 0xdc04586f503f2 0x7e40fd854d0dea 0x111c38a40378002)) (q (w 0x7ec37a8001006e 0x1afc22c400183f2 0xedc1da833f02b2 0xc3c3038320806f) (w 0xe6c1f885650962 0x7340e384590ac6 0x14440fd81bd0392 0x1aec1b9408b8002))) (q (q (w 0x14441908471091e 0x28e0fd855d065e 0xd241a380170229 0x95c1b98491090e) (w 0xc2410c84350d66 0xf942ae832f0146 0xf8c2af812d06d6 0x180c2b283910d9a)) (q (w 0x154c045820f03be 0x13e414d82a1054a 0x15642a884cb0aae 0x36400081f90a22) (w 0xed41c083b706ae 0xa540fd80dd01be 0x46402b8482802f 0x7bc107408b8c6a)))))) (q (q (q (q (q (w 0x22c35f80a3838e 0x137a045c39b0722 0x13fa058c5a90536 0x180a05bc4c50536) (w 0x2c405b80bf83ca 0x54c0a240b18a22 0x59c1bc8043016f 0xfaa060c0630d22)) (q (w 0x144433783c70956 0x177c1a5410f83f2 0x794087411b8972 0xed41c085c10a06) (w 0x2c414a83b706ae 0xe0400b808b0182 0x3641db83b5067e 0xa5400080dd01be))) (q (q (w 0x2c628880be802f 0x2de0b2803b016d 0x149c1f88719094d 0x17a410781bd039a) (w 0x44409181190a42 0x18ac0008511016e 0x14a405884f706ae 0x83a05fc1fd0702)) (q (w 0x17a4060c6bf038e 0xf94359410f8a3e 0xd9c1b5816506f2 0xe5428b810f0232) (w 0x38c26380bf0536 0xedc00080b109ee 0xa5431583b50702 0x2fe0fe80170a52)))) (q (q (q (w 0xf94032824b0519 0x67c0dd801907c6 0x1afa097c20f03ee 0x4ba099c1c9038e) (w 0x5a40b2803b06f2 0x1004116811a825f 0x15241f283050a32 0xd5c0fe851f0002)) (q (w 0x145c1da8381076e 0xdbc10e82530d32 0x13dc0f283df022e 0x83c0fb81050a52) (w 0x4bc09185210222 0xed41ca851f0266 0x7f43158001076e 0x52e10d839e8237))) (q (q (w 0xf7c107836f02b2 0x48c08c815f836e 0x46c000862b016e 0x2fc28d80eb01ca) (w 0x5c1da83b703fa 0x46435f40bf852a 0xe6c1c88653016e 0x18ac28f83b5017e)) (q (w 0xa5400081fd002e 0x1a4433e82ac802f 0x40dc8168817f 0x1a5c319419d81ae) (w 0x59c085815302aa 0x42e0b481230c6a 0x155c1e8822d0969 0x155406e80df0996))))) (q (q (q (q (w 0x5c28881fb033a 0x18ca0aac0010bfe 0x13fc058838107be 0x37c06c85a90b3e) (w 0x4cc35f820f03de 0x5a431a810b0246 0x7ec0aa85530b42 0x1a8c2da40b18002)) (q (w 0x1c4a0aac5010b56 0x2c40b480010242 0x7341f88562833b 0xecc1078357037a) (w 0x7ec0a18153029e 0x15920eac0010a22 0x75e1c0839b0d46 0x1141ef830b0ac5))) (q (q (w 0x30c06280870112 0x77c0f98565061e 0xd5c15c827d02b6 0x75c1d983b504a2) (w 0x15442ac852b0002 0x178c23e842709ca 0x11c422f804f08ea 0x154c2ab8511064a)) (q (w 0x5c0fd84cb0aaa 0xf7c1f18632809f 0x56e2ad83b30272 0x14b40db811f0db1) (w 0x56c1c086a30aca 0x13e42ab80170002 0xfc0ea415b83f6 0x7240e3845883ab)))) (q (q (q (w 0x67c03f80f883b7 0x13c0ed820f0376 0x13e4059800102b6 0x75406780dd01b6) (w 0x144419284750bc6 0xf940fd8557002e 0x67406c80df0002 0x178c342404f8162)) (q (w 0xc940eb84750766 0x6f40e681db0ac6 0x13e400b80010a22 0xf1c1e0407f83f6) (w 0x77c0f985650163 0x56e0fd85630a22 0x158c10786cd0a81 0xc6c2a2419d83f6))) (q (q (w 0x9440ce810503ee 0x83c0ad85630ab6 0x13e406f855700fe 0xdca0adc1fb01b2) (w 0x157419783470bf6 0x15941c883e30abe 0xfac0ad83810d46 0x11c424785df09f2)) (q (w 0x36419284750bc6 0x37c2ab80170a22 0x7ec2b18001009e 0x95c35c83c2833b) (w 0xcbc1ba837303b2 0x10141f1855f0aba 0xe0435185650722 0x128c247800103f6))))))))) (q (q (q (q (q (q (q (q (w 0x756288832508e2 0xecc1ab83df0339 0x155c03f820f03aa 0x37c00b80d909f2) (w 0x14320cec1fb0002 0x1bea08bc117075a 0x18cc05f811706f2 0x7dc08683df07ca)) (q (w 0x48c085863502ce 0x2fe0b480d90242 0x45e19f83410765 0x1afc10781ef017d) (w 0x18d408581170266 0x13e000804f033a 0xa1c27f86a30b51 0x1444192847108be))) (q (q (w 0x16ec1168616817f 0x21416080bf0c1e 0x7ec1bf82570202 0x174031804b0a22) (w 0x407d83e300ae 0x2140af86fa810b 0x58c319838102aa 0xf940dd83e307be)) (q (w 0x34c0f7819f034e 0x83c06f80d901a2 0x5c0008109038e 0xdba042c117009e) (w 0xecc128812307be 0x40a7815902ca 0x2fe08b80850d7e 0x2da0aac3e302f1)))) (q (q (q (w 0x7340aa8395036e 0x21435f80bf041e 0x19a042c1170002 0x7dc04583e307be) (w 0x72410780df01b2 0x14c04281050206 0x45c027800100c6 0x56c1ab86bc809f)) (q (w 0xf7c2b181d50766 0x5c288807f041e 0x13c00080d909f2 0x13c06f855703f6) (w 0x2dc319404f83f6 0xf8c07d81b70dd2 0x147c033c1c90266 0x4027862b03fa))) (q (q (w 0x53c306817880ff 0x464319408582b2 0x3ec1bd408b8246 0xec0b480650516) (w 0x6437081ba817f 0x51405f8019800a 0x5a40b2803b00da 0x21428f83b50116)) (q (w 0xedc1588064817f 0xfac28d835701d6 0x12fc30385e3064a 0x6432683fd0982) (w 0xec05b83910a52 0x149c00b851102d2 0x83c05f838103be 0x4027862b00fe))))) (q (q (q (q (w 0xf4032415583fa 0xd5c1db86fb0562 0xff425f85e307d6 0x149c28886610c9a) (w 0x3ac091812103be 0x194c29486a30a36 0x2fc1c0851f0d7e 0x55408c810f09ee)) (q (w 0x4315820f010a 0x7f4027807f002e 0x46c0a5836e807b 0x146c0758123076e) (w 0x1afc32985290d46 0x13dc05f83810a3e 0x2140aa8119021e 0x5c000862b041e))) (q (q (w 0x46e03f81fd009e 0x59c0a083790d41 0x9ec194839f007a 0x14a4351851b0236) (w 0x43c35f84f70ca6 0xe040aa81190242 0x1fc1078085017e 0x7f428f80170002)) (q (w 0x41ef804f0c56 0xf61ef8000802f 0xf42027c38306e9 0x1a0c26d407f845a) (w 0x205fc3250dca 0x121c0f3410f87c6 0xa2423085e308d2 0x16fc2d5829d045a)))) (q (q (q (w 0x7ec2f084d50c1e 0x31a08dc04b0a22 0x9c427f80690156 0x95c1c781c50dd6) (w 0xdec18284950886 0x52420384190852 0xf140cd81310702 0xfc41d283ab0676)) (q (w 0x14441ac85ef0bb6 0xa9c1fc837103f2 0x169c30485b280d3 0xa22034c51100d2) (w 0x1344269822d0532 0x177c20e85e300d2 0x11d4211842708be 0x2fc23e847108ee))) (q (q (w 0xf400b85110236 0x95c18140698096 0x1a42d185bb0bce 0x16f2034c04b0a22) (w 0x16942d885cd0c12 0x20c03480ab89b6 0x6ec0cf81f701f2 0x34c06f80d901a2)) (q (w 0x5c288805300c6 0x3ec0b4804b021e 0x5140ef800107ca 0xec0b2820f029e) (w 0x107425e83a480d3 0x14442fe82a708ee 0x20e0fe80170a4a 0x20c28d824d0551)))))) (q (q (q (q (q (w 0x131c0b4801900ca 0x149401e852706b2 0xf940878521002e 0xec0b2814f028a) (w 0x7f400080fb041e 0x7bc1d0408380d2 0x3ec03280830dee 0x53c0a281690032)) (q (w 0xf9401d8165041e 0x7f403480170002 0x8b414c86288107 0x189c07585170a36) (w 0x149429085190106 0x5c28881fd00d2 0xf940b4804b021e 0x13c29440698002))) (q (q (w 0xf5c25385f7091e 0x54c1f886310a46 0x1bdc1ac813f029e 0x7f429285270a42) (w 0x4f401e80170a22 0x16cc30484dc809f 0x11d42f186690b4e 0x144406f811b017e)) (q (w 0x20e025803d002e 0x31e180831b0ba1 0x179c2f68257078e 0x13642d185bb054e) (w 0x144404185c30b9e 0x34406f804b007a 0xaec17a82550156 0x18c016824101be)))) (q (q (q (w 0xdb4027805300ba 0x6f425681c9038e 0x59402583e500d2 0x5c000851102d2) (w 0x16c2027c10f007a 0x144406780a100fe 0xb7a029c29b0002 0x1a611683590bb2)) (q (w 0x131a041c2990e39 0xa6414e851b01d6 0x10a422181c48143 0x34e18b840c8157) (w 0x52e2e883590bad 0x5562d286490b61 0x56604c80b90c35 0x1a440b3804301ea))) (q (q (w 0xa742cf860f02b7 0x13c09081fb09aa 0xa5406e80df0002 0x1344031815a82bf) (w 0x4840af8299054e 0xa5406e8001009e 0x10c0ac845082b7 0x1a0c031869102ce)) (q (w 0xa540ad85bd09b6 0x40278121002e 0x5520adc0dd01be 0x2e406b83e50096) (w 0x48c2e6809902b2 0x11c422f8001009e 0x5c06f85bd064a 0x35a0aac15b0a22))))) (q (q (q (q (w 0x4842d2871300a6 0x16f400081230b9a 0x17fc11f415989b6 0x10c01f82930bba) (w 0x15c0ac8167007f 0x48400b815508a2 0x37c000804f0246 0x264349415581ba)) (q (w 0x18c0b3803f01ea 0x402781230242 0xb6c1618454807f 0x118c236842d002a) (w 0x122424582970152 0x16ac11685f10696 0x16dc2dd84ef0b3e 0x16fc2f0853d0b2e))) (q (q (w 0x168a054c06f0a22 0x18bc26c80b907a2 0x56619284710bbe 0x57e28881e50161) (w 0x12c1438257018e 0x170c2d180b901ae 0x11c422f80010132 0x16a2025c511064a)) (q (w 0x16841c0815f008e 0xd6411683c5074a 0x10740ac804b0bde 0xc9423a85e308ee) (w 0xccc1e840478a22 0x173c2d384dd045a 0x90412a8009008e 0xb400b836d0576)))) (q (q (q (w 0x2a417a811901ba 0x55401f812107ca 0x409180df01b6 0x144401e804f0222) (w 0x96c1c7404782b6 0x13424a832f050e 0x5240f580f30832 0xd241d583a50382)) (q (w 0x18bc2f582290462 0x134c1e785ef06b2 0x13b42d7859d0b66 0x11c29c85950b5a) (w 0x117c2ef841d0bc6 0xc94238847708ea 0x144403783e50152 0x13c0918111007a))) (q (q (w 0x37406d80df0002 0x11e01f815502b6 0x105422a82710065 0xcec29d80310792) (w 0x15c38985fe8067 0x8a411880328097 0x5d40e283e50b3a 0x106421484390886)) (q (w 0x524098819b01fa 0x176c1d583a507e2 0x10742f1862f0422 0xcec213845f0bbe) (w 0x11f4238847708ea 0x14440fd83250d7a 0x4090811103f2 0xf942d5403386b2))))))) (q (q (q (q (q (q (w 0x113402585ae80df 0x402781230242 0xcc1f285b28097 0x13c01e806f0096) (w 0x5540ad80df0002 0x1c5a019c047007e 0x16fc02b871d011a 0x14442e784530b4e)) (q (w 0x12e00081230242 0xc420a808f05b9 0x13ac29b80fd0772 0xcec0a481310336) (w 0x8442ed822d0466 0xd241d583a507e2 0x119c1ac862f0bde 0x11dc20e84710bbe))) (q (q (w 0x1ab2018c4750bc6 0x174438980d708ba 0x170c226805702be 0xc9423884670062) (w 0x48c09081110a22 0x195c06b40318002 0x46c1168489011a 0xc42f085bb0b3e)) (q (w 0x90417a82550096 0x444288803305b2 0xb401e812306da 0x13c08c80db0242) (w 0xaec0aa815b0002 0x37c00b80dd007e 0xf942804031808e 0x11c42ef862f045a)))) (q (q (q (w 0x141427f8503064a 0x55401f80310a12 0x144406f80d902b6 0x13c0918111007a) (w 0x7bc37b40318002 0xfe38d820f0067 0x4c40de81eb0a52 0x18bc1d583f10452)) (q (w 0x11d42ef841d0bc6 0x1af4367847108ee 0x4640888511064a 0x149c1ac850b0a2a) (w 0x13c0918521007a 0x5c29280a10002 0xca023c1fd0062 0xf9400040338e36))) (q (q (w 0xa2401a84148097 0x70423180fd050a 0x5cc245808f0126 0x18bc24485f102e2) (w 0x12c28c822d090a 0x3a407584e1098e 0x145c05080470a36 0x142c28a81110a22)) (q (w 0xf429383590a3a 0x402781230a42 0x7f400b80310a4a 0x129c32685ee806b) (w 0x149c288862f0bbe 0x7f4326404783fa 0xff418883fe80df 0x1bc2f784a90976))))) (q (q (q (q (w 0xcc29480470456 0x70c0e0820f03be 0x4640888511037a 0x5c292850b0a2a) (w 0x48c290803d0a4e 0x3a42708001009e 0xc40fe80e509ee 0xfb415485228067)) (q (w 0x894294806f03ca 0x149c1ac85110be2 0x6dc01f404783fa 0x13dc01980470232) (w 0x148401e811101ca 0x1494000804f0246 0xd40fe80170062 0x131c02a82908067))) (q (q (w 0xc942fe8047852a 0x17c425882250c0e 0xd6428881fd07e2 0x17f4112804680df) (w 0x177c303862f064a 0x14440fe84a70962 0xc3c1838320808f 0xeaa049c51103ca)) (q (w 0x138420e80e70be6 0xc841e7813108ee 0x1444023830f0126 0x7f428e850b0a2a) (w 0x7aa023c06f06b2 0x107431783a50456 0x1af423884770bbe 0x138415385fd0386)))) (q (q (q (w 0x13dc07180e1098e 0x6f401f8529008e 0x1444019851b00de 0x142c28a81190222) (w 0x148401e852706b2 0x1494000804f0246 0xd40fe80170062 0xcc02585188067)) (q (w 0x1c12018c1fd0062 0x1ad406d80dd07c6 0xc400b862b0002 0xaa019c1fb007a) (w 0xe2c35b402b8222 0x15642b0832f070a 0x50a01ac55d0aa2 0xfe1be837b0086))) (q (q (w 0x52420c80350abe 0xf241d283ab0702 0x15742aa83590bde 0x178c1f180fb07ca) (w 0x11dc23a85df083a 0x70415385fd08e2 0x155c27284cb025a 0x36c06e81f30d9a)) (q (w 0x4288820f0d6a 0x14ac00b85610c56 0xf401885630ab2 0xce01981bd03f6) (w 0x45201ac0df0179 0xcc01a403d886a 0x7ec00b80310c56 0xc61038408802f)))))) (q (q (q (q (q (w 0x7ec1ef815f0ac5 0x155c019c5650002 0x18ac06c84f90d6a 0x17c11b403583f6) (w 0x12e0c981ba808f 0x11ec02381270202 0x157a027c3e506ca 0x2ec22a849704b2)) (q (w 0x23c00a82c304ae 0x1c7416d869b07a2 0x13c2a9829b045a 0xf942aa831b0486) (w 0x117c233803501f6 0x1444182832108e2 0x15442ac852b0ab6 0x1ad42ab810f0aba))) (q (q (w 0x6140ed818908b2 0x5c0c584cb0002 0x7ec31580db09ca 0x99c0278222802b) (w 0x10341f283d50732 0x6640ed855b0816 0x43c0c2818908b2 0x36c00b820b0002)) (q (w 0xcc00a81fb0c56 0x36427c86b50aae 0x158a00ac1fb0c56 0x10741d5835907be) (w 0x132c15385fd08ee 0x4288855701ba 0x1574315801702da 0x7ec00a8561021e)))) (q (q (q (w 0x1b0a00ac62b01be 0x98c21886790242 0x1b0a019c61b05f2 0x186a01ac099013e) (w 0x18c02080430b96 0xd401940418d22 0x1a4403180010082 0x7f400b817f098e)) (q (w 0xa640bf84d1002a 0xa5400a8017054e 0x135414e859e8067 0x1040bf80df009f) (w 0xa5400a80170002 0x71c0dd40418066 0x195c090867880bf 0x1a4401a861b04c6))) (q (q (w 0x37c2dd811b009e 0xa5400a801702fe 0xf941ef83e30066 0x17ba020c0410002) (w 0x177c19684a70d12 0x89411f834b0492 0x6ec08881610522 0xa5428880050326)) (q (w 0x5ec0bb86f7038e 0x5fc263829d0a2e 0xcc28d8015002e 0xf7c293835907ca) (w 0x10400083e30a42 0x1b04225406f83fa 0x24e147826504c6 0x16e030805b0895))))) (q (q (q (q (w 0xa7428b82950126 0x5400b817f098e 0x24e0fe80410002 0xe041e286230c99) (w 0x107425383a70bde 0x5b4288846b08ce 0x540bd81770dee 0xf7c2938359002e)) (q (w 0x10400083e30a42 0x132429440a183fa 0xbfc2918257062e 0xb7c11282a9051a) (w 0x23403c807d0142 0x149c28c809300de 0xf8c1ef83e50a42 0x145c14a80010a22))) (q (q (w 0x5c0bf84c7053a 0xcc020851b002a 0x184010403383fa 0x10c35384848043) (w 0x27411d844b07be 0xe8c0b6800103fa 0x89400a80170066 0x14841ac85268083)) (q (w 0xf8c1ef83ab00df 0x146416f846b083a 0xa4414782250082 0x5b4000851103fa) (w 0x840468033002e 0x18943264021802a 0xeac24d85e307d6 0xf7c290852706b2)))) (q (q (q (w 0x16c03c807d07c6 0xcc0b685110042 0x40fe8017002a 0x148416285268043) (w 0x14441f183df0bfa 0x5fc263803302da 0x40fe8017002a 0x860fe80210a36)) (q (w 0x5ac02182630299 0xf7c24281110083 0x5b4148828f044a 0x5c1f180330746) (w 0x24e0fe8001002a 0x24c0b0804b00b5 0x5dc37b81c70042 0x7f400b801502f6))) (q (q (w 0xf8c29040218002 0xf7c037405b845a 0x1be00081fd07c6 0x14642f7805b0305) (w 0xf7c1f285210a4e 0x145c000851107c6 0x177c23381fd0042 0xeac24d85e30932)) (q (w 0xcc00b816d00de 0x7bc194840a8043 0x16c2fe851a80b7 0x178c2f783c50c9a) (w 0xeac250849b0c0e 0xf7c290852706b2 0x131c37b802107c6 0x7f40bf817702f6)))))))) (q (q (q (q (q (q (w 0x5c0b680010a22 0x1772010c033002a 0x9e40c882bf04c6 0x16e15d840b0812) (w 0xf1c037c49d0935 0x178433785c10756 0x5c0b681f90a22 0x41ef83e30066)) (q (w 0xd640af85048127 0x174a050c00107c6 0x52c1c180a10742 0x11dc20e83ab0752) (w 0x18c02d8093064a 0x5c0b685110576 0x8401983a3002a 0xf941ef80fb07c6))) (q (q (w 0xf341e040a98002 0xd741ad81e50442 0x151c2cd85cf0a12 0xe04204814b0142) (w 0x11dc20e83ab0752 0x5c0b68511064a 0x41ef83e30066 0x3ce1318690818f)) (q (w 0x3cc2cf822d0305 0x177c2f186dd07d6 0x126424d827f08ce 0x24c1d5840b0812) (w 0x178433785bb0b56 0x144410580a9018e 0xcc1d1816d03f2 0xf941ef83e30042)))) (q (q (q (w 0x5400b817f0002 0x8406c81970127 0x1b0a054c02101be 0x5ec376800b001a) (w 0x70438140c782ee 0x13c426b85c901e7 0x138a080c5c30b72 0x14fc226845301e6)) (q (w 0x2c00680c7001e 0x36c04981010dda 0x5dc0bd80df01b2 0x8400a801702fe) (w 0x2a400083df07c6 0x5b4288829e801f 0xeaa049c033002e 0x5c0b6851100de))) (q (q (w 0x34226406f8066 0x5ec0bb86ed0016 0x48404f81ba8153 0x90415d82548203) (w 0x35a08ac3650636 0x26405c81bb02c2 0x4040168115089a 0x2841c085d1081a)) (q (w 0x36c2dd86c905ea 0x6840d480d901be 0x24c26c806f0152 0xf94010816d0a22) (w 0x5ec1b6817f0686 0x5c00a800f078a 0x41ef83e30746 0x58419980d6805b))))) (q (q (q (q (w 0x26400681a10376 0x5dc1a180050012 0xf7c00b801502f6 0x684080406f8002) (w 0x169a049c3430dda 0x16fc1b280bb00fe 0x24c22980df01b6 0x13742e785b300de)) (q (w 0x1444007817f005a 0x840198015002e 0x41f283df07c6 0x3c1068016801f) (w 0x2c0068452801f 0x72010c5c9000e 0x19541d0826300b6 0xf9409080930416))) (q (q (w 0x2e406f845101f6 0x31c0e3817f0176 0x3c0c085c700c6 0x760008017002a) (w 0x35c04f86590069 0x4031801d0bfe 0x16f200ec015021e 0x136c06b805301be)) (q (w 0x169408785cd02fe 0x5c00a8181003a 0x5402b802d801e 0x340c9805e8067) (w 0x5842288099006b 0x4019802d00ba 0x6042e3817b02ee 0xb60078017002a)))) (q (q (q (w 0x58406a803508a1 0x171c0bd817700ba 0x2e422840338302 0x540078181005a) (w 0xa40354035802e 0x78c10980fd0092 0x105c20a81dd08b6 0x13404784230842)) (q (w 0x13cc38e869b08fa 0x141c11680bf0e02 0x3642d880db0536 0xf9409e83710b7a) (w 0x5ac32a80df031e 0xd400881210202 0xcc0638197038e 0x136c0b680010a22))) (q (q (w 0x171c2cc854302fe 0x169408785cd0b8a 0x5c00a8181003a 0x2ec01680b3001e) (w 0x540078675005a 0x144c000c1fd002e 0x1bbc08c8336801f 0x410481ed03e2)) (q (w 0xc1420f83f0802b 0xed40658357052a 0x59405b81510766 0x16440de8133036a) (w 0x45c00a86970c3e 0x1dc03c80090302 0x13a404e858305d2 0x59200ac001012e)))))) (q (q (q (q (w 0x45c09981b5027e 0x17d403240178302 0x3240f883370c6a 0x5400b861f03da) (w 0x240c0870b01c6 0x164a00ac00100fa 0x41c083910c06 0x48c38e858a803b)) (q (w 0x1b415981690b02 0x164a014c001052a 0x77c01b860303de 0x408c81b50c3e) (w 0x6041da838102ba 0x740ef861e805b 0xed401680b7002e 0x5427e80ed0052))) (q (q (w 0x160c0c0858505d2 0x25c046809d09d2 0xe4409740158002 0x59405b813f002e) (w 0x6e40c083b5076e 0xcdc0d4861e802f 0xb5c08586350266 0xca419582b500ca)) (q (w 0x60408b80010562 0x394075801701d6 0x240c0870b002a 0x5637a807700fa) (w 0xea00bc3df0109 0x60438585350372 0x5637a8001002a 0x3b2014c29b056d)))) (q (q (w 0x1604016c2b30562 0xb7c1ab822d076e 0x13a431c809107d6 0x180a019c0010b22) (w 0xcc074858505ce 0x12e425f84670bc6 0x160c1e3838107fa 0x13f42c985910116)) (q (w 0x7b40f783df07ca 0x3c0c08117066e 0x1bd4091858b0232 0x187c00b81df0002) (w 0x1bd40db86f50302 0x2f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,59),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1294366),(10,132502896492695),(11,132502896566430),(12,6973698022810101866631),(14,72846525446871590755598365),(16,1116991675178483832),(20,36573843403002462444134417),(21,1612380483001057383),(22,8892272009660182266008),(24,1139544861982531761),(28,792729753094414482),(29,96768768655499),(30,14462490573459618586630),(31,1062978719843729580),(32,7637866374558635049102),(34,16616688715103144019930474951534026758),(35,1085481323139948679),(37,6789226077373867409555),(39,8265069165717538734161),(40,100949106403997718168330257),(51,74962293173672968984068271),(52,299615645461891783585207615510),(57,1378133375638200343),(64,14765605011),(65,34155954870290006558760982),(81,139100503318704),(83,128106460790951),(85,247605237042488134778759692312),(88,4612231007314519752733),(90,76472970738255451097514123),(94,1135039062526509102),(96,68915708518061078327165096),(99,1026919682966675598),(105,139104060448956),(119,14905428604010761609222),(120,11289668611578937106450),(121,36574175471427282383609873),(122,91819019944070),(123,94018043199622),(124,12081062034),(125,1859767),(127,92918531571846),(139,16175112368),(147,1035923583082487942),(148,1035927981128999046),(149,1035927981531652230),(153,8412548564159745613996),(154,8486322025257252274310),(155,14429921439),(162,128654404575370),(202,136355885252788),(210,76473413581726355199271084),(215,58654720914825514701912814031623962653),(216,93696067932076568163434518),(256,1490975),(257,1294383),(258,1751932144508583966),(266,139102516641946),(291,1026934528051200142),(294,569517102945257209550647640198),(295,72543814295617704243101838),(296,132506990485680),(302,13282196226605859799080),(304,132506923581645),(307,8634067136076064604364),(342,932356186829086879),(350,8633868956249298919590),(360,70730646769481062093504646),(375,1121521666105114777),(379,136901614223532),(393,9150593984535890436142),(394,125359426871496),(397,139103523545288),(403,309519165923789313520106602544),(408,1058442130840871051),(410,2454461270236994620042337027686434),(411,98967590600762),(462,1080994218401956012),(464,9298240006267967553743),(472,132506990542953),(480,4612208489316382900253),(491,1117027413601517748),(492,1490991),(503,4464634536726975152184),(520,8486466158039661658246),(521,14315123789751604543522),(522,14942159955973048975366),(525,2535600817008393658009086796701713),(526,3481969),(530,3547417),(531,3547421),(532,14499591230488700059682),(533,14794739135668052885538),(536,120956950569102),(539,3579082729849721864214),(543,3350835),(544,3547447),(554,15052993570294320398402),(555,132502896591014),(559,3383631),(563,3383639),(564,3449175),(567,9335151511563211866284),(572,8855446083207178027152),(577,8633868956249298878602),(579,3449191),(582,13318999627365622546498),(583,3383659),(591,12618009843415447429145),(593,3383667),(594,3449203),(597,1697925786780926012),(598,1515673),(603,10671095866),(605,3416445),(612,37783396483988588098945098),(634,1117015863091470423),(646,936862535235526815),(666,80273610948666),(677,1135006074023149614),(750,113813011112078),(751,3383655),(753,3449209),(754,3088753),(757,36574175471427284195803161),(758,4464634536726706651192),(759,13872496542763753201752),(764,226505905602640),(766,1585329197751664657),(769,4612172460519363936285),(771,3514721),(777,36574286084332233813327894),(778,1139547061341618381),(780,2892119),(781,932341340804694166),(782,788217356300238987),(783,132503769120943),(789,1425566),(790,120960373612683),(793,74962293209726508034556072),(794,100617059377294),(795,132505715417264),(796,1116976276444995642),(797,9335169526511208620205),(802,36574286124867379909812249),(803,1040428282691272873),(805,13872496542762679066649),(807,29319698144468883112124441),(808,13356433585953380851810),(810,1053938531213361290),(813,1135039609597927580),(814,1085492868750647503),(816,1884387),(817,129207784136843),(818,129206509420686),(819,72846488503903778604712080),(821,111838994896594226715123810),(822,72846414698915284616052881),(825,1139544861915447469),(827,1139531664621740211),(829,103366375375017),(833,1080977166776803345),(835,87421577379898),(838,932336942758183047),(839,116009148244110),(840,936862535503962271),(844,129206576603334),(846,139104597319868),(847,84629271881429188815798289),(850,132506990739625),(852,3579064714900986707990),(853,1585333595798208537),(855,4706014259679983407852216439144582),(856,1657439569421631592),(862,4464634540575601393744),(863,8412526042313250930856),(866,1139544862318100653),(867,1585329197751697425),(868,4169450602750334599185),(869,100067639132328),(872,963870386017198219),(873,1080994218402029740),(874,4169432588351825117201),(877,8634067137725399154892),(879,1040428282691043463),(881,1860045476888920106),(883,13577312602188029493265),(890,1491102),(892,1139547061005811892),(894,4169450602750334590993),(897,36574175471427282584936465),(900,1139543212648366256),(902,13577348635934797389872),(903,783709904019308590),(904,1117015867252736089),(909,139100570378413),(910,31133418919791602235465750),(912,9335156008563756302517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1863908,get4 s1863908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1863908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xce0c0811700cd 0xeb415780e10d5d 0xde41c8828d03ee 0xa2c1bd4035829e) (w 0x93401a8037876a 0xf940c98145066e 0xf8c0dd814f01f6 0x15429a80330c3e)) (q (w 0x5a40b2800100c2 0xed2019c1810076 0x18e427e8585003a 0x39c07180eb00da) (w 0xf940a280650b06 0x187c0ef814f0032 0xec0b481650002 0x1bd400b80330302))) (q (q (w 0x1bd408b8067002a 0x5637a83df0302 0x19ea00bc1270375 0x3a4189401d8312) (w 0xf5c36240338e1e 0xc3c1f740358736 0x54315404985da 0x14e0bd820e802b)) (q (w 0x30c04380890089 0x47c0dd4045818a 0x17608481a480b7 0x11bc37c86d30329) (w 0xbb415385ec80bf 0x17c0ab86f880cf 0xf6214803c80bf 0xae2016c02d076d)))) (q (q (q (w 0x1ae1d983b70732 0xf64037c0010a9d 0x1f630f83df00f3 0x2c00380010a69) (w 0x419b407f801a 0x1f40f781f3010b 0x4ac03182d0810f 0x1ac076802f0276)) (q (w 0x19b400480050e12 0xcac1778223059e 0xe6420283f70c6e 0xf6c1d983b70806) (w 0x1c2408381f507be 0x21c0c4807d06d2 0xfdc178806a8013 0x22e20186a4805f))) (q (q (w 0x6241b480ed005e 0xbe03e81f5010e 0xecc20182ef07ed 0x3b401783b70556) (w 0x62403e810703ea 0x972017c08706d2 0xd24186822b091a 0x11a4243804505be)) (q (w 0xdcc2498491084e 0x13a41978113012a 0x16142c584cf0b06 0x161c2bf84fd0ace) (w 0x1bc000858d0a66 0x3fc05980390022 0x18b417f8257028a 0xbcc16582cf05fa))))) (q (q (q (q (w 0xfdc1ef83dd05ca 0xe04201840507b6 0xe8c1db82af0766 0x7d40f981df07d2) (w 0x36c0048709025a 0x62403e8369005e 0x18dc0354009810e 0x1f4004808b07ee)) (q (w 0x2604383690312 0x21c1b4808b00f9 0x101436d82f28023 0xecc31b802d0732) (w 0x1c240fa83f707ba 0xda400480dd01ce 0x4403e80870312 0x100c19583f68013))) (q (q (w 0xda400483b3076e 0x2603e80870312 0x3d407b845705ed 0xe6c005800d000e) (w 0x240e881cf0682 0x1c01883b2800f 0x1e00483f507e6 0xc00d814502cd)) (q (w 0x144c04885828013 0x98c040400b89d2 0x4632e83b4801b 0xb608e82bd0c8d) (w 0xa3a017c0010b05 0xed2018c5dd08f2 0xa6c2fc40398722 0x18603086de808b)))) (q (q (q (w 0x1a0c268829909b5 0xc3c0d786c680d7 0x5f408c816880fb 0xc3418484548103) (w 0x1d603a80f0810f 0x133a045c1f30069 0x11ba028c58b00a2 0x632047c10903de)) (q (w 0x2f2049c1050212 0x6141074097802a 0x13a41768590813b 0x175c1878508813f) (w 0x22e084808a8143 0x22c3308391007d 0xa5434c40a987c6 0x2760f9809c8167))) (q (q (w 0x19ca05bc1ef0ced 0x1c0c26740bf83e6 0x30e2c8858b0b1e 0x7cc1cb83d7017d) (w 0x31607384dc817f 0xfec0c28381007d 0x11cc0ef84bb041e 0xc3c1e386ab0782)) (q (w 0x13a42c984fd0b22 0xf7c38880d90002 0x80c18f815d07ca 0x1d2064c3e30cc2) (w 0x10ac1df83bd087a 0x70c0e081e90946 0x1aac1f783c108e2 0x1644197830f078e)))))) (q (q (q (q (q (w 0x164c2c6858b09fa 0x427485330b0e 0xf941ef871101b2 0xc7c0d683e30192) (w 0x1442c040758406 0xba42c140518b06 0x36410140c989d2 0x164404f807c8197)) (q (w 0x42bf85870a66 0x133c27e858f07be 0x1d406580010b26 0x80c06d820301ba) (w 0x1f606184e880eb 0x164427e83c70091 0x30e00084e90b26 0x72c0de820301b2))) (q (q (w 0x81203ac075039a 0x68c02e40cb8002 0x22e003808a80bb 0x6205fc109017d) (w 0x45c31940198036 0xd6084803481ab 0x1a1a02cc0590169 0xa6c14340b58002)) (q (w 0x17e049805e81af 0x1441f5865d0761 0x422f85e30b22 0xf14190847108ea) (w 0x4342068409060a 0x49c04c804a8127 0x14402c80470a6a 0xc84238800108be)))) (q (q (q (w 0x5a025c10d02ba 0x99c16480470132 0x12c18282ff016e 0x43404983990446) (w 0xf8c0c48215010a 0x3740ae805f013a 0xc7c10180db0e22 0x133a00bc075041e)) (q (w 0xe04000858f0d92 0x2fc05480fb007e 0x574107816d002e 0x36c38880dd00ea) (w 0x1b5200bc31f0406 0x133c0b7803f86b2 0x42c7858b0b22 0x1014008404b87c6))) (q (q (w 0x128c028866b0632 0x162c197845f091e 0xb7403983c28023 0x12441f88469094a) (w 0xedc21f837306ae 0x21c12b82c10702 0xa9418082ff076a 0xc841928305052a)) (q (w 0xcbc0088471094e 0x161c2c884fd099e 0x16342c1857f0b16 0x82c00083e3020e) (w 0x36c38880170096 0x80c06c80dd063e 0x7cc0f7808500ea 0x12a008c075002e))))) (q (q (q (q (w 0x5e03a815d0152 0xe141b083630669 0x1bf436a8067028e 0x133c274833702de) (w 0x15fc29985870b22 0x166000858d0b1e 0x16401ac0350109 0x6f40e481c70412)) (q (w 0x37403a80170022 0xc7c10180db0e22 0x3e402d80fe8023 0x5e08280bb0172) (w 0x36c38880dd0095 0x5a025c203063e 0x5e1018011019e 0xc6c20586150e41))) (q (q (w 0x117c0224059821a 0x16402380510b02 0x7bc00084cf0a6a 0x2ec05c83e3010a) (w 0xc7c06d871101ba 0x12c04e82030022 0xd2008c01700ea 0x440e481c70412)) (q (w 0xf941ef80750096 0x5e00085848023 0x46101801101be 0x8201ac6390b05) (w 0x17ba010c1ed03e2 0xcc022c70d0bca 0x157c2ae83c70706 0x5ec2a585610ac6)))) (q (q (q (w 0x120a019c10502da 0x12e08c80478076 0xf8c0198103017a 0x17ba028c1ad0022) (w 0x3940fb40598956 0xcc107805100b7 0x41400881ad07c6 0x154a019c1c90206)) (q (w 0x1b9c1d582250166 0x12bc233841d05be 0xd6404885ef094e 0x13942ae850f05d6) (w 0xf1c07483e301be 0x2f42b185550996 0x5ec2a581870ac2 0xcc082801102da))) (q (q (w 0x3641d0806480a3 0xec0fb801901c6 0x41405e811902d2 0x19840e4820f0206) (w 0x40c082801100b6 0x724028820f0066 0xf1c022403387c6 0x403e40518706)) (q (w 0x6f4061405b837a 0x72c02d80e30396 0x42c84017802e 0x133c01f858480b7) (w 0xfe000858f0b16 0x17e2c182e70b09 0x5b401fc001007e 0x83c0bf805b041e))))))) (q (q (q (q (q (q (w 0xf8c00880bd002e 0x162c1758050802f 0x13a42c185930b1e 0xa32028c0010b1a) (w 0x12bc112841d0d62 0x17bc309858104ae 0xf1c1ac80690992 0x162c00586390706)) (q (w 0x16342c185930b1e 0x5b410781bd0002 0x37c074805b00a2 0xe842c04051802e) (w 0x129c23382df045a 0x2c17583c70bde 0x160c2c9858f0b16 0x4330859109d2))) (q (q (w 0x37c074805100e7 0x180a00bc3e3002e 0x161427e82e70706 0x16342c185930b1e) (w 0x7c404240518002 0x1460ef805103da 0x180c36380c509e9 0x142420084c10c0e)) (q (w 0x842eb85bf0142 0x175c2ea85d30706 0x860ef80510b66 0x161427e82e70161) (w 0x77c00085830b26 0x38406c807280a3 0xf8c010805b00a2 0x162010c0170066)))) (q (q (q (w 0x162c1c18639078e 0x16342c185930b1e 0x1cc02d81df0002 0x8407480df07c6) (w 0x187c04b4017802e 0x1612010c1cb01b6 0x5406c80010186 0x84037861f037a)) (q (w 0x13f2010c011002e 0x42c985850c06 0x82c0ef80d50702 0x84104865b0e22) (w 0xabc3574033802e 0xdc1bc828d075a 0x640328145049a 0x46431a81650076))) (q (q (w 0x3640f681f10d7e 0x82c08b803301c6 0x4403783e30cc2 0x8600b80210412) (w 0x5c01080db0029 0x8406f80148043 0x17f42674017802e 0xf9400b40218b0a)) (q (w 0x60431d80c0802f 0x44037401d803a 0x401f85908023 0xcdc0b680a28067) (w 0x104a028c0010066 0x133c0b8817301e6 0x14cc2c584e90b0a 0xcc2c8858f0b0e))))) (q (q (q (q (w 0x37406d80010196 0x440ae80cd01be 0x7d40294059835a 0x6f438d80ed00a2) (w 0x14e000858500fa 0x104438d82650289 0x5a40b38121036e 0x1604029817f00aa)) (q (w 0x163c2c1800b0106 0x164402f85850b16 0x5b4025405b8002 0x39c38d803f00a2) (w 0x42c8805b0396 0x12e0bd804a807f 0xf14022838101a5 0x83c0b6846f008b))) (q (q (w 0x1c6c025833703de 0x4c01e405b8b1e 0x2bc16f83490112 0x119c2ef869f015a) (w 0x12cc2538147084a 0x71c0e483f100fe 0xd4267805b037a 0x3ac27e84e90016)) (q (w 0xd6401f80e501d2 0x14cc2c5858d065e 0x16242c1858f0b0e 0x5c0d680010b22) (w 0x4e02c801102ba 0x7bc02a8081066d 0x5fc041820f0b02 0x163c2c585850016)))) (q (q (q (w 0x1c4400080530b06 0x4402c8013017e 0x724042400b802e 0x4c05f800b038e) (w 0x2ac1f8400b802e 0x11d435e85e30796 0x5c40108359054e 0x1614267805f025a)) (q (w 0x163c2c385330b16 0x402880330b22 0x2c05280e7035a 0x2e0098017017e) (w 0x5b410580450d39 0x3fc18b800c8043 0x18d401d801900ca 0x83c0f786bf0232))) (q (q (w 0x162c01081330b12 0x42c885890b1e 0x16400880eb017e 0x3600580170026) (w 0x3a400680010069 0x192005c3e50016 0x1b413a82b901be 0xe401b837b04a2)) (q (w 0x12c01d80190722 0x19840e481190c6a 0x45c05186bf003a 0x2c00881810c76) (w 0x10da005c3e3002e 0xc0c18082c1060a 0x4600d8128801b 0x4e0e881cf0d7d)))))) (q (q (q (q (q (w 0x460b3801102c9 0x5e08483d308dd 0x17aa005c3df0015 0xcac12740198532) (w 0x13c2de401b8522 0x604018401d80d6 0x14d4011816901ba 0x2ec05c8589062a)) (q (w 0xab4000830305fa 0x193a010c0630bba 0x36c2c284e90192 0x14d411e802f01be) (w 0x42c482470176 0xab4010868f044a 0x860318691052a 0xc6174809505bd))) (q (q (w 0xc9a010c021001d 0xb8c2c980c9061e 0x8c17d801b081a 0x14d41ce868d003e) (w 0x1614153826504be 0x37c06d820b09fa 0x5dc0b6806301b2 0x5fc26781810b1e)) (q (w 0x6e00082630b1a 0x10200fc01f0a69 0x18c21880630036 0x164433280168037) (w 0xc4322831d044a 0x6ac01783c505aa 0x119c03d809b00ee 0x2e427484710c36)))) (q (q (q (w 0x83410582a70d8e 0x37c06c858501b6 0x163c0318589018e 0x40bf84cf0302) (w 0x5e00d8277060a 0x98c132801f0ca9 0x5c031861b0002 0x11c200bc01b05f2)) (q (w 0x164c18783230dc6 0x161414a84fd081a 0x37c2c5850d01b2 0x8c0a9814f05f2) (w 0x16340a2868d00c2 0x95c00082630a6a 0x59c021813d02d2 0xeda00dc063002e))) (q (q (w 0xa9c148858f014e 0x6c4325401f852a 0x98c0a24023837e 0x6b41ed81290206) (w 0x127c01185910086 0x11d422084670bc6 0x324192847d08e2 0x186c046809b005e)) (q (w 0x133c274801f0172 0x37c2c280dd01b6 0x59c088801b000a 0x18c010801702d2) (w 0x16040d6800f0002 0x40ff854f0002 0x40058566800b 0x160058201000a))))) (q (q (q (q (w 0x12007c3d3011d 0x1c7400240178052 0x7e03480048037 0x1bd2010c0830009) (w 0x6fc00c40238016 0x1634197858a8033 0x6fc1ab80168053 0x6e04a801a802f)) (q (w 0xc611682e705bd 0xd4c36886630c39 0xc005813507c2 0xe02b81410662) (w 0x11a008c14f0021 0x1aa2019c1030272 0x8a01bc22d0536 0x42c54039826e))) (q (q (w 0x13a41e3841a8077 0x13f42c08585099e 0x12da01ec5910b26 0x13f201fc0010092) (w 0x13a40df803f01b2 0xfe0008591078e 0xeec20a80ef0365 0x35c16e8071009a)) (q (w 0x117c23380ad0d3e 0x11c411784250882 0xc9435485ed08fa 0x133c006829b04ae) (w 0x15fc06f80dd0b0a 0x13a40df80950a66 0x36c31c800d81b6 0x42c88005005e)))) (q (q (q (w 0x161414d83248083 0x10e00084cf000a 0x42b383450081 0x494012404187b6) (w 0x8940578535004e 0x6fc35484250172 0x13a414d847d012a 0x1c4402184cf0006)) (q (w 0x36c06880cf0b0a 0x1401780df01ba 0xf6c02080010b22 0xe000856700de) (w 0x4e00980010b11 0x16442c580190b1d 0x142c2856709d2 0x5c2c840198002))) (q (q (w 0x5e00080070e12 0x11c00486870019 0x254018803b0006 0x6040ae8005005e) (w 0x16442b3808b09d2 0x1c00a80db013e 0xa4328400d8002 0x4741c08405016a)) (q (w 0x11c24783b30012 0x5c23880330b1a 0x7bc26780430d96 0x3401c861f01ba) (w 0x159c04584e90302 0x5406d809f063e 0x10a004c001000e 0x161404f80090c32)))))))) (q (q (q (q (q (w 0x406e800701b6 0x5406f80150016 0x261ed858a800f 0xbc0648095006e) (w 0x1614267803d0072 0xa04005856709d2 0x1c06f80d9000a 0x5406e800101b6)) (q (w 0x187c1ed8010801b 0x159c01e8181001a 0x36400282810016 0x406d800701be) (w 0x11a006c01501ba 0xd5c130858d0056 0x162c1c083b30cce 0x77c1ed84010cc2))) (q (q (w 0x60400680130c3e 0xf423984bb0bbe 0x13f4187832308e2 0x1614267829b0b26) (w 0x14140800b0ace 0x36c00380df01b2 0x3600a80dd0002 0xf400681d10cb5)) (q (w 0x1c06f80dd01b2 0x1414080010ace 0x1e400a80db0016 0x5ec36540078016) (w 0x36c1ee8018801b 0x1bd400383e101be 0x25400f40118016 0x36c2748035037e)))) (q (q (q (w 0x8c2c880030076 0x1c2c783d9005e 0x2c00080110ace 0x1614174801a8007) (w 0x37406f84e9003a 0x14140803b01b6 0x159c0178023000e 0x161ed800b0002)) (q (w 0x32001c0110006 0x36005807902ee 0x74a002c0110009 0x2c081871b095a) (w 0x7c016803a8027 0x13a401a81bf012a 0x164400986cb01b6 0xbc011800d000a))) (q (q (w 0x159c003858f00f2 0xc00580010022 0x1c02e820e800b 0x3600281ef0006) (w 0x161403383c5011d 0x340bf84cf01be 0x1e401184e9037e 0x2c2b380070b1e)) (q (w 0x42c880050006 0xc00280db001e 0x22001c023000e 0x37c2c280c90042) (w 0x25401180070b1e 0x159c008802f09d2 0x164c01f800b0002 0x42b380230006))))) (w 0x1180db0016 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h80 h93 h95 h96 h97 h109 h111 h119 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1863908 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 (R u31 Z1572 31) 63),(R (R Z3201 u61 61) u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z1958,Z3773,(R u65 Z450 65)⟩,⟨(R u82 Z903 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3950,(R u82 Z903 82)⟩,⟨(R u96 Z1217 96),Z2753,(R Z4053 u93 93),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1742 98),Z3339,(R u65 Z129 65)⟩,⟨Z557,Z2026,Z3831,Z557⟩,⟨Z960,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3975,Z960⟩,⟨(R u82 Z1323 82),Z2805,Z4107,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1798 u97 97),Z3579,(R u65 Z238 65)⟩,⟨(R Z693 u16 16),Z2064,Z3878,(R Z693 u16 16)⟩,⟨Z1065,(R u98 (R u82 Z2586 82) 98),Z4006,Z1065⟩,⟨Z1410,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4140,Z1410⟩⟩,⟨⟨Z345,(R u109 Z1886 109),Z3683,Z345⟩,⟨(R u96 (R u80 Z815 80) 96),(R u123 Z2210 123),Z3919,(R u96 (R u80 Z815 80) 96)⟩,⟨Z1161,Z2664,Z4030,Z1161⟩,⟨Z1506,(R u127 (R u123 Z3061 123) 127),Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u80 Z1644 80) 96),(R (R Z3225 u125 125) u128 128),(R u65 Z28 65)⟩,⟨Z471,(R (R Z1983 u47 47) u55 55),Z3789,Z471⟩,⟨(R u82 Z910 82),Z2342,Z3959,(R u82 Z910 82)⟩,⟨(R u96 Z1226 96),Z2767,(R Z4058 u93 93),(R u96 Z1226 96)⟩⟩,⟨⟨Z158,Z1752,Z3488,Z158⟩,⟨Z573,Z2039,Z3859,Z573⟩,⟨Z967,(R u80 Z2476 80),Z3980,Z967⟩,⟨(R u82 Z1332 82),(R (R Z2883 u55 55) u64 64),Z4113,(R u82 Z1332 82)⟩⟩,⟨⟨Z262,(R u98 Z1827 98),Z3606,Z262⟩,⟨(R u80 Z713 80),(R (R Z2114 u97 97) u121 121),Z3899,(R u80 Z713 80)⟩,⟨(R u18 Z1089 18),(R (R Z2616 u55 55) u59 59),Z4014,(R u18 Z1089 18)⟩,⟨(R u96 Z1425 96),(R u57 Z2968 57),Z4150,(R u96 Z1425 96)⟩⟩,⟨⟨(R Z375 u16 16),(R u34 Z1910 34),Z3719,(R Z375 u16 16)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2230,(R Z3924 u93 93),(R u96 (R u80 Z822 80) 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2691,Z4036,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1520,Z3071,Z1520,Z1520⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1663 1) 34),Z3318,Z88⟩,⟨Z519,(R (R Z2009 u111 111) u119 119),Z3805,Z519⟩,⟨Z917,Z2348,Z3964,Z917⟩,⟨Z1256,Z2781,(R Z4063 u93 93),Z1256⟩⟩,⟨⟨Z194,Z1765,Z3496,Z194⟩,⟨(R Z591 u16 16),Z2045,Z3863,(R Z591 u16 16)⟩,⟨(R u18 Z981 18),Z2511,Z3984,(R u18 Z981 18)⟩,⟨Z1344,(R (R Z2906 u119 119) u128 128),Z4120,Z1344⟩⟩,⟨⟨Z310,(R u98 Z1837 98),Z3633,Z310⟩,⟨(R u80 Z752 80),(R u98 Z2148 98),Z3906,(R u80 Z752 80)⟩,⟨(R u82 Z1108 82),(R u123 Z2634 123),Z4020,(R u82 Z1108 82)⟩,⟨(R u96 Z1438 96),Z2978,Z4157,(R u96 Z1438 96)⟩⟩,⟨⟨(R u1 Z415 1),(R u34 Z1924 34),Z3758,(R u1 Z415 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2269,Z3933,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1198,Z2700,Z4042,Z1198⟩,⟨(R u96 Z1540 96),(R (R Z3096 u59 59) u64 64),(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R Z1729 u2 2) 34),Z3328,(R u65 Z125 65)⟩,⟨Z550,Z2019,Z3826,Z550⟩,⟨Z948,(R u109 Z2361 109),Z3970,Z948⟩,⟨(R u18 Z1290 18),Z2793,Z4095,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1782,Z3546,(R u65 Z231 65)⟩,⟨(R u109 Z657 109),Z2059,Z3873,(R u109 Z657 109)⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),Z3995,(R u82 Z1000 82)⟩,⟨(R u123 Z1387 123),(R u57 Z2920 57),Z4134,(R u123 Z1387 123)⟩⟩,⟨⟨Z341,Z1855,Z3658,Z341⟩,⟨(R u96 (R u80 Z806 80) 96),Z2170,Z3912,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u82 Z1120 82),Z2652,Z4026,(R u82 Z1120 82)⟩,⟨(R u31 Z1458 31),(R Z3015 u121 121),(R u31 Z1458 31),(R u31 Z1458 31)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1942 98),Z3762,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2311 109),Z3943,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1212,Z2736,Z4046,Z1212⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3177,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u31 Z1573 31) 63),Z3221,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),Z1971,Z3774,(R u65 Z452 65)⟩,⟨(R u82 Z906 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3952,(R u82 Z906 82)⟩,⟨(R u96 Z1222 96),Z2755,(R Z4054 u93 93),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3399,(R u65 Z130 65)⟩,⟨Z562,Z2028,Z3833,Z562⟩,⟨Z961,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3976,Z961⟩,⟨(R u82 Z1325 82),Z2859,Z4108,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1799,Z3582,(R u65 Z239 65)⟩,⟨(R Z694 u16 16),(R u57 Z2067 57),Z3881,(R Z694 u16 16)⟩,⟨(R Z1070 u93 93),(R u98 (R u82 Z2587 82) 98),Z4009,(R Z1070 u93 93)⟩,⟨Z1414,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4142,Z1414⟩⟩,⟨⟨Z346,(R u109 Z1892 109),Z3686,Z346⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z2218 u111 111),Z3921,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1167,Z2665,Z4032,Z1167⟩,⟨Z1508,(R u127 (R u123 Z3062 123) 127),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u80 Z1646 80) 96),(R (R Z3226 u125 125) u128 128),(R u65 Z29 65)⟩,⟨Z472,Z1988,Z3791,Z472⟩,⟨(R u82 Z912 82),Z2343,Z3961,(R u82 Z912 82)⟩,⟨(R u96 Z1228 96),Z2768,(R Z4059 u93 93),(R u96 Z1228 96)⟩⟩,⟨⟨Z159,Z1754,Z3489,Z159⟩,⟨Z579,Z2040,Z3860,Z579⟩,⟨Z969,(R u80 Z2479 80),Z3981,Z969⟩,⟨Z1337,(R (R Z2884 u55 55) u64 64),Z4115,Z1337⟩⟩,⟨⟨Z300,(R u98 Z1828 98),Z3613,Z300⟩,⟨Z722,Z2117,Z3900,Z722⟩,⟨(R u18 Z1094 18),(R (R Z2619 u55 55) u59 59),Z4016,(R u18 Z1094 18)⟩,⟨(R u96 Z1426 96),(R u57 Z2969 57),Z4152,(R u96 Z1426 96)⟩⟩,⟨⟨(R Z379 u16 16),(R u34 Z1911 34),Z3721,(R Z379 u16 16)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2233,Z3928,(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2692,Z4038,(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1521 u32 32),(R (R Z3092 u59 59) u64 64),(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u34 (R u1 Z1666 1) 34),Z3319,(R u1 Z92 1)⟩,⟨Z521,(R (R Z2010 u111 111) u119 119),Z3809,Z521⟩,⟨Z935,(R u109 Z2356 109),(R Z3965 u93 93),Z935⟩,⟨Z1264,Z2782,(R Z4064 u93 93),Z1264⟩⟩,⟨⟨(R u1 Z201 1),Z1766,Z3498,(R u1 Z201 1)⟩,⟨Z618,Z2047,Z3864,Z618⟩,⟨(R u18 Z985 18),(R (R Z2538 u97 97) u121 121),(R Z3985 u93 93),(R u18 Z985 18)⟩,⟨(R Z1365 u59 59),(R (R Z2907 u119 119) u128 128),Z4122,(R Z1365 u59 59)⟩⟩,⟨⟨Z334,(R u98 Z1839 98),Z3639,Z334⟩,⟨(R u80 Z755 80),(R u98 Z2151 98),Z3907,(R u80 Z755 80)⟩,⟨(R u82 Z1109 82),(R u123 Z2635 123),Z4022,(R u82 Z1109 82)⟩,⟨Z1444,Z3004,Z4160,Z1444⟩⟩,⟨⟨(R u1 Z420 1),Z1929,Z3759,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2271,Z3936,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1201,(R (R Z2721 u55 55) u61 61),Z4043,Z1201⟩,⟨(R u96 Z1541 96),(R u123 Z3101 123),(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1735 98),Z3333,(R u65 Z126 65)⟩,⟨Z551,Z2020,Z3828,Z551⟩,⟨Z949,(R u109 Z2363 109),Z3972,Z949⟩,⟨(R u18 Z1303 18),Z2794,Z4099,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1789,Z3553,(R u65 Z232 65)⟩,⟨(R u109 Z659 109),Z2061,Z3874,(R u109 Z659 109)⟩,⟨Z1021,(R u34 (R u18 Z2561 18) 34),Z3996,Z1021⟩,⟨(R Z1388 u95 95),(R u57 Z2922 57),Z4135,(R Z1388 u95 95)⟩⟩,⟨⟨Z342,Z1856,Z3670,Z342⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R Z2191 u47 47) u59 59),Z3914,(R u96 (R u80 Z809 80) 96)⟩,⟨Z1126,Z2653,Z4027,Z1126⟩,⟨(R u31 Z1459 31),(R u127 (R u123 Z3049 123) 127),(R u31 Z1459 31),(R u31 Z1459 31)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1943 98),Z3763,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2320 109),Z3944,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1213 96),(R (R Z2747 u119 119) u125 125),Z4048,(R u96 Z1213 96)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z3198 u61 61) u64 64),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u31 Z1574 31) u32 32),Z3223,(R u65 Z25 65)⟩,⟨Z455,(R (R Z1979 u47 47) u55 55),Z3784,Z455⟩,⟨(R u82 Z907 82),Z2329,Z3955,(R u82 Z907 82)⟩,⟨(R u96 Z1223 96),Z2756,(R Z4056 u93 93),(R u96 Z1223 96)⟩⟩,⟨⟨Z139,Z1746,Z3439,Z139⟩,⟨Z565,Z2029,Z3837,Z565⟩,⟨Z962,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3977,Z962⟩,⟨(R u82 Z1329 82),(R (R Z2880 u55 55) u64 64),Z4110,(R u82 Z1329 82)⟩⟩,⟨⟨Z249,Z1824,Z3596,Z249⟩,⟨(R Z695 u16 16),(R u57 Z2074 57),Z3896,(R Z695 u16 16)⟩,⟨(R Z1074 u93 93),Z2594,Z4010,(R Z1074 u93 93)⟩,⟨(R Z1415 u32 32),Z2965,Z4145,(R Z1415 u32 32)⟩⟩,⟨⟨Z348,(R u109 Z1893 109),Z3708,Z348⟩,⟨(R u96 (R u80 Z819 80) 96),Z2223,Z3922,(R u96 (R u80 Z819 80) 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2673,Z4033,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1510,(R u127 (R u123 Z3063 123) 127),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u80 Z1649 80) 96),(R (R Z3227 u125 125) u128 128),(R u65 Z31 65)⟩,⟨Z512,(R (R Z2005 u111 111) u119 119),Z3799,Z512⟩,⟨(R u82 Z914 82),Z2344,Z3962,(R u82 Z914 82)⟩,⟨Z1231,Z2769,(R Z4060 u93 93),Z1231⟩⟩,⟨⟨(R Z188 u66 66),Z1763,Z3493,(R Z188 u66 66)⟩,⟨(R Z588 u16 16),Z2042,Z3861,(R Z588 u16 16)⟩,⟨Z970,(R (R Z2482 u111 111) u128 128),Z3982,Z970⟩,⟨Z1341,Z2897,Z4116,Z1341⟩⟩,⟨⟨Z304,(R u98 Z1829 98),Z3620,Z304⟩,⟨Z724,Z2140,Z3901,Z724⟩,⟨(R u82 Z1103 82),(R (R Z2620 u55 55) u59 59),Z4017,(R u82 Z1103 82)⟩,⟨(R u96 Z1427 96),(R u57 Z2971 57),Z4154,(R u96 Z1427 96)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 Z1912 34),Z3722,(R u80 Z388 80)⟩,⟨(R u80 Z825 80),Z2242,Z3929,(R u80 Z825 80)⟩,⟨Z1182,Z2695,Z4039,Z1182⟩,⟨(R u96 Z1538 96),(R (R Z3093 u59 59) u64 64),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1669 1) 34),Z3325,(R u1 Z99 1)⟩,⟨Z522,Z2011,Z3817,Z522⟩,⟨Z938,(R u109 Z2357 109),Z3967,Z938⟩,⟨(R (R Z1286 u93 93) u121 121),Z2783,Z4081,(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R u1 Z207 1),Z1777,Z3500,(R u1 Z207 1)⟩,⟨Z624,Z2051,Z3866,Z624⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2551 18) 34),(R Z3986 u93 93),(R u82 Z997 82)⟩,⟨Z1375,(R (R Z2909 u119 119) u128 128),Z4123,Z1375⟩⟩,⟨⟨Z336,Z1850,Z3641,Z336⟩,⟨Z761,(R u98 Z2160 98),Z3909,Z761⟩,⟨(R u82 Z1113 82),(R u123 Z2640 123),Z4023,(R u82 Z1113 82)⟩,⟨(R u31 Z1448 31),Z3010,Z4163,(R u31 Z1448 31)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1932 98),Z3760,(R u1 Z426 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2272,Z3938,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1203 u32 32),(R (R Z2722 u55 55) u61 61),Z4044,(R Z1203 u32 32)⟩,⟨(R u96 Z1542 96),(R u123 Z3106 123),(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1736 98),Z3335,(R u65 Z127 65)⟩,⟨Z554,Z2021,Z3829,Z554⟩,⟨Z950,Z2381,Z3973,Z950⟩,⟨(R u18 Z1305 18),Z2802,Z4103,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,Z3559,(R u65 Z233 65)⟩,⟨Z671,Z2062,Z3875,Z671⟩,⟨Z1023,(R u98 (R u82 Z2577 82) 98),Z3999,Z1023⟩,⟨Z1394,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4137,Z1394⟩⟩,⟨⟨Z343,(R Z1877 u45 45),Z3675,Z343⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2193 u47 47) u59 59),Z3916,(R u96 (R u80 Z811 80) 96)⟩,⟨Z1129,Z2654,Z4028,Z1129⟩,⟨(R Z1472 u61 61),(R u127 (R u123 Z3050 123) 127),(R Z1472 u61 61),(R Z1472 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1944 98),Z3764,(R u65 Z447 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3945 u93 93),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1214,(R (R Z2748 u119 119) u125 125),Z4049,Z1214⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R Z3199 u61 61) u64 64),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z1643 96),(R (R Z3224 u125 125) u128 128),(R u65 Z26 65)⟩,⟨Z460,(R (R Z1982 u47 47) u55 55),Z3787,Z460⟩,⟨(R u82 Z909 82),Z2341,Z3957,(R u82 Z909 82)⟩,⟨(R u96 Z1225 96),Z2757,(R Z4057 u93 93),(R u96 Z1225 96)⟩⟩,⟨⟨Z141,Z1751,Z3458,Z141⟩,⟨Z567,Z2031,Z3858,Z567⟩,⟨Z966,(R (R Z2461 u16 16) u64 64),Z3979,Z966⟩,⟨(R u82 Z1331 82),(R (R Z2881 u55 55) u64 64),Z4112,(R u82 Z1331 82)⟩⟩,⟨⟨Z261,(R u98 Z1826 98),Z3602,Z261⟩,⟨(R Z697 u16 16),(R u57 Z2080 57),Z3897,(R Z697 u16 16)⟩,⟨Z1076,(R (R Z2615 u55 55) u59 59),Z4013,Z1076⟩,⟨(R u96 Z1421 96),(R u57 Z2966 57),Z4146,(R u96 Z1421 96)⟩⟩,⟨⟨Z354,(R Z1901 u97 97),Z3716,Z354⟩,⟨(R u96 (R u80 Z820 80) 96),Z2229,Z3923,(R u96 (R u80 Z820 80) 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2680,(R Z4034 u93 93),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1519,(R u123 (R Z3068 u121 121) 123),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3317,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z516,(R (R Z2008 u111 111) u119 119),Z3801,Z516⟩,⟨(R u82 (R Z916 u66 66) 82),Z2345,Z3963,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,Z2778,(R Z4061 u93 93),Z1235⟩⟩,⟨⟨(R Z189 u66 66),Z1764,Z3495,(R Z189 u66 66)⟩,⟨(R Z590 u16 16),Z2043,Z3862,(R Z590 u16 16)⟩,⟨(R u18 Z972 18),(R u57 Z2499 57),Z3983,(R u18 Z972 18)⟩,⟨(R u31 Z1342 31),Z2901,Z4118,(R u31 Z1342 31)⟩⟩,⟨⟨Z307,(R u98 Z1836 98),Z3632,Z307⟩,⟨(R u80 Z751 80),(R u98 Z2145 98),(R Z3902 u93 93),(R u80 Z751 80)⟩,⟨(R u82 Z1107 82),Z2630,(R Z4018 u93 93),(R u82 Z1107 82)⟩,⟨(R u96 Z1433 96),Z2977,Z4156,(R u96 Z1433 96)⟩⟩,⟨⟨Z406,(R u34 Z1916 34),Z3756,Z406⟩,⟨(R u18 (R u1 Z833 1) 18),Z2265,Z3931,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,Z2697,Z4041,Z1192⟩,⟨(R u96 Z1539 96),(R (R Z3094 u59 59) u64 64),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1719 34),Z3327,(R u1 Z104 1)⟩,⟨Z541,Z2014,Z3823,Z541⟩,⟨Z940,(R u109 Z2358 109),Z3969,Z940⟩,⟨Z1288,Z2788,Z4085,Z1288⟩⟩,⟨⟨(R u1 Z212 1),Z1779,Z3505,(R u1 Z212 1)⟩,⟨(R u109 Z648 109),Z2054,Z3868,(R u109 Z648 109)⟩,⟨(R u82 Z998 82),(R u34 (R u18 Z2557 18) 34),Z3994,(R u82 Z998 82)⟩,⟨(R u123 Z1376 123),(R (R Z2910 u119 119) u128 128),Z4133,(R u123 Z1376 123)⟩⟩,⟨⟨Z340,Z1852,Z3654,Z340⟩,⟨(R (R Z776 u95 95) u111 111),Z2166,Z3911,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2647,Z4025,(R u82 Z1115 82)⟩,⟨(R u31 Z1450 31),(R Z3013 u121 121),Z4167,(R u31 Z1450 31)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1936 98),Z3761,(R u65 Z434 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2274,Z3940,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1210 96),(R (R Z2726 u55 55) u61 61),Z4045,(R u96 Z1210 96)⟩,⟨(R Z1551 u93 93),(R Z3123 u128 128),(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1739 98),Z3337,(R u65 Z128 65)⟩,⟨Z555,Z2025,Z3830,Z555⟩,⟨Z951,Z2435,Z3974,Z951⟩,⟨(R u82 Z1319 82),Z2804,Z4105,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1796 u97 97),Z3561,(R u65 Z237 65)⟩,⟨(R Z692 u16 16),Z2063,Z3876,(R Z692 u16 16)⟩,⟨Z1053,(R u98 (R u82 Z2583 82) 98),Z4000,Z1053⟩,⟨Z1404,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4139,Z1404⟩⟩,⟨⟨Z344,(R u109 Z1880 109),Z3680,Z344⟩,⟨(R u96 (R u80 Z813 80) 96),(R (R Z2195 u47 47) u59 59),Z3917,(R u96 (R u80 Z813 80) 96)⟩,⟨Z1156,Z2657,Z4029,Z1156⟩,⟨Z1500,(R u127 (R u123 Z3051 123) 127),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1948 98),Z3765,(R u65 Z449 65)⟩,⟨(R u82 Z901 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3949,(R u82 Z901 82)⟩,⟨(R u96 Z1216 96),(R (R Z2752 u119 119) u125 125),(R Z4051 u93 93),(R u96 Z1216 96)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z3200 u61 61) u64 64),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
