import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2394469 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 166029477363750) (lf 51133398278219) (lf 3424599)) (node (lf 13892706443) (lf 1024061) (lf 57731273482279) (lf 10939924496)) (node (lf 828746454143238280) (lf 15638012041) (lf 203417436569650) (lf 14362001462)) (node (lf 417827) (lf 123709085556881) (lf 3211535) (lf 138554169589866))) (node (node (lf 11208351879) (lf 434227) (lf 53332555817037) (lf 3342691)) (node (lf 1204243) (lf 1441184869865881632) (lf 132506789404873) (lf 113259898847256)) (node (lf 14698111115) (lf 1053962173398221003) (lf 2039929) (lf 119860592590926)) (node (lf 1368103) (lf 120410953392339) (lf 3309861) (lf 1368103))) (node (node (lf 9597722763) (lf 31339772796967) (lf 6510338127) (lf 3342701)) (node (lf 117108525703317) (lf 125358554317000) (lf 129207851638955) (lf 119857237147676)) (node (lf 10805764239) (lf 15906513101) (lf 14020102025498824900700) (lf 138552827412566)) (node (lf 15637749927) (lf 134154714497172) (lf 3440955) (lf 15637749927))) (node (node (lf 112710479126669) (lf 8120639529) (lf 15101198496) (lf 3187075)) (node (lf 10268893319) (lf 127008023044231) (lf 139104396091565) (lf 15033172003)) (node (lf 53328528744465) (lf 113813011087502) (lf 1056889) (lf 15435874405)) (node (lf 7315234859) (lf 118211594469526) (lf 3342661) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 1450033) (lf 12765570287955625001034) (lf 3359067)) (node (lf 82209907429036952849072140) (lf 4094009373) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 1946378251) (lf 58829979639883) (lf 8389599349) (lf 1876022)) (node (lf 1859747) (lf 132505178546321) (lf 3162391) (lf 1859747))) (node (node (lf 13356032135) (lf 1482805) (lf 68725718605901) (lf 3457383)) (node (lf 5570224147) (lf 1441222253261226016) (lf 136905372803273) (lf 10201374744)) (node (lf 85837127663781805736280084) (lf 1053962173398212746) (lf 13872528070710125199448) (lf 128656685744206)) (node (lf 6912663591) (lf 119861130461395) (lf 3408175) (lf 6912663591))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 1843297) (lf 3391859)) (node (lf 1237015) (lf 56630687948871) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 1269911) (lf 1695823) (lf 16980541676) (lf 126458467762266)) (node (lf 12416524425) (lf 52232775720983) (lf 3350935) (lf 12416524425))) (node (node (lf 1140973579) (lf 101716906541208) (lf 126459139874978) (lf 3416479)) (node (lf 14429642887) (lf 1646665) (lf 9298226494919463764140) (lf 15435874339)) (node (lf 10805813393) (lf 53331750412305) (lf 3195139) (lf 1966181)) (node (lf 11879686315) (lf 66526963769431) (lf 3375437) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 3288702993) (lf 120410684874907) (lf 3318163)) (node (lf 114908697059469) (lf 103915929829532) (lf 1044962122311188646) (lf 16107307024)) (node (lf 6107127819) (lf 129206509478091) (lf 112434676557187076642734132) (lf 16643981366)) (node (lf 1482915) (lf 1728595) (lf 3244315) (lf 1482915))) (node (node (lf 110511187435657) (lf 3825639445) (lf 68725987057741) (lf 3359083)) (node (lf 10403094675) (lf 811075) (lf 9150634525732254580904) (lf 16107372568)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 136905641238713) (lf 119861129461846)) (node (lf 3825541159) (lf 1744981) (lf 3359031) (lf 3825541159))) (node (node (lf 7453250302387237781643) (lf 3825655849) (lf 106390194929471084095537232) (lf 3539315)) (node (lf 47830433718279) (lf 118211393167559) (lf 13429788191944442740780) (lf 138548935098396)) (node (lf 1318945) (lf 12322848423588720590862) (lf 139104597409980) (lf 138553095848026)) (node (lf 368683) (lf 12617996333166656897046) (lf 3473729) (lf 368683))) (node (node (lf 5301723147) (lf 172627352502314) (lf 860261) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 7047094345) (lf 132506990739664) (lf 1966115)) (node (lf 15100813457) (lf 114912858316945) (lf 3350935) (lf 16912449637)) (node (lf 11879686285) (lf 66526963769429) (lf 3490127) (lf 11879686285)))) (node (node (node (lf 2617434119) (lf 97318323159184) (lf 14698496154) (lf 3514795)) (node (lf 6493974569610265067656) (lf 4094107697) (lf 66527500754985) (lf 10200834072)) (node (lf 14698127515) (lf 129207314800843) (lf 139104664330421) (lf 15033172035)) (node (lf 1482925) (lf 50033618214931) (lf 3178789) (lf 1482925))) (node (node (lf 1812062219) (lf 16443187381) (lf 68725718491165) (lf 3506539)) (node (lf 14161240211) (lf 1745097) (lf 1630362445917470762) (lf 10940022812)) (node (lf 846763051944411276) (lf 100344827939109294114947084) (lf 16712007864) (lf 126458199326806)) (node (lf 7046897705) (lf 7852433429) (lf 3506487) (lf 7046897705))) (node (node (lf 95117487743115) (lf 66524279136281) (lf 1843408) (lf 3252619)) (node (lf 10256632912558071889926) (lf 118210990497927) (lf 139104127639757) (lf 14362001443)) (node (lf 2214830097) (lf 113813078204559) (lf 8658067577) (lf 128657893703776)) (node (lf 94569476931722) (lf 14430126278) (lf 3195205) (lf 94569476931722))) (node (node (lf 113809185431691) (lf 1548349) (lf 1908965) (lf 3506559)) (node (lf 101715631349911) (lf 15638012103) (lf 132506722107568) (lf 16912449571)) (node (lf 123705863905425) (lf 132506252353743) (lf 3514795) (lf 136354877866086)) (node (lf 15906218125) (lf 53332287234073) (lf 3293523) (lf 15906218125))))) (node (node (node (node (lf 1138823) (lf 166029477363726) (lf 51133398278171) (lf 3473751)) (node (lf 13892706439) (lf 8389107765) (lf 1612345848116297798) (lf 9664118800)) (node (lf 828750302635278472) (lf 1663051) (lf 203417436438578) (lf 14630469686)) (node (lf 811043) (lf 132505178579089) (lf 3457297) (lf 16644964472))) (node (node (lf 13355835527) (lf 3557187603) (lf 68725987057755) (lf 3359079)) (node (lf 3422724115) (lf 1441222253529727024) (lf 132506789404841) (lf 117657945423896)) (node (lf 981870491076804746) (lf 981897982156300426) (lf 70926621122649) (lf 123159127523406)) (node (lf 3691323431) (lf 118211795902611) (lf 3326245) (lf 3691323431))) (node (node (lf 13624254603) (lf 31339772796951) (lf 6376087639) (lf 3285391)) (node (lf 117110136348821) (lf 1630279) (lf 129758144512202) (lf 123155772080156)) (node (lf 1319063) (lf 14027432077) (lf 14020102025498824900668) (lf 123159932829786)) (node (lf 12416589993) (lf 1761367) (lf 3473723) (lf 12416589993))) (node (node (lf 112711552966797) (lf 8120639513) (lf 1859683) (lf 3219847)) (node (lf 14429659287) (lf 963883583378350214) (lf 132507057627309) (lf 15033720928)) (node (lf 6509830169) (lf 1712209) (lf 1056865) (lf 15436914790)) (node (lf 4094042157) (lf 53332287348821) (lf 3162439) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 401453) (lf 12765570287955625000986) (lf 3391835)) (node (lf 82209907429036952849072136) (lf 8389107741) (lf 128108608643271) (lf 123154966773776)) (node (lf 50029725442059) (lf 50033081278475) (lf 8121131093) (lf 15435874358)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 3293463) (lf 10773348927599370633250))) (node (node (lf 9740205152083120300038) (lf 4094074931) (lf 51133398229021) (lf 3211625)) (node (lf 3422773267) (lf 581699) (lf 136905372803241) (lf 15369175064)) (node (lf 85837127663781805736280076) (lf 5436448843) (lf 13872528070710125199416) (lf 16107814990)) (node (lf 6912532487) (lf 117661972979858) (lf 3440943) (lf 6912532487))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 53332555800609) (lf 3424627)) (node (lf 30238247673875) (lf 47834057990151) (lf 129207784521898) (lf 128653330300956)) (node (lf 1269903) (lf 44535523139655) (lf 139104597409980) (lf 128657491050586)) (node (lf 15637881001) (lf 52232641470487) (lf 3375425) (lf 15637881001))) (node (node (lf 43431850270731) (lf 136351858458792) (lf 128658163130530) (lf 3441021)) (node (lf 963853893275631750) (lf 5436416071) (lf 9298240007367613317292) (lf 15436374118)) (node (lf 15100813469) (lf 53331750395921) (lf 3227907) (lf 1966309)) (node (lf 12684992683) (lf 53332287348761) (lf 3408207) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 3288670225) (lf 14698561738) (lf 3375457)) (node (lf 88520417992841) (lf 138551150149804) (lf 127558852591782) (lf 136349106503696)) (node (lf 10404368996933625331722) (lf 113813212455051) (lf 139104933028053) (lf 16912449590)) (node (lf 1417385) (lf 50033618231379) (lf 3293467) (lf 1417385))) (node (node (lf 900812294115631238) (lf 7852236853) (lf 53332555702301) (lf 3391851)) (node (lf 14161191059) (lf 630857) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 720662262378037388) (lf 7315529805) (lf 16712106216) (lf 123159664394326)) (node (lf 7046766631) (lf 7852433491) (lf 3408183) (lf 7046766631))) (node (node (lf 15944059559947) (lf 3825655833) (lf 106390194929471084095537184) (lf 3277173)) (node (lf 47832447000599) (lf 127007486189767) (lf 139104396091627) (lf 442403)) (node (lf 18143888220177) (lf 12322848423038629232654) (lf 139104597409980) (lf 15033213024)) (node (lf 352267) (lf 12617996333166656798742) (lf 3522881) (lf 352267))) (node (node (lf 5301723143) (lf 172627352502298) (lf 893029) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 7047159881) (lf 132506990739632) (lf 1966243)) (node (lf 88521223381137) (lf 123709085573321) (lf 3416479) (lf 16913309820)) (node (lf 15906250925) (lf 53332287332377) (lf 3539279) (lf 15906250925)))) (node (node (node (lf 4764917767) (lf 131953275011240) (lf 120410617757850) (lf 3539297)) (node (lf 7674566190327676371080) (lf 4094107681) (lf 13282128667113555558440) (lf 10939990040)) (node (lf 120407060603027) (lf 120410416439435) (lf 1135043461982748852) (lf 1876035)) (node (lf 1876141) (lf 5839151123) (lf 3195173) (lf 1876141))) (node (node (lf 2885804043) (lf 12685058197) (lf 105181121517887267174711324) (lf 3539307)) (node (lf 10182981059645553156114) (lf 1876169) (lf 1630362445917274154) (lf 10469425180)) (node (lf 846764701413179532) (lf 14027432139) (lf 136905574121656) (lf 128657222615126)) (node (lf 7046766601) (lf 16443416787) (lf 3522871) (lf 7046766601))) (node (node (lf 112709673787531) (lf 3825639449) (lf 1843360) (lf 3375481)) (node (lf 10256777027746147745798) (lf 127008023109831) (lf 139104127639725) (lf 14362632278)) (node (lf 53328528777233) (lf 114363102478534) (lf 8658067553) (lf 16107962464)) (node (lf 128654404575394) (lf 14430126230) (lf 3227973) (lf 128654404575394))) (node (node (lf 9731956871) (lf 499765) (lf 1941733) (lf 3539327)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 7852417075) (lf 16912769148)) (node (lf 1335331) (lf 123709085573265) (lf 3547567) (lf 138553901154406)) (node (lf 3288686631) (lf 66526963769369) (lf 3342675) (lf 3288686631))))) (node (node (node (node (lf 1204359) (lf 166029477330958) (lf 51133398212635) (lf 3490135)) (node (lf 927820697673220230) (lf 8389107741) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 828750302635262088) (lf 50033081294923) (lf 203416228479026) (lf 15033172022)) (node (lf 1368227) (lf 132506252353737) (lf 3522833) (lf 16913399932))) (node (node (lf 11208417415) (lf 3691405331) (lf 53332555816989) (lf 3408231)) (node (lf 1812127763) (lf 1441222253529727008) (lf 136904835915977) (lf 119856968712216)) (node (lf 1286173) (lf 1053955576194228362) (lf 66528305946681) (lf 15369617486)) (node (lf 6912548903) (lf 120410819158163) (lf 3162407) (lf 6912548903))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 6376087631) (lf 3482023)) (node (lf 954862087250813074) (lf 47834058006599) (lf 129758144512170) (lf 10469810204)) (node (lf 1319055) (lf 15906480269) (lf 14020102025498824769596) (lf 14630559834)) (node (lf 11879653513) (lf 52232775721043) (lf 3506491) (lf 11879653513))) (node (node (lf 918828891648401546) (lf 136901614280857) (lf 7181492323) (lf 3375485)) (node (lf 118207768879239) (lf 1035941177416278150) (lf 139104127393965) (lf 1876003)) (node (lf 6509830161) (lf 53331750412365) (lf 3162371) (lf 15704342629)) (node (lf 3288702989) (lf 48934106603545) (lf 3342663) (lf 3288702989)))) (node (node (node (lf 1335443) (lf 401449) (lf 12765570287955624935450) (lf 3490139)) (node (lf 79724190736521) (lf 139100905971869) (lf 127558852821190) (lf 126453501706256)) (node (lf 6107144219) (lf 99740291179273090748661770) (lf 8121131061) (lf 15704342582)) (node (lf 1384611) (lf 8265082710607389065360) (lf 3522841) (lf 1384611))) (node (node (lf 84122371432583) (lf 7852171315) (lf 68725718605853) (lf 3309929)) (node (lf 5570256915) (lf 614467) (lf 136904835670185) (lf 126454038577176)) (node (lf 86322065875085) (lf 6241755211) (lf 13872528070710125068344) (lf 136353267253326)) (node (lf 88859811120682653817520134) (lf 119860996235410) (lf 3457327) (lf 88859811120682653817520134))) (node (node (lf 13624369291) (lf 1515577) (lf 53332555735073) (lf 3473779)) (node (lf 47830433718291) (lf 56630151012359) (lf 1941613) (lf 16107405340)) (node (lf 1237135) (lf 12322848423588720623686) (lf 16980541628) (lf 16107913306)) (node (lf 15637749897) (lf 47834326425623) (lf 3408193) (lf 15637749897))) (node (node (lf 1140973575) (lf 4094058539) (lf 1876069) (lf 3539325)) (node (lf 1253401) (lf 7047028807) (lf 132507057856721) (lf 15704342563)) (node (lf 10805780625) (lf 123709085573325) (lf 3293443) (lf 16643981413)) (node (lf 15906218155) (lf 48934106505241) (lf 3440975) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 120410617757850) (lf 3408225)) (node (lf 97316511015049) (lf 138551150149788) (lf 127008761233574) (lf 138548129792016)) (node (lf 10537361555) (lf 129207314784459) (lf 139104933028021) (lf 14362001475)) (node (lf 1482921) (lf 5704933395) (lf 3375389) (lf 1482921))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 68725987057693) (lf 3441003)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 1925227) (lf 138548666662936)) (node (lf 846764701413228692) (lf 5436448781) (lf 136905574121656) (lf 14362124374)) (node (lf 3825606697) (lf 6241853525) (lf 3424567) (lf 3825606697))) (node (node (lf 42333143965709) (lf 8120639543) (lf 106390194929471084095471648) (lf 3309941)) (node (lf 47832446984211) (lf 113812943986823) (lf 132507057873101) (lf 1335350)) (node (lf 2214830105) (lf 114912858300615) (lf 1056863) (lf 15369764960)) (node (lf 876587) (lf 12617996332616565440534) (lf 3547567) (lf 876587))) (node (node (lf 9961593089371192508422) (lf 172627352436762) (lf 958565) (lf 3441023)) (node (lf 84122774184073) (lf 7047028745) (lf 1085497268139327664) (lf 16643981347)) (node (lf 123705863938201) (lf 132505178595529) (lf 3449251) (lf 128658296356966)) (node (lf 12684992653) (lf 66526426865689) (lf 3162451) (lf 12684992653)))) (node (node (node (lf 13355786375) (lf 3691421747) (lf 120410617757850) (lf 3162467)) (node (lf 7674638256168252850316) (lf 4094042145) (lf 13282196222757233557544) (lf 10200989720)) (node (lf 120407060603019) (lf 129206509461643) (lf 1117027413064843444) (lf 1966147)) (node (lf 1876149) (lf 6107586579) (lf 3227941) (lf 1876149))) (node (node (lf 2885902347) (lf 16443220149) (lf 6510338139) (lf 3178861)) (node (lf 86321931657363) (lf 1745101) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 10805797015) (lf 15906480331) (lf 2072701) (lf 16107880534)) (node (lf 11879653543) (lf 14295916693) (lf 3359035) (lf 11879653543))) (node (node (lf 95118293049483) (lf 8120639541) (lf 15101198496) (lf 3424633)) (node (lf 10268893331) (lf 118211393151111) (lf 130307900154029) (lf 14630469667)) (node (lf 6509830173) (lf 114363102478478) (lf 1056893) (lf 136354475212896)) (node (lf 1417261) (lf 118211594469526) (lf 3260741) (lf 1417261))) (node (node (lf 113809185431687) (lf 499757) (lf 2007269) (lf 83572547584016)) (node (lf 720660063086346376) (lf 15638077641) (lf 6644457523) (lf 548918)) (node (lf 319523) (lf 132505178595473) (lf 3383707) (lf 16108044394)) (node (lf 3288686607) (lf 66526426767385) (lf 3359063) (lf 3288686607))))) (node (node (node (node (lf 1335431) (lf 166029074677774) (lf 50033349713947) (lf 3539287)) (node (lf 44533509398537) (lf 8389107765) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 1269787) (lf 58829174317131) (lf 2007157) (lf 827446)) (node (lf 1400995) (lf 123709085524113) (lf 3277077) (lf 138555109113976))) (node (node (lf 13355901063) (lf 450611) (lf 51133398294557) (lf 3424615)) (node (lf 3422740499) (lf 1441222253529661472) (lf 136904835915945) (lf 123155503644696)) (node (lf 51131384569877) (lf 1053962173263995018) (lf 70926621024345) (lf 126457662455886)) (node (lf 3691307015) (lf 120410953375891) (lf 3359023) (lf 3691307015))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 6376054863) (lf 3359091)) (node (lf 954862087519248530) (lf 56630151028807) (lf 129758144315562) (lf 15369207836)) (node (lf 10403111055) (lf 1062963875027697804) (lf 14020102025498287898684) (lf 15369715802)) (node (lf 15637815465) (lf 48934106587159) (lf 3522875) (lf 15637815465))) (node (node (lf 1171471) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 14429642899) (lf 1035945575462789254) (lf 8855504637150434525356) (lf 1876131)) (node (lf 10805813401) (lf 53331750412361) (lf 3187075) (lf 15705350250)) (node (lf 7315267629) (lf 53332287348809) (lf 3342667) (lf 7315267629)))) (node (node (node (lf 89070240874630) (lf 401425) (lf 12765570287405265141786) (lf 3244381)) (node (lf 97316511015053) (lf 139100905906333) (lf 127558852821158) (lf 128652524994576)) (node (lf 6107127827) (lf 120410416455883) (lf 8389566517) (lf 1966134)) (node (lf 1417379) (lf 8855378520966094717072) (lf 3162395) (lf 1417379))) (node (node (lf 92919001391241) (lf 4094107701) (lf 68725987057749) (lf 3342697)) (node (lf 5570453523) (lf 680003) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 103914386186389) (lf 7315497035) (lf 13872528070709319761976) (lf 138552290541646)) (node (lf 92370185240710) (lf 119861130453138) (lf 3522863) (lf 92370185240710))) (node (node (lf 13624500363) (lf 3825655861) (lf 53332287299617) (lf 3506547)) (node (lf 30238247673863) (lf 98531217785703672605851654) (lf 13429720636300764741676) (lf 136349911810076)) (node (lf 87971266216078) (lf 12322848423588720623630) (lf 16980476092) (lf 136354072559706)) (node (lf 1400875) (lf 12617996333166656897094) (lf 3440961) (lf 1400875))) (node (node (lf 5301739535) (lf 3422904347) (lf 827491) (lf 3359103)) (node (lf 48932092846103) (lf 5973352521) (lf 132507057856689) (lf 15704809578)) (node (lf 15100813465) (lf 132505178595533) (lf 3326211) (lf 16644874360)) (node (lf 12685025453) (lf 66526426882073) (lf 3457359) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 132503030800529) (lf 14698561690) (lf 3490145)) (node (lf 114908697059465) (lf 138551150084252) (lf 1908841) (lf 85772107743256)) (node (lf 10537361547) (lf 120410282221707) (lf 136905641074869) (lf 14630469699)) (node (lf 1876137) (lf 6107619411) (lf 3490077) (lf 1876137))) (node (node (lf 1138699) (lf 12416622741) (lf 68725718556701) (lf 3457387)) (node (lf 14161207443) (lf 1679561) (lf 1630362445917470794) (lf 10469269532)) (node (lf 846764701413228684) (lf 7315628109) (lf 16712106168) (lf 15369683030)) (node (lf 7046832169) (lf 5973385237) (lf 3473719) (lf 7046832169))) (node (node (lf 86321394720907) (lf 66524279136297) (lf 106390194929471083827036192) (lf 3342709)) (node (lf 47832446984199) (lf 127008023060679) (lf 132507057873069) (lf 13825761358)) (node (lf 53328528777241) (lf 114912858300559) (lf 25636634718) (lf 126458870415456)) (node (lf 129204227498123) (lf 118211661586583) (lf 3178821) (lf 129204227498123))) (node (node (lf 9731956875) (lf 172626681348122) (lf 1876195) (lf 3473791)) (node (lf 101715094462613) (lf 14027399367) (lf 132506990543024) (lf 16644333688)) (node (lf 123705863938193) (lf 114912858284177) (lf 3482023) (lf 16108011622)) (node (lf 15906349229) (lf 66526963769417) (lf 3277139) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 3691421747) (lf 53332555817045) (lf 3309923)) (node (lf 7674638256168252850312) (lf 3825606689) (lf 136905372803303) (lf 10201096216)) (node (lf 14698111123) (lf 129207314768011) (lf 1135041811574325428) (lf 117661569302606)) (node (lf 1026919682631073954) (lf 102157552558725185994768402) (lf 3260709) (lf 1026919682631073954))) (node (node (lf 5033385995) (lf 16443154581) (lf 6510338135) (lf 3244397)) (node (lf 99516339658901) (lf 1876181) (lf 130307900334283) (lf 117658213859356)) (node (lf 1319067) (lf 13758980237) (lf 68727329366077) (lf 136353804124246)) (node (lf 12416524455) (lf 16443416725) (lf 3391803) (lf 12416524455))) (node (node (lf 95118293082253) (lf 3825541145) (lf 15101198496) (lf 3449251)) (node (lf 118207768879251) (lf 127007486173319) (lf 139104396091597) (lf 14631067738)) (node (lf 2214797329) (lf 114363102445710) (lf 8658034785) (lf 138553498501216)) (node (lf 4094009387) (lf 14430027926) (lf 3293509) (lf 4094009387))) (node (node (lf 13892722831) (lf 499741) (lf 1892455) (lf 85771570872336)) (node (lf 828750302635278484) (lf 14027399305) (lf 203417436569682) (lf 13825065014)) (node (lf 352291) (lf 132506252353741) (lf 3211529) (lf 136355146301546)) (node (lf 2886000655) (lf 1794139) (lf 3408215) (lf 2886000655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2615582b10905 0x1e2e0be81830909 0x16aa311c6710c45 0x1e3e313878d8cbe) (w 0xd723c8c6710b95 0x15ec2e9479386e2 0x197632f865c8ba7 0x19c42d347958b9e)) (q (w 0x15f433785568f2f 0x1e6e338865a8f33 0x184c3cec6710cdd 0x1e8622b879f8aae) (w 0x18a23d1c6710b79 0x1e7432d47a58aee 0x169e3c885a68f3b 0x104a3cdc79b0b61))) (q (q (w 0x70425947a78632 0x1eae00f835e8f53 0x1eb61b883770581 0x1b323d7c1a90401) (w 0x155a3d8c74d084a 0x9fc36647b38cf2 0x39607283de8f6b 0x1ede21e843f0e61)) (q (w 0x1edc39984430e85 0x1ee60ea82028f6f 0xa8a3ddc2550489 0xbdc1ef47bd8502) (w 0xb941b782c08f7f 0x1e8c2e547c185ee 0x1f1626984f08f87 0x1f1e33386690c29)))) (q (q (q (w 0x3a3e4c37908bd 0x186430b47cb8db6 0x17be32285ee8c2f 0x16d22f8c6190be1) (w 0x19a42e645758aea 0x19c430447cd8cce 0x15e62bc85c48c13 0x18322dfc6690b7d)) (q (w 0x15743af45798af2 0x1f3e2b187428b8b 0x3a36fc6df001d 0x1b8c00747d18df6) (w 0xad42b885e08dc7 0xb6c1ad47d38b46 0x19d633a85568fab 0x1cc23ebc30f0831))) (q (q (w 0x1c823ecc445088e 0x16b23edc6df0102 0x174410287dd8aee 0x1b8c04087228fbf) (w 0x1c7c040800e8fc3 0x1f8e3f0843f0db6 0x1f9622084470e65 0xdb416047e38fc6)) (q (w 0x1c0422187028fcf 0xb04373800e8fd3 0x1d5421e87468dcf 0x1d7c21e87508fd7) (w 0x1fbe33885b08fdb 0x172a3f8c7950a59 0x1fd612487f38fde 0x1fde23d847d0a91))))) (q (q (q (q (w 0x17f2300c65f0c01 0x1fe632d85fd8ce2 0x19da36ac6d5001d 0x16b62ab85ad0c8a) (w 0x15ec2d747fb840a 0x1ff612a873e8b5f 0x89c12547ff8e02 0x1c041f487109003)) (q (w 0x19a433348038e0a 0x201e12a875c900b 0x1b6c0cf48098e0a 0x175c15a46db8e6e) (w 0x1dcc37d819e9017 0x62c2b885a28df7 0xad411885e10ae3 0x15cc32485028463))) (q (q (w 0x203618d84188b47 0xf6a407c0b7082d 0x16fc2d94811874e 0x205611382729027) (w 0x1162305c6690c15 0x144c25482c106fe 0x1cfa40bc5370a72 0xde43c248198ac2)) (q (w 0x127c39c481b8e5e 0x137c27b481d8e7a 0x158c2b0875c903f 0x16d63c685b49043) (w 0x1d223c6c31b0825 0x9fc3684823872e 0x1e4433748258502 0x1b22337c557054e)))) (q (q (q (w 0x1b5c007479184fe 0x209e1d183da8daf 0x14d233cc6190cf1 0x1d0a414c47908fa) (w 0x20ae361875f085a 0x20b60f581f7098d 0x20be23d834109d5 0xd7a318c6710c61)) (q (w 0x83c154483185be 0x83c3ef82a89067 0x197c32547df8aaa 0xc9a41bc5c1106b) (w 0x19c432348398676 0x9aa41dc5cb0ce3 0x151241ec1930332 0x70c10c483f8a12))) (q (q (w 0x6a43ef86888433 0x110421e872100fe 0x1f34152484180ce 0x1d22422c5451087) (w 0x1f7a423c7030352 0x196c29748498352 0x13a623d84e89097 0x1f0e15287c304e5)) (q (w 0x1d0a3efc1650fbd 0x1592426c723088a 0x42cc884f8cc2 0x19a432448518316) (w 0x14b41e4824690a7 0x15f42b9865b0b66 0xf262aa86470c92 0xf14123879b0a59)))))) (q (q (q (q (q (w 0x15541e485030796 0x19243348624878b 0xf2e12a877e8793 0x15ce10185a7054d) (w 0x15962b385650001 0xd7a2b3c2f705cd 0x14242814625804e 0x192611382708c8f)) (q (w 0xd723cdc11f0dc5 0x20522b3c3610ace 0x16f62e5857d0b7a 0x89c1234855854e) (w 0x172c2be85b110af 0x954359457d854a 0x110437f45b184a6 0x110439648598e0a))) (q (q (w 0x11043af485b8eba 0x1104390485d8e5e 0xb02426c84d087a 0x15ec2e3485f86ea) (w 0x171e26685468af7 0x11a2430c2530d45 0x1992234c18908ee 0x15dc2db48638f46)) (q (w 0x12c02684ca8aef 0x219e18c836090cb 0x1c7a434c5090789 0xc64435c723087e) (w 0xaa2436c7e50f6e 0x134c262486f84aa 0x21ce283854890e3 0x1f0e2aa827f0f85)))) (q (q (q (w 0x21d628382790a99 0x1f0a43bc4d30a91 0x89c2824879844e 0x1f963f2886a90f7) (w 0x21ae15287f3048d 0x9c243ec5070a99 0x191431b48139026 0x152243fc5c30c6f)) (q (w 0x18a2440c54f047a 0x75425d45778aee 0x12ec43f82748c53 0x18ce334863290ff) (w 0x1b5a441c4bd0b66 0xeaa442c6e30882 0xdd41af48878776 0x222e266854e9113))) (q (q (w 0x192e325865f0c69 0x9c2446c4ff096e 0x1284278488f8af6 0x1f8421e87da9123) (w 0x1f6e42683490106 0x224e3ab843d0e91 0x22563ac843d0e95 0x225e3ab84410e4d)) (q (w 0x17d242dc25510b5 0x11622fac5d70cc2 0x144c2a6489986f2 0x227610786909137) (w 0xf7a44fc2d107bd 0x189a450c45906aa 0x1e3c24346278cbe 0x1141ae465f8402))))) (q (q (q (q (w 0x13dc0e384b0808b 0xb741f0478f89e2 0x22960b5845c9147 0xf7c19d82f70581) (w 0x16d410048a788b2 0x147a454c2490b6b 0x22ae29985390472 0xf62456c3ef0a59)) (q (w 0x50c22d48af86aa 0x22ce28385329163 0x14cc29b81cb095d 0x22de0e38538916b) (w 0x1f9a45cc6370975 0x1a6c00747e786e6 0x1c9422287468d37 0x442785d68e8f))) (q (q (w 0x89442845d7856a 0x11143a7484f843a 0x63400748bb8e5a 0x22f61c282c0831b) (w 0x22fe299847d1155 0x230638184450dfd 0x230e35084450d49 0x1f6439084430e3d)) (q (w 0x1f4e3e9818a8fb3 0x231635184430d49 0x231e39e84430e99 0x232639484410eb1) (w 0x2040a7804d06c1 0x233618a84189197 0x233e29981cb0a6d 0x234612387f30551)))) (q (q (q (w 0x1e762ab879d0a59 0x1e7c22948d38a12 0x235e305867291ab 0x108c46cc5570812) (w 0x175a46dc43d0ab6 0x124a46ec3050616 0x152246fc2fd05ee 0x13419248e183ee)) (q (w 0xa92471c4170826 0xa92472c55d0516 0xe3a3f8c5610fe2 0xae422c845b02ee) (w 0xbec01a48e7857a 0x23a60e482fb803a 0x175a475c49f09f1 0x13e21ccc3990726))) (q (q (w 0x23be10488ed892e 0x23c613182a90a5e 0xc8a45ec37f1179 0xf82479c2c10742) (w 0x13402248f585b6 0x23de0e48032808b 0xc342b785c90bcd 0x1364261430d8002)) (q (w 0x115a47cc3110bcf 0x19e430248fb86ce 0x19cc2ab46798aae 0x23fe21188d491fb) (w 0x155c33386690ce5 0x17862f082b48ccf 0x14ca334c7cd0a8d 0x1864302467389da))))))) (q (q (q (q (q (q (w 0x1f362bd867a8c0b 0x2392480c55704ee 0x17542dd49038ba6 0x155c123867b0b77) (w 0xf6401383da920b 0xd74011835a920f 0x242e14282729213 0x243648382e507b1)) (q (w 0x243e1ad890905cd 0x14e2488c34108b1 0x244e253848f037e 0xb8a2edc5db0569) (w 0x2456246848f0052 0x1ea624687a90929 0x104a48bc49f0a65 0x177c15a4919862a))) (q (q (w 0x12240d9849c8bbf 0x17d415a491b8906 0x183630c860c8beb 0x4e23e6c7cd0aad) (w 0x13c191491d80ca 0x9ca48fc4c50986 0x235c20547cd8f9a 0xb241a648d78aae)) (q (w 0x248e16d83d89243 0x6ba492c49f09e1 0x11f428e41af830a 0x147e23e851e8a3b) (w 0x762235c18908d5 0x61c0ed41d9830e 0x146e23e851a83b7 0x12ba273c47b09cd)))) (q (q (q (w 0x11e425944af88f2 0x13ae23d84ea8967 0x126a258c4790961 0x11c424e449b88e2) (w 0x144623a8510893b 0x133a268c47309a1 0xabc1cf44cf88e6 0x6b60be81ac873f)) (q (w 0x119a167c2ab059d 0x37c41344678306 0xc36156830c924f 0x23fa46ec2ad11b9) (w 0xabc1cc48ff887a 0x205e41488168733 0x22b6c56d0001 0x15a4000456f8ade))) (q (q (w 0x62b580008ad3 0x62a2b5c5990315 0x16740c545998b36 0x16762cf818a8b37) (w 0xad20c5c5a10315 0x177415a459f8bb2 0xce62f48338856b 0x155a2d0c67b0aad)) (q (w 0x19142c145578cee 0x165e30c85968b07 0x16322c2c5d50b09 0x198430e458d8baa) (w 0x176633085e28bab 0x163a2c4c6610b11 0x19842d2458f8cc2 0x15a633185688b4b))))) (q (q (q (q (w 0x167a2ccc6630b31 0x1964000459f8cc6 0x166e32c859a8003 0x16722edc6590bb5) (w 0x190c15a459d8c86 0x162e308858a856b 0x17e22c9c6110b25 0x18442b645dd8c22)) (q (w 0x177e30885de8adb 0x3a2b7c5c90add 0x6440074185830a 0x6260c4800e8323) (w 0x3a0bdc17b001d 0x63c0074187830e 0x1726375800e831f 0x3a2f1c6f3001d))) (q (q (w 0x1bdc00745e98d72 0x1846377800e8bf3 0x67a007c681001d 0x2c0cf4007800e) (w 0x36006819e8017 0x67e23782b108cd 0x1ef2233c47708d5 0x156c47f446b8aba)) (q (w 0x1876161835a8c33 0x242a321c3091241 0x9fc1524645821a 0x19863cc85ca8cb3) (w 0x198e29687f907a1 0x139a33bc5bb048d 0x105a33dc54d03ee 0x19a41534681827e)))) (q (q (q (w 0x1ae62b786208cd3 0xaa2375c17708b9 0x3240a746ef8cc2 0x133410486688de7) (w 0x19a624f84f109f2 0x41c37bc391082d 0x23fe19d84128f7b 0x242e27f88350bd9)) (q (w 0xd7a331c0d30cc5 0xc9c024800305ce 0x13ec2a2490f921e 0x24861dd854c89f7) (w 0x130c26581ed09d5 0x24ae06483de9253 0x198a496c0d307a1 0xb1446e466384b2))) (q (q (w 0x214c27f492f8596 0x24ce269891e9263 0x24d62cc862b0935 0x106235cc6b9033d) (w 0xa043f849378632 0x19ec2a4493984c6 0x152249dc5130cf7 0xc0c209493d8a26)) (q (w 0xc64494493f8722 0x250624f89149253 0x14da4a1c39107b5 0x251e12689458a0e) (w 0x14724a4c23d0a9d 0x252e2a4854f047a 0x126a46cc30911b1 0x38c1ed41b98372)))))) (q (q (q (q (q (w 0x253e2318504929b 0xa924a8c5710c81 0x2dc1d6495382c6 0xb5c4aac3df07b2) (w 0x133e31f84ce92af 0x256616b84a10919 0x14024abc2b912ad 0xb5c246495b88c6)) (q (w 0xbe417b84f092bb 0x13dc17e84f292bf 0x258e07183de92c3 0x259626984df11c5) (w 0x13ca4b3c1190831 0x6e4296496983de 0x183c21d41b98a52 0x2bc1cf443b8bb6))) (q (q (w 0x130a307c50109fe 0x26a4b5c4d5062a 0xb0c1ef496d867e 0x1ae035856e92df) (w 0x7622fac5f50c1d 0xc7c20c497183d6 0x125417c848e92e7 0x25de1b184f092eb)) (q (w 0xf624bcc2e107bd 0xaa24afc4d312be 0x2e41d5497b8b96 0xc5448c897d8832) (w 0x22f422c4919857a 0x2606140866e92ff 0x250a4c1c2c9079d 0xe4428149438192)))) (q (q (q (w 0x261e1818418930b 0x252a4c4c9111295 0xc9420c498b89be 0xeac00480b9131b) (w 0x21d4152498f91c6 0x141c29a49918f3a 0xa942a2824d1327 0x186c30a85d3100a)) (q (w 0x1856334836308aa 0xf7a30dc0e912f1 0x127c30a466981d2 0x1e7e3cf84548c2b) (w 0x22ca4cac1c30a71 0xa40d74997894a 0x266e26f85489333 0x266624789990919))) (q (q (w 0x93429b499d9226 0x2686283899f854a 0x268e26a838309e1 0x7624d2c4a90581) (w 0x130c26584dd0096 0x269e252848c89bb 0x22aa4aec4a512b9 0x15124d4c2b90952)) (q (w 0x104a4d0c2811342 0x20b42a7497d92fa 0xa04152482d89b6 0x26b614082a69357) (w 0x26724d7c3bb11c5 0xc542f349b1893e 0xae417e88aa8bcf 0x132623484c89367))))) (q (q (q (q (w 0x13fa4dac1bf04d1 0x121a4dbc675106a 0x144c29949b9892e 0x12ac4ca84f29377) (w 0xcec22c499589a6 0x12bc0ca851e937b 0x22f43e249bf916a 0x19e41cb89829383)) (q (w 0x185614086148cf3 0x152a4c1c33d0825 0xc0c30e49c389c2 0x271616d848c8c3b) (w 0xb3a4e3c30f12f9 0x15bc18685e50566 0x102c00d803f014a 0xace1e883cf0812))) (q (q (w 0xf7a186c1ed03b1 0x22d22f2c2dd0f56 0xb023d5c2b90a26 0x8b428849c98776) (w 0x15c24e5c4ff0a0a 0x85427b49cd8426 0x24b61f5892c939f 0x271a49dc93b0581)) (q (w 0x24f416049c7857a 0xf3c00d82ce93a3 0xe5c15942cf87a2 0xae416889548567) (w 0x11e023835c93a7 0x1e4a4eac24d0489 0xdbc42f47938622 0x275e0e184f890bf)))) (q (q (q (w 0x184c2fe86090565 0xb7c1b042b388a6 0x26c623389b08c13 0x248a4ecc3a5082d) (w 0x276e16d83df016e 0x14e24c5c2bd1315 0x269a4eec4a704ce 0x6f40d749a785a6)) (q (w 0x27861cb83d093bf 0x53a4eac5bb13a9 0xe5c1e749e3822a 0x279e28487f093cb) (w 0x17fa4f4c7e708b1 0x15ec13a45ff9262 0x27ae086840a9263 0x27b601280b70309))) (q (q (w 0x8c24f7c2dd07bd 0x6d40f28335076e 0x1b52094c12b0252 0xd6420e412b822a) (w 0x1c420dac3a707c2 0x38c34e41e584c6 0x1124388880307f6 0xcd6330846a8463)) (q (w 0xede1b08371064d 0xd824f8c2850a8d 0x104645182dd0822 0xa92095c1170255) (w 0x15aa143c25d050e 0x1342451c20b041a 0x96c15249f38666 0xe0c40f49f584f6)))))))) (q (q (q (q (q (q (q (w 0x82c106818a903f 0x23a40e6853893ef 0x2c36a48e985f6 0x277a4fcc709001a) (w 0x8444e649df8042 0x27e600389f8939b 0x27ee20c80b90825 0x279a4fec28d0a99)) (q (w 0xc0c1a949e78502 0x131419e832293ff 0x27e638489f89403 0xbea22ec37b08b9) (w 0x71604d809d038a 0x2c609b80b10275 0x280e0f781f30a9d 0x192502c1ef09ed))) (q (q (w 0x281e099813503ea 0xb4e3eb82d30581 0x1252504c0c90ced 0x125c27a4a0b88ce) (w 0xb7403e835e89eb 0x283e1138500941b 0x13fa455c9bf1155 0x27b41ef49bf8792)) (q (w 0x15dc2444a1187b2 0xcec1c645778492 0x1554129886a9427 0x234250ac27f10d7) (w 0x3a437148d184a6 0x20e641c835e942f 0x94c3fac7f50549 0x214250cc55504fe)))) (q (q (q (w 0x155446841df83be 0x48408f888491a3 0x16c43fa4a1b909a 0x39c36f47f58aaa) (w 0x7040d74a1d81d2 0xf7a50fc48d092a 0x1edc4268a2185b6 0x8940d3856c9447)) (q (w 0x27d4123824913ee 0x18ec2e985bb0552 0xc743a581d5097a 0x118c0b182530606) (w 0x287c352803706c2 0x3a40718a1d029a 0xb6c3818a230192 0x1d0c3db884d0aaa))) (q (q (w 0x288e38b86dd0e8a 0x83c3a6837d0d11 0x1fbc4958248944b 0x58c12982a90b96) (w 0xd7c51289630d4a 0x24ac0a683de9257 0x24ae38181a90aaa 0x1a2425881cd013d)) (q (w 0x89c12244b189f2 0xaa42e587ef144f 0x1b7a514c1a90aaa 0x10c47482c1124e) (w 0x13dc04e809f067a 0x28943a6868906ba 0x21045148209041e 0x53a474c2d105ba))))) (q (q (q (q (w 0x1f6c36f80c7022e 0x3fc1dd80b3047e 0x14dc35280e3129a 0xb74381824d04a6) (w 0x1d0c51188931256 0x1b7a493c84d0f6e 0x25340a780b9022e 0x1a94360807f01c6)) (q (w 0x5940b1815d0d12 0x2894258874c9457 0x21045148209041e 0x1d3a258c2d111d2) (w 0x28ac2588255124e 0x1fac381892b05ba 0x224c3a187b7109a 0x58c35244b19446))) (q (q (w 0x23a60ea82009083 0x249e24b84f90eb5 0x24ae13f8159054d 0x1a9c511c0bd01fd) (w 0x289c382824d04a6 0x15d42e5892b0d86 0x155410285ab0f2e 0x19c3db80e70e0a)) (q (w 0x213403f868b041e 0x1d5a2d5c4b1087a 0x21342d581a913b6 0x1edc258843d0e0a) (w 0x53c05c83da8b57 0x16ae3db80e70b56 0xdf450680450dc5 0x83c3ad868b144b)))) (q (q (q (w 0x11416e86e29457 0xef407f4a2d86be 0x94c3538a2f929a 0x1b0c0ac8a29049a) (w 0xb044f786e3022e 0x1fac512868b06de 0x28b43df8a2b0e0a 0x10f42d587db029e)) (q (w 0x1d6c3db884d0962 0x1d5a512c4b1087a 0x1b8c4658a2505b6 0x10f43db884d13de) (w 0x28a2465c5ab0962 0x2896129820f02be 0xdf41ae80430389 0x224c3ad8a250d16))) (q (q (w 0x1b8c3ed884d05b6 0x38c35385ab01d2 0x10f438287b71196 0xdf43454a298962) (w 0x83c516c75b1457 0x1d6c0af8a2a9463 0x12f431d85d30552 0x6a43ab8a1f08c6)) (q (w 0x1d640ea8a311152 0xd7c1b08303063a 0x1b8c35382531452 0x232c06480e901c6) (w 0x10f438285ab0fb6 0x155442687b70962 0x1b8c04186088963 0xc6420c8121023e)))))) (q (q (q (q (q (w 0x1826090879a8b57 0x12c416f83550832 0x38406e86e28c77 0x106418d8357029e) (w 0x18ec505479b8962 0x12c40d487570b56 0x1d622d5c7050342 0x4d231dc1d5126e)) (q (w 0x89c13887db84f2 0x118c25e48cb8166 0xd643ac84951417 0x232c20e83030632) (w 0x18cc2e5892b0d86 0x80c2d487970b7e 0x1a2c3f0820f0c76 0x1554033807f0106))) (q (q (w 0x1d5c0d083490962 0x21aa31dc7050352 0x203c37148cb844e 0xd7c1ae82df0636) (w 0x1d5c258863b029e 0x18ee2d587050352 0x1824514c0831061 0x6a43ab85ab0c76)) (q (w 0x249a2d5c7050962 0x1e9410084870412 0x75413a85c30fba 0xd7c18c82c30eb2) (w 0x9fc08385ab1212 0x20c43ab81190d86 0x18ee25886090106 0x28b242ac55510a9)))) (q (q (q (w 0x18ec518885502b2 0x41c08c86c304fe 0x14e231dc7050962 0x1e6c353485585fa) (w 0x1e6e31d870504a6 0x81412480670de5 0x312379c7970fde 0x8fc0a786e301c2)) (q (w 0xc6c1ab80b3077a 0x105c20c81350a9a 0x9e413f875f0d86 0x1bcc2e582a308d6) (w 0x12c42aa8a310f36 0xd5e31d85ab0e0a 0x20c0188217013d 0x314003806509ce))) (q (q (w 0x8fc0fc86e30582 0xc6418d80b3077a 0x4d409b854d0a9e 0x1b0c3eb84170832) (w 0x11ac13c827f0ebe 0x1d5425885550546 0x1b8a032c3570c76 0xd7407080dd0636)) (q (w 0x1b0a0fcc4b1029e 0x1a2c3f0892b1446 0x7e403f8083029a 0x19412682530d4e) (w 0x18ec38283490aaa 0x7e4353406586ae 0x1bcc102825300ce 0x1c1403285cb0f2e))))) (q (q (q (q (w 0x1961ab863b0b56 0x7341af81f905f5 0x1a2c27c807f013e 0x194104820f0eb6) (w 0x1b8a032c63b06ae 0x1f9403d80771022 0x118c43d41f9829a 0xbee20e84cb0722)) (q (w 0xbec02489790109 0x80c0e781d50eb2 0x172c3ab87970ce2 0x94c0af82a91092) (w 0x19c42c87e50aaa 0x7e4345820f029a 0x107643e885c86af 0x1a9c3f2802301c9))) (q (q (w 0xd5e258806506ae 0x2142d5c0490831 0x19425881f906ae 0xa04269885c83f3) (w 0xbec0e782710eb6 0x11943ac831f0986 0x14142318a1f112e 0x91c2d985bf10a6)) (q (w 0x3241c883d7044e 0x94c07480e7110a 0x21643f280e30d4e 0x12c40fc814f082e) (w 0xf6c3f241f980ca 0x1d5c170849485f7 0x20221abc1a10352 0xd5c122824d0a6e)))) (q (q (q (w 0x141428184630a0e 0x9cc2e08575106a 0x9fc17d8391044e 0x46450d81490d86) (w 0x12c442c81f9020e 0x130a032c0650fca 0x15ca0fcc4cb061a 0xf7a17dc1d504fe)) (q (w 0x110421f871f0046 0x16ac36b430d80ca 0x10fc38f84b1074e 0xc3403284410296) (w 0x10fc220871f07b6 0x83c468414b80ca 0x52e0a6814a861b 0x170635180e70d35))) (q (q (w 0x172431dc2db0929 0x62400781851092 0x1fc04080670fc6 0xb4401946f38106) (w 0x1bcc12683df0206 0x1fc007806502ca 0x20404187e3031a 0x52c04180810daa)) (q (w 0x20c040869b029a 0xd644fd40338296 0xd6c17f80fc86b3 0x1cec17d86be8f37) (w 0xb043cd8319140e 0x1a1c10787370aaa 0xd643eb83a50166 0x1a1c0b284170d46))))))) (q (q (q (q (q (q (w 0x12c4019811f036a 0x2040338065087e 0xce0a6814b00fe 0x14140ea81d30d71) (w 0x1e5c33882270406 0xaa41c881a70b96 0x218420b87df1092 0x1a1c3808161041e)) (q (w 0x47c0da86d90e2a 0x10fc25885550142 0x52c03f806700ca 0x6d601980ed029a) (w 0x20436a82530de5 0x6d400781610106 0x20403f80830066 0x31a019c0650296))) (q (q (w 0x1a6c4a680ff0742 0x21e20a5c24d04a6 0x17a40c8814b02ba 0x21e442c414b8daa) (w 0xf7c00e8102836b 0x6d412682530d42 0x104442c86bd02ba 0x41c03284410296)) (q (w 0x12c40a781210232 0x8fc063414b8066 0x218407f8537077e 0x53c08c824d0ffe) (w 0x19421f87010962 0x1c0435f815d10f2 0x53c08381190296 0xcc032843f0962)))) (q (q (q (w 0x12543188a0a8297 0x6a415287390b96 0x15540ea8a1904fe 0xc6439d830302ae) (w 0x10fc3f284b106c2 0x21820dac03300ca 0x22a211fc065087e 0xdd439c889d0352)) (q (w 0x232a17dc37711be 0x105c1de813504f2 0x1cec0ea82fb0582 0xd843eb831902c6) (w 0x6d435f811906be 0x9401386a3047e 0x32401984b101c2 0x19421f87370fca))) (q (q (w 0xc6c0908418836b 0x1f2c0da8700847f 0x10fc25887e5047e 0x220a0dac14b00ca) (w 0x94c0ea824908ca 0x172430886d50352 0xd8424a83030632 0xbee11f81850312)) (q (w 0xbec1eb8149082d 0x10fc07185c10192 0x4da17dc0e9047e 0x9e4342835980ae) (w 0x2854435830d0d7a 0x21643508163044e 0x3a417d86d71436 0x52c06481b501c6))))) (q (q (q (q (w 0xcc03284410962 0x47c407814e80cb 0xce258803300ca 0x2142032c2db143d) (w 0xca0a5c1ab034a 0x20dc28141a5827e 0xbee1138502836b 0x8021bbc1430065)) (q (w 0x10f434444118b5e 0x10f435244b18d16 0x27143b146318d4e 0x1c0a379c47708f2) (w 0x1d3239bc705087a 0x8023cdc75b087a 0x15343f645a78b4e 0x18c23e5c2790502))) (q (q (w 0x83c12984b102da 0x5442aa82a7054a 0x10f43a744b18066 0x14cc5138255100e) (w 0x1fbc3118487092e 0xeec3e584b10b96 0x125c32f44b18352 0x13dc27881d50412)) (q (w 0xd74188833d112a 0xb4425882c10f82 0x6a41ed83df0586 0x1fac4f78a211126) (w 0x2142188c79b0e6e 0xc42258c2b108de 0x1b9a188c0330286 0x1f5c1ed83a1113e)))) (q (q (q (w 0x27bc1ed83a7101a 0x6960d2831106ee 0xc4639284410ea9 0x216a311c2f907bd) (w 0x912318c24d0a72 0x216232fc5cb0fde 0x123c44b46318c62 0x14140d081a908c6)) (q (w 0x4fc20c884c8e6f 0x9123cdc1a50066 0x172c3f786710e6e 0x5442aa86310552) (w 0x18c642c82270066 0x140c4d682790839 0x16fc42985cb04e2 0x75410085a90f2e))) (q (q (w 0x221423388c906ae 0x188c1608317062a 0xe440a885550c62 0xc441ed82270742) (w 0xd5e42c884d0066 0x107612281fb04e1 0xa942e587ef0f46 0x1b0c2d4c25304fe)) (q (w 0x1a2c0b681690d4e 0x15541138357041e 0xd5e019885902a2 0x5a435085a90d79) (w 0x544107868502da 0xb0418b86d68b53 0x225c24a895905c2 0xc4442681a10352)))))) (q (q (q (q (q (w 0x93429b885a8623 0x118c2838311048a 0x1fbc33885050a06 0x1a840b386bc8623) (w 0xaa4153825304fe 0x89c2d483110b96 0x1e6c1ab84410e56 0xe4442c81510aaa)) (q (w 0x213401983db0742 0x6944268811034a 0x8d413441a586ee 0x1252188c537119e) (w 0x26b2010c0210046 0x5140d24357841e 0x2407541458066 0x21b420c41a58006))) (q (q (w 0x21a21bbc1450f6e 0x10fc3ad45a9844e 0x1d5a318c1450e7a 0x207427947378352) (w 0x119426682090ffa 0x12f425d82a7054a 0x170c3d186370b96 0x1e5e113815104e2)) (q (w 0x221c27080b31239 0x5a42a684170a9e 0xa0413f87410d7e 0x22223cbc79704f2) (w 0x7543cb42d585aa 0xc0c187831b0e76 0x1554380841906ee 0xcc09f87e50c62)))) (q (q (q (w 0x13da3cbc1450f6e 0xa9c26682091462 0x1e8c31b85cb0976 0x5442aa82710b86) (w 0x1f9431884190606 0x4fc1bb875903aa 0x51411387b70066 0x5163cb843f0e0a)) (q (w 0xc321bbc921082d 0x5a4353868b01a6 0x51413f86c302ce 0x1e5c21f8705044e) (w 0x123a019c03302a2 0xd8c4764145893e 0x8741418270861b 0x37407086de843b))) (q (q (w 0xcc1bc88c68507 0x170e019845f0fb2 0x2852318c45b0065 0x1fa40698797844e) (w 0x110c0b586c102a2 0x170c019816f118a 0x1e6e232874a8b87 0x1402173c2f905cd)) (q (w 0x12a427847b788ca 0x131419e84ca8f83 0x1cde39b87048f97 0xa043efc88f0b41) (w 0x13e41a084e88fc7 0x25d417144e989e6 0x146e2a7851a8fcb 0x1b423f4c3690e55))))) (q (q (q (q (w 0xeb23f5c423084a 0x1fb61ef82e50572 0x1ff636783fb0d2d 0x201e3a783fb0d49) (w 0xd32404c4d309e5 0xc241a7480d8612 0x1b0421a87509093 0x119438547eb8fd6)) (q (w 0xc2c1828398909b 0x1fae3f5882a8617 0xb0232fc65f0545 0x10621c0c381070e) (w 0x152a08ec31f023a 0xaf41c64387851e 0x134c4a488769057 0x216e24f84f290b3))) (q (q (w 0xd3a42ec4e10a9d 0x111418487b30be2 0x21a641a850490c3 0x1532435c4ab13ad) (w 0x152a436c515046a 0x21b429b487d89a6 0xe2416048838a2a 0x22264df8482910b)) (q (w 0xeb44aa800505c9 0x224e0ea84b8911f 0xa5a331c3ef0cc5 0x171214ac2950332) (w 0x94c37742978ac6 0x12ca2e2c1630ac6 0xfbc353489585fa 0xfac3ae43ef87d2)))) (q (q (q (w 0x1a8a1f7c3ef0d66 0x141244bc73307f6 0xe3a1e4c4830792 0x1cfa44fc2b9057a) (w 0x243244bc3ef112e 0xeb2454c3d905f2 0x12ac27448c58776 0x11f423c853289d3)) (q (w 0x23260e784c6918f 0xb02468c0bf0209 0x52409845198a32 0x2fc46880fd046a) (w 0x37407086d491a3 0x170e1e185c291db 0x1f0248ec55d1359 0x156441f47c186ea))) (q (q (w 0x249e22189e09243 0x26a2321c4450c85 0x156414349498576 0x60e0c184b0850f) (w 0x1eaa258c56312a5 0x111433c47ab857e 0x1e5e0aa87968cf3 0x2342274c19309d1)) (q (w 0x156446948d182ce 0x21162ae884491a7 0x23c20a5c17d0295 0x10f415948f18ac2) (w 0x24b621f892c8567 0xd5a221c44313c9 0x111446c43578aba 0x254e2ae898091b3))))))))) (q (q (q (q (q (q (q (q (w 0x18523f1c55d0fc5 0x9fc33746158ac6 0xda403783509303 0x211221fc43f0592) (w 0xcec19149a98516 0x11e423d84f2935b 0x123c4ba84b2937f 0x130c02781d88967)) (q (w 0x20c16a4975898a 0x13143e584ea85ab 0x2c00685f893af 0x12524f0c76f000e) (w 0xc742b347e58fca 0xc2425e45678006 0x282e1dd83da93cb 0x13fa180c3010069))) (q (q (w 0x146c4e14a15872e 0x14243b9451b89c2 0x340c449c38ede 0x286623b80070016) (w 0x147a50dc00d0309 0x14243c24a2b8776 0x15643338920945b 0xf0c07485c08ccf)) (q (w 0x2c006869a9463 0x28ce35580070d56 0x9da470c8e10a99 0x104c0838391036a) (w 0x1c30841b58832 0x28d63b3800d0016 0x28de0068007030d 0x3400580070dad)))) (q (q (q (w 0x6a437f4a398e4a 0x192c2804a3b8e4e 0x192e11384651126 0x21fa51ec49f1331) (w 0x754386487f83aa 0x29062af879e947f 0x17a437184250dbd 0x3400386e29487)) (q (w 0x157c3d04a458016 0x1c3442486fe948f 0x1d563aa8a449093 0x2c00680070b91) (w 0x6a45134a458ec6 0x133418184ba9493 0x104620885a09497 0x293638881a90ef1))) (q (q (w 0x77a527c37d09f1 0x77e10282010076 0x294528c2250495 0xa5c28a882094a7) (w 0x20062ba880094ab 0x14b429582f30935 0x296611387e294af 0x1d0217dc39705f5)) (q (w 0x5bc22d4a5b8a9a 0xcd62ae833494bb 0x1e0a52fc1c30435 0x9543774a618ac2) (w 0x298e16483508ddf 0x150a532c16f08bd 0xa940c5852503ce 0x10c422585df050e))))) (q (q (q (q (w 0x23f42e98805107e 0x14961fb83f10b42 0x178241fc42f0bbd 0x23ea217c431085e) (w 0x10c441f48fb87ee 0x80c00a81ac907f 0x6b62b585a50402 0x27ea03ec07d1061)) (q (w 0x843f245a58632 0x20c618d89ec8043 0x17d2533c3191211 0x127c29a45f58ce2) (w 0x133e2cd84ce94d3 0x16822cdc2650a6d 0x135c36d49319262 0x29ae1cf85048db7))) (q (q (w 0x135626a8315098d 0x116a40ec81d0a71 0x225c5234a6d82a2 0x29be39980330e7e) (w 0x27aa538c4a31011 0xecc28849eb884a 0x29ce0ba845a8767 0x1c02230c38b08c1)) (q (w 0x141c4c24a75844e 0x29de0888900930b 0x1e7a53cc2270f99 0x14944694a7b884a) (w 0xa0436c87350e2a 0x1d0419a855d0e66 0x75452c45258066 0x8342924a598e76)))) (q (q (q (w 0x1ffc0198741066a 0xc644b345258e7e 0x108c21a87310d7e 0x29fe1b3849c94fb) (w 0x267a540c29f1491 0x26e24cfc5a10ba6 0xd7c27889b98586 0x1a1c03f873d06fa)) (q (w 0x1334283899f02ca 0xa0453e85470a8a 0x19d431387990cca 0xbb424e499f8aba) (w 0x27fa176c4850912 0x7f42b284cb059a 0x1f8c52981cf03a6 0xbb42318227102a))) (q (q (w 0x93c45185710c5e 0x254c152820d0416 0x1ecc2f881a90502 0x16842bd85bb0ba6) (w 0x12762ae86750c4e 0x16ec1128a530f99 0x1cc42849ff8b42 0x94412781d303a2)) (q (w 0x16bc19a8201040a 0xa040d489ff0b42 0x1c7c24e8a810aba 0x1b6439a8715133e) (w 0x16842dd81a90a42 0x293a24ec55d0e72 0x5c38f8487092e 0x1cf4343856500e6)))))) (q (q (q (q (q (w 0x82410788a30072 0x80410e8275040e 0x27fc24e873b03aa 0x19d42d7857b0c4e) (w 0x1c5439c81a90b42 0xa042ae86d90e6a 0xa94126881c802f 0x15742d085d30502)) (q (w 0x11fc40e40398e82 0x1b6a19ac335049a 0x207442d826704ca 0x1a8c19a82090e7a) (w 0x5c23f803902c6 0x14943a08a590e82 0x5e38080330e66 0xa042ae82270cbd))) (q (q (w 0x5c423040398352 0x83c39e8687066b 0x172c3d18648893b 0x14960ea828108d6) (w 0x1b6e1298a5d0d45 0xe624e87410072 0x14cc2318507141d 0x2076380849f133a)) (q (w 0x1e8c14086490e01 0x1402324c46b0b96 0x18840c5819f0a1e 0x68c052856f0ada) (w 0x89c5138857034e 0x19240e981d1102a 0x172c3f787a30ce2 0x1b6439a871508d6)))) (q (q (q (w 0x1b6c25a82810e02 0x1d04380849d0072 0x127436d85248073 0x1c0400b80390e76) (w 0x204c12240178e82 0x95c0d182448073 0x14960ea873a84af 0x2922324c1d50fbd)) (q (w 0x1cf23efc5a10b76 0x121c10484971012 0x15b4009801b040a 0x1cec0e981d10316) (w 0x89c32482710496 0x189c5248251049e 0x27fc2df85af0b76 0x1c5447e85a10cea))) (q (q (w 0x158c01986d90e6a 0x5c38081a90e66 0x289c2dd85a09027 0x1ccc2b180330e02) (w 0x267e0fd82a290a3 0x16842df85d304e2 0x1c04428822711fa 0x1ffc39985630066)) (q (w 0x27fe26f82c090a3 0x1412524c51310bd 0x67c1d9c5010766 0x15ac2b885d50cae) (w 0x2966128824f14a7 0x74452c899f0489 0x214c2e985bb04e2 0x192447e85a10b7e))))) (q (q (q (q (w 0x1c0436c8735044e 0x158c01980170a7a 0x204c42885210e66 0x1f7e2b187de9027) (w 0xe7c2b681d314ed 0x1404282850b0152 0xe7e2ee88fd10a6 0xfc53789f30975)) (q (w 0x36c2b680ed02c6 0x67c0ea8901014a 0x162c2ea8641073e 0x69c0c5856b0ae2) (w 0x18cc2dd8a2704ae 0x89c47e85a1120a 0x1b6439a87150fbe 0xcc00b853d0e02))) (q (q (w 0x9ec13e87330ac6 0x3b63ff873f1026 0x296a1cfc5b50f75 0x2a4285c5030a0e) (w 0x8140e980130ada 0x94414c818b0402 0x16ec1138a270496 0x23f42d088530b5e)) (q (w 0x1b6439a87150352 0x1ccc2b180330a7a 0x4e13d827d04f2 0x91414c88e914b1) (w 0x12ea054c22704fa 0x142a2c5c03f1116 0x24042c5856d015a 0x195c1d9819f03aa)))) (q (q (q (w 0x62c2b585710baa 0x16ec05481a70346 0x168431988530b5e 0x1c54009822711fa) (w 0xcc29e86d90e6a 0x9f413c87330ac6 0x204c076852104f6 0x1402009c0170e02)) (q (w 0x187c0c5819f0a1a 0x2b60e882008153 0xe2c076c4d309ed 0x824107873d0d0e) (w 0x197c01c85250a17 0x6a42b082270073 0x153c269873c8a4b 0x75424e82008b6b))) (q (q (w 0x16dc3ee85b50e76 0x149413c82270f76 0x15b405445258352 0x9c405281d303a2) (w 0x1e8c338824704e6 0x142c15185cb0fde 0x1b6439a87150e76 0xe40d181a70a4a)) (q (w 0x118434340398ac2 0x83c0a8873d0a17 0x1e8c2e582a3054a 0x29d401c81d504e2) (w 0x4c39f87ff0ac2 0x116a01cc701002e 0x16d439d461f82d6 0x1a1c1c586ea8b6b))))))) (q (q (q (q (q (q (w 0xe7e1cf820f0e7a 0x18cc052858b0ad9 0x1c5447e89051202 0x5ac3e4458b8db2) (w 0x197452b465f8fb2 0x6d418184bb0c6a 0x15342a78507099a 0x14942b0873d0cbe)) (q (w 0x1cfc0ea839f0346 0x15c4317858b0e02 0xe7c0d381a30316 0x1afc53a85b503aa) (w 0x9e413e827f04f6 0x1cd43ff85610072 0x4c00b87010db2 0x57c28540178e7e))) (q (q (w 0x187c35f403982a2 0x207439c439f84fe 0x1fbc3388a270352 0x1a8c01c82a10b96) (w 0x1c0424e873d14ba 0x4c38086db073e 0x12c20c4013802e 0x7cc26340178996)) (q (w 0x138c4d2403983d2 0x2212025c4f709f2 0x12e025839f8706 0x27224ec1d504e1) (w 0x8d42a544e380be 0xe24448450b8472 0x14964a884d08713 0x224c25e832f09a1)))) (q (q (q (w 0x16d612685388b17 0x197e2a4851312fd 0x116a314c3090c51 0x1bc101417982f2) (w 0x1b66107886e8d0f 0x293a36dc2c30925 0xccc2a346eb8946 0xcce12789f70bbe)) (q (w 0xf9c1f1836b0bc1 0x1c5610982a886d7 0x108c2a2473984a2 0xb0425685388fbf) (w 0x7dc0f7885a895b 0x1c2c24f870e8fff 0x1fa63f486909027 0x7962d881e50d39))) (q (q (w 0x166a40ec00b146d 0x6a43fd459b8a2a 0xf8c21987d28ff7 0x1bc2b9443387ce) (w 0x9543414573841e 0xa9c152820f0d26 0x1b3414587848fa7 0x221610c853890a3)) (q (w 0x1af2399c5630e65 0x14a2448c721021a 0x284a474c47508e2 0x127c29c495192c2) (w 0xdae2b8836a933f 0x1032271c21509c5 0x23f43cf860b0656 0x17c09b432b8842))))) (q (q (q (q (w 0x138e1be84e280bf 0x17a4d2c0610265 0x304099405f851e 0x2fc146813493e7) (w 0x28de10786829427 0x1baa52bc1d50efd 0x59433f46eb842e 0xfa42974a5982ba)) (q (w 0x1cb252dc56304aa 0x2782537c6ff04aa 0x14d253ac9f904aa 0x178a253c267094e) (w 0x14d60058007001a 0x29de11383970a09 0x26062b1815d1301 0x15b253ec66d0a89))) (q (q (w 0x12b2540c10f0222 0xe4420d44ad8f56 0x2a0e0ea877c8837 0x14d2542c1630d61) (w 0xc640fc45358ed6 0x2a262698974950f 0x248c4ab88310fa9 0x1bcc4e287a9112a)) (q (w 0x12ce259847f05b6 0x1bce00580071435 0x26ba3d4c7991095 0x15342a7851d09ca) (w 0x20c6505851c89cb 0xd2425c1870995 0xd604c809d05fe 0x28c204ec1cd0601)))) (q (q (q (w 0x111c53142ff81c6 0x2036222880c8603 0x23ea21ec43d13d5 0xaec4d944418882) (w 0x146e0cc851a8577 0x116a267c473099d 0x11cc292489582e6 0x213e0c0884e8a4b)) (q (w 0x1102025c19b0095 0x156c3ef44418abe 0x1b662b086d88ab7 0x12a377c5610ddd) (w 0xa3c42e404b842a 0xcce2ae83328fbf 0x2632415c2b91055 0x217620b83ab057a))) (q (q (w 0x1b2a0f6c1ed1039 0x13f425e48fb821a 0x1b24086874889fb 0x1d7c1f48740931b) (w 0x28840e084b2935f 0x1d6a0e0c9c50c76 0x12ce3c1873d07d2 0x15424d9c18713ad)) (q (w 0x169c1534551899a 0x2f40b980fa8b4f 0x4d4146800c938b 0x275e05e802f00be) (w 0x20ca4f5c1730261 0x13c02346618cc2 0x13e3f683da808f 0x146a38ac2610e29)))))) (q (q (q (q (q (w 0x1fb6544887103d6 0x2642456c2631159 0x2a224c8c7990b96 0xd6a505c87103d6) (w 0x8d41484a1b90be 0x5940b1867c9463 0x17a60ae85e894c7 0x153a545c2210295)) (q (w 0x25fc16088ab1222 0xb7c23448ab8066 0xc18c886703f2 0x233418a84dc951b) (w 0x1d24222872689bb 0x1d34222872a951f 0x2a4e22286889523 0xca54ac3170831))) (q (q (w 0x22bc2094a9788b2 0xcc22c87e70742 0x6640fb84e4915f 0x238c1d0894b09ce) (w 0x1dac3f344e59312 0x26261d0890c89cf 0x276254cc3bd01f9 0x111c39649d9823e)) (q (w 0x11ec278473f8e7e 0x48454a4a9b88f2 0xb9617c82e4952b 0x2a763a884450e5d) (w 0x18ea54fc9891179 0xb6c4ed8a110312 0x1a1231dc35f0092 0x111436049db9526)))) (q (q (q (w 0xc7c2094a118d7a 0x15542be431f91c6 0x155442185428afb 0x238e47f88e29087) (w 0x2052272c4e50065 0x23240da4837906e 0x6d6019833b1222 0xb043288a090f7d)) (q (w 0x142411381b50c8e 0x139645e84e4836b 0x1fc2464c13f0831 0x5ac0a88a2d10a2) (w 0x21e436448ff8066 0x2826019816b02a2 0x19f2549c1a90f75 0x5543f84aa182b2))) (q (q (w 0x1dcc4e186c70516 0x1ca4222874a8fe3 0x299653281e4888b 0x2a8e1ed813d082d) (w 0x19fa552c4470e5d 0x53a33fc15502be 0x7944724aa78102 0x2aa6019815102de)) (q (w 0x26ca550caa10d2d 0x170c00949b3831e 0xb5c0a183de9557 0x276c51288c0955b) (w 0x9d2512c03302e2 0x9fc0ea85731122 0x214451685448ae7 0x6244d948918f0a))))) (q (q (q (q (w 0x25ce09089729367 0x1af2552caa50e81 0x1bfa35ec6bf088e 0x1a8a35fc701088e) (w 0x19a2223c6a1088e 0xb0c4aa42dd85ba 0x4c06987968cd3 0x1af422387018d7e)) (q (w 0x123c0de84e892ab 0x15ca247ca3d093e 0x284436c85cb0f46 0x116c4ed815102d6) (w 0x2a5c01985550716 0x111454888bb1182 0x22ee52e80328ae7 0x172c2fd867114d5))) (q (q (w 0xa9438b86dd0ade 0x32c067810d0212 0x89c3cb887904fe 0x14e22fdc5c30aaa) (w 0x244c24f851704d2 0x11942fd4a6b922e 0x119c5358a8f0bf7 0x2a5c54888bd0762)) (q (w 0x28440a88747088a 0x230c22d825302d6 0x230401985731176 0xc443398552888b) (w 0xcc54b88bd0a26 0x1ddc2fd86cc8ae7 0x11141bc870f0efa 0xcc0b58151152e)))) (q (q (q (w 0x1b240868a088bf7 0x1d1e019816b0e92 0x1a7434b810d10f1 0x7041d885fb0d4a) (w 0x794222837908ce 0x2a5c0b581511176 0x2a5c1bc84e70066 0xcc22d8033088a)) (q (w 0x119c03241c19556 0x17ee22282dd09cf 0xeec504c8b107b5 0xde41b985fb116a) (w 0x70401988c70fce 0x7065558a97088a 0x111645e83a111c5 0x17ee01981c1152e))) (q (q (w 0x22c06580cf00d5 0x6cc10981bb0fea 0x177c2f0862d0936 0xff41fa852b0872) (w 0x160c47f8a2d1122 0x173c2e888050cba 0x21443588aa90b9a 0x1bc438e87690d9a)) (q (w 0x17ec395870f0f06 0x5ac0a883630aaa 0x2a5c23f816f03ca 0x1114348406b8066) (w 0x70454b817100d6 0xe1454f406b8066 0x17d2045ca970066 0xfd44d485cb0872)))))))) (q (q (q (q (q (q (q (w 0x28b4554846507fa 0x1b34358877711fe 0x22c3c1871d0ed2 0xf0c0e083ff00d6) (w 0x5bc0f2816b02a2 0x11143be406b8066 0xcc0e08a9700d6 0x11944cc876280d7)) (q (w 0xad433885f70c1e 0x10dc21c85cb07fa 0x1aac4d48aa90fe2 0x1dbc3b389c30d8e) (w 0x65c23684790e36 0x5bc0f2846700d6 0xffc019815102d6 0x1ae31883c30382))) (q (q (w 0x22f431883a11545 0xcc03587730f0a 0xf62035c1c1152e 0xe84272408b85ee) (w 0xcc03587f711c6 0x702035c1c1152e 0xde43b5806b115e 0x1ae54b803300d6)) (q (w 0x26f41c78a6b0581 0x24341ed813d082a 0x22ec46388af152e 0x6ce019845b02e2) (w 0xcec0ddc8c908b5 0x6cc1d088c70582 0x7042338a970576 0xca0d9c03300d6)))) (q (q (q (w 0x12bc29c42b59162 0x64c0c782690c36 0x153c2a4823d0522 0x1efc49d8341152a) (w 0x15cc47183a7056a 0x22ec22d816b0366 0xcc03588c7115e 0xb02035c1c1152e)) (q (w 0x5bc4aa41b38ed6 0x1ac019845b02d6 0xde412a870e8383 0x16a415aca970066) (w 0x1ac39e83491036 0x7041bc870f0f06 0xf1220ac033152e 0x19ec15a8507044e))) (q (q (w 0x1cf43c1870f082a 0x7041bc836d00d6 0x232a0e0ca970066 0x1c3c358885101a6) (w 0x4c019816b02a2 0x18c215ac37900d6 0x94c140857d02a2 0x1afc2238aa501a6)) (q (w 0xca1e2c06b0026 0x18c41e28a97056a 0x5ac38086bc856b 0x1ac2238033078b) (w 0x24ea035c03308b6 0x2a5c1b6837906e6 0x1ac01981c10fee 0x5bc318406b856a))))) (q (q (q (q (w 0x16a2035c03300d6 0x2a94009873f04b2 0x6a40cf41c18d7e 0x15bc1c886210a0a) (w 0x4240be871707b6 0x191406480cb019e 0x89c2be8879144e 0x172c3f787a30ce2)) (q (w 0x94c14082a51422 0x230422d815102d6 0x155454e88c30fb2 0x96603584b50066) (w 0x2ab409f88cd0581 0x6d215ac3a100d6 0x2a5c55183a10722 0x22f4387878300d6))) (q (q (w 0x70412c8aa30742 0x6d60f28033152e 0xe8428188bd1459 0x172c20b86710722) (w 0x89c43c82a5020e 0x1e1c38986d104fe 0x15540a8816b036a 0x70412c8a970066)) (q (w 0x6d6019845b03ca 0x1f0c2f081090add 0xff419b80cb019e 0x210c2be86c707ea) (w 0x5440b58939108a 0x1c6c372846d0066 0x116c38482270502 0x6d43b787731386)))) (q (q (q (w 0x191a0dac03303ca 0x1f0c33881070dee 0x5ac15286970b96 0x794140845b02a2) (w 0x89c35980330aaa 0x9640da86b50d3a 0xa541d088aa836b 0xaec0b58aa3056a)) (q (w 0x7060198a9708b6 0xcc0e083c508b5 0x6d446381c1088e 0x75c41741b584b2) (w 0x11a40fc84cb0986 0x50c1ef82db06aa 0xcc54b837900d6 0x18c42e18013036a))) (q (q (w 0x75e0d487468383 0x26cc04182df10cd 0x24a4234823f13f6 0xdb403581c10632) (w 0x2a5c01981b506f2 0x169a0dac03314ba 0x8dc06341c1839e 0x1ae2063c0fd0206)) (q (w 0x4240be82378562 0x289c28280cb019e 0x19c43cb822710f2 0x20cc1c885cb0fde) (w 0x94c0a18a2507b6 0x5ac0b88a1113b6 0xcc25a855502a2 0x230c46087d900d6)))))) (q (q (q (q (q (w 0x229a065c8bb0c62 0x50c55184190742 0x6d43fb8631027e 0x187c01940cf8066) (w 0x42406789548213 0x32e0198a5d0196 0xcc06583790e1d 0x9e40e040cf952e)) (q (w 0x153426581e503ae 0xeec23487ab019e 0x54445083db1442 0x116c3f3889d1162) (w 0x6d42aa87f71176 0x32c1bd837900d6 0x170c0098a970066 0x33c18c81ba819f))) (q (q (w 0xce019806b0196 0xf7a035c67f1541 0x1a12011c023003e 0x1a22065c72302ca) (w 0x59434740cf82ca 0x4fe0b186ae8213 0x1a2a084c1090eb1 0x57e53186a702be)) (q (w 0xcc0d485ad040d 0x6ee46388b4836b 0x1d3a0e0c5610e59 0xb6407241d78ac2) (w 0x4fe09f875881cb 0x37e05e80df01f9 0x71212cc15d0d81 0x794154429580ae)))) (q (q (q (w 0x15742b08786856b 0xcde2ae875085b3 0xdee34681a90d05 0xcc1a983090ef9) (w 0xfd62ae8784878b 0xff63bb81a90e1d 0x153a20ac03311ad 0x12ac278443789a6)) (q (w 0xf3e01983ce8873 0x114a222c03308ad 0xcc20644478066 0x102e019840a881b) (w 0x1152204c0330811 0xcc22844538066 0xf4e01983d288a3 0xf421eac03307a9))) (q (q (w 0xcc20743d18066 0xd3e019834e881f 0xd321a8c03306a1 0xcc1a9434d8066) (w 0x115601988d486a7 0x241222bc03311a5 0xcc3cc446d8066 0x126e019879c88f3)) (q (w 0x19d2272c0330b41 0xcc47e45558066 0x15f601987b28ae7 0x198a2abc0330aad) (w 0xcc48045838066 0x169e01986148b43 0x254a167c033059d 0xcc3d045a98066))))) (q (q (q (q (w 0x170e01987e28b5b 0x17122fac033136d 0xcc3cf45c58066 0x17ee01988488bef) (w 0x1f3230ac0330ccd 0xcc377462d8066 0x19160198a468c63 0x1922323c0331481)) (q (w 0xcc33746498066 0x199e0198a7a8cc7 0x1fea208c0330821 0xcc195466f8066) (w 0x19d601989308657 0x29e233fc0331301 0xcc3d446858066 0x198601986608d1f))) (q (q (w 0xf4a019c0331321 0x15743a046b98c0a 0x1afe2ae87128d7b 0x1dea360c55d0d69) (w 0x15743b946c78aba 0x1cbc03786948da3 0x157439746e58aba 0x1bde2ae87808ddf)) (q (w 0x245c4cf82391455 0x1c5e02b81328e03 0xfce1f983f90bc1 0xd421fcc23904d1) (w 0x24441c7471b8586 0x12a44e4473f8a9e 0x114a3a0c5390a6e 0x12ba3a3c3650842)))) (q (q (q (w 0x6c410047638c46 0x8062708a048363 0x23aa3b7c513122d 0x216a0f9c92503e6) (w 0x6c40d644d789ae 0x93c13d82a2835b 0x7440e9856d0316 0x81410181a3034e)) (q (w 0x26a0d8c5d30b5e 0x1dce07a80c1073e 0x4ca3cbc8050ae5 0x16823ccc057022e) (w 0x17f41e8479d83aa 0x1e861cb84088f3f 0xbea3d4c397081d 0x22641fa47b3906e))) (q (q (w 0x5bc36047c3852e 0xa5a360c29701a6 0x24fc1ea47cd88b2 0x16e42f78605069a) (w 0x1a0419b45b78b6e 0x116c1ea8391072e 0x1f662f68601052e 0x1af43ec86c10d7d)) (q (w 0x1bbc1a8829708b6 0x1afe3e683630f86 0x267c24985171369 0xb24363849f122e) (w 0x1bbc35e82d90586 0xfd43e688bd0f86 0x1afa35ec2970da2 0x1f0c0b786bd0dca))))))) (q (q (q (q (q (q (w 0x116c1fa87cd0716 0xe2c37246bd852e 0x1afe1fa829706f2 0x784055822d0295) (w 0x1e24242803d08e6 0x279425b84ff0a0a 0x18cc4298627081e 0x11942f585ed0c16)) (q (w 0x1afc1a744738612 0x1bbc1b1830908e6 0xe8419b83910d8e 0x24341dd8533092e) (w 0xfd445e83791292 0xb6435e82970da2 0xcdc48f86f6866f 0x24341d083bb0ce6))) (q (q (w 0xb6435e894908d2 0xfd445e837906fe 0xf6a19bc2970da2 0x1af419b87010286) (w 0xa5c22d83f505b2 0x1d5214bc29708b2 0x280c14b42d98ac6 0x14dc2558a5505b2)) (q (w 0xcde14b88170a72 0xb621fac8991041 0x11ce270853314aa 0x1af614b87c10952) (w 0xb0426f850b05b1 0xa5c44c81c30d7a 0x1afe1fa8337118e 0x14c435f82010a95)))) (q (q (q (w 0x1af416084df09e2 0x217c14b88990386 0xcde1fa8337118e 0x13e427b84a913fd) (w 0xfd4463885f066e 0x158c3ad4337852e 0x231c360c9e90d7f 0x153219bc33714c2)) (q (w 0x14dc07c83118622 0x1eac289845b1442 0x3e614b8a610d7e 0x8d416c84e10a91) (w 0x144c29b88cf1132 0xa5c19b80f907ea 0x1b1c2a682968d8f 0xcdc07c83f50a26))) (q (q (w 0x66c16c40f9852e 0x298219bc19d032e 0xafc49d43f587ea 0x158c3ab42bf8366) (w 0x1b461cb874c8d8f 0xcda372c4590d7d 0x1d62377ca9b06f2 0x24f414b46f78ac6)) (q (w 0x1bbc1ba836f0582 0xb04289867307ea 0xfd4377837506de 0x12a44874375852e) (w 0x13dc47584f909be 0x8d416c46ef81da 0x152a3e0c2970402 0x1f0e37784ef0a62))))) (q (q (q (q (w 0x1f043e1847309e1 0xdd4435829701f2 0x1c12239c89907ea 0x13bc29c47c18ac6) (w 0x220410082d889df 0x11643e1c2970a9e 0x11cc27784f10956 0x3e414b83750dde)) (q (w 0x9fc3d9437587ea 0x13be1ba86e488e7 0xfd4289816f0621 0xdb40d9829708b6) (w 0xdd435f84ef06e6 0x153411a85348623 0x14d21b6c297105a 0x238411a82d91132))) (q (q (w 0x144c2a688cf0a6e 0x21ac29c4373852e 0xb0425486bd06eb 0x226442f897d061e) (w 0xdcc3608373118e 0x3e41fa8311118e 0xc3e2b0877e81f3 0x1b3a188c56113c1)) (q (w 0xdce086816b0ac2 0xfd63a5849d11f5 0x127607c85630e45 0x1a2a277c5630ea5) (w 0x1af624e806f0ac6 0x282c13a81d50ded 0x9d635f829704f2 0x158435980d30e21)))) (q (q (q (w 0x1b961b9887e8d83 0x6740cb819b0621 0x1bbe2b087108623 0xf3a3e6c5610ef1) (w 0x3e439545ff8bfe 0x5de0bb845a8fb3 0x298429b88cf06d9 0x190c232890a86db)) (q (w 0x5c422d4643872e 0x1f9e52e86be8fc7 0xdb4387850708e5 0x1d3418183090efa) (w 0x1afc22d816b0d9a 0x154029839886db 0x16143058089081e 0x1bc1a785f30bd6))) (q (q (w 0x1da4378836d113a 0x1d340a8845906c6 0x1b3434882c50596 0x43435f845b02d6) (w 0x1afc22d816b0d9a 0x1afc22d81710e9a 0x2263f186be80a7 0x175a1b6c06f06a1)) (q (w 0x103c204810b0856 0x3441f683e511ba 0x1b441ea83cf019a 0x17ac2f6860b0c02) (w 0x1a440b586cd06da 0x1c7437880530112 0x116c22c83630ed2 0x1f9c358874d0d7e)))))) (q (q (q (q (q (w 0x43440a870e80a7 0x1b342f9857b04fe 0xd8c22d816b06da 0x1a443a686bf08b2) (w 0x1cf4044889f0cd2 0x1afc22c80f900a6 0x116c0b7826880a7 0xa5c53086bf10da)) (q (w 0x2a5430d85e28113 0x12bc19d89fb12fa 0x22429c8855071e 0xe040298a6101f2) (w 0x22635f84590ed6 0xe3c48882910a9d 0x3e40ba826710aa 0x65435f845b08b2))) (q (q (w 0x33653082970326 0x4f414887bf0e7d 0x116c22c80f90832 0x229a068c2970d7e) (w 0x64c0ca80d11162 0x1afc22c876b0702 0x1afc029845b02d6 0x6a412440d18112)) (q (w 0x34c3bb82c90b6e 0x9340df870f0926 0x6cc17b82fd10aa 0x34439e897d0676) (w 0xe0404480cd0d62 0x11641b1876b14c2 0x14da029c0530d7e 0x144c2a688e11462)))) (q (q (q (w 0x3e414b805311ce 0x53a029c6bf14c2 0x6a42bb4089810a 0x1bdc363825308ca) (w 0x3362b186a70f82 0x9e40ea84370ded 0x16cc2df881504ee 0x1f04129822710ae)) (q (w 0xf6c0648a090d4e 0xe4414b8013129a 0x3462b18053072e 0x42e48b88a90a65) (w 0x4f6410837308b5 0xa5c28988c712fd 0x257c4ab80cc82eb 0x3241ec82c3052e))) (q (q (w 0x3e4085817507b6 0x1ffc1cf8218819b 0x2434492899f10b6 0x231c4a6854f019a) (w 0xa5c07c810b0a26 0x5d406689fe82eb 0x42c4a688c70a26 0xe5c068813d0026)) (q (w 0xe4402980f9052e 0x1a0422d40cd87fe 0x1522068c82103ae 0x116428981b38ce6) (w 0x34414b88c712fe 0x99e0298391019a 0x8040f7804b12a1 0x22042a785130522))))) (q (q (q (q (w 0x259407c82970a92 0x3e420984170232 0x142c29d4277852e 0x1f3a17ec29714aa) (w 0x334068826704ee 0x14a066c0530722 0x2232133c82104ee 0x14cc363850708ca)) (q (w 0x133415c83ab12b2 0xc0c41084670dee 0x134c26f83250012 0xb0213bc0f9052e) (w 0x137c19b82771376 0x14ea13bc2971042 0xb04289854d1462 0xa5c4b383371042))) (q (q (w 0xdce299882086db 0x2564363864b0f81 0xae41b98507131e 0x3e4233827706da) (w 0x1bdc26f84e1099a 0xf2213bc29709a6 0x1f0439982c9044e 0xb0436383a108ca)) (q (w 0x9dc24b84a9093e 0x14c26f84d30dee 0xa5c19b8821019a 0xfc545426784ce) (w 0x9c424284bd0156 0x15ec3d2863704ea 0x75415586510c9a 0x11940ee888909fe)))) (q (w 0x141c37b82d904f2 0x266c4b588810a9e 0x127c4e884690d8e 0x208424b84a90956) (w 0xfe14b84ef066e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1753174),(11,1058470171944501387),(16,8523413693231168536719),(17,14429577351),(25,9334629028575696060448),(26,435805674616520401644369838214),(28,129206173704365),(31,72846488544446071861944402),(34,114363102093451),(35,114363102224523),(37,1121528812594897041),(39,69521278376644494559953030),(41,16107184207),(47,9334831712004035788945),(50,1040455773166624902),(53,85772108693537),(62,1040445877024596103),(68,62265583361893805205831814),(69,118211594559689),(78,128103306305670),(84,67133518578305132504567109716080394274),(86,166029477388326),(88,846764701413171340),(99,64078972100324597892792456),(101,1008919575892967457),(102,8657723471),(103,981863890114265121),(104,136353535762522),(111,7932820613957418115208),(114,118210990121095),(118,1139543212648169648),(124,1695873),(132,1053965467771551777),(133,9187577559522016379086),(142,129207314391179),(148,212523165492200682788326650029407069528578917757329434),(149,86322065752118),(158,136348099633179),(159,1053965468308422689),(162,1121528813870399654),(165,255045873673483131460744527882),(175,123155504037921),(186,75264524664623567386329217),(187,15100780689),(188,15100747921),(189,80273610948643),(193,29922832695026112912244742),(194,91819019944070),(195,94018043199622),(196,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194620672491619),(210,117657945956491),(214,50180425894265383714990096123265630242),(215,11275657350),(216,8782600301256811059227363077406734),(217,1139547611298930897),(218,576517380843585550),(220,931039717589282765552942252104),(221,1121530463741853896),(224,136353267327054),(226,62871485144761566481203340),(235,136354072633434),(236,11544125578),(237,15704883371),(239,411077715929231053555777610326019267510278),(242,16644243513),(246,1067478468093370536),(249,1121528813870252205),(252,129207784521866),(256,1139543210836074669),(268,101716705247376),(270,1414199006162493482),(280,1116975727226069046),(283,32040297801453765893636102),(287,14698537099),(299,1396182408629731369),(300,981870487184031777),(307,1067476271687016527),(321,981868841540862042),(323,1441220608355901472),(330,515043206305909274460646654091),(331,2064513),(345,1427391989379158926764499569762725529062228000),(346,11807033183453174956064),(349,138555176919241),(351,9335174029561348849864),(359,846849518089030855946956030024),(361,69823878784447326914666650),(362,132505044328583),(364,1008905284121591937),(366,14430101639),(370,1049465170840576134),(371,1049465171377447046),(374,108816532174561988472799270),(381,1666395639909113911),(382,9187541525777798832257),(383,118207634554904),(384,12322888959833724805134),(389,2028466291749516073564784185065478),(390,132502963167313),(391,136355146375274),(392,16644874369),(399,986403780941152395),(405,4722803382066446860314),(409,34712057819312087065533747433496539737798016901154),(410,16175079569),(411,15369764993),(412,124523344331401877609070604),(422,1504246261309063238),(423,1504246261309063182),(424,1504246261309030414),(425,1504245711217672206),(427,175930249314321),(428,6936696433977169420427),(437,136129065463174158265326177157794008154129),(442,1121528813937361065),(443,1139531116543705242),(445,126453501190160),(451,1139544861982433437),(452,1085497268072161425),(460,2028466291749516060052333485178886),(463,1085492868750647441),(473,112443752373287389384572978),(475,579421832554398342737652990090),(482,100954161428869262558674958),(485,1117021357562339383),(487,1540279456911474758),(488,1540279456911474710),(489,1540279456911376406),(490,1540278906820018198),(503,1117015863091470423),(505,123314123386405014953541657),(506,777497074875149304400747839515),(508,134702590918808),(510,16108011559),(516,1558296054712647754),(517,1558296054712647706),(518,1558296054712582170),(519,1558295504352788506),(520,70371965747238),(522,576511335945879578),(525,120410080493651),(526,94912114091320857795641393),(535,123315045737123898500644930),(537,136129065544308750253478729796626371854365),(539,139104396075196),(540,1121528814205796521),(541,2515266406971510306941989988876316),(542,1558298803491717149),(543,12322888965331752706065),(544,12987052816778052313120),(545,1540281106246066246),(546,12987084341976047943712),(547,12987084341976316444704),(552,12987084341976316444752),(553,12987084341976316379168),(554,576514084792107040),(555,68727597629496),(558,123708950970513),(560,132506251952273),(563,1917155),(564,1884387),(565,175930249510960),(566,576491542320398358),(572,3383424),(583,9298280541963685781730),(589,576527280542253112),(590,15033442382),(595,1121530463137374361),(598,626472924366146538417979588777),(600,1441205211099496473),(601,1117024664017354841),(612,1062978720112394410),(615,32947139636544433371283490),(616,1639378441399271468),(618,1085496717511073962),(619,9187564045425672847533),(622,129207784661197),(625,72845418363038630533013646),(626,3539072),(627,1053969320827805830),(628,9298280541963685331113),(629,1135039063399170220),(634,1085497266528452713),(637,114852675792873177769017395),(638,13355924640160543039530),(648,13724936103172250435636),(652,9335156008563756302517),(653,1139547061341356205),(654,136355885252788),(655,138554908508340),(658,37480722140563735033741346),(666,131953476337832),(680,139104597016685),(682,3440768),(683,3473536),(685,14020088509750865256508),(690,14351864145614343323654),(691,8671005660219421343883),(692,14499438098204019736582),(693,14315123789751604543522),(694,14942159955973048975366),(695,15089733908562725388294),(696,15089887040847405711394),(697,3408000),(698,3449143),(700,2842939),(701,3547451),(702,3506304),(705,38690090862199362336251929),(708,3186967),(709,110025605586145804856688682),(710,3547417),(711,3186971),(713,3318043),(715,3514653),(716,14499591230488700059682),(717,139104932503705),(718,14794739135668052885538),(719,14499591248083033849922),(720,70372099964954),(721,229255959691314),(722,129207314800787),(723,75264524642054434038972448),(724,8389001248),(725,120406859178123),(726,576514084523606048),(727,3547439),(728,136349642858551),(730,16712007737),(733,3547447),(734,176475643240474),(735,3416379),(736,5608490317826732245016),(737,8389017642),(738,53330005327897),(739,14020592919508079575100),(740,1035908187906162790),(745,3547457),(746,3187043),(748,3187015),(749,14647165200672710262850),(750,3318099),(751,14942313105852063088706),(752,15052993570294320398402),(753,131951194357894),(754,118211460325511),(755,1139539913509396685),(756,5756041752418271895585),(759,3481935),(760,3514703),(762,70376529608786),(763,576514084792041504),(764,1116972981198831736),(765,100953939941839588544659470),(766,3383639),(767,4280086026248449048646),(768,3449175),(770,3514711),(772,1008926723457204320),(773,3416411),(774,3514715),(775,111838108835818465202454612),(776,1053922586415644778),(778,68727597662268),(779,3514721),(780,563003285842886688),(781,15503908999),(782,114363101438023),(783,1843357),(785,128107534688406),(786,936862532081139847),(787,3449191),(788,1630362445917413455),(790,70372771119130),(792,66524144861216),(793,3416427),(795,3481963),(797,69823399119559065517736070),(801,35062796835976815147876431),(802,544988887132012576),(803,544988887400448032),(804,70375925317682),(812,1441222253261094941),(814,3449209),(815,9335174030111239078113),(816,70372502536209),(817,70372771102752),(819,4722803382066648186909),(823,576517380843634702),(824,3383667),(825,1121530463809020113),(826,70372771053594),(827,1950089428668399638),(828,4722830403664949731407),(829,1139544862251368652),(831,6509953053),(834,70372771160090),(835,1360130521396756497),(839,576527279736946744),(845,684627416971264024),(860,1932092624492609558),(862,123154967044111),(864,1116976279129350167),(867,126458870636646),(874,80273610948662),(875,927821796849270862),(876,1441218404903288849),(877,127558852329543),(879,981864992377716826),(881,1008886590141939808),(882,5030594703387316672170054006685756),(883,7822338331537795268742),(885,1085494517682217105),(887,16644055094),(889,1026919682631073959),(891,128657893892202),(893,1135006073687965820),(896,1135044011470151891),(906,11806492734449621663761),(907,5903665253400882323595),(909,1504311682318065678),(921,123159664664662),(923,126458870366247),(924,11806492698165737947153),(928,9187564041576040202424),(931,106390194929469433955590176),(938,1008905284121591904),(945,8855486620552029077654),(951,1139547611097522389),(953,40047618158598491807209221849269518476),(964,196819561537603),(965,196819561537571),(966,120410617798795),(967,74962293209726508034818248),(968,126454307012669),(969,1058459725644046478),(970,3088705),(971,3121280),(972,720662261975359627),(973,1053962166485147738),(974,70375925235738),(975,1860035030454779926),(976,1558296054712688714),(977,3383611),(978,3481959),(979,129207314825423),(980,1558295504688332826),(981,1139547611030405333),(982,1026937277300465809),(983,1360143716006101034),(984,1080983767806124125),(985,4280054500499489480730),(986,16107405373),(987,1666395640982986802),(988,166033436835854),(989,1396182408629731366),(990,14697521179),(991,118211527385238),(992,15033442358),(993,8892393616199325646977),(994,1139543212648366288),(995,3121505),(996,132506252337312),(997,129207784546474),(998,136354877939814),(999,123159933100122),(1000,1134987379708313724),(1001,11807033179055128543264),(1002,1040449725382910154),(1003,120410416455834),(1004,16107184206),(1005,720662262378037309),(1006,3481903),(1007,139104395567261),(1008,8264798949191549976654),(1009,1843345),(1010,8523413693231168536710),(1012,1080977169931051089),(1013,1135030266030686301),(1014,1139547061341741282),(1015,3383607),(1017,2629943),(1019,2072805),(1020,3088727),(1022,9150287705671201398812),(1023,1121528813870096557),(1024,231450888945686),(1025,1117015867252219958),(1026,3416445),(1027,9150566928848098377817),(1028,1139543212648366256),(1029,14315123807345938333762),(1030,12322906976431257542726),(1031,120406859243667),(1032,120410952876179),(1033,136904834859062),(1034,172627352543258),(1035,1139547611097473208),(1036,136353804197974),(1038,1026919682631098536),(1039,1139543210634641553),(1040,16644833409),(1041,1035947767908458579),(1042,16912711741),(1043,118211795402899),(1044,16711983288),(1045,1008923428546789520),(1048,1117027412192166038),(1049,1441222253261094929),(1050,3449203),(1052,70730204160228680669446282),(1053,3039553),(1054,16644513965),(1055,122408351372412926619615298),(1056,981868288160776225),(1059,126458467663911),(1061,8670987639219748421766),(1062,126451018653750),(1063,247607957162471252242194317318),(1065,3416435),(1066,136903225057464),(1067,170428060852246),(1068,139104396075189),(1069,1121528814205984944),(1070,70730241085243671794827402),(1071,1085492868750647503),(1072,4722848418062922276878),(1073,3121467),(1074,129207784136843),(1075,1058466322848465038),(1076,231453774987314),(1077,1121528812326559913),(1079,11806492734450561318944),(1080,1139543212648317098),(1081,16980476021),(1082,16979501117),(1083,139104597450987),(1085,203416228479031),(1086,1139544862318485692),(1088,16980476085),(1089,16980582581),(1090,1121523862443753616),(1091,134704537428114),(1092,4280113056093288677446),(1093,16980082797),(1094,4280131072690821414986),(1095,69521278376647797188968648),(1097,199018853261410),(1098,123705595469969),(1099,1117015867252736089),(1100,16175079631),(1101,139104932765884),(1102,16107307057),(1105,1747451634491203618),(1106,15101198493),(1108,1049465171444646094),(1110,13872528070710125060121),(1112,1843351),(1113,16712007797),(1115,136901547139241),(1116,1914089222441615402),(1118,1085492869623087313),(1119,138555177107668),(1122,134704805863570),(1127,16712106153),(1128,815237854485643400),(1132,4722848418613416312911),(1133,563003285842837578),(1134,2028466290842674116885172300431366),(1135,127007620407462),(1136,16980541613),(1138,1441220603993653277),(1140,1693423836756484184),(1141,1121528813870252208),(1142,84122774093878),(1143,132505110650929),(1144,931027632500442595834974175257),(1145,564565645462391544464620978314),(1146,1040449725517127830),(1147,900821639964467334),(1148,1139539913509298381),(1153,1950127361886519325),(1155,14430126215),(1156,114363102478471),(1158,1035946125889749192),(1161,136904701657257),(1162,8560329705974331457736),(1163,136905574195431),(1164,129207314858189),(1165,891425031574011810672575840326),(1166,175930249445408),(1168,1711436585998450748),(1169,127008023134415),(1170,1121528814205984976),(1171,1540281106246066198),(1173,1441222252724199441),(1174,12618009843415447429145),(1175,2028466291749552967052931537059858),(1177,76473450479738995181469900),(1178,259998239548003133278107533346),(1179,129207314800794),(1184,75264524642109967228846280),(1185,14429085719),(1186,16711614581),(1187,16711065657),(1188,138555177181385),(1189,139104865845460),(1190,14430126233),(1191,203424885522482),(1195,127008224501961),(1196,1085494518957662409),(1197,203424885801010),(1198,1121523315976626377),(1200,132506990485680),(1201,14430027929),(1203,14698496157),(1204,1085497268139172013),(1205,1085496717980950733),(1206,62871706699349633019265160),(1207,14429634631),(1208,12684976266),(1209,15772377227),(1210,129758144512172),(1211,132506990739537),(1212,127008022642823),(1213,1855553418979311648),(1215,132506453811412),(1217,130306826453197),(1218,203426094538802),(1219,14698102859),(1220,8486488680436583743688),(1221,139104865886413),(1222,1035947771532460059),(1223,8634062632476437233868),(1225,136904768422005),(1226,1139547611097555113),(1227,136904701452405),(1228,127558852821160),(1230,136904768807138),(1231,136905372786872),(1232,114859759901063630058913824),(1233,1085496718383489169),(1234,7563885732483294199953),(1235,1121523315976560841),(1237,1441222257891803168),(1238,981899631557959818),(1239,9298167937122211668057),(1240,136905372811495),(1244,1612416773058781222),(1245,139104932921557),(1247,16175112368),(1248,76473450479742294387597524),(1250,55616380669045303061651592),(1251,120410886234317),(1253,112443752373287389384835154),(1254,15089887040847741206545),(1255,1085497266528428177),(1256,9335174027361922941128),(1257,119861197529289),(1258,1950160347168391206),(1259,5132014178744612506526785484234889),(1260,14698586259),(1262,136904701190297),(1263,11879637135),(1264,1116991675178483832),(1265,720662262109593742),(1266,13355924648408021327914),(1267,563016479780831264),(1269,56825306493165181198278796),(1270,116009685147786),(1271,118211392749703),(1272,14020102025498287898653),(1273,7859033637662647066764),(1274,1441222253059768345),(1275,1819509228529131554),(1276,98967590600758),(1277,14698496147),(1278,139104596959389),(1280,71032730812578762820239498),(1281,16979992749),(1282,1085497266528559277),(1283,61661120465599488792330378),(1284,15101255890),(1285,1139543212648317117),(1286,968388282986668167),(1287,203417436569655),(1289,9334867740801054752921),(1290,1666395640378908759),(1291,8265109701964690702432),(1292,124806650757288),(1293,8892357580805170086086),(1294,981902926401323098),(1295,127008761233542),(1296,127008023109782),(1297,6789122481387425939603),(1299,170428060852262),(1300,127007553347719),(1303,7933059319581545537686),(1304,103916265373852),(1305,810742502202212376),(1306,1053941280395296874),(1307,9664118833),(1308,927840490828922958),(1309,126457662259239),(1310,1121528813870399656),(1311,15703916587),(1313,67707889381477186628796509),(1314,1035926881885814886),(1316,76473745672688417816322255),(1317,1630433370859986986),(1318,136354877866023),(1319,1085495067438088337),(1320,1396146123604934675),(1321,503638508511075218679651362702857299361826),(1323,136355146301483),(1324,85771571437601),(1325,13872496536165609562167),(1326,1843353),(1327,131953811923116),(1330,136354543042617),(1331,1058466322915647623),(1332,1121530463808970936),(1334,1843233),(1335,136353266909241),(1336,9335137998015349260457),(1337,15100780697),(1338,1116991675178483769),(1339,1666385744304463927),(1342,15938563409164618137660),(1343,108807751456825608640258088),(1344,14942272563556993163270),(1345,16108044331),(1346,131951596675105),(1347,1058470171944542346),(1348,1139543212648317100),(1350,1058466322848006279),(1353,1396182411850997810),(1356,7859263322892843270280),(1357,16175112400),(1363,932333094131908747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394469,get4 s2394469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae14b89690a9d 0xd8c1cf86bd069d 0x193418185ef09e2 0x144c148850312ce) (w 0x89c2a4854f0a0e 0xbf419b80ab0f82 0x14c0668267007e 0x221201fc2971042)) (q (w 0x153c28981ef073e 0x13c427982970a92 0x2ae19b882100a6 0x1524289888f0751) (w 0x12a401f80f9052e 0x208402980ab093e 0x103c1668a808157 0x1954241878b0f12))) (q (q (w 0x18e428886270c1a 0x119425b888d0c6a 0xb6436383b10452 0x12a4255849f0582) (w 0x14c14b853d092e 0xc244108521066e 0x22cc44642298dee 0x99e410830908ca)) (q (w 0x123416082d70751 0x119c13386c70ede 0x137c26986f70452 0xa5c05584cd09c2) (w 0xcdc41080cd00a6 0x26c2055c03f0f9e 0x7bc2a7422989a6 0x8a442d81c305b2)))) (q (q (q (w 0x245c24f85150a72 0x8a60298821052e 0x24cc19d84390f85 0x208407c82970986) (w 0x7bc27a888884eb 0x1ccc28382d90592 0x5d42a785491102 0x1bdc23280cd052e)) (q (w 0x8a4363846904ea 0x14c01f88210156 0x1ccc283864284ef 0xd8c0bac1750a92) (w 0x1b1c3e7829704ee 0x8a423482750dee 0x14c01f88210156 0x1f3c0ba829684ef))) (q (q (w 0x11a413a86f70d8e 0xfc41080ab0452 0x9dc255897700a6 0x1cca0bac0531042) (w 0x189c24182c90216 0x12dc24b85070c6a 0xc242328267111a 0x5d426684d30dee)) (q (w 0x1f3c05582290d8e 0x3e414b8821007e 0x116201fc0cd00a6 0x11ec4bf40ab89da) (w 0x2ac4dd803f00a6 0x2ae14b8053007e 0x11f44dd88bd09e1 0xa5c029803f0156))))) (q (q (q (q (w 0x14c440b410b8a66 0xfc055810b0a92 0x2452055c29700a6 0x116a085c0f90786) (w 0xc2401f80ab0dca 0x153418784cd04f2 0xa5c02988770a92 0x103a0bac0ab03ae)) (q (w 0x13fc327860d027a 0x24cc187830908ca 0x33407c847f08d2 0x75c14b80531316) (w 0x8a60ba85070156 0x9e43d980ab0279 0x75c37785070a9e 0x4f614b81750156))) (q (q (w 0x1f3409e84ed0215 0xe1405584670452 0x206209ec053007e 0x22f41dd813d1412) (w 0x5d4188803f00a6 0x1b0442b413d8156 0x19442dd8a091032 0xeec499846309fe)) (q (w 0x79422c88bd027a 0x5bc06680f90dde 0x2ac4c5831108b6 0x141c14b8053007e) (w 0x18ac48d413d82ea 0xc1c326859f0f4a 0x11c429382f3055a 0x22242ff888d09fe)))) (q (q (q (w 0x12e20bac4650592 0x18dc180848903fe 0x75e16485ef0f4a 0x3bc32b89cd0541) (w 0x8b435986931396 0xf3c28285230302 0x1744301864d07aa 0x11940ba847503ae)) (q (w 0x1f8c066853d0592 0x2ac22d816f02a2 0x1f32066c03f052e 0x133427680cd0216) (w 0x206413c830f08ce 0xe842a688770a92 0xd8c1c283b10776 0xffc068845912fe))) (q (q (w 0x14c0558311027a 0x140a01fc03f052e 0x265423340539286 0x1c9432f40ab9226) (w 0x3e40e0849d052e 0x144c339803f0fb2 0x1c940e0845912fe 0xfc3ec849d01f2)) (q (w 0x1ffc2a7403f852e 0x14540558a3909c2 0x269c37340cd922e 0x34005800709be) (w 0x217c0f989251432 0x2ac23e8515019a 0x224a066c9170ede 0x34601f85730c66)))))) (q (q (q (q (q (w 0x342077c47912f5 0x145451a8a4508ca 0x14cc26684e110d6 0x3463e284f10a72) (w 0x18cc241861d096d 0x11942aa85730c4e 0x13842698a35148a 0x12ac24b803f099a)) (q (w 0x19c3dc40f981a2 0x189c24182c306be 0xfc27285550b5e 0x21c43088465092e) (w 0x2c003881d148a 0x12ac54d8a19001a 0x3e427b820901a2 0x344100854e81a3))) (q (q (w 0xb02068c88301f2 0x33406840f993b2 0xa9423c85ca81a3 0x1b0a09ec03f0217) (w 0x29220bac03f0cb2 0x3440d9818188fa 0x21c40f5854e81a3 0xf7438f41b389c2)) (q (w 0x11b416180c9079a 0x14dc24b824d0906 0xe442aa86270a66 0x89c28085050a0e) (w 0x1bfc2aa88350e4e 0x119401f80d1019a 0x70606680d10e4e 0x3440e088770e51)))) (q (q (q (w 0x824065866283af 0x10e440489c1073e 0x9e40f58a390956 0x75c28a85130a9e) (w 0x134c01f872510e2 0x11a406881c10e52 0xbdc24640cd819a 0xe5c16741c1922a)) (q (w 0x8a630283d483af 0x13da116c5a30ae5 0xfc419426786fa 0x9de45c855684eb) (w 0x13e2148c03f0af9 0x2f409942978946 0xaae24585328543 0xab60ca81990435))) (q (q (w 0xb3e29983f90a71 0x24d216cc6370aad 0x90417642f3836e 0xbf62f8857c85ef) (w 0xd7a10cc219133d 0xd7a183c49113be 0xc2413b430f80fe 0xc463cb854684ef)) (q (w 0x178219bc1cf0991 0x23c21b6c3e307ce 0x198a1b9c5cb0cb6 0xc0c19b4381807e) (w 0xb2435c857c866f 0xc461408310870b 0x12f21c7c03f0ae5 0xfc07742d985b2))))) (q (q (q (q (w 0xf2613c86148753 0x26aa1e6c2270b41 0x13121eec8570fe6 0x5a1f2c54f03d6) (w 0xcec4b640178632 0x2d605a880e87db 0x24e080809301fd 0x922080c20914e1)) (q (w 0xfac33e43f984a6 0x11ce3db86ca8873 0x11f61c2882307a1 0x1d6a241c8c50a6d) (w 0x16401a44898fd2 0xcec1af40598006 0xfa4223448b86c2 0x12761d084168923))) (q (q (w 0x26aa0f6c47b03d9 0x5a43cc44af8aba 0xc7e3c6831e8973 0x162276c5610e29) (w 0x2a6c3c740598326 0xbce23882f289df 0x153a1eec55d07b9 0x5cc3b944f589be)) (q (w 0xce2b080328a17 0xa9a199c2990665 0x157418842a7807e 0x144610582f28623) (w 0x177a291c10d0d85 0xc82213c42b084e 0x9543c143218676 0x95425745278e1e)))) (q (q (q (w 0x37e0b980de8a63 0x132a29dc2c9079d 0x131a0f6c4c303da 0x2a14223454792e2) (w 0x1b0c0ac868a8abb 0x5b407e456194b2 0x22743314577805a 0x11141b3842e8b0b)) (q (w 0xbbc094442f888e 0xbbe27a82c08253 0x205227ac28b0c29 0x21bc3bf45798af2) (w 0xc241a7459f8e1a 0x16ce0ea86748b47 0x16fc40a887505f5 0x2dc1d742fb90a6))) (q (q (w 0x1d3c45686a48b6f 0x1f522e8c03f0e62 0x1d722ebc5e50c76 0x574359869302f2) (w 0x1a4a2f2c15502b2 0x1a4a2f5c75d02ca 0x15aa2f6c6cf02d2 0x93c12888a3015a)) (q (w 0x74c03881b4815b 0x17fe06a8a508be7 0x12c21f2c4db07c9 0x11aa258c6b30b62) (w 0x192420885cb0482 0x180e14081d508f2 0x11ac2e182410821 0x1a9a30ec4790b96))))))) (q (q (q (q (q (q (w 0x1b0a31ac69702ba 0x18e631a816302aa 0x16b231dc84d0e19 0x7543d7464387d2) (w 0x193601f84e48c97 0x922327c5f106a5 0x3840a7465f83ca 0x8ec09b466980f6)) (q (w 0x3160048057018a 0x5861b481610b59 0x11bc3a28a150e69 0x170c3c2468188ea) (w 0x3461a480d08d73 0x4da312c01f0c49 0xc4c50d406380c6 0x20a41ec87410776))) (q (q (w 0x16c02380508d7b 0x11603c80450626 0x11e08b8077029d 0x16e3798a190289) (w 0x243203cc4ab06e9 0x5a4023408b8116 0xaae15583d8808f 0x178200bc017150d)) (q (w 0x11542d6841f06ce 0x15f430b874707e6 0x83412f80ee8627 0x7cc24f81c081df) (w 0xdd60ae866684bf 0x176c11183950a09 0x149431e863f0aca 0x133c2a1422389a2)))) (q (q (q (w 0x10a4332825d08ca 0x42c10882130bea 0x142423c86150cc6 0xe8433e83910d4a) (w 0x25fc0a8838b0116 0xa0422d889908b2 0x1aac34c86b30ab2 0x1a5a085c6ad0d6a)) (q (w 0xe56216821382d6 0x236418184c30d5d 0x15cc30583950812 0x11a41c886a50ce6) (w 0x22c01f83a10776 0x1aac22c845b12fe 0x42e350810b0d6a 0x42a1cac1511205))) (q (q (w 0xb6c2eb410b9132 0x10b427a42db86f2 0x10a610986b30d6a 0x116a17ec2fd1019) (w 0xa2c53e44298852 0x1ad4109842d072a 0x934283803f08b6 0x42c214899f122e)) (q (w 0xc7c05a869a8217 0x84e1d083db120e 0x1aac45e810b0d4a 0x25fa085c45906fe) (w 0xae44c4428b8d56 0x24321cac28b1132 0x10a614588990572 0x13b425b81e10445))))) (q (q (q (q (w 0xb1c166842b0076 0x21842e988350c6e 0x15542ab82fd11b2 0xc2423282d909ca) (w 0x109c32a89ca8077 0x236401d8835058e 0x10a41c8855505fa 0x1a9449986af08ca)) (q (w 0x187c34b803f072a 0x1a841b1838b0cfa 0xaf41d8889908b2 0x1a6435684690516) (w 0x54429e86a90d3e 0x1a7201dc10b08b6 0x125406481a10cbe 0x139416185bb07be))) (q (q (w 0xfc25a82fd08ce 0x21dc0a1883083c3 0x1dbc0f086af10b2 0x1aac085845b12fe) (w 0xee01d82db0d42 0x11644bf837f0425 0xec352410b8d56 0x1ac4085845906c6)) (q (w 0x113c185834c8077 0xb241c283d507ce 0x42e2be86050be2 0x296c359849f0d61) (w 0x50e3568493092e 0x78623c810b0cb6 0x84e22583c70815 0x88e33a829d0821)))) (q (q (q (w 0x237403982cb06a1 0x113c1f1844b0812 0x2b4513428b87ce 0x107c210880a858f) (w 0xf54052821285b3 0x84e164853b0516 0xf1c18080730215 0x18143068213089e)) (q (w 0x1592085c57d0be2 0x92412580ad015e 0x1a7406481a90be6 0x1aa434f869907b6) (w 0x13942dd85af0722 0xe5c35186a70ac6 0x13242e386b4815f 0x73c357855d01da))) (q (q (w 0x10041b18209053a 0x81410383030612 0x6ac166835306a2 0x16bc33280af00e6) (w 0x139423c85f10c2e 0x11fc35385630522 0xbfc0a68294815f 0x1a8c1ed83d90116)) (q (w 0x1a6423f80af0216 0x1a9c31a85630d52 0xd241c8815102be 0x68c13e884e815f) (w 0x73c11186750b42 0xc0c203807300a2 0xa442f8834d06a2 0x31425c40ed806e)))))) (q (q (q (q (q (w 0x7141b180ec818b 0x158c354869f0586 0x1dc08b81510d3a 0x18d40af80570d4e) (w 0x18b2076c39107b2 0x6c41a9829d080e 0x89c14884e50be2 0x28408a814f00ce)) (q (w 0xf8416182e10d36 0x1a6434e80ed05fe 0x18d42b186a90d3e 0x1ab41c881510d4e) (w 0x69402340af815e 0x6c414e867481db 0x42e03881d30222 0x536210836508a1))) (q (q (w 0x2be05783970d45 0xb64204834b08a1 0xf3c00d82c50aca 0x1814306828b07a2) (w 0x15f408586130be2 0x42e2b184e508f2 0x1abc46c844d0b45 0x17c42b186b1086e)) (q (w 0x17040a780670afa 0x1a6434d80a10216 0x158c0a886a90d3e 0x940f086a28357) (w 0x53c06482ff004e 0x1a640d5801100f6 0x54434e85630d52 0x1ac20d5c15106b2)))) (q (q (q (w 0xc24357854f09a6 0x158c2be860d081e 0x22a0d5c1ab020e 0x13cc16084a30776) (w 0x22e4b084f70a92 0x133426986290d5d 0x1ac410b881f0116 0x155c31b83490d56)) (q (w 0xa3c1468a330ac6 0x894087862c8117 0x1a6404586a30216 0x1a742b186a90d3e) (w 0x18d405781ab04f2 0x133a045c15f0d4e 0x187410e820b041a 0x1abc26684c7039e))) (q (q (w 0xc442bd8303060a 0x1a6427288db11b2 0x22c35a84230ac6 0x22e353869d015e) (w 0x122c057c0610389 0xb44187410f86e2 0x1a6a0d5c7ad0582 0x71402b82ff13c6)) (q (w 0x78603f830f141a 0x7860f0837d0d61 0x20d4109c46314ed 0x108c188421d8aaa) (w 0x21c426286b5099a 0x138c1ae81d9064e 0x1ac408783ff06fa 0x78435180ed043a))))) (q (q (q (q (w 0x22c350807f0d3a 0x158c0a8815f0c6a 0x3e434d408b8d4e 0x13c4187862505f2) (w 0x12ec26686b106fa 0x75418185570c6e 0x53c3578419021e 0x158c355807f126e)) (q (w 0x3b404586a50232 0x5440af86a70c6a 0xb0c1648142821f 0x1a841c889ed07aa) (w 0x196c30284170192 0x4642b184790afa 0x89c20e41438d3a 0x87614e829f03c3))) (q (q (w 0x1ec34d80a10362 0x16ec2bd814f00ce 0x1a7c34c84e50286 0x1a7408c85630d52) (w 0x3b404586a502a2 0x57c35386350d46 0x1ec34d40ed821e 0xbfc1ed814f074e)) (q (w 0x43c24e80c4821f 0x22c352811901da 0x3b60a8815f0c6a 0x89c1e687bd0459) (w 0x1ac4069870e821f 0x8962af84448287 0x13e2145c46513c9 0x20a42564295860e)))) (q (q (q (w 0x105433284fa858b 0xb3601f84790c5a 0xe6216dc0d301d9 0x4da170c3670222) (w 0x24bc1a7405d80ba 0xaa601f82a88603 0x1112151c03f0545 0xfc2234305807e)) (q (w 0xd3601f852c860f 0x14a21acc03f0a5d 0xfc2954371807e 0xe5601f854086ff) (w 0x114a1ccc03f0a85 0xfc2a243a7807e 0xa9601f82a4879f 0x11b21eac03f08a9))) (q (q (w 0xfc23c43e1807e 0x101e01f849a8803 0x15520dcc03f0371 0xfc2ab4409807e) (w 0x103e01f85828817 0x27d220ec03f0cf1 0xfc159441f807e 0x109e01f85ac8567)) (q (w 0x17da214c03f1255 0xfc316442b807e 0x111601f8648885b 0x23a2208c03f0821) (w 0xfc3374447807e 0xcae01f832a8897 0x1ce2227c03f0ce9 0xfc3424451807e)))))))) (q (q (q (q (q (q (q (w 0x115601f868e88a7 0x1982236c03f13e1 0xfc0da4479807e 0xad601f82b4836b) (w 0x6c220ac03f0829 0xfc1e641b1807e 0x126e01f8658879b 0xe12251c03f0fa5)) (q (w 0xfc13b4385807e 0x124601f849084ef 0x8b223ec03f08f9 0xfc2c2422d807e) (w 0x12b601f879c8957 0x167a217c03f085d 0xfc2f944b7807e 0x3be01f80ee8993))) (q (q (w 0xc4a268c03f0b65 0xfc3014313807e 0x58601f816089c7 0x190a1bac03f06e9) (w 0xfc17e44e5807e 0x13b601f89a085fb 0x532111c03f0445 0xfc087414d807e)) (q (w 0x43e20085ca807f 0x102227ac2530279 0x41c22944fb9002 0x153426f85188a53) (w 0x1d3a28cc19d0a9e 0xe62295c74307d2 0x22a296c27110c6 0x89c1f0452f82c6)))) (q (q (q (w 0x1c3c2a0c2530a77 0x89c25645438d62 0x15560bc86828a8b 0x10222abc16f03c9) (w 0xc122acc9270c02 0x1554382455d8c26 0x23b22aac15d02b2 0x157e0a7809b00ae)) (q (w 0x1ec09582a10da9 0xf4a2b1c09100ee 0xe14302870b0db6 0x14e400988030522) (w 0x32407181c7037a 0x17c0a7821b14be 0x1bfc1cf856302f2 0x6f638480c10f5a))) (q (q (w 0x23b45018a5f0205 0x3041cf81bd022e 0x70c07d41bd8e12 0xa3414788ed13f2) (w 0x2640de813b0972 0x4b42bb413b8ac6 0x15c476814f0256 0x15da09dc5630276)) (q (w 0x15c095812d11da 0x4ee09d809b0abe 0x1b540dec0bd01f9 0x4ec03b807b11da) (w 0x17c50989f88277 0x4ec016802f0256 0x155435d405f82a2 0x1f8c382405f80be))))) (q (q (q (q (w 0x17c34e86bb02ae 0x58c0bb870482af 0x17e0ab805f0d3a 0x1a0c0b2861f0e09) (w 0x2974382415780be 0x1aec0a9815b0d3a 0x17e02f868302ae 0x1c3a087c10f0545)) (q (w 0x1a0c0a8845f0716 0x1aec0ae870502b2 0x3ee47680fa82a7 0x4b405e86690da9) (w 0x54c02b815102af 0x54c02b815101f6 0x4160a8810481f7 0x4da0adc1ef0525))) (q (q (w 0x40a10dc15302a2 0x56c10d811711da 0x3ec04c8105017e 0x3ee0a9805f02a2) (w 0x86e03b807b0da9 0x3ec0a98105017a 0x26c1cf8a5e81f7 0x55c07e41058132)) (q (w 0x54c02b815111da 0x23440ad89ea82af 0x23b403b81170132 0x55c0a9805f02a2) (w 0x1c3a07dc0fb01ee 0x55c384809b073e 0x54407d80fd0182 0x3f405e821b02a6)))) (q (q (q (w 0x3ee0a9815101f6 0xb0436a8317068d 0x1c0c06080bd03ee 0x1c242118133026e) (w 0x54c02f871302a2 0x17c1e4871282af 0x30403182c080bf 0x54c0a887090262)) (q (w 0x1c44382815700be 0x27e405f813280bf 0x4ac0a9815100be 0xbc016803102a6) (w 0xc607d808d012e 0x17e0fb84f70e1d 0x27e4132823d0a6d 0x4ac05e89eb00be))) (q (q (w 0xb40a980310436 0x23404a8097005e 0xc60a9889501f6 0x53c07a84b911d9) (w 0xb40a981510256 0x1c12018c03101f6 0x1a0c0a9816514e6 0x58c38240318062)) (q (w 0xc6018869d14da 0x9c202fc24d0751 0x41c20d406394ae 0x89c2298503012b) (w 0x20d428382010676 0x9e425489d10812 0x23840cd84e10a9e 0x13842a781ef09e6)))))) (q (q (q (q (q (w 0x9540f082a2812f 0x9c42dd85d314ae 0x9e432682270af6 0x105a05fc0970a36) (w 0x21dc16083bb0a52 0x9e40f78961017e 0x66c04b898b0a36 0x32429d409789c2)) (q (w 0x64c0cc826b01fe 0x196c49385d0817f 0x215c2dc87ef0c0a 0x54405f889705b6) (w 0x54422d80970026 0xae4270894a817f 0x15841c189ce81f7 0x66428e82c1070e))) (q (q (w 0x1b3a098c4e10336 0x89c11641538bca 0x54c203853b078e 0x3ec09883bf070e) (w 0x116c00984e1017e 0x141c47040bf82a2 0x19c22540bf817e 0x38c0a88a2e81f7)) (q (w 0x15845028639073e 0x9ac14784e10336 0x54422d81930332 0x54a05fc0bf0a36) (w 0x146c05f828f04aa 0x282c22283f4817f 0x15ec234822708a6 0x1ffc13c80970c9a)))) (q (q (q (w 0x13842a780bf051e 0x4c60c98a3c817f 0xeca0abc5cb0935 0x15c4329862f05ee) (w 0x64e12782510b3a 0x1b24100c27f08a5 0x1e6c0c9421b931a 0x5fc0e7874510e2)) (q (w 0x20541388255021a 0x77429e827f0936 0x174c1138469017e 0x20d4313864d0af6) (w 0x25c3ef821b0812 0xa8e23286ca847b 0x152c28381b308e5 0xa8c0c941b389c2))) (q (q (w 0x7ac09e887104aa 0x1adc36281b304f2 0x189c41a821b047a 0x14f423482270812) (w 0x25c3ef80bf03ba 0x141c4ad8130812f 0x64e270854b0a36 0x20d423188730a01)) (q (w 0x95409e41b38812 0x9c40d9887114ae 0x64c13c87ff03d6 0x25c05f84e1044e) (w 0x102441a864d0af6 0x2fe2918742812f 0x64e367810d0e9d 0xf620d9c5bb0c99))))) (q (q (q (q (w 0x39c50b41c5838a 0x86e1d683da83d7 0x1b3a11ec1a70495 0xf32151c69302b2) (w 0x20d420442db8222 0xe0e0d9824a85ef 0xe1600781650dc5 0x1c3c3da85790879)) (q (w 0x10e434543c98d9a 0xaa612682a887b3 0xa921fac3971259 0x25244a0440784aa) (w 0x10e62f7840a8837 0x25d43b384e30e11 0x11ec23b89bf0412 0x6740cd81970df6))) (q (q (w 0xd620cbc76b0fee 0x119a0cdc3d10ff2 0x7e00f849510ce 0x676021804d0265) (w 0x1c5a114c2290521 0x2274153417382e6 0x117e1eb83ae887b 0x1e1a239c8250279)) (q (w 0x89c4344477935e 0x18442e484650812 0x11ee05b85e288cb 0x1572232ca1f08c9) (w 0x1e7c30944a98bfa 0xdf40af83d9060a 0x1d7a1ecc39106c6 0x49c04383391116)))) (q (q (q (w 0x2ec015805511ca 0x15c42c3857f0bc2 0xee4051859d0b32 0x9e40f1823305ea) (w 0x3cc0788247036e 0x16342dd82b5080e 0x66c30385fd0ba6 0xfbc3ae83d1081e)) (q (w 0x1c6437083910192 0x1c1435382530ea6 0x2dc1e180eb0022 0xc64066867a8057) (w 0x221c1a483af138e 0x15605b88b10ebe 0x22c438280c907b9 0xc0c1e1802b00aa))) (q (q (w 0x22c4353870504a6 0xdf423c868a8057 0xf5c3f0875b06be 0x94c015801301d2) (w 0x2dc1a487050d4e 0xd8c254402b9162 0x3ac44b862507a2 0x2dc1c880c90026)) (q (w 0x4e43fe40559162 0xe9c13c8807084a 0x172c30982a5060a 0xc9c02680430802) (w 0x217c1b783bd0742 0x3a043c19706c6 0xd7c187804908f2 0x3a405b80870147))))))) (q (q (q (q (q (q (w 0x10aa043c05507ae 0x10c11a81390fd6 0x233c1938269009a 0xef41dd83a10e82) (w 0x28c1b1885f06de 0xd2407483d7019a 0xac04388b1016e 0x11e41ec4043832e)) (q (w 0x10c00980eb0c4a 0xac45880b70192 0x9c24587408087 0x65c05b80eb0106) (w 0x1b54129869a809b 0x3a41eb85370d7a 0x10c12681e5009a 0xc642db4043816e))) (q (q (w 0x1f42043c043009b 0x61c0c4887111b6 0xc7404380e9143a 0x2dc1c880430632) (w 0x11ea021c02b0606 0x2dc241408781d2 0x324124824d03ca 0x10242ba870f07fa)) (q (w 0xc6c18e80e909ce 0x20e2043c043010e 0x9c0418025003e 0x21c05b80eb034a) (w 0x221c15c81ba803f 0x2dc01580550756 0x7e0438043003e 0x21c00f8319075d)))) (q (q (q (w 0x38c026401f816e 0x38c1d74025803e 0x1b52013c0b7003e 0x8a4161818908ca) (w 0x384013831b016e 0x7c0718013004a 0x106200fc0c90722 0x9e00f80258292)) (q (w 0xae01380b708bd 0xd8c5038a430855 0x51c04081410fc2 0xef41b0835b00fe) (w 0xebc1d680e9057a 0xd2400f80270056 0x13ea00fc8b1016e 0x7c01881a90192))) (q (q (w 0x287c1618228804f 0x9c2e480650026 0x2dc0c483910192 0x1814496875a804f) (w 0x57c076829106fa 0x3a407086250026 0xc44588391004e 0xef40ce4027803e)) (q (w 0x122c0af86390356 0x22c40d283d706c2 0x9c040801f02a2 0x38c2db401f832e) (w 0xc6c012401f803e 0x81200fc027003e 0x17c42d783511476 0x11da012c2910c9a))))) (q (q (q (q (w 0x9e1bf83590a12 0x23ca015c1970581 0x65c0064043832e 0x2e0cb800a801b) (w 0x2742003c197000d 0x65c169404d832e 0x21e0cb897e80ab 0xe7a051c19710bd)) (q (w 0x65c28540b7832e 0x3ae0cb80f88177 0x1bca078c1970f59 0x65c17740f3832e) (w 0x16e0cb805a81f3 0x275a093c1970355 0x65c0824141832e 0xd2c06b83d2820b))) (q (q (w 0xd9c20a840d0616 0xa443068605089a 0x5261808350828f 0x7e491801f1441) (w 0x65e2038279086d 0xbdc15782b110f5 0x67619e802a8337 0x105a0cdc19b0df9)) (q (w 0xf820d2c3150086 0x13da0d5c22d128e 0x143417941bb816e 0x10a114c359069a) (w 0x18c2021c90701ca 0x1e0c387869102ca 0x79c10685248467 0x9a60aa849a83cf)))) (q (q (q (w 0xabe1ea84250e99 0x1e1438785310f05 0xad6293813c8563 0x66c03980710ac9) (w 0x1c4136820680e3 0x18c4053822b1146 0x1e0c2938249048a 0x1da4378870f07fa)) (q (w 0x1f7420485750e56 0x278a039c2b50816 0x3bc2b840a782d2 0x892103c19b0626) (w 0x1ed409e422587d2 0xae608f84168457 0x133429f85530f09 0x106428383030976))) (q (q (w 0x18dc15c8391045a 0x2a0c222840b04f2 0x1694113811f0efa 0x8740d842b98e1e) (w 0x66c0a8814f00ce 0x2f40b38134843b 0x47c09e822b04f2 0x15b406b824a857b)) (q (w 0xa6413881d303f6 0x53c03381b113ee 0x15d41c785bf0c9a 0xb060cd824f0812) (w 0x8442138433074d 0x1bc43ad84890cfe 0x5bc0cd86910ed2 0xb040b3816d0d9a)))))) (q (q (q (q (q (w 0x93c12887690de2 0xb4e408873c8423 0x89c10e82bd0422 0xae43b486f10142) (w 0x16fc20086130c9a 0x3742048575071e 0xea208fc70f023e 0xb4a108c89d04a6)) (q (w 0x47c2a180c90286 0xae629d870e823f 0x1d6c15ec10d0791 0xb4e0b3816f0d9a) (w 0x1d6c51182bd0d99 0xae412682d308b6 0x1d3439e839701ba 0x1fc0a742b9823e))) (q (q (w 0x93451142bd82da 0x116c3ad816504ea 0x10042e584290d9a 0x37415e889d0d22) (w 0x93c144836a85a7 0x10f42288307074e 0x1bc42e5861304ea 0x10040cd86910ed2)) (q (w 0x5bc366875b0f62 0xaf4169815102ce 0x1cf438780dd023e 0x59c3da843c84eb) (w 0x20520b6c15102da 0x1d3436687b5021a 0xb02144c70f023e 0xb840a342438486)))) (q (q (q (w 0xe4c1e38149029a 0xa442f880d70216 0x1f6c15241478336 0x22543ad8243028e) (w 0xe3c2df8289017a 0x5b40a78067010a 0x1cac20085cb0c26 0x284004800504ea)) (q (w 0x47c3a687690de2 0xae4387873d01ba 0xabc0948374828f 0x1ed411587b1021a) (w 0x1d343b486f10d9a 0x12bc3c241498336 0x37c0498141049a 0x87408f8149017a))) (q (q (w 0x15d40d8845b0eb6 0xe3c204864d0b7e 0x5b40a78067010a 0x1420085cb0b2a) (w 0x1da437880a10012 0x66c0a3870f01ba 0x1b42b282c68127 0x112c3ee857500d2)) (q (w 0x1ddc1fe840b0812 0x1da437880a11442 0x22740cd870f01ba 0x51c04982bd0d22) (w 0x1ed4229406981ba 0x1a408381150e1e 0x1941c8894e80d3 0x94c513406d91ea))))) (q (q (q (q (w 0x1ac4002806d07fa 0x19342dd822700d2 0x1b6387838f10a6 0x1cf403481430a85) (w 0x150a036c06d0127 0x1b6034806d0192 0x53c05381510421 0x1ac408a809301ce)) (q (w 0x114a049c70f00d2 0x1d3436687b5021a 0x81a06fc70f023e 0x1d6c5428141883e) (w 0x172c0d8820b02ee 0x19c04284010c9a 0x1438780df0126 0x1da437880a10012))) (q (q (w 0x47c3a680690d62 0x260cd806d0e56 0x15b2000c19b0001 0x66c2b740698336) (w 0x2160cd843a80db 0x1592049c19b0bbd 0x66c2b440df8336 0x5260cd82b2828f)) (q (w 0x20fa0a5c19b0295 0x66c0ef414d8336 0x5de0cd884e82db 0x2a020efc19b0665) (w 0x66c1f942078336 0x6c60cd81b08423 0x4a2121c19b06d9 0x66c21741298336)))) (q (q (q (w 0x42e0cd810a84eb 0x14ba0cdc19b05b1 0xc02142898892 0xa9638084128087) (w 0xef454c88f701fd 0x1c34298877e855f 0x169442542b38f02 0x27ec11f8189047e)) (q (w 0xb0610786868573 0x9ca163c4af0d29 0xa9a01ec271007a 0xc6415c42d38b7a) (w 0x29a16cca670573 0x3740de42e181ba 0x215c14d8270837b 0x102432685750af6))) (q (q (w 0x193c14842ef844e 0x89c38742c98592 0xc06240850085eb 0xc161ca87c7074d) (w 0x10aa185c28d0a31 0x17c41b2834f065a 0x85c14b43138522 0x13342118304852f)) (q (w 0x2ac42d83630e26 0xb3c28381c300f2 0x1c3c4098917133e 0xc161e2874c80f3) (w 0x15aa0d9c1b3144d 0x74c28080df08ea 0xc6e0bf822703a2 0x113c0e881d302ed))))))))) (q (q (q (q (q (q (q (q (w 0xc76326857b04e6 0x6ca193c7370705 0x2a641ed41b38352 0xb5c01540c7818e) (w 0x241c54c83ac865b 0x46400283df003a 0x3a4011814f0ac2 0x5943ab433382a2)) (q (w 0x2a0c3d743398d1a 0x1d2417e8774867b 0x19342d7833d0e4e 0x12c1b182090072) (w 0x26c04c83ed107a 0x4b408c802b020a 0x40c0638a990586 0x144a683df0aee))) (q (q (w 0xccc01680e5029e 0x8c01889ef14ba 0x26201cc15101d2 0xe2063c09f0686) (w 0x4fa01cc0e912f2 0xc401c845b0a8a 0x3a4011814f020e 0x26b445240e582a2)) (q (w 0x57c03580030232 0x7e44f7814f0072 0x186c234800301ca 0x1ae0a880e90046) (w 0xf7c4d680af0645 0x1ac22d86390232 0x53c4f780e503f2 0xc0a884690046)))) (q (q (q (w 0x8e30d803901d2 0x53a01cc0e71021 0x258a035c0e30b56 0x17c44c383530586) (w 0x53c36b80670522 0x3c07682ff057a 0x8c371816502c6 0x3e53681510072)) (q (w 0x1502035c15100d5 0x3b40af80470192 0x29b4007806b0062 0x1dc2f486e2801f) (w 0x18e42b080e3029e 0x54401c8023001e 0x17a4304400f94da 0x29b400781210232))) (q (q (w 0x18e2007c0230072 0x3c09180b9129a 0x1b0c05f820080d7 0x1adc362821c815f) (w 0x19342bd85bb02ba 0xc405785e90142 0x38c007802300d6 0xe74282406b8c72)) (q (w 0x68c0d384630636 0xa6c3658a2710ca 0x16ec41a815d04f6 0x114c1e6864d0812) (w 0x9640838545044e 0x1dc0a78031001e 0x18e4071856100d6 0x114c01840af82a2))))) (q (q (q (q (w 0x1ac03b814f020e 0x54431c80e30ac2 0x1ae05786c304fe 0x32407185410115) (w 0x22e3a18031008e 0x22c0f588270dc5 0x22e035800f0046 0x1440ed81e900b1)) (q (w 0x11c03b805701c6 0xa244204051822e 0x38c1448a1c815f 0x13c51e85e28173) (w 0xe8c0c4819104d6 0x3f407f894d005e 0x2e401181510182 0x22c035800f015e))) (q (q (w 0x13e07180ae805f 0x1ac007802f008e 0x3c027402f8116 0x89c4ea404f8116) (w 0xa2432680c101fe 0x29c2e486df0352 0x1fc02780471442 0x8c0a8808b005e)) (q (w 0xbe0358031001e 0x49c0ea87930c21 0x172408381a90446 0x11c510814f014e) (w 0x1fc018802302a2 0x3c40228126809f 0x116007804f0172 0x2e4027c1170189)))) (q (q (q (w 0x2ba045c15101c6 0x45415040af801e 0x75426682768173 0x1f2c1948611068e) (w 0x1b7c0c481870dae 0x3c01181510172 0x2fe0308047008a 0x19342dd857b0439)) (q (w 0x11143768765018b 0x2fc05740e5844e 0x1ac007802f0116 0x9e42a380e4815f) (w 0x54405081150162 0xeb44a682888163 0x3c01180b10dbe 0xcec1a080470062))) (q (q (w 0xbc0458061015e 0x21a2030c06b001e 0x3940fc840908c6 0x2cc113813504f2) (w 0x28408a83db0722 0x3c191803102a2 0x3c10d40af808e 0xbc0458045015e)) (q (w 0xbe030806b001e 0x1b8c05081150189 0x1b840188023008e 0xbe035802f0ea6) (w 0x324071854101d9 0x2a9a017c031005e 0x4540444045822e 0x8c1c2802302a2)))))) (q (q (q (q (q (w 0xc12030c15f01c6 0xf7c16182910be2 0x7dc14984d909be 0x4dc11d80670196) (w 0x38c0a780410266 0x18408b800f02be 0x3e0358151005e 0xa442f8896f06a1)) (q (w 0x19c065815f01c6 0x124007834706c6 0x54408b814f0082 0x1ac030815f01c6) (w 0x13e444e400f805e 0xb5c19c844b0412 0xac4b187bf0c46 0x10409980c1001e))) (q (q (w 0x45c0a7803100ce 0x57c071815100c2 0xaa007c06b005e 0x258c1ed82d1055e) (w 0x106071802302a2 0x12610484f71139 0xce402480fb06b9 0xcfc1a283430faa)) (q (w 0xc402083850172 0x57c071800f008a 0x8c0a8806b005e 0xa6c29d400f94da) (w 0xa34005402388a6 0x150417f402f851e 0x172c0a040418192 0xb941ef40458802)))) (q (q (q (w 0x93453a8539147a 0x79c0ea82768093 0x1f44438861104f6 0x178c024813d095e) (w 0x5ec0c38189001e 0x64420085cb0dae 0xf6a030c18f031a 0xea42fc824d0906)) (q (w 0x1b7c19580610c62 0x1b5400781070232 0xea402485e280d7 0x6340c88189001e) (w 0x67420c4049831e 0x2dc0dd84f90c46 0x178c36f83db0742 0xc4c024820900c2))) (q (q (w 0x104035814f00ce 0x1b540b4800f0dae 0x3241fc82fe8083 0x1864dc83de8093) (w 0x289c1268a750a72 0x10242dd86270092 0x6340c781a90c9a 0x10403285c90322)) (q (w 0x10636a86e30312 0x121419184971345 0x134c0ec8463098e 0x1260d480971512) (w 0x73416281c7018d 0x3c03985b50ec6 0x25bc2434065849a 0x189c0d4806080d7))))) (q (q (q (q (w 0x6a403540618812 0x12da039c4090c4e 0xc7414c864b0a72 0x124030807308e2) (w 0x41c008800f00ca 0x172c128824d08fe 0x189c32685af0802 0x4644f781b30812)) (q (w 0x1ec0b480e9029e 0x14e43c340498082 0x11c424b831d0502 0x1024313804900d6) (w 0x6cc126825504a2 0x53c08380110352 0x10403d816901d2 0xa0421182cc8093))) (q (q (w 0x1a7402184c680c3 0x82402284d3103e 0x1c3c0e781d1147e 0x1c1c369844f0702) (w 0x3c37f80610e26 0x1a74016813a8087 0x1c4c021827d008a 0x1bfc369870700c2)) (q (w 0x3c02487030e0a 0x53c08c810713de 0x10403d816901d2 0x186c2a287748087) (w 0x1ec0b4814f020e 0x28040fc404981d2 0x25e41e68469039e 0x41c08c80430092)))) (q (q (q (w 0x1ec4f78169029e 0x1c2a024c04101d2 0x10402180490c36 0x188c4d2802a8083) (w 0x4ca021c0b709f2 0x2cc0048043011e 0x29c08a81690746 0x39c1ed804101ce)) (q (w 0x72416740418082 0x13a021c09d0a72 0x38c0b484b9077a 0xa4a024c041008e) (w 0x1dc0b4815b00b2 0x21dc1908050809f 0x4dc1df80c3009e 0x2dc1be84b9082e))) (q (q (w 0x1dc0b48049038a 0x11c0718057022e 0x9e415a40498082 0x45c02b800f026e) (w 0xab401a404f82d2 0x297c45b4035832a 0x2640ad81ef005e 0xd409b804f0086)) (q (w 0x45c02b80e30092 0x1040018077008e 0xb7c1db402f82d2 0x289a01ac00300fa) (w 0x193422985bb0536 0x42a020c7750352 0xd4394802301aa 0x4643a583970082))))))) (q (q (q (q (q (q (w 0x1bb403d8669020e 0x574365870d0eca 0x3c009813f0212 0x9c2011c44902a2) (w 0x15ac05681d10482 0x93c14d81b100e2 0xd62d7829f04a2 0x89c29d81ab0795)) (q (w 0x324386874b072e 0x4c0118611008e 0x4240ae86cb001e 0x21543bf40418892) (w 0xf44015809b07d2 0xe4418b80f501ee 0x1dc20b841902e6 0x15c4f980470192))) (q (q (w 0x1041488605022e 0x57436580230c22 0x544009813f0212 0x6f2011c00f0892) (w 0x45405e89eb011a 0x8d40e5800c8083 0x23404889c509f2 0x1df402080b903ea)) (q (w 0x19c32681b10412 0x8c05080dd05c2 0x4240ae86cb0e1a 0x11243b286ed027e) (w 0xc3422a400d82a2 0x15343c04023884e 0x67a020c5070a12 0x10843078a270902)))) (q (q (q (w 0x15c42ee80930c42 0x14c12340438316 0xdfc0db8043043e 0x196c3b286ed0082) (w 0x16ec1c788530802 0x1cec1f883f70c9a 0x10e0f1827907d2 0xdfc24b84f90ef9)) (q (w 0x10ac02083630412 0x12dc09e82790086 0x1484200865b0b96 0x10e14084f48083) (w 0x1bfc381841d0e15 0x13e28883708093 0xbac0eb85d90335 0xf5421386050886))) (q (q (w 0x11f439040518522 0x102406986010ab2 0x1c3f240498092 0x14e223876c800f) (w 0x278202cc26304d1 0xa3414782a70202 0x2862030c43704f2 0x2052032c7df1102)) (q (w 0x1ae38887870502 0x1cba039c01f0025 0x1f639686ff0a62 0x25642a6830b1061) (w 0x24743ca83708113 0x13dc2788209092e 0x23bc1b8408b8a12 0x19ac2e9865d123a))))) (q (q (q (q (w 0x22c26683990cda 0x8a2045c5090502 0x296c112808f85e2 0x95436e87430a56) (w 0x1943f640918e9e 0xfa4039406589a6 0x26e0ea81ac8133 0x2761b28431074d)) (q (w 0x96c2b8821104e9 0x18c438940af813a 0x69420c40b18b52 0x90c13a40b3823a) (w 0xc2c17481b8817f 0x1aec53a85070c56 0x9fc28d854d0b32 0x1b4c029827904fa))) (q (q (w 0xa52029c25d04c2 0x28c01580550942 0x15608d8417074a 0x41c18184fd0959) (w 0xe440ea84170826 0x1564c580548187 0xfa062c2f308a9 0x30409c403f8a0e)) (q (w 0x1d84374809a818f 0x9b42c5409b8eea 0x15c432086570766 0x102441a827b04fa) (w 0x1ab40bc868c8197 0xbe427740e58eae 0xb62073c4d30f8a 0x86447540f186c6)))) (q (q (q (w 0x14cc28980b681eb 0x97c07a40f78f8a 0x28f207ac49f0382 0x1dbc05b40fb852e) (w 0x144c01540b781f6 0x3fe380841681f7 0x406257824d133d 0x3e2084ca0b086d)) (q (w 0x2da07cc2791136 0x2de24f80f708ce 0x28c2085c5c30ef5 0xf0426d8537025e) (w 0x144c44d849d0742 0x179c4ae802b009a 0x141c1c882aa822b 0x62208bc5010a0a))) (q (q (w 0xf6c48380b5063e 0x129401540b58742 0xcb205ac0b5117e 0x46e1ed83df0742) (w 0x1d6208ec7010f4d 0x51c2c0400d801a 0x8dc53b407580ea 0x141c2a8412181ae)) (q (w 0x100c202822d0976 0x11b2091c38f0c66 0x67c2824127886a 0xa144a283ce825f) (w 0x4de2008665086a 0xc1c21380f10fd5 0x1d42078c2910c2e 0xdfa09cc6b507ea)))))) (q (q (q (q (q (w 0x89c2848a270602 0x4fe00780128277 0x7604f801d05cd 0x6aa04fc0810acd) (w 0x3ec29b4141872e 0x286400340fb894a 0x1ce1f58072800f 0x62a0a3c31b04e1)) (q (w 0x1334296415b840e 0xc6426584c3039e 0x1ddc2dd8a9282bf 0x1fb43c182270c9a) (w 0x39c1af417388d2 0x5e61be807f01cf 0xd20bdc0d700d1 0x156c3a441878bfe))) (q (q (w 0x89c284813b02be 0x19c4402865d08d2 0x172c2e685cf0fde 0x1dea0afc5310502) (w 0x5cc0af82550366 0x35c0bb415f84aa 0xbc12487bb0026 0x1dec34a84c90352)) (q (w 0x2094140807d0ee2 0x82c10685cb0b76 0x18c4200864d027a 0x57c12a817308f2) (w 0x19c432e813a80fb 0x14c42e585cf0fde 0x95403e87570ebe 0x19c0da407d82e6)))) (q (q (q (w 0x4ee083826f029e 0x4ec111826d0639 0x1eec12480c901ae 0x193422a85bb0932) (w 0x5443b8877b0352 0x115a0afc255027e 0x4ec18e417784aa 0x92406480d70277)) (q (w 0x19342dd81a90f76 0x63612a810f041a 0xfa40b9817702bd 0x6320afc07d027e) (w 0x1d4c3ab875f0502 0x1f40a8813f02be 0x29fc1a8407d82e6 0xaf400d872d090e))) (q (q (w 0x2940fe80c90306 0x170c125803d020e 0x18ac176822708a6 0x944127820b0b32) (w 0x1bd409e85a90946 0x10042e582810eda 0x17c4326857b0b76 0x6e20486270522)) (q (w 0x32406b820d0275 0x16ec124810f048a 0x442fc410f8c9a 0x74c04f82e100ea) (w 0x112c208872d00ce 0x1b3c087829f006a 0x17ac0ae81650bfe 0x6c0a8800f027e))))) (q (q (q (q (w 0x172c2dd857b0962 0xa0452684010c9a 0x1bd43b687870ef2 0x6e0b9807d0eba) (w 0x1d630f82550455 0x1d403ec4690211 0xcd434a413b8036 0x57612a8479095e)) (q (w 0x6c20085cb0562 0x554072413b8276 0x9540d940e582b2 0x39430f86c882ab) (w 0x6c09d844902aa 0x118209dc78301cb 0xa0425784a30aae 0x1cb422e82a282ab))) (q (q (w 0x17fc2d8803514e6 0x5540a8813f021e 0x15ec03e87870502 0x100432685cb0b76) (w 0x1de43b686f5149a 0x6e00d813b01ca 0x14e429b89851151 0x5fc06b816c806b)) (q (w 0x6a43d7824b0bfe 0x1eac015407d84da 0x44406f40e593a6 0x17fc05682fb0022) (w 0xff43a685e3144e 0x27c34086f10012 0x5c47c80e50026 0x16ec2d7838f08d2)))) (q (q (q (w 0x6c20488350c9a 0x11d423785008023 0x17fc06b80de81cb 0x93401a8013021f) (w 0x289c12580ad0992 0x1ddc1fe872b05ea 0x16ec2d786f10ed2 0x4420488350c9a)) (q (w 0x61c51340118036 0x8b424b89928223 0xf6c1618391090e 0x16ec12580c907be) (w 0x4ee20486270c9a 0x3240acc1070579 0x92c25584530d62 0x1e141fe82810086))) (q (q (w 0x19342dd82270022 0x49c21181128087 0x163c26780a50622 0x114c105820d049e) (w 0x2b4125809d0992 0x1cac14085a9095e 0x1e14378877707fa 0x16ec41a80e50086)) (q (w 0x172c30986650b5e 0x10043268409044e 0x10e00884b50eb6 0x4fc06480d50439) (w 0x4ba0afc57b0b76 0x15ac06f86210736 0x6a40d3812f8ae2 0xf841258251049e)))))))) (q (q (q (q (q (q (w 0x5fc0e8810702be 0xa042e18453007a 0x20d411380e50f0a 0x193420485bb0af6) (w 0x4425a8043027e 0x209427a803a8087 0xee22d816b02de 0x37a0b2c10702bd)) (q (w 0x92c2ff80d7007a 0x4c14084af015a 0xec3c286f107fa 0x16ec2d784010b96) (w 0x89c072864d0af6 0x10c0088409106a 0x6a452e86ac8077 0x57c1f0824b04a6))) (q (q (w 0x170c229817f020e 0x89c07287850502 0x10242dd88350076 0x4600880430c9a) (w 0xb6a01dc4cd066d 0x17fc06b80df03a6 0x2b4126813b0026 0x1d440d48a270496)) (q (w 0x16ec2d786f90ef6 0x20d411380e50c9a 0x4dc08940438812 0x108c276416d8e86) (w 0x5ce20086650b96 0x5b40b9813b0ead 0x29406f80d70026 0x7ec2b5824b0b1e)))) (q (q (q (w 0x93c229803d02fe 0x170c105820d049a 0x10c2d484af0502 0x34411380e5002e) (w 0x10042e5801108d2 0x20d4326857b0b76 0x1f20bbc01b0812 0xea43d7822f04a2)) (q (w 0x19342dd85af0702 0x94c069867680fb 0x4e609c86b50c0e 0xa04141815908a5) (w 0xc42067c841019e 0x89c2e188db0076 0x33c211813f072e 0x5c021800f013e))) (q (q (w 0x440bb846901a2 0x594193403b8036 0x1d4c14084530c9a 0x89c021803b0dc2) (w 0x5dc23480d1002e 0x4444c80110036 0x25244c4802a8077 0x94c06983dc813f)) (q (w 0x16a42e286b4819f 0x2b4087824a81a7 0x35c03680be821f 0x2b2036c09d0bfe) (w 0xb2451385ff00e2 0x1cbc37c877b0352 0x17fc0bd824a80e3 0x5fc0e981fb13ee))))) (q (q (q (q (w 0x12bc2e185a9049e 0x172c11380e500e2 0x19342dd85af0802 0x7e41818409106a) (w 0x25ac04f801312e6 0x11a4084803b0036 0x5cc0b6409d8022 0x27dc12580a50b26)) (q (w 0x5fc0e981fb08a6 0xa042d4824d049e 0x10c07284af0b86 0x16ec20085cb044e) (w 0x27e20488350c9a 0x81c05fc0d70025 0x93c22989f7006a 0xa042d4824b049a))) (q (q (w 0x1d0c39b8227095e 0x27c37087530ebe 0x16ec20085cb013a 0xec20488350c9a) (w 0x4423481090036 0x7fc1a78a3a813f 0x57c188824b089a 0x114c2628107099a)) (q (w 0x170c140817f039e 0x25cc0fc830300e2 0x16ec2d7822701ca 0x20d414885f10c9a) (w 0x11a4084813f0812 0x1c604f80110076 0x93c0d3815b108d 0x57c42b824b04a2)))) (q (q (q (w 0x5fc0e88453020e 0x89c02185c30502 0x19342dd80710d02 0x27c0078409106a) (w 0x6c00884690212 0x1c8c39b811080e3 0x4fc03886e10ea6 0x19342bd85bb013e)) (q (w 0x209427a40718076 0x116c0b7816b0d6a 0xe2c23c82c6813f 0x172c01a8459049a) (w 0xd620488350802 0xf40bf81fb021d 0xa042d485c3095e 0xd4009809d0086))) (q (q (w 0x15ec41a822701ca 0x10242e585af0b76 0x11a408484010c9a 0x1c401d80110036) (w 0x4453680708023 0x1d6c44e82328023 0x6c017822a8037 0xcc3c2401b84aa)) (q (w 0x95400d84b313ce 0x6e3c180750f06 0xf3414e81ff0361 0x5f410e8107085a) (w 0x32406a8a2701ca 0xf842dd857b106a 0x89c09f864d0812 0x15ec0f0846a806b)))))) (q (q (q (q (w 0xee14085d30b76 0x6c021c2550069 0x1a41cd850480e3 0x92c2ea81a7033e) (w 0x7440af818b0ad6 0x10b4138803d020e 0x93c2dd857b106a 0x1934204829b04a2)) (q (w 0x1bd43b68227006a 0x12d400d813f00e2 0x139200dc01108fe 0x4c23b8027011e) (w 0x1d7c37c8695005e 0x14c436c820b104a 0x9543188197080e 0x100432d85cb08fe))) (q (q (w 0x82c52940278022 0x126c33f8251049e 0x12d429e80610d9e 0x39420085cb08fe) (w 0x1bd41138409106a 0x64c26a811a80e3 0xc6a03ac02f01c6 0x29403a819f017e)) (q (w 0x7ec2b8824b0c42 0x82c106824f039e 0x12bc2e186930962 0x1ac1ab8281123a) (w 0x1bd43ae80710f0e 0x15ec41a80e5004e 0x193420485cb0b76 0x11fc25a82270802)))) (q (q (q (w 0x572013c01b0022 0x1f8c251406b832e 0x1e1c03086cf04fe 0x10042e5806b02aa) (w 0x9e00d8011004e 0x482030c0831519 0x35432887a3007a 0x12bc1ee803b0b96)) (q (w 0xe9a035c281044e 0x35c11e407183be 0x54c12b80a880eb 0x1a42c88113024a) (w 0x5fc0e880750002 0x9e42168271007a 0x14041cd850710fa 0x20d407285050426))) (w 0x193420485bb0af6 0x89c09f847f096a 0x6c013810908c6 0x18022))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139104865837111),(3,69823362217048873356296358),(4,1966227),(5,98967590600843),(6,128657893703713),(7,1761313),(8,15772467255),(9,1753174),(11,129207784661199),(14,4726370954754116574936580775616654),(15,15503909071),(16,8523413693231168536719),(17,72844274430684240670031904),(18,8486430059414795190286),(19,136355212877856),(21,14228750536),(23,123159732002961),(24,442401),(25,1139477232084254752),(26,3758546977),(28,14698602643),(29,238052656480311),(30,172627352502283),(31,134704871694378),(32,579392512302747952907630862368),(33,8120623137),(34,247617327665864939714549907481),(35,86321730297995),(36,8486484171880764465177),(37,1121528812594897041),(38,1139547610761756872),(39,7626485627525147442402328003878946),(40,252569994738786168058883457056),(41,511826721715092466597294806202888099405878),(42,5132063720829662211352392331665555),(44,175929980854297),(45,9187564043223227007144),(46,6936754982421794078859),(47,12415533088),(48,129207314800775),(49,11585672299648100302898),(50,9335169526511544107165),(53,2535563674575753403050101716566048),(54,32156492806943437225093704535551025915831311851530),(56,34714588987921686475048506155065650015301336842272),(57,1040445319886348313),(58,1396163716932059143),(60,616563960638471740636719923232),(62,3800479686979351871520),(66,307039356319764441765379637276),(67,16175079636),(68,5132063720829662211350192033341590),(69,8892267460978094571552),(72,4193019256106993500821569558529888520876949536),(73,1824012830304206920),(74,120410079911963),(75,139104395567159),(76,1040445321497026649),(77,6125867125758188046367806036770860),(79,1135030809477439520),(81,132505379938511),(83,707147614735442062),(85,1139547611097522345),(86,117276946786430853025415202),(87,479138343840596640478122039811007288967193),(88,138546585665568),(89,71032472544650931802972314),(90,76171514154726668554133708),(91,1139547611097522321),(92,720662262310920332),(93,596734554919356978718689050764),(97,199026302345299),(98,2454424128408890953772322569682978),(99,7859159738452213440652),(101,7342539321923370109861571934355490),(102,139104932995150),(103,562997785868369945),(104,139104932995279),(105,9297843613622979657760),(111,1751918947952836614),(114,24831107122),(115,626472622171607642006022119566),(117,120410215088275),(118,123155503128600),(119,2751725593),(120,623992812456807693926334660640),(121,98967590600871),(122,75264524642109967228846224),(123,9335174030111172001937),(124,1139547611097268285),(125,9335174025712856826040),(127,9298280541963484356762),(128,11807037735987982606368),(130,524942495822559030177147486344),(132,139104396075234),(133,1135033556780073002),(138,76473745627646923850342615),(139,111834825833358228938571826),(141,1040451924875903126),(142,76171514199767063679688911),(143,16107921555),(145,626454483339946423240492400667),(147,1711436585126076445),(148,3166841946426044148029137236295895989476368410),(149,86322065752118),(151,4125782158401425161727943614023178450823626758),(152,1121528813870399661),(155,1121497470674411549),(156,623987671865369353932830597170),(157,75263565199681321209053222),(158,4026990624),(159,704545),(160,9186888424105894625302),(161,131951596593175),(162,1121528813870399654),(163,61483163724322289362919012071867826182),(164,17614339990117884059277381986131656736),(165,31133529438102815655477258),(166,14942425704640249831496),(170,11807033232387952582688),(171,226503153680413),(172,932329245572735003),(173,247615512838131851835461558278),(176,436897547668365329),(178,130869909569815023490129943),(185,1121465033202294816),(186,11806925099258993901600),(188,76473708761182573487054993),(192,9335174032310597722319),(194,91819019944070),(196,124804368777350),(197,14905419600110310195234),(199,95117554827398),(205,14315123814493904920648),(215,11275657350),(242,16644243513),(243,4575283464424284102690),(246,1058470170803470504),(249,1121528813870252205),(259,1824007879146037254),(265,1666456662804455479),(268,9187564043223025680528),(277,131951864774688),(280,1116975727226069046),(287,14698537099),(300,981870487184031777),(307,1085497266461343889),(308,175925618778137),(323,1441220608355901472),(325,13355924651156800397354),(328,428),(331,1085494517749325969),(338,9298280541963484356810),(339,175925887369248),(340,175934275977248),(345,11807051250635356586016),(346,136355548463136),(348,129207314800774),(349,138555176919241),(351,9335174029561348849864),(352,166031557738513),(359,136904768290968),(361,270246217433481242),(362,132505044328583),(366,14430101639),(375,30239388606486),(378,1966131),(379,371),(387,1585320401323098144),(391,114363102445713),(393,436892599731879950),(397,916105249783138020770990669830),(410,16175079569),(427,175930249314321),(441,124528251687765581851000857),(442,53332421509149),(443,1139531116543705242),(445,126453501190160),(448,4026925088),(451,1139544861982433437),(452,1085497268072161425),(455,416),(468,3758489632),(486,3691331610),(489,1540279456911376406),(490,53332488683552),(496,30790016974870),(498,139103993348269),(512,413),(515,1441218405239021600),(516,420),(517,424),(520,3221569574),(525,76171514199764864320848078),(527,175925417476121),(531,53332220182560),(532,175925081907217),(533,53332488618016),(539,139104396075196),(540,335),(543,12322888965331752706065),(544,12987052816778052313120),(545,1540281106246066246),(546,7181140018),(554,66527433523256),(563,1917155),(564,1884387),(569,138548934541344),(572,3758358545),(583,9298280541963685781730),(584,12987052816778924843040),(589,175925618802717),(593,1441288229864570912),(595,1121530463137374361),(597,131951059501088),(598,7181058074),(599,175930249510944),(601,1117024664017354841),(616,7181139994),(619,9187564045425672847533),(622,129207784661197),(626,544988887064903712),(628,9298280541963685331113),(629,1135039063399170220),(631,9150670557827942711496),(634,32989040082969),(655,138554908508340),(666,131953476337832),(674,7181099034),(675,1062978718233239690),(683,136354542657593),(684,50033685356566),(693,14315123789751604543522),(699,689133216293068935),(701,3547451),(708,3186967),(715,3514653),(717,139104932503705),(723,75264524642054434038972448),(724,8389001248),(727,3547439),(728,136349642858551),(733,3547447),(737,8389017642),(745,3547457),(753,131951194357894),(758,1116981226327212048),(759,3481935),(765,100953939941839588544659470),(767,1396163716931960851),(770,3514711),(774,3514715),(779,3514721),(780,563003285842886688),(781,15503908999),(783,1843357),(792,66524144861216),(793,3416427),(795,3481963),(796,123155772538913),(797,128658296299574),(802,544988887132012576),(803,544988887400448032),(805,1360145918250639408),(806,432),(820,720660613043462279),(824,3383667),(831,6509953053),(860,138554571636778),(874,80273610948662),(876,1441218404903288849),(885,1085494517682217105),(896,1135044011470151891),(909,1504311682318065678),(923,126458870366247),(938,1008905284121591904),(968,126454307012669),(976,1558296054712688714),(977,3383611),(980,1558295504688332826),(988,166033436835854),(989,1396182408629731366),(994,1139543212648366288),(996,132506252337312),(1003,120410416455834),(1007,139104395567261),(1009,1843345),(1013,1135030266030686301),(1014,1139547061341741282),(1015,3383607),(1023,1121528813870096557),(1025,1117015867252219958),(1028,1139543212648366256),(1035,1139547611097473208),(1042,16912711741),(1045,1008923428546789520),(1050,3449203),(1053,3039553),(1067,170428060852246),(1069,1121528814205984944),(1070,70730241085243671794827402),(1074,129207784136843),(1083,139104597450987),(1089,16980582581),(1097,199018853261410),(1101,139104932765884),(1102,16107307057),(1105,1747451634491203618),(1127,16712106153),(1135,127007620407462),(1136,16980541613),(1142,84122774093878),(1156,114363102478471),(1161,136904701657257),(1163,136905574195431),(1164,129207314858189),(1166,175930249445408),(1168,1711436585998450748),(1170,1121528814205984976),(1188,138555177181385),(1189,139104865845460),(1195,127008224501961),(1203,14698496157),(1209,15772377227),(1210,129758144512172),(1217,130306826453197),(1221,139104865886413),(1223,8634062632476437233868),(1227,136904701452405),(1228,127558852821160),(1230,136904768807138),(1231,136905372786872),(1235,1121523315976560841),(1260,14698586259),(1262,136904701190297),(1275,1819509228529131554),(1277,14698496147),(1278,139104596959389),(1286,968388282986668167),(1287,203417436569655),(1289,9334867740801054752921),(1292,124806650757288),(1299,170428060852262),(1300,127007553347719),(1307,9664118833),(1310,1121528813870399656),(1311,15703916587),(1317,1630433370859986986),(1319,1085495067438088337),(1323,136355146301483),(1326,1843353),(1330,136354543042617),(1332,1121530463808970936),(1334,1843233),(1335,136353266909241),(1339,1666385744304463927),(1345,16108044331),(1346,131951596675105),(1348,1139543212648317100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394469 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf400dc1d1025d 0xa042e18251049e 0x10c37a8787006a 0x15ec41a807501ca) (w 0x12d432684090b76 0x11fc0008227027e 0x312000c0270022 0x1bc4259820b04f6)) (q (w 0x9e12a8631027a 0x12cc27282f108a9 0x95400980270eb6 0x199403882a6804f) (w 0x56a021c5cb0c26 0x1d4138827303a2 0x14e2034c7ef0f46 0x25cc2a3407181f6))) (q (q (w 0x20e26c83150a9e 0x166c13c84f50d61 0x129401585351136 0x448983e51332) (w 0x220c50c408f8022 0x4041808f013b 0x1c612680708153 0x89c2808507119d)) (q (w 0x405fc409106a 0x1344cb8500818b 0x2a4026c4db044e 0x118c20480c5106a) (w 0x40088083011e 0x8ac01786908107 0x144c29b824d08f2 0x25d2047c4d90056)))) (q (q (q (w 0x23e4ab808f07ca 0x1d342cd81430281 0x448982270a6a 0x23c1f280130022) (w 0x23e04180010022 0x102441a8227022d 0x2a623180010022 0x2a400982130e99)) (q (w 0x102441a8083011e 0x202407b82188107 0x4041849f012e 0x166c29a40838022) (w 0x448983e5150a 0x18e2047c0830022 0x25e28a859b13fa 0x40b189dd01d9))) (q (q (w 0x2862054c0830022 0x246404b80a9009a 0x102441a8463001e 0x40088083011e) (w 0x4fc1098258809b 0x102441a8a0e8153 0x286426d8386818b 0x3b40628507094e)) (q (w 0x134054809702c6 0x23c2318409106a 0x13604180110002 0x1d52038c0710069) (w 0x404b891307ca 0x23e02680830022 0x44000891900e1 0x84a038c083001e))))) (q (q (q (q (w 0x23c038874305ee 0x136041813f009a 0x60407a84630189 0x1f1407b85330a0e) (w 0x20c007804d093e 0x1a007c0110002 0x220c07981ed0632 0x1e08a83e51226)) (q (w 0x1254191835508b1 0x220c00580f303da 0x13644ba404d9226 0x1e1f28007009a) (w 0x2fa026c5070189 0x4007800708c6 0x93409e40718022 0x1c038809c8107))) (q (q (w 0x1c60088001001e 0x1c4231804d11c1 0x44000800f000e 0x1c2758974800f) (w 0xe44328184801f 0x123420d802901fe 0x3c24f8145023a 0x137400880070002)) (q (w 0xf3404a8504801f 0x13042048835044e 0xc6a014c463039e 0x143c48e85c3041a) (w 0x1d420085cb0f0a 0xe6c280864d0b76 0x102441a82270a0a 0x93c1288146809b)))) (q (q (q (w 0x19342bd80350536 0xe6c1138409106a 0x89c02680750a0a 0x193420485bb106a) (w 0x3c05a801308c6 0x1360088001000e 0x245a038c4bf0549 0x85c0158a190a2e)) (q (w 0x249442d82bb071a 0x1c007804d023a 0x13403880110002 0x3c00880070002) (w 0x3c01484c68057 0x1412014c02b062a 0xe44204883505ea 0x3c23180291306))) (q (q (w 0xac18a82a50056 0x3e00380110002 0x1e12014c1390ebd 0x10a015c74d02e6) (w 0xf9c127825100d2 0x89c0a483e300d6 0x1d6a021c4230502 0xae00380010056)) (q (w 0x9c401e817f0035 0xd414d824f04a2 0x15ec41a807501ca 0x4fc32684090b76) (w 0x12d4015801b844e 0x3c015c01108fe 0x1a621185a6809b 0x267c4ee826500b5)))))) (q (q (q (q (q (w 0x1aa434c804280d7 0xa406786a50d4e 0x7c009822700d6 0x1c23f84b50692) (w 0x44000804d001e 0x38c38083da8053 0x34c10580448087 0x1163b886f90d6a)) (q (w 0x10c00982130835 0x1d442048835008a 0x4008875f0e5e 0xa4026800f000e) (w 0x10042e58100801f 0x1340008011001e 0x11fc25a801a801f 0x63a007c011001e))) (q (q (w 0xac11f8061023e 0x174c154401b801e 0x1d441098651133e 0x1a9406387ea8053) (w 0x1d0a015c5a700d2 0x41c338802b14ee 0x33c48e82d30b96 0x4c23180290502)) (q (w 0x28c098820903e2 0x7cc26b87ff003e 0x44000801b023a 0x1b3200dc00f000e) (w 0x4f4126802f026e 0x1c3c282810956 0x1b412540298002 0x184c2dd81fb03a6)))) (q (q (q (w 0x16a42e186f10ed2 0x4c39584010c9a 0x89c3ad87850052 0x29a2014c01b000e) (w 0x854415851f00be 0xa40f984d70412 0x1c00880010036 0xae200dc00f0332)) (q (w 0x5fc097402980c2 0x1d401e80e504e2 0x20d414d824f04a2 0x102401a85bb0af6) (w 0x89c09f84b50c9a 0x6c00781dd08fe 0x1f8c255400f8022 0x3c003861f104a))) (q (q (w 0x9340b584728037 0x4400d899f08b6 0x29b4000800f000e 0x101c0314001801e) (w 0x19342bd84010b96 0x1df2003c2270002 0xa64513400f8002 0x89c22281a90c96)) (q (w 0x16bc00787770023 0x42a007c64d0b76 0x6e11381d50022 0x1532015c7d7057d) (w 0xbc44e403f807e 0x1b343c18631004e 0x9e23f82b504fe 0x59c509805d0015))))) (q (q (q (q (w 0x28a448986b10bc6 0x10ac1ea836300e6 0x269c015874d0246 0x2e004810708ce) (w 0x226c015c3ab082d 0xc2409187a0808b 0xbc00980450e9a 0x2c39582c10d22)) (q (w 0x9fc3ad86cd0012 0x1514222810704f2 0x16bc013877d03aa 0x89c148860d0c9a) (w 0x9fc30f86cc8013 0x3c004877d088a 0x1ae2004c2270002 0x89c004877d03aa))) (q (q (w 0x2f41d540098002 0x2e20b8135077a 0x2a0c2a2816505dd 0x1bc411380e50efa) (w 0x420488350c9a 0x7418740098012 0x36a007ca4f06fa 0x15ac011858907d2)) (q (w 0x1c318827d0412 0x19342dd87bb0032 0x66004822707c2 0x4c00ec3e90065) (w 0x289c39b837b005e 0x19342dd825508f2 0x1541bb802a804f 0x11fc00f80130122)))) (q (q (q (w 0x262c19289668057 0xac04480130122 0x29410380df006e 0x228c0c583cd020e) (w 0x3240be81a703f6 0x89c42b8a2701ca 0x185c013847f04f6 0x16ec200865b0522)) (q (w 0x82c20488350c9a 0x4f413c8631041a 0x423382550012 0x1adc0528018804f) (w 0x9ec42b85450d8a 0x8c02083fb04fe 0x4f4000802702ea 0x16ec20085cb04aa))) (q (q (w 0x83410480090c9a 0x1fc00740198c62 0x1dfc0088778801f 0x6432685bb0b5e) (w 0x7c53740238002 0xbc34984790582 0x82013c64d0b5e 0x324010c14f00fe)) (q (w 0x215c34985ed0342 0x19342dd8479144e 0x62c103874e8057 0x16c412881670016) (w 0x9c00980750056 0x9e413e827b020e 0x119c00382270a8a 0x295c37a877f0eda))))))) (q (q (q (q (q (q (w 0x400c864d0b76 0x1a005c1250046 0x6400586cf04fe 0x6614d84448017) (w 0x34011c035044e 0x2e000800b004f 0xf3410383350d11 0x69c0fd818b007e)) (q (w 0x89c51380e502fa 0x102441a864d0b76 0x82c106827904f6 0x2c3188479027a) (w 0x1b3a015c2550012 0x2c003827f0c3e 0x95401a800b8056 0xac011877e8057))) (q (q (w 0x28f2005c0010016 0xc92011c4670156 0x3e44b3800f056e 0x1d240178169008e) (w 0x7ec4fb83cd040e 0x1a34364827b0412 0x5f40d481a70192 0x11e424d813d0752)) (q (w 0x10042e58a2710ae 0x89c072864d0b76 0x2c0048409106a 0xa6401e402b8002) (w 0x35c2ff807d01be 0x1bb4056813b0026 0x16bc0d480110496 0x394326857b0b76)))) (q (q (q (w 0x9342048835044e 0x37402287488023 0x540a7820701c6 0x1ee4208816700ce) (w 0x9f414c87910316 0x12b4222810704f2 0x1dd437486ad03aa 0x93c12982510022)) (q (w 0x411380e50056 0x102441a864d0b5e 0x2400080230016 0x226c04340158016) (w 0x2c00a813d04f2 0x205c00440238012 0x2c011824d002a 0x89c00c80350017))) (q (q (w 0x116c0058001001a 0xea005c00b02a2 0x27a006c7750022 0x4600580070502) (w 0x6c3c0800d0565 0x16ec2d784010b96 0x36000800b0c9a 0x2b401e85ff01bd)) (q (w 0x1dd401d82810352 0x1d400d86ed0f02 0x3409f822701ca 0x16bc2dd857b106a) (w 0x4005864d0812 0xbc0b48020801b 0x215c34a81a10192 0x1e1c12a86d90f76))))) (q (q (q (q (w 0x89c1408825020e 0x3423380070a8a 0x172c159864d0b76 0x44000800b0802) (w 0x1c0008026800f 0x4453680068023 0x24233848e800f 0x4003800d0016)) (q (w 0x1aea003c70f0003 0x11e2004c5570936 0x5a40b3868303ca 0x2e000812b029e) (w 0x4341ba8129060d 0x9fc33f849b084a 0x172c14886170b2e 0x39c389400d8802))) (q (q (w 0x191430c83630023 0x3435d800b0462 0x1c4438386d3000e 0x5600082b90e06) (w 0x1c141bc81550021 0x10042e58007002a 0x56434e40118002 0x9fc02c84d10946)) (q (w 0x4388800b0d76 0x4a005c4010b96 0xb0c34e83d301c6 0x19141b1835f06e6) (w 0x181420087110462 0x1f2200ac0c90522 0x54382861f0012 0x1c008870d0016)))) (q (q (q (w 0x2600084010b96 0x80c10281d30295 0x83c13d827d0142 0x20434184a30daa) (w 0x16bc004806700fe 0x1c1c200864d0b96 0x3a004c0010e16 0xbc0b480b10412)) (q (w 0x10dc389400b82f2 0x1a0c251835704f2 0x2c40180f08023 0x2e0bc87110892) (w 0x1c4c00581550e09 0x440bc837d141a 0x13ba005c4010b96 0x4a008c9091496))) (q (q (w 0x5638884e505ba 0x104400a83790e6d 0xd8c1be8683041e 0x2c51f870d0022) (w 0xe3c004863305aa 0xc2004c0070002 0x26004800b8002 0x9e427f883b0945)) (q (w 0x10dc23185070dd6 0x1aec084887700ca 0x5241cb84250e26 0x4c01487030c32) (w 0x12d423f8349003e 0x1c4400480990da6 0x1c00087050002 0x27ec525894a8023)))))) (q (q (q (q (q (w 0x1c4c11f86d513b2 0x144514808b0e06 0x4c387863306c6 0xd2400f838f084e) (w 0x2404c870708fe 0x28fc38680010e22 0x2600880010e0a 0x1c3c09e837914c9)) (q (w 0x430f86bb04fe 0x2600080310012 0x4623380cd091d 0x1aea00ac0d10011) (w 0x3c2668169024e 0x824107868304ce 0x3e20085a90cca 0x1c4c034811d0e05))) (q (q (w 0x6e0b987028033 0x40048469002e 0x2400a87130032 0x8fc00d40178002) (w 0xe400d40198e26 0x1c4c16e80190daa 0x64008800e8033 0x1c1400b80150e26)) (q (w 0x2400383490002 0xe040b88a368013 0x435d87c904fe 0xc400380090c3e) (w 0xed404240098002 0x24840a689f6801f 0x462d482870502 0x16a4257820b015d)))) (q (q (q (w 0x19fc12e81e6802b 0x1c0c4b386bb0936 0x12f4145832f0606 0x18ec3868a3f1126) (w 0x110400887130fda 0x172c30986650c6e 0x1c2c38884010816 0x1b4c38387050dfe)) (q (w 0x2423480070002 0x200c110804e802f 0x9e430d8501054e 0x15242a781890a0e) (w 0x118c1c480eb12e6 0x5c23f810909a6 0x262c20488350cb6 0x185c22080110e26))) (q (q (w 0x100433285cb0522 0x1c1c38280090dfe 0x1c00087110da6 0x6e071811a8033) (w 0xec4153809313ed 0x97414b898f00a6 0x124400e83630662 0x11fc009880309ca)) (q (w 0x1c4c4c5865b002e 0xa4430b84410022 0x1bfc20086650b96 0x1b4c38387050012) (w 0x6400380010e22 0x794134869c8033 0x64017801b0d76 0x110400887131316))))) (q (q (q (q (w 0x100430b85cb0cca 0x1c1437f87110522 0x2400086d30e0e 0x3a00bc017000e) (w 0x10a432286470882 0x172c30983130b52 0x1004037820f06d2 0x1c1437f87110d06)) (q (w 0x5c00480010e0e 0x29406c400f87fe 0xd2c1b985890f52 0x15641b1819b0596) (w 0x200c27284910886 0x181438380070026 0x184c22082910c1a 0x2437f87050802))) (q (q (w 0x17ea00bc0010e22 0x1bc1b48279086e 0x5c01786830946 0x1aec22080110e26) (w 0x172c30986650bde 0x1c0c200840b001a 0x1c1c38286ff0e22 0x1c00480010da6)) (q (w 0x55c35d400f801e 0x430f81e50802 0x4018800f14ba 0x1bc1b4871a801f) (w 0xbc071868307be 0x2437f87050026 0x23405c40118002 0x23b405e80a701fa)))) (q (q (q (w 0x4ca00bc1670daa 0x1dc02380570176 0x4ac0b38007002e 0x4421f86830002) (w 0x17bc385861f0e0a 0x400486ff0816 0xcbc0f38380802f 0x28fc44980cb097a)) (q (w 0x1c4c084863b0e1a 0x1a74077841f002a 0x172c3098637002e 0x148423484010816) (w 0x1c1438386d30016 0x1bfc003800f0c3e 0xb8a00bc0010012 0x124c46f84370086))) (q (q (w 0x6bc23381f30ffe 0x244ee899d00b6 0x267c48b8239093e 0x2cc1714019800e) (w 0x6fc4a484e90926 0xb3c38180ab0386 0x127c4cf801900f2 0x24095801708fe)) (q (w 0x3c30f87050016 0x41200bc001000e 0x40c060812d0096 0x1ec01685770cd2) (w 0x660708167000e 0x26a008c4390021 0x1c4c21f899f086e 0x934117827904fa)))))))) (q (q (q (w 0xe042d485af0bde 0x44326840b08f2 0x2c00c8683041e 0x1c007861f0e0a) (w 0x5c00080090dfe 0x83c1b480248023 0xf7c34182c300de 0x4c017861b01d2)) (q (w 0x400486ff0e0a 0x2a2408c885c8027 0x2dc3ef84690092 0x184c00a86830e26) (w 0x100407781610b96 0x1a7400983c307d6 0x5c00180050022 0x1b4c38387050dfe))) (q (q (w 0x187c00580090002 0x13fa001c00f000e 0x42431d870d0186 0x14dc09b85070e26) (w 0x11a4003800d0e06 0x102c31b87070da6 0x4f41268409106a 0x3c00186bb04fe)) (q (w 0x1c12002c0010062 0x83c3418005066a 0xc435d827f0702 0x1600180070002) (w 0x1aec13f8083133d 0xc00780070002 0xb000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h29 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h108 h110
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have good : Claims4 f s2394469 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u23 Z1151 23) u31 31) u55 55),Z2281,Z3719⟩,⟨(R u79 Z341 79),(R u32 (R u29 Z1504 29) 32),Z2598,Z3899⟩,⟨(R Z615 u108 108),(R u98 Z1841 98),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4039 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,Z3384,Z4161⟩⟩,⟨⟨(R u65 Z126 65),(R u57 (R u29 Z1242 29) 57),Z2331,Z3774⟩,⟨Z406,(R u32 (R Z1627 u31 31) 32),Z2679,Z3928⟩,⟨(R u79 Z659 79),(R Z1899 u97 97),Z3071,Z4104⟩,⟨Z917,Z2091,Z3495,Z917⟩⟩,⟨⟨(R u65 Z221 65),Z1343,(R u63 Z2390 63),Z3817⟩,⟨Z498,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3951⟩,⟨(R u79 Z755 79),(R u98 Z1943 98),(R Z3198 u61 61),Z4123⟩,⟨(R u82 Z1000 82),(R (R Z2166 u108 108) u110 110),Z3593,(R u82 Z1000 82)⟩⟩,⟨⟨Z288,(R u32 Z1412 32),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3866⟩,⟨(R u79 Z543 79),Z1792,Z2794,Z3999⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),(R u63 (R u32 Z3271 32) 63),Z4141⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3641,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R Z2297 u61 61),Z3733⟩,⟨Z377,(R u32 Z1514 32),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u29 Z626 29),Z1866,(R u57 Z2966 57),(R Z4043 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,Z3422,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2337,Z3789⟩,⟨(R u1 Z421 1),(R u32 (R Z1631 u31 31) 32),Z2690,Z3932⟩,⟨Z694,(R Z1904 u97 97),(R Z3092 u59 59),Z4109⟩,⟨(R u23 Z935 23),(R (R Z2111 u97 97) u121 121),Z3538,(R u23 Z935 23)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),Z2435,Z3835⟩,⟨Z512,Z1763,(R Z2751 u125 125),Z3955⟩,⟨(R u95 (R u79 Z762 79) 95),Z1958,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4127⟩,⟨(R u82 Z1010 82),Z2177,Z3613,(R u82 Z1010 82)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z1441 u91 91) u96 96),(R (R Z2538 u97 97) u121 121),Z3875⟩,⟨(R u79 Z556 79),Z1799,Z2804,Z4005⟩,⟨(R u79 Z805 79),Z2020,Z3319,(R Z4145 u56 56)⟩,⟨(R u82 Z1103 82),Z2229,Z3671,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1196 32),Z2320,Z3756⟩,⟨Z383,(R (R Z1547 u93 93) u96 96),(R Z2643 u119 119),(R Z3914 u56 56)⟩,⟨(R u29 Z638 29),Z1881,Z2991,(R Z4048 u91 91)⟩,⟨(R u82 Z903 82),Z2064,Z3445,(R u82 Z903 82)⟩⟩,⟨⟨Z185,(R u18 Z1302 18),Z2343,Z3801⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z2697,(R Z3936 u56 56)⟩,⟨Z718,(R u34 Z1916 34),Z3112,Z4114⟩,⟨(R u18 Z972 18),Z2117,Z3572,(R u18 Z972 18)⟩⟩,⟨⟨Z244,(R u32 Z1399 32),Z2456,Z3841⟩,⟨Z521,Z1777,(R Z2779 u56 56),Z3960⟩,⟨Z777,(R Z1983 u55 55),(R (R Z3228 u110 110) u125 125),Z4132⟩,⟨(R u29 (R u23 Z1025 23) 29),(R Z2193 u59 59),Z3617,(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z588,(R u34 Z1811 34),(R (R Z2906 u119 119) u128 128),(R Z4009 u56 56)⟩,⟨(R u79 Z812 79),Z2041,Z3328,Z4151⟩,⟨(R u82 Z1114 82),Z2235,Z3686,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1229 u87 87) u96 96),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3763⟩,⟨Z400,(R u32 Z1617 32),Z2656,Z3920⟩,⟨(R u79 Z648 79),Z1892,Z3010,Z4085⟩,⟨(R u82 Z910 82),Z2077,Z3488,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),Z2349,Z3808⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R Z722 u110 110),Z1929,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4118⟩,⟨(R u18 Z985 18),(R u34 Z2137 34),Z3578,(R u18 Z985 18)⟩⟩,⟨⟨Z276,Z1404,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3854⟩,⟨(R Z533 u15 15),Z1781,Z2787,Z3995⟩,⟨(R u32 Z791 32),Z1997,(R u63 Z3265 63),Z4136⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3633,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z330,Z1500,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z597,(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨Z821,Z2045,Z3337,Z4156⟩,⟨(R u82 Z1121 82),Z2241,Z3704,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u23 Z1153 23) u31 31) u55 55),Z2283,Z3721⟩,⟨(R u79 Z344 79),(R u29 Z1507 29),(R (R Z2615 u55 55) u59 59),(R Z3901 u91 91)⟩,⟨(R Z616 u108 108),Z1852,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4040 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2053,Z3395,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),Z2332,Z3784⟩,⟨(R u1 Z414 1),(R u32 (R Z1628 u31 31) 32),Z2680,Z3929⟩,⟨(R Z669 u93 93),(R Z1900 u97 97),Z3083,Z4105⟩,⟨(R u23 Z922 23),Z2094,Z3496,(R u23 Z922 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1344,(R u63 Z2394 63),Z3823⟩,⟨Z504,Z1746,(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨(R u95 (R u79 Z756 79) 95),(R u98 Z1944 98),(R Z3199 u61 61),Z4124⟩,⟨(R u82 Z1007 82),Z2170,Z3594,(R u82 Z1007 82)⟩⟩,⟨⟨Z293,(R u32 Z1413 32),Z2488,Z3868⟩,⟨(R u79 Z545 79),(R Z1794 u97 97),Z2795,Z4000⟩,⟨(R u32 Z796 32),Z2011,(R u63 (R u32 Z3274 32) 63),Z4142⟩,⟨(R u18 Z1087 18),Z2224,Z3642,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 (R u23 Z1184 23) 32),(R Z2299 u61 61),Z3735⟩,⟨Z378,(R u32 Z1516 32),Z2623,Z3909⟩,⟨Z627,Z1867,(R u57 Z2968 57),(R Z4044 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3428,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u18 Z1293 18),Z2338,Z3794⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),Z2691,Z3933⟩,⟨Z695,(R u34 Z1906 34),(R Z3093 u59 59),(R Z4110 u56 56)⟩,⟨(R u23 Z936 23),(R (R Z2114 u97 97) u121 121),Z3539,(R u23 Z936 23)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2448,Z3837⟩,⟨Z515,Z1764,(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u95 (R u79 Z764 79) 95),Z1959,(R (R Z3225 u125 125) u128 128),Z4128⟩,⟨(R u82 Z1011 82),Z2183,Z3614,(R u82 Z1011 82)⟩⟩,⟨⟨Z304,(R (R Z1442 u91 91) u96 96),(R (R Z2539 u97 97) u121 121),Z3876⟩,⟨(R Z562 u91 91),(R u34 Z1800 34),Z2805,Z4006⟩,⟨(R u79 Z807 79),Z2026,Z3321,(R Z4146 u56 56)⟩,⟨(R u82 Z1107 82),Z2230,Z3682,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1199 32),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3758⟩,⟨Z384,(R (R Z1548 u93 93) u96 96),(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R Z640 u15 15),Z1882,Z3003,(R Z4049 u91 91)⟩,⟨(R u82 Z906 82),Z2065,Z3447,(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1306 18),Z2344,Z3803⟩,⟨(R u65 Z441 65),(R u34 Z1719 34),Z2699,Z3938⟩,⟨(R Z719 u110 110),(R u34 Z1917 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4115⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3574,(R u18 Z974 18)⟩⟩,⟨⟨Z249,(R u32 Z1400 32),Z2458,Z3847⟩,⟨Z522,Z1778,Z2781,(R Z3983 u91 91)⟩,⟨Z788,(R Z1984 u55 55),(R (R Z3229 u110 110) u128 128),Z4133⟩,⟨(R u29 (R u23 Z1037 23) 29),(R Z2195 u59 59),Z3619,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R u23 Z319 23),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z590,(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),(R Z4010 u56 56)⟩,⟨Z814,Z2042,Z3331,Z4152⟩,⟨(R u82 Z1115 82),Z2236,Z3688,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1230 u87 87) u96 96),(R (R Z2327 u110 110) u125 125),Z3764⟩,⟨Z401,(R u32 Z1618 32),(R Z2670 u56 56),Z3921⟩,⟨Z651,Z1893,(R Z3013 u121 121),Z4088⟩,⟨(R u82 Z912 82),(R u57 Z2080 57),Z3489,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1331 82),Z2354,Z3809⟩,⟨(R Z484 u2 2),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),(R Z3944 u91 91)⟩,⟨(R Z723 u110 110),(R u98 Z1932 98),(R (R Z3123 u108 108) u128 128),Z4119⟩,⟨(R u18 Z986 18),(R u98 Z2151 98),Z3579,(R u18 Z986 18)⟩⟩,⟨⟨Z277,(R u32 Z1406 32),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3858⟩,⟨(R Z534 u15 15),Z1789,Z2788,Z3996⟩,⟨Z792,(R (R Z2005 u111 111) u119 119),(R u63 Z3267 63),(R Z4137 u56 56)⟩,⟨(R (R Z1071 u87 87) u93 93),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3635,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 (R u29 Z1501 29) 32),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z612,(R u98 Z1829 98),(R u57 Z2922 57),Z4016⟩,⟨Z830,Z2046,Z3339,Z4157⟩,⟨(R u23 Z1130 23),Z2242,Z3706,(R u23 Z1130 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u23 Z1154 23) u31 31) u55 55),Z2285,Z3722⟩,⟨(R Z349 u87 87),(R u29 Z1510 29),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R Z617 u108 108),Z1854,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4041 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2054,Z3399,(R Z4164 u56 56)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1247 29),Z2333,Z3786⟩,⟨(R u1 Z417 1),(R u32 (R Z1629 u31 31) 32),Z2681,Z3930⟩,⟨Z671,(R Z1901 u97 97),Z3087,Z4107⟩,⟨(R u23 Z924 23),Z2097,Z3498,(R u23 Z924 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3830⟩,⟨(R Z509 u66 66),Z1751,(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨(R u95 (R u79 Z758 79) 95),(R u98 Z1950 98),(R Z3200 u61 61),Z4125⟩,⟨(R u82 Z1008 82),Z2171,Z3595,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1436,(R u57 Z2499 57),Z3873⟩,⟨Z547,(R Z1795 u97 97),Z2799,Z4002⟩,⟨(R u32 Z797 32),Z2013,Z3317,Z4143⟩,⟨(R u18 Z1088 18),Z2227,Z3651,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u23 Z1187 23) 32),(R Z2300 u61 61),Z3739⟩,⟨Z380,Z1545,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u29 Z628 29),Z1875,(R u57 Z2969 57),(R Z4045 u91 91)⟩,⟨(R u82 Z901 82),Z2059,Z3439,(R u82 Z901 82)⟩⟩,⟨⟨Z172,(R u18 Z1297 18),Z2339,Z3799⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),Z2693,Z3934⟩,⟨Z702,(R u34 Z1910 34),(R Z3094 u59 59),Z4112⟩,⟨Z941,(R (R Z2115 u97 97) u121 121),Z3540,Z941⟩⟩,⟨⟨(R u65 Z238 65),Z1394,Z2450,Z3839⟩,⟨Z516,Z1765,Z2753,(R Z3957 u56 56)⟩,⟨(R u95 (R u79 Z767 79) 95),(R Z1979 u55 55),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4129 u56 56)⟩,⟨(R u82 Z1012 82),Z2185,Z3615,(R u82 Z1012 82)⟩⟩,⟨⟨(R u23 Z306 23),(R u29 Z1452 29),Z2541,Z3879⟩,⟨Z565,(R u34 Z1802 34),Z2897,Z4007⟩,⟨(R u79 Z808 79),Z2039,Z3325,Z4149⟩,⟨(R u82 Z1109 82),Z2232,Z3683,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,(R (R Z2324 u110 110) u111 111),Z3759⟩,⟨Z385,(R (R Z1549 u93 93) u96 96),(R (R Z2646 u119 119) u123 123),Z3917⟩,⟨(R u79 Z645 79),Z1886,Z3004,Z4081⟩,⟨(R u82 Z907 82),(R u57 Z2074 57),Z3451,(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),Z2345,Z3805⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),Z2700,Z3939⟩,⟨(R Z720 u110 110),(R u34 Z1918 34),(R (R Z3119 u123 123) u128 128),Z4116⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),Z3575,(R u18 Z981 18)⟩⟩,⟨⟨Z262,(R u32 Z1401 32),Z2459,Z3848⟩,⟨Z528,Z1779,Z2782,(R Z3984 u91 91)⟩,⟨(R u32 Z789 32),Z1985,(R u63 Z3235 63),Z4134⟩,⟨(R u29 (R u23 Z1038 23) 29),(R Z2196 u59 59),Z3620,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z593,(R u34 Z1815 34),(R Z2908 u119 119),Z4013⟩,⟨Z816,Z2043,Z3333,Z4153⟩,⟨(R u82 Z1119 82),Z2239,Z3697,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u29 Z1236 29),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z403,(R u32 Z1620 32),(R Z2673 u56 56),(R Z3923 u91 91)⟩,⟨Z653,Z1894,(R Z3015 u121 121),(R Z4095 u56 56)⟩,⟨(R u82 Z914 82),(R u57 Z2083 57),Z3491,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R u63 Z2385 63),Z3810⟩,⟨Z486,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨(R u79 Z751 79),(R u98 Z1937 98),Z3177,(R Z4120 u56 56)⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3589,(R u82 Z997 82)⟩⟩,⟨⟨Z281,(R u32 Z1407 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3860⟩,⟨(R u79 Z539 79),Z1790,Z2789,Z3997⟩,⟨(R u32 Z793 32),(R (R Z2008 u111 111) u119 119),(R u63 (R u32 Z3268 32) 63),Z4139⟩,⟨Z1076,(R (R Z2220 u108 108) u123 123),Z3637,Z1076⟩⟩,⟨⟨Z333,(R u32 (R u29 Z1502 29) 32),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R Z613 u108 108),(R u98 Z1837 98),(R u57 Z2932 57),(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2047,Z3341,(R Z4158 u56 56)⟩,⟨(R u23 Z1132 23),Z2243,Z3716,(R u23 Z1132 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u23 Z1155 23) u31 31) u55 55),Z2294,Z3724⟩,⟨Z372,(R u32 Z1513 32),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z618,Z1855,Z2965,(R Z4042 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2055,Z3417,Z4167⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u29 Z1248 29) 57),Z2336,Z3787⟩,⟨(R u1 Z420 1),(R u32 (R Z1630 u31 31) 32),Z2682,Z3931⟩,⟨Z690,(R Z1903 u97 97),Z3088,Z4108⟩,⟨(R u23 Z934 23),Z2103,Z3536,(R u23 Z934 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2399 63),Z3833⟩,⟨(R Z510 u66 66),Z1752,(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R u79 Z761 79),(R Z1955 u110 110),(R Z3201 u61 61),Z4126⟩,⟨(R u82 Z1009 82),Z2174,Z3596,(R u82 Z1009 82)⟩⟩,⟨⟨Z300,Z1440,Z2511,Z3874⟩,⟨(R u79 Z551 79),(R Z1796 u97 97),Z2802,Z4004⟩,⟨(R u79 Z804 79),Z2016,Z3318,Z4144⟩,⟨(R u18 Z1089 18),Z2228,Z3670,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 (R u23 Z1190 23) 32),(R Z2302 u61 61),Z3745⟩,⟨Z382,Z1546,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨(R u29 Z637 29),Z1880,(R u57 Z2972 57),(R (R Z4046 u56 56) u91 91)⟩,⟨(R u82 Z902 82),Z2060,Z3441,(R u82 Z902 82)⟩⟩,⟨⟨Z184,(R u18 Z1299 18),Z2341,Z3800⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),Z2696,Z3935⟩,⟨Z703,(R u34 Z1911 34),(R Z3096 u59 59),Z4113⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z2116 u97 97) u121 121),Z3543,(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1395 32),Z2453,Z3840⟩,⟨Z520,Z1769,(R Z2776 u56 56),Z3959⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1982 u55 55),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4131⟩,⟨Z1023,(R Z2191 u59 59),Z3616,Z1023⟩⟩,⟨⟨(R u23 Z310 23),(R u29 Z1464 29),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z575,(R u34 Z1810 34),Z2898,Z4008⟩,⟨(R u79 Z810 79),Z2040,Z3327,Z4150⟩,⟨(R u82 Z1113 82),Z2233,Z3684,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1227,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3762⟩,⟨Z386,(R (R Z1550 u93 93) u96 96),Z2647,Z3918⟩,⟨(R u79 Z646 79),Z1887,Z3007,Z4083⟩,⟨(R u82 Z909 82),(R u57 Z2076 57),Z3456,(R u82 Z909 82)⟩⟩,⟨⟨Z194,(R u82 Z1328 82),Z2348,Z3806⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨(R Z721 u110 110),(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4117⟩,⟨(R u18 Z983 18),(R u34 Z2132 34),Z3577,(R u18 Z983 18)⟩⟩,⟨⟨Z275,Z1403,Z2460,Z3849⟩,⟨Z532,Z1780,Z2783,Z3994⟩,⟨Z790,Z1988,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4135⟩,⟨Z1059,Z2211,Z3632,Z1059⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z594,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨Z818,Z2044,Z3335,(R Z4154 u56 56)⟩,⟨(R u82 Z1120 82),Z2240,Z3703,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u57 Z1239 57),Z2330,Z3773⟩,⟨Z404,(R u32 Z1623 32),Z2678,Z3926⟩,⟨(R u79 Z657 79),Z1898,(R Z3016 u121 121),Z4103⟩,⟨(R u82 (R Z916 u66 66) 82),Z2086,Z3493,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1334 82),(R u63 Z2388 63),Z3813⟩,⟨Z497,(R u98 Z1742 98),Z2732,Z3950⟩,⟨(R u95 (R u79 Z753 79) 95),(R u98 Z1938 98),Z3195,Z4122⟩,⟨(R u82 Z998 82),(R u98 Z2163 98),Z3591,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R u32 Z1411 32),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3861⟩,⟨Z542,Z1791,Z2793,Z3998⟩,⟨(R u32 Z794 32),(R (R Z2009 u111 111) u119 119),(R u63 Z3270 63),Z4140⟩,⟨(R u18 Z1081 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3639,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 (R u29 Z1503 29) 32),Z2594,Z3896⟩,⟨(R Z614 u108 108),(R u98 Z1838 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4038 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2051,Z3352,Z4160⟩,⟨(R u23 Z1141 23),Z2276,Z3718,(R u23 Z1141 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
