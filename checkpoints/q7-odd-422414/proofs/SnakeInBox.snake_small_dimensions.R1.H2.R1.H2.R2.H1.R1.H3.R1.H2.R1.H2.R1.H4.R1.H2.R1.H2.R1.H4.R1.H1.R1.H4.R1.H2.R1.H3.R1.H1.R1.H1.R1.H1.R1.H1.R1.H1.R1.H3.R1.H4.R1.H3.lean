import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2452349 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 639011) (lf 155655) (lf 155655)) (lf 11745419399) (lf 50033618231379) (lf 139104933028083)) (node (node (lf 112710479126669) (lf 15033172046) (lf 112710479126669) (lf 112710479126669)) (lf 133603213598867) (lf 9076798001593970114710) (lf 3326221)) (node (lf 14295441557) (lf 33539064438813) (lf 68725987057693) (lf 3522881)) (node (lf 51131384569883) (lf 13490512009) (lf 16577749191) (lf 3408249))) (node (node (node (lf 4765048839) (lf 1425509) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 133605361377491) (lf 16577880279)) (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 1396146674501828646) (lf 123709622509769) (lf 3490077)) (node (lf 118207768879251) (lf 1135012671898730652) (lf 123709890863261) (lf 3162451)) (node (lf 1812127759) (lf 129207314768011) (lf 7315742795) (lf 9663963152))) (node (node (node (lf 9740205152083120300038) (lf 138550679928886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524510351) (lf 7852433429) (lf 1121531563521802424)) (node (node (lf 1543675923) (lf 138554706460786) (lf 1543675923) (lf 1543675923)) (lf 66524279136281) (lf 9150593986187708924056) (lf 3309863)) (node (lf 119309428007049) (lf 614467) (lf 53332287299617) (lf 3375457)) (node (lf 6510092321) (lf 13758980237) (lf 139104127639757) (lf 11678187544))) (node (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (lf 12953460881) (lf 1540279456911376406) (lf 3162371)) (node (lf 14161207443) (lf 1531963) (lf 999920078253867162) (lf 3211577)) (node (lf 6107127819) (lf 118210990497927) (lf 1013431976446263456) (lf 3342701)) (node (lf 123705863905425) (lf 44535523155985) (lf 1666395641519816786) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 15704342563) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 50033618214931) (lf 16980549875)) (node (node (lf 1140973579) (lf 16643981390) (lf 1140973579) (lf 1140973579)) (lf 1466517) (lf 53332287348809) (lf 3178773)) (node (lf 3691192343) (lf 68723839311901) (lf 123709890978005) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 135255501324454) (lf 3539321))) (node (node (node (lf 13355786375) (lf 16912859260) (lf 13355786375) (lf 13355786375)) (lf 128655344099466) (lf 981902380739747986) (lf 16577650871)) (node (node (lf 82209907429036952849072140) (lf 128657893703776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101717107859607) (lf 119311441666201) (lf 3440927)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 9298167940976811344076) (lf 3408215)) (node (lf 157232310435854) (lf 5436448843) (lf 130307900334251) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688294) (lf 14832836821) (lf 1711436585663037532)) (node (lf 1812127763) (lf 66524279021593) (lf 1558296054712647706) (lf 3326251)) (node (lf 7969822186296669536392) (lf 696393) (lf 1585320401054597152) (lf 3514795)) (node (lf 53330676293661) (lf 15906611405) (lf 24562712654) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (lf 63225610002451) (lf 135804250415315) (lf 3260675)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 1810525) (lf 3391803)) (node (lf 120407060603027) (lf 1646665) (lf 16309379299) (lf 3309935)) (node (lf 1008894837687255184) (lf 53331750395921) (lf 134706483716307) (lf 117658213859356)))) (node (node (node (node (lf 1543577607) (lf 12215238710) (lf 1543577607) (lf 1543577607)) (lf 3288670217) (lf 102158438002440724053245970) (lf 16712114389)) (node (node (lf 5301739535) (lf 14362124374) (lf 5301739535) (lf 5301739535)) (lf 2007225) (lf 66526426882073) (lf 3211543)) (node (lf 5838659603) (lf 139101174472891) (lf 139103053766869) (lf 3162439)) (node (lf 121506572230797) (lf 50033081294923) (lf 1908841) (lf 3391869))) (node (node (node (lf 11208417415) (lf 12214452278) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 1744981) (lf 1693419988130267192)) (node (node (lf 114909770817673) (lf 15704342629) (lf 114909770817673) (lf 114909770817673)) (lf 9076626847213796245654) (lf 136903762026649) (lf 3178789)) (node (lf 1253401) (lf 106115557171361) (lf 9298154428528259072156) (lf 3293529)) (node (lf 2214830097) (lf 7315529805) (lf 129758144512170) (lf 119856431841296))) (node (node (node (lf 1812045835) (lf 128655343566906) (lf 1812045835) (lf 1812045835)) (lf 1450033) (lf 14832803989) (lf 139104664527069)) (node (lf 5570256915) (lf 16711622839) (lf 122610379350171) (lf 3277107)) (node (lf 1946378259) (lf 1745101) (lf 123710025179345) (lf 3342691)) (node (lf 53330676293649) (lf 44535523106831) (lf 15638077617) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 12550856883) (lf 122609976631495) (lf 3350935)) (node (lf 1243039678521843730) (lf 103366643826858) (lf 53332555816989) (lf 3522875)) (node (lf 120409073868947) (lf 7047094345) (lf 893029) (lf 3424627)) (node (lf 417827) (lf 123709085556881) (lf 1108019114164240562) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 1425486) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 118211795902611) (lf 2040055)) (node (node (lf 96216999387275) (lf 138552827412566) (lf 96216999387275) (lf 96216999387275)) (lf 1098981675520901268) (lf 103972048106303450790821912) (lf 3522841)) (node (lf 5838921751) (lf 12953559197) (lf 139103053766813) (lf 3342667)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 16712016073) (lf 3539325))) (node (node (node (lf 13745036271623) (lf 12214640694) (lf 13745036271623) (lf 13745036271623)) (lf 4094009357) (lf 6241853525) (lf 136905641238745)) (node (node (lf 7674638256168252850316) (lf 133056611369066) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953558569) (lf 136903761928345) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 106115490054304) (lf 123160269373654) (lf 3490139)) (node (lf 4362346521) (lf 7315496973) (lf 1941613) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 12885450816) (lf 5033287691) (lf 5033287691)) (lf 1369121227708629008) (lf 48934106488855) (lf 139104597278908)) (node (lf 12013707411) (lf 16711688377) (lf 122610245066955) (lf 3424567)) (node (lf 50031738724379) (lf 43435608825863) (lf 123709622460577) (lf 3342697)) (node (lf 106113677893777) (lf 5302181903) (lf 15839396016) (lf 138548666662936))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 16308986035) (lf 8191327264458147414166) (lf 3383707)) (node (lf 10537312403) (lf 1548349) (lf 68725987057749) (lf 3408193)) (node (lf 981886983818403978) (lf 7047028745) (lf 15638225063) (lf 3277173)) (node (lf 1368103) (lf 14027399313) (lf 68727329415253) (lf 1425443))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282290311) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 112159850864778) (lf 827470) (lf 112159850864778) (lf 112159850864778)) (lf 1089973376620322962) (lf 1777753) (lf 3244303)) (node (lf 14295474325) (lf 68723570860077) (lf 68725718556701) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 14564335817) (lf 16577749159) (lf 3424633))) (node (node (node (lf 9597689991) (lf 15704899690) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 120410953375891) (lf 16577880247)) (node (node (lf 44533509398543) (lf 136354072559706) (lf 44533509398543) (lf 44533509398543)) (lf 1396146674501828630) (lf 136904298930391) (lf 3522845)) (node (lf 100615582834823) (lf 1581121) (lf 139103322218653) (lf 3277139)) (node (lf 1288047087359016974) (lf 119860459298954) (lf 7315742763) (lf 11678122000))) (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524477583) (lf 14564368595) (lf 1121531562716496056)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 35737953443865) (lf 1794139) (lf 3326247)) (node (lf 6789122479188201341064) (lf 680003) (lf 1585320401323098192) (lf 3408225)) (node (lf 53328528777241) (lf 14832771277) (lf 16980484301) (lf 100065759117336))) (node (node (node (lf 10403029131) (lf 12885729344) (lf 10403029131) (lf 10403029131)) (lf 105564995960976) (lf 1540278906820018198) (lf 3187075)) (node (lf 12013756563) (lf 1414163272303001642) (lf 999920078253801626) (lf 3309881)) (node (lf 6107389979) (lf 13490512007) (lf 1013430876934635680) (lf 3162479)) (node (lf 123708011454617) (lf 53331750412361) (lf 1666395641519816754) (lf 105563585773596)))) (node (node (node (node (lf 9799024774) (lf 16241279011) (lf 9799024774) (lf 9799024774)) (lf 2751782921) (lf 63227757748243) (lf 16443662549)) (node (node (lf 43431850270731) (lf 16912449614) (lf 43431850270731) (lf 43431850270731)) (lf 2007219) (lf 66526963769431) (lf 3227925)) (node (lf 5838675991) (lf 11658900734477227884572) (lf 123709890977997) (lf 3260741)) (node (lf 85837127663781805736230924) (lf 14564270217) (lf 127558517047462) (lf 3187075))) (node (node (node (lf 10134610055) (lf 102266795671606) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 1089988771796639890) (lf 2039929)) (node (node (lf 82209907429036952849072136) (lf 133055940280416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 100617327796375) (lf 136903762043033) (lf 3473695)) (node (lf 118209782145159) (lf 1441187618913452064) (lf 8265136760400524181660) (lf 3424599)) (node (lf 157231907782670) (lf 6241755211) (lf 130307900137643) (lf 9664225296))) (node (node (node (lf 109960827576454) (lf 119859250413626) (lf 109960827576454) (lf 109960827576454)) (lf 96768768688270) (lf 16443449557) (lf 1711436585663037500)) (node (lf 3422740499) (lf 11511308769138242289688) (lf 1558296054712582170) (lf 3211569)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 123710025212121) (lf 3539297)) (node (lf 35736342700049) (lf 15906480269) (lf 15906709713) (lf 10201186328))) (node (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (lf 11289668611578869858322) (lf 119311441748119) (lf 3285391)) (node (lf 1220629) (lf 103916399648923) (lf 53332555817045) (lf 3440955)) (node (lf 102814874558603) (lf 5436416071) (lf 16242262243) (lf 3482023)) (node (lf 1008911880453062800) (lf 53331750363153) (lf 1108019665061036242) (lf 119857237147676)))) (node (node (node (node (lf 2617319431) (lf 12483674170) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 102158438020455122562727954) (lf 16980549845)) (node (node (lf 5301723147) (lf 128657222615126) (lf 5301723147) (lf 5301723147)) (lf 1548437) (lf 66526963769429) (lf 3375385)) (node (lf 47832446984211) (lf 12685107357) (lf 121510733455517) (lf 3211591)) (node (lf 121508719763613) (lf 58829979623499) (lf 1621353596925313064) (lf 3416479))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 5973385299) (lf 1693419988130136120)) (node (node (lf 114910844690577) (lf 16241279077) (lf 114910844690577) (lf 114910844690577)) (lf 1107986675685179542) (lf 136904298930377) (lf 3195173)) (node (lf 31338296188951) (lf 106115288670369) (lf 15101321435) (lf 3359067)) (node (lf 4362346525) (lf 5436448781) (lf 1062978719843958954) (lf 123154966773776))) (node (node (node (lf 2885787659) (lf 133053390143546) (lf 2885787659) (lf 2885787659)) (lf 35737416605713) (lf 16443416725) (lf 139104127525053)) (node (lf 5570453523) (lf 106115288719513) (lf 121510733439179) (lf 3309875)) (node (lf 1946378251) (lf 14228750536) (lf 123710025179297) (lf 3211625)) (node (lf 88521223381137) (lf 5436465167) (lf 15839592656) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12282388627) (lf 122609976631447) (lf 3449251)) (node (lf 86321931657363) (lf 103366643826842) (lf 68725718605909) (lf 3277117)) (node (lf 120409073868939) (lf 5436416009) (lf 958565) (lf 3473779)) (node (lf 811043) (lf 14027432081) (lf 2007157) (lf 133051376877596)))) (node (node (node (node (lf 4764852231) (lf 14362722390) (lf 4764852231) (lf 4764852231)) (lf 10994736873683535806474) (lf 133605361361107) (lf 16712130775)) (node (node (lf 96216999387271) (lf 123159932829786) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 123709622509781) (lf 3244315)) (node (lf 47832446984199) (lf 16980123837) (lf 139103322218709) (lf 3359055)) (node (lf 8117414157133615939724) (lf 99740291179273090748661770) (lf 16712016073) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 128655075131446) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 7852466261) (lf 136905641107641)) (node (node (lf 7674638256168252850312) (lf 136355146301546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737953558553) (lf 9150593986187843240136) (lf 3326245)) (node (lf 101715094462601) (lf 106115489988768) (lf 1843297) (lf 3539291)) (node (lf 6509830169) (lf 14027432139) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 12885540928) (lf 2885902347) (lf 2885902347)) (lf 106114751783057) (lf 47834326425623) (lf 139104060407996)) (node (lf 14161191059) (lf 16711622809) (lf 122610245066907) (lf 3506487)) (node (lf 3959644179) (lf 47834057990151) (lf 1013431976714764496) (lf 3178861)) (node (lf 123705863938193) (lf 12322785372643846045710) (lf 15570960560) (lf 10469269532))) (node (node (node (lf 9887797121270329483274) (lf 16912449603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16308920467) (lf 9076798002144061571222) (lf 3178761)) (node (lf 14295408787) (lf 35738222026797) (lf 53332555767837) (lf 3440961)) (node (lf 981886983751221386) (lf 14027399367) (lf 16577798343) (lf 3309941)) (node (lf 1324080283297005574) (lf 15101206673) (lf 68727597867093) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 14630469667) (lf 1138823) (lf 1138823)) (lf 100067236438150) (lf 63228026200147) (lf 16712114419)) (node (node (lf 112160656171146) (lf 15704342606) (lf 112160656171146) (lf 112160656171146)) (lf 1515699) (lf 53332287348821) (lf 3457297)) (node (lf 1237015) (lf 68723570860061) (lf 68725718491165) (lf 3178821)) (node (lf 85837127537679366701088780) (lf 15638077641) (lf 15235342503) (lf 3449251))) (node (node (node (lf 10134560903) (lf 16241770610) (lf 10134560903) (lf 10134560903)) (lf 102266259726474) (lf 133605092909203) (lf 2023639)) (node (node (lf 44533509398541) (lf 138553095848026) (lf 44533509398541) (lf 44533509398541)) (lf 1396146674501730326) (lf 123709622509721) (lf 3359007)) (node (lf 118207768879239) (lf 35738222010417) (lf 139103053717661) (lf 3342675)) (node (lf 157232310468630) (lf 128656552321162) (lf 7181262891) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 12482797626) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 14832804051) (lf 2072701)) (node (lf 3422724115) (lf 66524816023593) (lf 51133398212635) (lf 3244331)) (node (lf 7969714099905612644488) (lf 811075) (lf 1585320401323098144) (lf 3440993)) (node (lf 35736342732817) (lf 15906513101) (lf 138554371817676) (lf 102264782405656))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 122610110882003) (lf 3195139)) (node (lf 14161240211) (lf 1414163272303001626) (lf 990912328639266970) (lf 3326265)) (node (lf 85232590957988797898440714) (lf 14430036103) (lf 1859683) (lf 3211631)) (node (lf 123708011454609) (lf 44535523123217) (lf 1666395641519685682) (lf 10469531676)))) (node (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 1140973575) (lf 119861129461846) (lf 1140973575) (lf 1140973575)) (lf 1548473) (lf 53332287348761) (lf 3277077)) (node (lf 47832447000599) (lf 12953559227) (lf 139103322218715) (lf 3293509)) (node (lf 121506840682651) (lf 15638012041) (lf 135255501095078) (lf 3219847))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 1089990970819895442) (lf 66528305946681)) (node (node (lf 88520417992841) (lf 136354475212896) (lf 88520417992841) (lf 88520417992841)) (lf 1107986675685277862) (lf 136904298930389) (lf 3490079)) (node (lf 963853893275631750) (lf 1441187618913386528) (lf 9298167940976811344028) (lf 3490135)) (node (lf 1318945) (lf 7315497035) (lf 129207851638955) (lf 9664315408))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 96768768655502) (lf 14564368533) (lf 1711436585662906428)) (node (lf 5570224147) (lf 12953526455) (lf 1558295504352788506) (lf 3244337)) (node (lf 7969822190145161560200) (lf 1679561) (lf 123710025212113) (lf 3162467)) (node (lf 53328528744465) (lf 5436465227) (lf 15906709681) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 639043) (lf 11476885643) (lf 11476885643)) (lf 11289920813158002606098) (lf 122610110881991) (lf 3293443)) (node (lf 46731190542357) (lf 103916399583387) (lf 53332555817037) (lf 3473723)) (node (lf 120407060603019) (lf 4899528713) (lf 827491) (lf 3359091)) (node (lf 319523) (lf 12396576851988690042896) (lf 1108019665061036210) (lf 123155772080156)))) (node (node (node (node (lf 4764803079) (lf 12886327360) (lf 4764803079) (lf 4764803079)) (lf 3825541129) (lf 120410953392339) (lf 1135043461982863572)) (node (node (lf 5301723143) (lf 133055269191766) (lf 5301723143) (lf 5301723143)) (lf 2007229) (lf 66526963769417) (lf 3424537)) (node (lf 3691175943) (lf 16980091067) (lf 139103053766861) (lf 3342663)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 2040041) (lf 3441021))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 6241820755) (lf 1693419987324829752)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107986125593821334) (lf 123709622395033) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 869298094524989600) (lf 15101321431) (lf 3391835)) (node (lf 6509830173) (lf 7315628109) (lf 129758144315562) (lf 9664503824))) (node (node (node (lf 1812062219) (lf 136351925076026) (lf 1812062219) (lf 1812062219)) (lf 35737416572945) (lf 9003002018649834406036) (lf 139104597410012)) (node (lf 10134659219) (lf 136901614297241) (lf 121510733439131) (lf 3359031)) (node (lf 3959660571) (lf 1630279) (lf 123710025113761) (lf 3228009)) (node (lf 106113677893785) (lf 5302214727) (lf 15839592624) (lf 133051108442136))) (node (node (node (lf 15944059559947) (lf 15704342595) (lf 15944059559947) (lf 15944059559947)) (lf 16308953267) (lf 122609976533143) (lf 3514795)) (node (lf 10268876947) (lf 103366643761306) (lf 68725718605901) (lf 3350935)) (node (lf 981870491076804746) (lf 7047159881) (lf 16577798371) (lf 3506547)) (node (lf 368675) (lf 15101206729) (lf 68727597867123) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 14631157850) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 120410819158163) (lf 16712130743)) (node (node (lf 79174434898054) (lf 14630559834) (lf 79174434898054) (lf 79174434898054)) (lf 31339772796951) (lf 136903762043093) (lf 3375389)) (node (lf 84023517546404981246148614) (lf 139101174472861) (lf 123709890928797) (lf 3457359)) (node (lf 8117414155484147122316) (lf 129207314784459) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 133053121708086) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 5973385237) (lf 1121531563521933528)) (node (node (lf 7674638256168252833928) (lf 138554169589866) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524816023607) (lf 8265118743802991411352) (lf 3162407)) (node (lf 119307280490633) (lf 106115221553312) (lf 53332555800657) (lf 3244381)) (node (lf 4362346513) (lf 14832738507) (lf 16980484331) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 117660629778496) (lf 5033385995) (lf 5033385995)) (lf 12953460911) (lf 1540279456911474758) (lf 2023647)) (node (lf 10403111059) (lf 136902151184537) (lf 122610245001371) (lf 3522871)) (node (lf 6107127827) (lf 12027628456416746422278) (lf 1013431976714764448) (lf 3244397)) (node (lf 123708011454621) (lf 1712209) (lf 1990771) (lf 11678220316))) (node (node (node (lf 9887797121271134789642) (lf 14362001486) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 102816619585683) (lf 9076770979996205891734) (lf 3260681)) (node (lf 10537345173) (lf 35738222026781) (lf 68725987057741) (lf 3473729)) (node (lf 1286173) (lf 14564270279) (lf 16577798311) (lf 3252619)) (node (lf 100617059360903) (lf 1008921229187940496) (lf 13724918087124272316500) (lf 12482723875))))) (node (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 63228026216531) (lf 139104664576213)) (node (node (lf 1171471) (lf 16241279054) (lf 1171471) (lf 1171471)) (lf 1548467) (lf 66526426882133) (lf 3522833)) (node (lf 1677910035) (lf 68723839311917) (lf 105180088500219139439820828) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 135255501324486) (lf 3506553))) (node (node (node (lf 11208302727) (lf 16644423800) (lf 11208302727) (lf 11208302727)) (lf 128654538793098) (lf 133605361344659) (lf 2023607)) (node (node (lf 44533509398537) (lf 15033213024) (lf 44533509398537) (lf 44533509398537)) (lf 1396146124410372118) (lf 136903762043081) (lf 3408159)) (node (lf 118209782161559) (lf 35738222010401) (lf 139103053652125) (lf 3359063)) (node (lf 157232310468622) (lf 1679437) (lf 130307900334283) (lf 102264245534736))) (node (node (node (lf 110511187370119) (lf 12482887738) (lf 110511187370119) (lf 110511187370119)) (lf 792729753094504590) (lf 16443416787) (lf 68727329235005)) (node (lf 5570207763) (lf 66524816023577) (lf 1558296054712647754) (lf 3309867)) (node (lf 7969822190145161576596) (lf 630857) (lf 1585320401323032608) (lf 3490145)) (node (lf 53328528777233) (lf 14027432077) (lf 876623) (lf 105563317338136))) (node (node (node (lf 10403045515) (lf 133053792796736) (lf 10403045515) (lf 10403045515)) (lf 63225878470707) (lf 119311441748167) (lf 3227907)) (node (lf 14161436819) (lf 1414163272302936090) (lf 999919527894007962) (lf 3359035)) (node (lf 102814874558611) (lf 117661167575174) (lf 13060772240729089523746) (lf 3285391)) (node (lf 864779649611399312) (lf 53331750412305) (lf 1666395090623021106) (lf 10469621788)))) (node (node (node (node (lf 1006706695) (lf 16912449571) (lf 1006706695) (lf 1006706695)) (lf 3825606697) (lf 102157552558725185994768402) (lf 16980582645)) (node (node (lf 43431850270727) (lf 123159664394326) (lf 43431850270727) (lf 43431850270727)) (lf 1515669) (lf 66526426882121) (lf 3326229)) (node (lf 3691175955) (lf 106115557187741) (lf 123709890977949) (lf 3342661)) (node (lf 121506572230805) (lf 1663051) (lf 135255098441894) (lf 3375485))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (lf 3020251149) (lf 1089990970954113170) (lf 1693419988130267224)) (node (node (lf 114909770817679) (lf 138553498501216) (lf 114909770817679) (lf 114909770817679)) (lf 1107986675685277846) (lf 123709622493337) (lf 3522847)) (node (lf 963870385950048390) (lf 1441187618644951072) (lf 9298167940976811278492) (lf 3539287)) (node (lf 2214830105) (lf 6241787981) (lf 129758144512202) (lf 117657408552976))) (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 96218677297294) (lf 16443482325) (lf 1711436585126035516)) (node (lf 3422773267) (lf 12416639129) (lf 122610379350227) (lf 3162419)) (node (lf 1269787) (lf 1745097) (lf 123710025212065) (lf 3309923)) (node (lf 53330676293657) (lf 5436465223) (lf 15906513073) (lf 119856968712216))) (node (node (node (lf 13624369291) (lf 14362001475) (lf 13624369291) (lf 13624369291)) (lf 11289920815357025861650) (lf 135804250415303) (lf 3326211)) (node (lf 1243039678253408274) (lf 102816351084699) (lf 68725987057755) (lf 3506491)) (node (lf 120409073885339) (lf 5973352521) (lf 860261) (lf 3391859)) (node (lf 352291) (lf 15101206733) (lf 1108019665060905138) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 1425475) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 133605092925651) (lf 16712130803)) (node (node (lf 9961593089371192508422) (lf 136353804124246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 2007189) (lf 66526963769369) (lf 3490073)) (node (lf 5838659591) (lf 139100906021021) (lf 121510733389981) (lf 3162443)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 1908937) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 7852433491) (lf 136905775456473)) (node (node (lf 7674566190327676371080) (lf 16912449637) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1515577) (lf 136904298930329) (lf 3260709)) (node (lf 84628054252196339615170568) (lf 106115490054320) (lf 14967070935) (lf 3440987)) (node (lf 2214797329) (lf 6241755149) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 2885804043) (lf 138550948364346) (lf 2885804043) (lf 2885804043)) (lf 1369129474381414440) (lf 1761367) (lf 139104597409980)) (node (lf 10403094675) (lf 12953526425) (lf 121510733373595) (lf 3408183)) (node (lf 6107144219) (lf 47834058006599) (lf 123709890896033) (lf 3309929)) (node (lf 123705863938201) (lf 5302214671) (lf 129757943038128) (lf 136349643374616))) (node (node (node (lf 24740957921293) (lf 16241279043) (lf 24740957921293) (lf 24740957921293)) (lf 12550824083) (lf 9076798002144061571270) (lf 3547567)) (node (lf 117108257235091) (lf 102816283967642) (lf 68725718605853) (lf 3375425)) (node (lf 981886983818403986) (lf 5973286921) (lf 15638225095) (lf 3539315)) (node (lf 1315106069726691362) (lf 123709085524113) (lf 66528306159701) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 15033811040) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 133604958691475) (lf 2023667)) (node (node (lf 95667109314694) (lf 128657491050586) (lf 95667109314694) (lf 95667109314694)) (lf 11437233557518980268054) (lf 119311441764505) (lf 3391773)) (node (lf 100615582834835) (lf 16980091037) (lf 139103322218701) (lf 3211601)) (node (lf 8117414157133615890572) (lf 129206375243915) (lf 7315742819) (lf 85771570872336))) (node (node (node (lf 40134926082057) (lf 136351656640566) (lf 40134926082057) (lf 40134926082057)) (lf 97318524510375) (lf 6241820693) (lf 1121531563521933496)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 9150562459341049888920) (lf 3211559)) (node (lf 119309428007061) (lf 581699) (lf 53332555735073) (lf 3318163)) (node (lf 6509830161) (lf 15906480331) (lf 15906726093) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 119859653066816) (lf 5033517067) (lf 5033517067)) (lf 11879702673) (lf 1540279456911474710) (lf 2015454)) (node (lf 12013723795) (lf 1116998273120780440) (lf 999920078253867210) (lf 3178809)) (node (lf 3959644171) (lf 14430052551) (lf 1013431976714698912) (lf 3309933)) (node (lf 106113677861009) (lf 53331750412365) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 14630469710) (lf 86321394720907) (lf 86321394720907)) (lf 133603213631667) (lf 9076798002144061472918) (lf 3178765)) (node (lf 117108525703317) (lf 68723839311931) (lf 53332555702301) (lf 3506497)) (node (lf 51129237069845) (lf 15638012103) (lf 15637995687) (lf 3375481)) (node (lf 12282355879) (lf 1728595) (lf 13724936101522781798484) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a92462c38306a5 0x231e37b86a58f36 0x1e6c37b48c9834a 0x2336463832c9197) (w 0x1c02467c1630349 0x234619787018cee 0x1ab419786750dfd 0x23560a782f291a7)) (q (w 0x1bec46bc7850f05 0x236e197863111b3 0x161a46ec3830981 0x12a41a948df8ad2) (w 0x238e3c2874491c3 0x23962a487838f06 0x7042a448e78c66 0x23ae352874091d3))) (q (q (w 0x1e6c3bf48ed8352 0x23c63cd874091df 0x1ae2373c79b0dcd 0xd2c0fb870d0e7e) (w 0x18cc46c832e91e7 0x23be47786d491eb 0x231247bc2b7055d 0x19d43c348f98776)) (q (w 0x1abe33b86ae91f7 0xaca47ec21f049d 0xbc247fc12303fa 0x464467490184fe) (w 0xcac17e87ea9207 0x241e092847e920b 0x1eca484c163034d 0x2a485c1c1037a)))) (q (q (q (w 0x1e2c367490d8502 0x7dc13686b10d9f 0x243e15e82a084db 0x16d2488c2ff0651) (w 0x2352489c24b00d6 0x4240d448d585f2 0x1b9c37b49158376 0xbfc19582e3122f)) (q (w 0x143443549198382 0x174a48dc85f10c2 0x16542ea491d8b7a 0x1a2e3be868a923f) (w 0x15742af844311f1 0x248629984e309c2 0xd2c39e877d0e11 0x7fc2c445078a0e))) (q (q (w 0x248e30085ee8e7b 0xcb4492c8c70351 0x24a612e833c924f 0x24ae34687670e15) (w 0x24b63c887930e85 0x197a497c59b0c79 0x19e43c749318c4a 0x24d63a487469267)) (q (w 0x24e62a389378dfe 0x158238ec76b0e39 0x19cc36c493b87ea 0x1b6647585468ce7) (w 0x24f63c887930df1 0x5b4005493f865a 0x1e6c399494182d2 0x1bba4a2c7411287))))) (q (q (q (q (w 0x1e4c37449478cea 0x1ce24a4c6a70dd3 0x25044254947928e 0x59c0b5800a9283) (w 0x1e3a4a0c9411297 0x24ac077494d9286 0x146c1a9492b8696 0x127c470494f8a3e)) (q (w 0x25460ff824891c3 0x5da4a9c9370659 0x1b520bbc1790012 0x23bc15241798f36) (w 0x23ee47d863292ab 0x1bda4abc8d90c65 0x18a4157495982f2 0x257613282e492b7))) (q (q (w 0xa944afc6750db5 0x1e1439549618d5a 0x11844b2c6a912c7 0x1c9e3cd872692cf) (w 0x19cc35449698efe 0x1ab44af82a692d7 0x23ec396496d84ce 0x20cc15e889691f7)) (q (w 0x7fc15a496f90ba 0x25ce28a835292e3 0x20dc419848b107d 0x25de393874092eb) (w 0x1ab23c8c7930f21 0x12ac32046758cea 0x218415e88ac8d5b 0x1e343594979906e)))) (q (q (q (w 0x2122370c1f70dc2 0x19ac368497b861a 0xd2a335c6b704de 0x19c435d497d8e0a) (w 0x188c32f467183ee 0x25fe033824e8d77 0x197a4c0c6010c81 0x181432049838a6a)) (q (w 0xbcc03682f0930b 0x262610e800a930f 0x87c124498b903e 0x263e10f85b4931b) (w 0x1b5a4c8c25d066d 0x15a42d849938dd2 0x1c6e3cd871a932b 0x1ca44cbc7930e69))) (q (q (w 0x266e2b485f09333 0x13220d1c96b0345 0x1c74355499d880e 0x26864b381a8933f) (w 0x7fc2c649a39036 0x269e0ff824e934b 0x26a617f82fd0fed 0x26ae3f982fd10a5)) (q (w 0x26b63ee83091051 0x26be3f883091179 0xbd24d8c8d30351 0x226a4bfc21d12fe) (w 0x176a4d9c7ed02ae 0x209a4dac3830712 0x226a4dbc81b0916 0x26e63f688af09ee)))))) (q (q (q (q (q (w 0x1bac3b8c7850ee1 0x19403480b49377 0x26fe3cd876c937b 0xef41d249c18dee) (w 0xcaa4e1c4e109ce 0x19324e2c64d127a 0x24cc3b649c7927a 0x189430f88949267)) (q (w 0xa1414682f29393 0x27363c887809397 0xb924e7c6f70655 0x274e19589d1922e) (w 0x1ac44eac78b0cc1 0x18c24ebc1f70006 0x17dc31949d98b22 0x276e24b86328bef))) (q (q (w 0x17623b7c7930edd 0x1db42f149dd84a2 0x19e637b82650cf2 0x225a3b6c38b0095) (w 0x21924efc6190c4a 0xa4f0c8bb057a 0x1792330c6630cc2 0x264c15346638bea)) (q (w 0x23bc31a49e385c6 0x8a412749e5854a 0xaec15e87d693cf 0x27ae48b82e693d3) (w 0x27b640882bd1029 0x193233bc6770de1 0xb044ed46f18bea 0x27be373878e93b7)))) (q (q (q (w 0x27c6036806f0b6d 0x17542ec838507f9 0x1a403585b693e7 0x27de15e832e93eb) (w 0x16c24fcc7830c69 0x86412749fb8b7a 0xd412649fd83f2 0x280610f824a93ff)) (q (w 0x280e2f982f90cb1 0x179a502c5bd0ca9 0x14444b94a0784ce 0x28264ac82a292e7) (w 0xb0408481a30545 0x282e0b884e08347 0x283632d82950ca9 0x174a507c26705c9))) (q (q (w 0x16e42e94a118b2e 0x1c863c587209427 0xd2c2078a158e0a 0x1c5e3c58716942f) (w 0x196250cc5f51115 0x7e41524a1b8622 0x287e1608868943b 0x1f8a510c50b06a5)) (q (w 0x25543184a23860a 0x2896224835292ab 0xd4a513c50b09bd 0x12841a94a298896) (w 0x12cc1a94a2b8936 0x27762dc89dc945b 0x28be31e82910c85 0x18ca510c5091441))))) (q (q (q (q (w 0x99417b4a318922 0x28d62f986309467 0x28de19e828d0675 0xd2c00189d50e09) (w 0x11ec222855c8e0b 0x28e61fa835293ab 0x28ee2b083c30ab9 0x157251ec27f05ed)) (q (w 0x196a51fc55f0706 0x112c32a4a4185f2 0x22340ac87e89487 0x291e1be8366948b) (w 0x14ba4a9c9530a89 0xad2296c52d06a2 0xaba297c27f0c46 0x9fc31182f3051a))) (q (q (w 0x1084310847a9493 0x2936310865e9497 0x17aa483c8e1120d 0x185c4c04a4f889e) (w 0x294628686589303 0x294e240837d08f5 0x23ca335c66b03ed 0xb1422083b9047a)) (q (w 0x61c0c4864d0c9e 0x1bdc34e878f0656 0x295647585448d3b 0xef42704a57834a) (w 0x42c0d24a5989ce 0x297613f85f094b7 0x1a9a52fc273055d 0x25240d34a618f26)))) (q (q (q (w 0x298e17f81bd05ca 0xee01d82c90271 0x29961c883970e09 0x6cc18481570d39) (w 0xe141bd858c8d3b 0x29a64a482e694cf 0xe92535c15514b6 0x29b627084df00de)) (q (w 0x29be151896b0351 0xcaa538c3090655 0xfec3d24a7392ae 0x29d60e781cb106e) (w 0x176a53bc3c90b89 0x25dc2a44a798b2a 0x75419c4a7b88c2 0x2986530873494fb))) (q (q (w 0x29fe0b184cb119e 0x100620484010e09 0xd4a540c6190c7d 0x176a541c4b5095e) (w 0x18d4542c2510b22 0x2a26163832f150f 0x28e2516c4ad1459 0x55c2654a3987de)) (q (w 0x29dc2e94a8b872a 0xa2c14a82f094ef 0x2a3e4758548951b 0x2441f38a91834e) (w 0x2a560aa81a49527 0x296c085848d12cd 0xd4c20a83a2952f 0x1e740d887be9533))))))) (q (q (q (q (q (q (w 0x2a7627784ca9537 0x251626489450a89 0x1ce42f087490ee9 0x19bc37a8718953f) (w 0x17c238cc0030736 0xcaa550c5eb0516 0x182c2f54aa3835a 0x257c3964aa58ad2)) (q (w 0x2a9e179881292bf 0xa8a554c2f905e9 0x2ab60d28aab92d6 0x1cae39588e30a89) (w 0x238e22f89650351 0x692557ca8f0349 0x2ac608c896792ce 0x1522111c2231479))) (q (q (w 0xc5c3ee4ab387c6 0x13bc2788829156b 0x1c3e387834a956f 0x29f255cc1470f81) (w 0x49c3e04abb863a 0x1b5647886d4957b 0x6a2478c93d0c9d 0x185c32f4abf810e)) (q (w 0x150c49686489583 0x1cb63a4872c9587 0xcf2562c1e10ac1 0x1c045384ac785ae) (w 0x1c0c36e4ac98e96 0x11dc019847a8dbb 0x2b3616a86409597 0xb92567c2ff1029)))) (q (q (q (w 0x78c19c4ad1860a 0x1d243cb864e95a7 0x187c55247478e8e 0x151c47581a6954b) (w 0x2b5e2df835295ab 0x187c5504aa5954a 0x6643ee4ad98ad2 0x2b7608c81a495b7)) (q (w 0x17fc386873f0ef5 0x9845634adf8696 0x6ec40a87a30f82 0x2b860d681c1037e) (w 0x1d14571c96308bd 0x2b9e07082ae95cb 0xad2574c38f0b6d 0x16da575c58f0066))) (q (q (w 0x141b34aed844a 0x1c241a54aef8746 0x162401a83668e13 0x1644579c58715e3) (w 0x2bde2ca863c95eb 0x163a57cc3a315d9 0x141b38afb840a 0x15a413a827915f2)) (q (w 0x106c20b84470bda 0x15a455285bf06a6 0x2be60f187c0954b 0x2bf640889ed0582) (w 0x2b6e17c814f15b5 0x289a552c61f1549 0x9d42f74a27873a 0x58c2654aff8c0a))))) (q (q (q (q (w 0x1c36386834a9603 0x17cc2a187830c5d 0x2c0e32d865709d2 0x204a582c3f30bb1) (w 0x2ad60b18157156a 0x1e8a50aca150695 0x7040df881504c2 0x1ce63a48738960f)) (q (w 0xa8a465c8cb0e65 0x3fc22a4b098232 0x2c3628886549617 0xe8a564cac90a89) (w 0x2c3e2d885af00e2 0x20544f682c71579 0x2c4646c832a957b 0x19544144b138c6a))) (q (q (w 0xcda58ac4e909de 0x11242b04b1785f2 0x2c6e32e8b198abe 0x20544f681c91625) (w 0x2c7618782f29627 0x197a58fc94f0ca9 0x16443174b218a66 0x209c57989b71647)) (q (w 0x2c9e30f865e964b 0x174a594c3dd0a91 0x7943d14b2b8b2a 0x69c4d68091102a) (w 0x1e4c3c786a70c9a 0x132439987350f36 0x6b441487dd02ae 0x1cd604881a68e67)))) (q (q (q (w 0x1e6e15780310559 0x2692596c0910f45 0x188c52e49a58c4e 0x2bde30c8af694bb) (w 0x164a10dc1ef0435 0x15cc2ff45938ade 0xe6e1a0839a8bff 0x9ba2fec5730bf9)) (q (w 0x7c4135426f83e2 0x16ee2b885ba84d7 0x103a209c3430825 0xd0c208440f8686) (w 0x7ee0f681fa8823 0x159a1aec33f06b9 0x7c4136456783e6 0x1c661a0871884db))) (q (q (w 0x1002532c34114c9 0x19b400144018686 0x19be33780028cdb 0xa332c6650005) (w 0x19a400146678cce 0x19a635881f68007 0x7da358c6b303ed 0x1adc0fb46b38d6a)) (q (w 0x7de35c81f68d6b 0xd2a35bc7070695 0x1d942e4434b8e16 0x1c1e3b485c88d73) (w 0x1a7a2e4c7630b91 0x1e1434a469f8f26 0x1a163b586848d2b 0x1a8234bc7490d2d)))))) (q (q (q (q (q (w 0x1c0c34346a18e92 0x1a6638186988d0f 0x1d32351c7030d45 0x1e2c38847038f16) (w 0x1af63c586bc8e17 0x19922e4c78b0b91 0x1e3435846658f1a 0x1ade3c686b68d63)) (q (w 0x199a388c77d0ea9 0x1df435946678efa 0x1c263be87088d67 0xa33ec7670cf9) (w 0x1d9c35a40038ece 0xd2e3b3834a8d6b 0x19b2398c73f0e61 0x1cfc386466d8e7e))) (q (q (w 0x1a0637a86808e1b 0x1b0a347c6f50d1d 0x1bd436446c38dea 0x1b9637a86e48d93) (w 0x159a337c6f50cdd 0x29aa2b3c56d068a 0x6fc54946f5835e 0x1d260dd8a968e7f)) (q (w 0x1d3624784870e19 0x8143aac291055d 0x39c1b385ed0b1e 0xd44214800701c2) (w 0x2c9c29a85330746 0x265430f85af00e2 0x1d8e5528ad90ad2 0x2b423b2c6e905c9)))) (q (q (q (w 0xbf4195476782b2 0x1dae1e485d88ed3 0x1df621480e70bd9 0x20523c2c2c7065d) (w 0x1b4113478b8672 0x1e3653081a6844f 0x117a3c9c66d0da5 0x464535c63312d2)) (q (w 0x1a9a549c81115fa 0x55c56e47658eca 0x293e2228a4e952f 0x2b462f684470be1) (w 0x65a597c5c50ba5 0x4443374b3180ca 0x19c2599c1a9022e 0x25342654b35860e))) (q (q (w 0x180c57b4b378c9e 0xbfc163832a8c07 0x208c2e388189673 0xcb23b1c7631677) (w 0x159457a4b3d91e2 0x2cfe070842895eb 0xaca5a0c26314f1 0x19bc3a84b438406)) (q (w 0xfc40ed855e968b 0x236431a4b478a42 0x174c1288591065e 0xb5c19c48d98bb2) (w 0x2d2e1ff85ee9693 0x55c52d4b4d84ca 0x7743e087dd169f 0x29da5a8c1ad03c6))))) (q (q (q (q (w 0x99447b4b538b2a 0x16e41288b3c91ef 0x2cf62ca85d30bb6 0x2b8e354849115c5) (w 0x204a58bc2b7162d 0xcac3ee82ff02de 0xb1c0dc8b5594e2 0x2d662f985ea96af)) (q (w 0x2992301c4ad0c05 0x13242658b5b881a 0x2d7e2dc864896bb 0x117a5b0c94d0991) (w 0x124408584c91332 0x55c2644b63880e 0x2a4a5b2c78f1286 0x2a4e0f187c10922))) (q (q (w 0x26b44e3c9c714e1 0x6b42038a93102a 0x189c58d881b15fa 0x14743ee84e90c4a) (w 0x20a42fa8509103a 0x16e45874a938a36 0x1e3c2f086490aca 0x132439b89430ee2)) (q (w 0x29ae0868a6a96cf 0x2d2415b87c10922 0x2d943264b698672 0x17d45b482f916cb) (w 0x7144e34b69880e 0x2da440a89ed135a 0x1894313881b1022 0x155c1fd87a30cbe)))) (q (q (q (w 0x20743ee84e90a9a 0x208a4e3c8290bea 0x55c5b38b698b8e 0x14d440d8819080e) (w 0x17d44e38a930cbe 0x146c41484e9104e 0x142440e851d0fba 0x271e3b1882506a6)) (q (w 0x2bda549c6190cbd 0x271c1a9844f0892 0x2d9e53084c8938f 0x78c3e0815714b6) (w 0x186c32f4b6b835a 0x2d865b0864c8c37 0x13225b6c30502b2 0x2dbe32687670bbe))) (q (q (w 0x19643ee84530331 0x2dc60a78ab502ae 0x2dce2b285b90b5d 0x19325bac2671559) (w 0x17d427b8309127e 0x2dde18b8658927f 0xadc55e82c71571 0x42c5714ab9902a)) (q (w 0x1f042038b51157b 0x43422f4ae383c6 0x2de6016800a96a3 0x117a535c2c114d5) (w 0x1dfc3938b7b8216 0xd6c27a870496fb 0x118c326816102ba 0x1abc39687950356)))))))) (q (q (q (q (q (q (q (w 0x101c3bb87750ee2 0x2c3c2e58af282bb 0x44453283da96ff 0x57438e811708b2) (w 0x2dfc2b285e10ee6 0x20842fa85c71046 0xd4c21887f9102e 0x209420383dd0986)) (q (w 0xfec3d180910ec6 0x57640d848f1032 0x19542b285f30bc1 0x208c3b785bd16fe) (w 0x11660d385c70d4e 0x2dc418e87dd0362 0x206c20384c306a6 0x1d5a3b9c8190122))) (q (q (w 0x85c2c984f50e1a 0x18cc317864d06ae 0x1cb43c0879508ba 0x17843ba876f0ee2) (w 0x171c4118b7f0aca 0x1dcc41485f502ba 0x130c40b882105f2 0x101c1fd87a30cba)) (q (w 0x158c40c85351036 0x1d8c41289c70aba 0x238a3b9c3530862 0x2e06248810b036e) (w 0x2e043e087731691 0x1e8c20388190122 0x14d440d856307f6 0x1d8c41289c70aba)))) (q (q (q (w 0x67c0b580828ee7 0xbfc07f88130332 0x19140ae82f9135a 0xd4c5c087c10cba) (w 0x1e8c20388190122 0x14d440d856307f6 0x1d8c41289c70aba 0x5764138773102a)) (q (w 0x130c1a98b7108b1 0x116640d84071032 0xb142c9866f0eb1 0x45c088816106ae) (w 0x69c22e86330c5e 0x1abc39687810352 0x17843bb87750ede 0x171c4118b7f0aca))) (q (q (w 0x116441485f502ba 0x2443b98815037a 0xfec40d87a3080e 0x158c40c865d0a6a) (w 0x271c3fc88170aba 0x1d8c41284c3104e 0x11663b785e082bb 0x1dce2f08af50c5d)) (q (w 0x1dcc2fa8a051051 0x1dbc3bf85c71046 0x42c22f87290e4e 0x206c20384831032) (w 0x2da23b9c763104a 0x20a432a8af58b7a 0x29ac313881096e3 0x1dcc40c8b710bea))))) (q (q (q (q (w 0x112c40d87c1080e 0x574241849b095e 0x209441389c706a6 0x16f4587415d8ec6) (w 0x45c0888a648ee7 0x258c26683d508c6 0x69c35386a9132e 0x1e8c3ee809102ae)) (q (w 0x123c3e081e103ae 0x6b43fc88210922 0x13341ea845c9707 0x1a9c354899712c6) (w 0x1f740488157034e 0x6b40f081d70f46 0x2df43194b859706 0x18ca5bec2c70bea))) (q (q (w 0x1c043bf832b1406 0x197a5c3c72f0e4e 0x2e1c5bd4b898c4e 0x1f041638b7d1052) (w 0x2b8c40a8b83170a 0x2e0e40c81ad080e 0x1d7a5c2c5351261 0x206a5c5c5bb0e1a)) (q (w 0x271c2188b83170a 0x2e0e1a98763104a 0x1ac45c6c7530b25 0x2d165a28566971f) (w 0x5725c8cb7d16e1 0x2a0aec8271706 0x137c27080dd00de 0x2e0e20a847b1596)))) (q (q (q (w 0x2e4e15185df0c65 0x235c5c4881115fa 0x296c5c086a90ce6 0x1f04248810b0122) (w 0x2bf25cac1ad03c6 0x1bdc5aa8b978c4e 0x6b439a81ad0d4a 0x2e5c1954b99829e)) (q (w 0x6b439a86a50dee 0x196c17c83fb0f46 0x2c845cc88290b7a 0x29b40a78b95102a) (w 0x20643b1882509c2 0x156c1fd87a30aba 0x2e025cbc533138e 0x78c5ccc7c10122))) (q (q (w 0x1f042488b909737 0x4644928a70973b 0x197c313881115fa 0x1f745cd8815035a) (w 0x1e8c40c809103ae 0x2e7440c8b7107f6 0xffc2238b9b102a 0x1d8c4128353172e)) (q (w 0xfec3d1855d1032 0x249629989c70ab6 0x249440d86251705 0x14cc41389c706a6) (w 0x2042492c15d103a 0x6dc52d4b719712 0x18cc3c486af1707 0x1e8c5c488110582)))))) (q (q (q (q (q (w 0x2e5e0a7853307f6 0x157c0f28b950f45 0x2e560a78533172e 0x2054163895716ad) (w 0x281441485f5172a 0x14cc270881914da 0x235c37b8a8892af 0x1f025abc6a90d4a)) (q (w 0x112c40d895792ae 0x120c24d8443095e 0xd4c0ae881d124a 0x1d8c4128827138e) (w 0x249627b8b6c82bb 0xb6432185d10679 0x271c2ae865d0ac6 0x2db61a9815d095a))) (q (q (w 0x29c41958adb0e69 0x17843bb87010d5e 0x114c3218565056e 0x2bdc2ca8b7f0be6) (w 0x20541fd87a3037a 0x101c40c856316da 0x14d440d8533103a 0x157432e8763104a)) (q (w 0xd4c0ae84ad138e 0x20a43068a0488a7 0xd4c0ae89c708a6 0x1962229c81916d2) (w 0x2db63208adb851a 0x13dc5b54b7f8c1a 0x2cf25b5c1dd0fba 0x20a43ee89ad09ee)))) (q (q (q (w 0x2e540ed8b40972b 0x206c2038b6b102a 0x20a432f85350aaa 0x57425689c716fe) (w 0x207422981ad06a6 0x57430c8763104a 0x5760ae86191642 0x2dba229c59515e5)) (q (w 0x20524e3c4f702b2 0x193417c89ad1692 0x13243e089430f1e 0x20a40ab85f516c6) (w 0x13a4290894f0fba 0x1d8c412840702ba 0x55c27b84c89643 0x2c841f785629683))) (q (q (w 0x57451d85351036 0x153c32f4b21904e 0x2dbe1f7815c96d7 0x76c0eb8b990f45) (w 0x17d427b873296ff 0x2812399c7dd0c8a 0x2e562e1865b052a 0x1ccc41485c71046)) (q (w 0x14d440d840716fe 0x5745b58b6f0ab6 0x1d8c41288271032 0x2052590c81d1642) (w 0x189449f881b15c6 0x14842ec87dd04a2 0x6b41f7855b0792 0x574413865d1476))))) (q (q (q (q (w 0x156a5b5c763104a 0x2dac414851f16de 0x20740ae8b210cba 0x2dae13282f29643) (w 0x131a5cbc7710e6d 0xbc2404a9f953e 0x18bc2c885d29733 0x197a5cec73711ae)) (q (w 0xfbc2af4b9f8a96 0x1c325cfc15d173e 0x159c263874f09e6 0x11742f083d506ae) (w 0x18bc3bf8727137e 0x16fc5ce85d30b22 0x101c2fa83a70b3a 0x154440d8b691743))) (q (q (w 0x205c4108b9f0a6a 0x2094241881902ba 0x131a5cfc8270ec6 0xf241ca8ba3973a) (w 0x2e842af882309d2 0x205c410840707de 0x1d8c41285f502ba 0x206a5d2c65d104e)) (q (w 0x2e7c2418ba50c4a 0x170c0ae4b9f9032 0x20a40ae851f141a 0x2e7e590881d173e) (w 0x16c25d2c3bd0b5d 0x196c2f48ab7044a 0x2e8a2f4c4e9162a 0xe7c2f4838f0776)))) (q (q (q (w 0xffc2b48b0f0b5e 0x209c59d8aa515b2 0x2c3a2f4c825103a 0x2a942b48a05174a) (w 0x17a42f985c71046 0x17a641288291032 0x2ade2e186091629 0x283258aca150821)) (q (w 0x2e8e57a8b3b89d2 0xf3c2a14ba79032 0x258c3a1845d1753 0x11725d5c737132e) (w 0xf341ea854312ee 0x2e9c5d5cbab098e 0x206440f881b080e 0x2ebe2de8a0c975b))) (q (q (w 0x164a5d8c5c71046 0x2c1c2ec4bb3842e 0x18d41498ab8976b 0x17cc13085910cae) (w 0x2e742ec85d30f46 0x1d0c2a183dd07ce 0x2ede39b899711ae 0x2ee62f98ab50cad)) (q (w 0x15943a089bf0bc2 0xe3c1e685af0a86 0x171c41184c70992 0x11441308ab89777) (w 0x2ebc1e1835307fa 0x18cc2c885d50ba6 0x11462de88270c5e 0x16f43a288d71772))))))) (q (q (q (q (q (q (w 0x15141ee8bb49773 0x7240d34bb58a86 0xc5c18887dd102a 0x195c10c82e91026) (w 0xf5c2f985df0b6a 0x235c2658451071e 0x1d145dc86af0cee 0x2edc5dd8bb50e96)) (q (w 0x2e9c2e388230b7a 0x20a440c881f175a 0x101c5d54451904e 0x207c22885e8974f) (w 0x149c1a94451903a 0x17a632d85258a4a 0x7043ee8815063a 0xa5c32b4bad836a))) (q (q (w 0xcb419782f91572 0x1e8c1288261102a 0x151c1ee83e70bb2 0x2ed62de8bac9573) (w 0x55c55a85e90fb9 0x2ee61eb81a6976f 0x208c2de8bb70996 0x250c3a586af0b8e)) (q (w 0x2edc2654bbd8e82 0x151c37b83cd1286 0x16f45da8bbd1572 0x20645d185c71046) (w 0x2ae641389b7103a 0xffc2d7838f098d 0x11425dacad90ad2 0x1146414881f1572)))) (q (q (q (w 0x290a55ccaf51051 0x49c1584a438892 0xa34143831b1626 0x56455342b185f2) (w 0xf345ce84cb029e 0x195c58185f30516 0xac257ac5d30b22 0x164457a84bb0c4a)) (q (w 0x1f742d785d30af2 0x130429383bd0786 0x208c5218353141a 0x209c40f8ab90b8e) (w 0x114440c84831052 0x20a440c8ba3103a 0x11460e7832a8563 0x205418e82d714f9))) (q (q (w 0x2ae6506852b0382 0x11fc23b80e10859 0xd341a78ab888ef 0x14ec41482b10b7a) (w 0x2ae641384970f82 0x1924326823b0b75 0x69c00b8b5c95eb 0x2d763ae85ba9627)) (q (w 0x18945d1c5970b0d 0x16445094bb786be 0xbca5dfc62f0c92 0x53c32b88130516) (w 0x1e8c39a8ab502c6 0x1d2c2e986af07f2 0x2ae415885470b2e 0x20a42de84c30a76))))) (q (q (q (q (w 0x2cc0ea8262956b 0x28342ea85d30a56 0x2ef41a6834f0b2e 0x14ec55a81ad0a8e) (w 0x209c24b87c10986 0x171c41188290b7a 0x55c3c684ca8167 0x165c15881d30fba)) (q (w 0xf4c1f385d30f46 0x2cc1ee8541079a 0x130c29d88290b7a 0x125c3e085c71046) (w 0x15942f140b3904e 0x2ad61ff84c884c7 0x2ae60b18b13119d 0x1c32589cbb91539))) (q (q (w 0x159c587874f074e 0xbcc13285e30aca 0x2ae44098b13029e 0x192432685b905f2) (w 0x1abc4a189bf0f22 0x151c3a587410e86 0x1fe440b882115c2 0x17d42e388230986)) (q (w 0x19bc08a826a9627 0x6a455c85e302c2 0x1abc4a189bf034e 0x103457a87990f1e) (w 0x1b443a78567153e 0xd2c386870f0eba 0xf341e983df0e12 0x1fe440b88210a82)))) (q (q (q (w 0x2cc2fa8b130b8e 0x2ce4138493092a 0x11f401881270409 0x2c1c5de835f14ce) (w 0x208c2de85d50ba6 0x2ef22a0c6250b8e 0x16f42a08597175a 0x2ef22a0c5c71046)) (q (w 0x150425482b1035a 0x2eec1ff84c30a76 0x2cc2de87411286 0x150641485c71046) (w 0xc74368c2610675 0x20543d187dd14cf 0x6b40e781cd0386 0xfe459681a89573))) (q (q (w 0x165c23e85d3020a 0x16f45de862506be 0x1abc2e388231052 0x23745084b138e96) (w 0x2ae45898a430982 0x2eec1ff85410f82 0x2cc29d87411286 0x171c41188290b7a)) (q (w 0x174c2cb82b08983 0x150c2a283dd035a 0x20a426085bd0a76 0x206c2e388230986) (w 0x2e32158c0b3174e 0x18cc20282170d6e 0x250c46b84c70c5e 0x131a260c78f0f2a)))))) (q (q (q (q (q (w 0x1d745ce8709080a 0x13043248af50b72 0xf741e683e307be 0x2bd2260c5f50b8e) (w 0x1d643b08593068e 0x18cc11d82170ce2 0x235c324864d0c5e 0x150c3a187450f22)) (q (w 0xac42fa84c10a83 0x209c3fc88171042 0x20a2059c0b30b8e 0x2cc27484ef1762) (w 0xac62b48bb68167 0x171c4118825154a 0xdfc1bd85d28983 0x17641c285d491bb))) (q (q (w 0xa4414b8148870b 0x89401382790bda 0x2c1b281250b1e 0x2c3c56c839f084a) (w 0x13044ca85690b5e 0x120c26185c71046 0x2cc41289b70c42 0x2ae641384970f82)) (q (w 0x176a589c32f1029 0x9c05b4b2d84c2 0x6b42c787a3005a 0x150c2a2836507ce) (w 0xf041dd87430016 0x2ed42d78997073e 0x105c21283530ad2 0x2ae4260862115b2)))) (q (q (q (w 0x209415880b3104a 0x20921cfcb690166 0x2eac1ff80b315b2 0x2da455c839f1036) (w 0x13062b485ae873f 0x188430384170bd5 0x208c2b487729573 0x20942618ab70b8e)) (q (w 0xe7c27788290166 0xe7e1af858c8167 0x1f0255bc6090bd9 0x104a53eca7d0216) (w 0x2e3622e8461019a 0x187c552859711bd 0xc9e193878a973b 0x2cca3c5c3bf0749))) (q (q (w 0x1d14570854907a6 0x1cbc4b1804d0d5e 0xffc213845d0016 0xd541b18aa10e1e) (w 0x20845528b9d06d2 0x26dc40d87f9102e 0x171c41185690c3e 0xf8c50a8b8c9757)) (q (w 0x106c56c4bad879e 0xd8c0054bb186a6 0x165c55088df084e 0x1304038839d1762) (w 0x20a427e8bab132a 0x13a430f8569175e 0x20a25d5c5c71046 0x2ee62748bb5975e))))) (q (q (q (q (w 0x2ece3178bb30c65 0xbfc197829d04d5 0x2eee1288261102a 0xa7453e8acf04d5) (w 0x2a9a567c2f9056e 0x2a9e17c82ff16aa 0x20545aac1d90675 0xbe41328acf154e)) (q (w 0x1174230840b1776 0xf3c1f3853f0f46 0x1522553c5010fba 0x192c5538acf95c2) (w 0x26fc3c889350bc6 0x1e043c387010e4e 0x159c5d987890efe 0x1c343a9874f0da6))) (q (q (w 0x13f440b88210d6e 0x2a9e2e385b90bea 0x2c940b785a709c9 0x27b417f86271026) (w 0xbe415b8a7d102a 0x1e4446b864b0c66 0x206c41387430e8a 0x26dc56785b9136e)) (q (w 0x206c22e846107fe 0xadc1934813936e 0x152431982f9035a 0x1e443a2877f0c96) (w 0x204c39489630e4e 0x2a9c1b483e306ae 0x26dc40d84e90b72 0x1f7441388250bea)))) (q (q (q (w 0x20745d58bb90a02 0xc9e05985c71046 0x26fc1968bbb0bc5 0x20543c4877f0e02) (w 0x1b4c130862f0ace 0x1644128840b0e9e 0x1174230870d0f46 0xf9c29f85d30bb2)) (q (w 0x20841ee83cf07c6 0x17d427e85c7102e 0x1e1c49a8ace8a7f 0x208435b87531766) (w 0x98a369c5f5102e 0x189c1578b2504ca 0x206c17c8a7d13da 0x26dc31982b7020a))) (q (q (w 0x29f2131c8270bea 0x98c19688150632 0x164415b85d504a2 0x26fc46b862f0c66) (w 0x1d2c3a087450e02 0x17d44db881b0a92 0xd5c2308ae1104e 0x206c29f86d306d2)) (q (w 0x209c41284fd136e 0x2eac5dc85010fba 0x2cc2e38823103a 0x1d4c5d94263864e) (w 0x2c1c2a4453f8d6e 0x16442e985d507ba 0x1c9c3a2877f0c5e 0x17d4193826312c6))))))))) (q (q (q (q (q (q (q (q (w 0x209c5d588251772 0x20742e38823136e 0x13e45da42638166 0x13a42e3882304c6) (w 0x204431382ae84c7 0x4142f28265053a 0x34c207429d856e 0x16ba069c5e30bc2)) (q (w 0x197a193c5bf073a 0x204e31286d38a6e 0x98c05989ed903a 0x29f6130833c84c7) (w 0x2bd21e0c3c1016d 0x14fc3ae87810f22 0x1d72384c5f50e12 0x1dfc57a8bb30e22))) (q (q (w 0x117439487270f22 0xf8c1ef87090806 0x15042fa85c7079e 0x2ed42a0c5c70bea) (w 0x205c41085c71046 0x98c40d88270ff2 0x254c18d88148e13 0x117a388c25105f2)) (q (w 0x22c337429d853a 0x1dc20580a9011e 0x85c3ac8671053a 0x195c2f986331766) (w 0x26fc46b87111606 0x1d140e386870e4e 0x150c3d1874b0e82 0x247412883dd07f2)))) (q (q (q (w 0xda42cb83850fba 0x20a42de89730a32 0x20842e385411046 0x207441387f9102e) (w 0x1c24131881b0166 0x85c33887588117 0x18bc3198bb30476 0x1e443bf86490c9a)) (q (w 0xffc22e87290e4e 0xa761f183cf15b2 0x258c3a28ae10a89 0xf7c14e85fb175a) (w 0x209c3fc88171042 0x208c5d788291036 0x22c41282630b8e 0xda45c7429d8166))) (q (q (w 0x18cc592823b042e 0x2084324864d0c5e 0x2ec210bc8270ff2 0x2e742cb84c1073a) (w 0x2d622a0c61f11be 0x235c22e821707fe 0x1d0c3a287270f22 0xa7441485430e82)) (q (w 0x15a430f881b175e 0x171c411854106aa 0x2074131808b104a 0x2dc3d142178166) (w 0xf9c0d6806500d2 0xd8c2a185450016 0x2a943a2838106f6 0x117426085b712c6))))) (q (q (q (q (w 0x15a41ff842709a6 0x150410b8ad906aa 0x98c40d85c71046 0x2cc40e808b104a) (w 0x17845b986488117 0x1dfc3c089bf0f22 0x98e31086d2842f 0x22e05989ed0115)) (q (w 0xa76386875f15e9 0x26da269ca1501a5 0x22e04580b313da 0x1622059c5a90b0d) (w 0x15122a0c58f06fe 0xef458745fb95ca 0x11fa369c5690982 0xbd2384c62506ca))) (q (q (w 0x692388c2f7050e 0xe2448e47598db2 0x5ac17a49b78706 0x138c072842a93db) (w 0x142c1ce8a27142b 0x255a513c53306a2 0x28e42ad8483096a 0x1e8a4abc34f0a66)) (q (w 0x2df440a81e51736 0x156c24184b50f82 0x206c4138a391242 0xd3c045881f0a66) (w 0x2c842418ba0954b 0x209c40b882107de 0x22c40f815d103a 0x2b3e51c855e954f)))) (q (q (q (w 0xffc21580e51549 0x8143aa85ec954b 0x10a401a80e101ce 0x2b642cb854111be) (w 0x2a9a3aac34f0ad2 0x574412881b144e 0x2a9e5b4808b103e 0x207c4138aa512ad)) (q (w 0xd34412881b0116 0xb045b84957869e 0x120c25a86330f82 0x20542488af8954b) (w 0x2e2457e8a710c66 0x235c5528561035a 0x19243cc87950e02 0xfd42cb85d30b72))) (q (q (w 0x255c274850f0fba 0x17d4045881f1036 0xd3c30a8827104a 0x1f023eec829154e) (w 0x120c25a88151722 0x209c567855b15c6 0x22c40f83f5069e 0x29ac5b84957880e)) (q (w 0x158424184b50f82 0x101c4ab853116fe 0x17d440d87dd103a 0xfd41a68827104a) (w 0xd3c30a808b103e 0x2c823eec829154e 0x255e2998b9f0aa6 0x1dbc2f085650b0d)))))) (q (q (q (q (q (w 0x1f04085845f0e52 0x120c25a837d0712 0x209c5bf8732954b 0x206c203808b103e) (w 0x32c08b8a648e67 0xf5422e8463090e 0x250c4df84c70bca 0x16e4324878f0e4e)) (q (w 0x158c27485970ba6 0xda41fa8aa50e66 0x14cc40e840712ae 0x20942fa87dd0cba) (w 0x20a441387f91042 0x121e045881f1036 0x13dc34e4733964e 0x165c3aa8b2e8d3b))) (q (q (w 0xfd4399865d0a66 0x207c2438763069a 0x187c46f44878116 0x2b3c24d855c8e67) (w 0xfd45b7449b8a6a 0xdec23b47558ab6 0xd7c23b4763869e 0x2cba23bc34f0c4a)) (q (w 0x2efa3eec34d0b2e 0x121a413c79111ae 0x121e045881f170a 0x157c0ae83c51419) (w 0x26dc49d4aa5947e 0x22c40f85c71046 0x121c552894f090e 0x2832552c08b103e)))) (q (q (q (w 0x5742438aa78b86 0x138a571c08b103e 0x240728ae5874a 0x2da257cca6d0856) (w 0x207c2438755136e 0x2472571cae30116 0x171c4118afd8b2e 0x2b8c4a785571607)) (q (w 0x22c40f8487154a 0x255c1fa8b02954b 0x22c40f8aa5090e 0x188c13f82ac8117) (w 0x255e2808546890f 0x145e28b851306a5 0x193415b85f31501 0x1d0c38087910656))) (q (q (w 0x2cf41ee85470e96 0x1acc362821a954b 0x2a962ca8aa495c7 0x151a590ca930115) (w 0x1d1e28083050e8e 0x16242c380350409 0xad414282b2964b 0x2d6615b832e967b)) (q (w 0x2dbe253849d06a5 0x18645b8c595145d 0x2bca5bec08b16e7 0x2d625bfc58706fa) (w 0x1d2c31f88150e02 0xff42a4844b04c2 0x2c1c1ee838311f2 0x169c2ea85d304a2))))) (q (q (q (q (w 0x120c40f808b073a 0x12e4258835296b3 0x268c08587c11723 0x29e42e98b070b7e) (w 0x206c1ee83cf07a6 0xaba5cdc5950906 0xb545ceca810516 0x42c08c87c11022)) (q (w 0x2aba5cfc619020a 0x2b86272814f15c2 0x17cc40a82d90c7d 0x1dbc3a285e111d2) (w 0xffc22f872912c6 0x206c30c8b9f15c2 0x165424188250a6e 0x2dfc2b28b591736))) (q (q (w 0x22c30c881f0b2a 0x20745908b7d0a6e 0x2d6616e833c95c3 0x42c1e783d31345) (w 0x120c5b787c11036 0x26b428b8a2f0972 0x2c1c1308815154a 0x174c2ed87a30792)) (q (w 0x13a441483dd07ce 0x268e04585950c32 0x94415b82d91625 0xd4c2f989b50c7e) (w 0x13a42dc83c90c92 0xf0c46249ad8892 0x2c1c4d648c58892 0x1e4446285d30bb6)))) (q (q (q (w 0x150c3a587430e02 0x16544d18b730906 0x22c27488290c32 0x26b62cd8a2e9347) (w 0x207a583c5bf0ba5 0x268e40e8ae11346 0x137a589c60f1409 0x183c31e4a15942a)) (q (w 0x22c4b985990c32 0x2e6c4628b029737 0x20744d18ae112e6 0x2b8617f832a9347) (w 0xcb2581c16909c1 0xb4431f4b9b85fe 0x268c5b44b9f8c1e 0x2eae18a86589347))) (q (q (w 0x2eb60dd810b14f5 0x268c40e85330ea9 0x57430c89ac8eab 0x268c40e87550a16) (w 0x289c5b447558116 0x1d54251881d145a 0x161a3aac9a30116 0xb4432049a38b22)) (q (w 0x2ec613882f2944f 0x183c57b4bb58626 0x2eee2c8891c9773 0x5761a7835102b9) (w 0x24725dec5950115 0x1443824bbf9472 0xf6c054803906da 0x101420680910156))))))) (q (q (q (q (q (q (w 0x205c4108a9d098e 0x7345b783a70ff2 0x2e9c40d84ab0f82 0x1d2c343808b104a) (w 0x150c3a089430e36 0x2df4241875509de 0xdb62028b5a80a3 0x29925adc8f90b5d)) (q (w 0x17842f385f9019e 0x15945ad4bc186da 0xf41b684c91782 0x1441eb80ab0072) (w 0x7343438943137e 0x150c3d1874b0e82 0x17541ee83f304a2 0x171c41185bf0ba6))) (q (q (w 0x2dbc2ca87f91042 0x206c25587c1093a 0x1d542778483174e 0xf65be808b104a) (w 0x22c48e88c51625 0xf44148bbd16fa 0x1460198a46807b 0x15ac5bf846d0b0d)) (q (w 0x18645de8b21007a 0xf640f8b7d0116 0x5741b6ca39160d 0x2df4045803d145a) (w 0x2b6201ecb69177a 0x237c2b48b7f08ce 0x185c3028a2682bb 0x12ae21385f0893b)))) (q (q (q (w 0x692343c2ff1549 0x48c5a147558212 0x1fe613f82f28f47 0x57240fc4650cbd) (w 0x2da4045803d0c2e 0x9e42f7403d977a 0xf74509408b8c0a 0x1d043c785430c92)) (q (w 0xf0c2ec415d89de 0x237e3028af69043 0x17aa01ec03d16f9 0x181431e477d8efa) (w 0xc144e34a138b36 0x1c541a3835c938f 0x174064866f0e32 0x117426384c9003e))) (q (q (w 0x81c479405d88be 0x96435886ca8193 0x289e22383528e2b 0xe6e4be87170735) (w 0x138a38bc48d16a1 0x7c1ae4b138a2e 0xd4a590c45f08ba 0x101c02e4b43972a)) (q (w 0x576591815c80bb 0x209e3a188270e89 0x290c25d4b518a8a 0x5725adc5bd136e) (w 0x1e0c2a2415d8efe 0x2df635b871296d3 0xa8a5cac31105e1 0x4640d44bbd8bbe))))) (q (q (q (q (w 0x1c343bd85fc9783 0x2f161de8a249787 0x88a5e1c43b1785 0x2f0c324422382e6) (w 0x2f1e1df85d29787 0x16f44db8a4306a5 0x2f2e468874a9793 0x2f361a683510975)) (q (w 0x2cba5e7c0270095 0x29840d54b2f978e 0x13225e3c1630996 0x122c2a4478d8f1a) (w 0x2c0e2138b0297a3 0x1dd25e9c4430859 0x101c22f4bd58e5a 0x2f66203845c97af))) (q (q (w 0xbca5edc5f514e5 0x101c4714bdd921a 0x26642314bdf8216 0xb1c47a4999898e) (w 0x251c17348f58396 0x2d0e4a78b4297c3 0x190201ec03d1031 0x42453f48198c1e)) (q (w 0x2f962e0865497c7 0x19625f3c10914dd 0x182432b4be98c12 0xd4c1e485d297d7) (w 0x174c31c865497db 0x18dc32f46398b86 0x2fbe30e865e8c6f 0x2a5f8c1590991)))) (q (q (q (w 0x20c25f9c03101c2 0xe845fac83b0b8e 0x2f2e5e5854897ef 0x14045644bf9858e) (w 0xc2428089529593 0x2ff6163883e97f7 0x16da5ffc21f05ed 0x96c1264c018ad2)) (q (w 0x3016182864e9807 0x2e6a603c2190495 0x97c3d248f191e2 0x56c0af866e9813) (w 0xbfc4f58b9a9817 0x148428e835293d7 0x173c2d88bf4981b 0x25043ef4c0f8496))) (q (q (w 0xbe418482f509de 0x17d4196882b104e 0x1d2c42087011736 0xf9c41d8549123a) (w 0x74460788310b8e 0x97c12e87a5105a 0x303e41b824b04a2 0x2c8427a84f316f9)) (q (w 0x101c4a1872700ba 0x13bc0dd8b5080bb 0x1f0c41f88370bea 0x120c4708b6f0942) (w 0xdf4399883d069a 0x171c41d891d1082 0x1782250c3890706 0x20fc2b38b218bea)))))) (q (q (q (q (q (w 0x20dc3868a2d0e9e 0x131c27784f509e6 0x20cc2038bd907aa 0x1c9c4a189bf0942) (w 0xd342418839105e 0xdf4399883d06d2 0x171c41d891d1082 0x2eca250c3890706)) (q (w 0x28b43ab883f0bea 0x13d427988370e1a 0x120c41c882f09de 0x1ccc41e8369069a) (w 0x20ec48e884106fa 0x1dfc1c483830b8e 0x17d45af4b7d8942 0x20dc516883f0ba6))) (q (q (w 0x12843c78b7d174e 0x1ccc41e834d0906 0x20ec48e884106fa 0x12861c483830b8e) (w 0xb1c0e588d10f31 0x16e441687a50c92 0x17d4128825d04be 0x20fc3e189b50ba6)) (q (w 0x20441a68a2d096a 0x21041be8733107a 0xe0c2e3883b123a 0xf9c3d241cb8712) (w 0x26d4413825f0a86 0x72c41b88110906 0xe0c48e88410bea 0x171c41d8733107a)))) (q (q (q (w 0xbd2468c38906fa 0xc2441587df02de 0x73c552868705f2 0x97411f8835105a) (w 0x1f0c41989b50942 0x18645c884a70b1a 0x72c41b88d1107e 0x2104408837d069a)) (q (w 0xe0c2e3883b123a 0x24447641cb8712 0x73c1f385490216 0x97412f882d0f4a) (w 0x1f0c41b8833136a 0x120c5c884b3094e 0x14fa250c811069a 0x13e40e883e711ca))) (q (q (w 0x23d43e144b389fa 0x1e942598837096a 0x94412e825f105a 0xda42418839105e) (w 0x20fc2fa81cb1022 0xe0c48e88410942 0x171c41d8733107a 0xe242ed838906fa)) (q (w 0x90c10241cb8706 0x72c4184243805a 0x17d42778b508397 0x12ce18c833a8943) (w 0x1e9441687df04c2 0x6b40df81c1036a 0x268a468c4a10a7f 0x23962f0862f0aca))))) (q (q (q (q (w 0x1ca4393876f0efe 0x2a0c3e1810b08be 0x20cc41884071742 0x17d446888370a6a) (w 0x120c41c882f107e 0xdb2468c65d17ea 0x268e2568a2d0b2a 0x20cc2ca8b0716dd)) (q (w 0x13bc4188483174e 0x2fd446889a3106e 0x110c27248d1907a 0x1cfc1a9814f0892) (w 0x161c3d285bf0b4e 0x29e42ca825f0ba6 0x19745fa81cb0906 0x20c44088533106e))) (q (q (w 0x2c1e0a7873e9347 0x97c2d387a509ca 0x19742ed85d30b0e 0x20c44088533106e) (w 0x20ac2d58a3296a3 0x57c27285d90bc6 0x2ccc0a7825f0ace 0x1c3c0d387a50e06)) (q (w 0xf8c1e983e712fa 0x24d42a2854909fa 0x1dfc3c386af137e 0x2d442c8862f0f12) (w 0x17d421884490886 0x20444d1883f0976 0x20c441b88330a7e 0x234441a85330a6e)))) (q (q (q (w 0x120c41c87fb105e 0x20f45fa859d0396 0x14dc4d18b5a8a7f 0x3022468cbf50a66) (w 0x55c40889a38e7e 0x149c41b87df1062 0x72c2418aa71686 0x20d42de8a431792)) (q (w 0x21042de85d911a2 0x247229fcbf50a7e 0x18dc2e948d18b2a 0x13bc5d388308c6f) (w 0x28b45b788371066 0x234442086370b7e 0x14fc41e8bf50906 0x13bc5d3805c8c6f))) (q (q (w 0x20b202ec5f502ba 0x7340e787a5165a 0x17441988e10f86 0x235c317859106e2) (w 0x209c32485430f2a 0x1fec41784ef0942 0x1762fa84831072 0x2f6426383d51061)) (q (w 0x19243c787271286 0x244418415d880e 0x76c3d28bdf0943 0x6b40ae84f70fbe) (w 0x28ac2af87c31066 0x17d402e88371506 0x16f41a988410892 0x72c24185b90b7e)))))))) (q (q (q (q (q (q (q (w 0x14fc41e8bf50b3a 0x19b40b084cc80bb 0x32c2d7874f071e 0x179400f85650ace) (w 0x101c5ec845f0bc2 0x7e2ce87fb105e 0x6b43e187851059 0x1f7c2af84a503ba)) (q (w 0x13a427784f7106e 0xfc07881368197 0x1acc08289c70592 0x1014240829d04d6) (w 0x17842f183ff081a 0x1c0c367868b0ace 0x1f0c57a875b0eba 0x20bc51584a5074e))) (q (q (w 0x8ec24188390ff6 0xfe2fa864d0c92 0xbfc3d282611059 0x101414e826b07d6) (w 0x159c2f085e3081a 0x2bd43ad87030d9e 0xfc41b85430762 0x189406586490c9a)) (q (w 0x1e4449a801f1066 0x19dc3938943137e 0x1e043c387010d32 0x17d431787890efe) (w 0x16742418839105e 0x164429f883d17ea 0x1742ec82510ba6 0x2d6a00fc637107e)))) (q (q (q (w 0x2f24553894f1262 0x72c31b801f1082 0xb9a00fc53f17ea 0x110c17f84e1029e) (w 0x87c1a9882b0892 0x15d42d883270432 0x176412e882d0cbe 0x92201fc8110396)) (q (w 0x16ac32f805d8afa 0xd4c274844309be 0x16e42df85cd0c92 0x1e0433b8791007e) (w 0x120c2fa862f0f12 0xfe2c888110396 0x32e5e48973154d 0x5a458d8a8303cd))) (q (q (w 0x90c100800b181e 0x169c2d58b7f0b16 0x110c26f84e117ee 0x97c2df83530892) (w 0xfc2ed85d304ba 0x14fc41e84831022 0x7c41a80cb1082 0x20fc49881cb17ea)) (q (w 0x17aa00fc53f1526 0xd4c01fc44b0886 0x32e30f8569064e 0x17644ca823f1021) (w 0x163c01f83530b7e 0x72c00f861f0ad2 0x2f7c3e1401f97ea 0x120c5158a831066))))) (q (q (q (q (w 0x57604d824c826f 0x137c50a84690cbd 0x1cfa0f3c1cb0196 0x884039424382c6) (w 0x90e121883480e7 0x20ac462835103ce 0x20dc1e283bb131e 0x7c1f987a507de)) (q (w 0x17520f3c8110906 0x90a135c58d047e 0x9ac2ca84bb0a6e 0x20ac0f3865d0b6a) (w 0xfbc3d28837131e 0xd441f983c50776 0x204400f81cb0906 0x20b425987de83cf))) (q (q (w 0x24d42a188e90a02 0x93431780af0f0e 0x20f42c885790bea 0xf742d784c10baa) (w 0x2ca121c81104be 0x1392059c2430b96 0x140441a87df02d2 0x17d4561824389de)) (q (w 0x26404d883d0016 0x16dc12585b90ad2 0x97c1ee80b30b6a 0x90c34340b39022) (w 0xbc400581c11056 0xa341428099105a 0x8042d4824b05b2 0x2a042c3858d0baa)))) (q (q (q (w 0x97c059883f0b2a 0x281441b83fd1082 0x2314241865d0aa2 0x110c2258811003e) (w 0x2ce0e581e706a6 0x20ca121c2ff0de1 0x197c41e8625174e 0x210424184ef164e)) (q (w 0x79c1a9844b140a 0x9ae00f88c50396 0xadc16389291059 0x101c10b829d8c66) (w 0x204430f883d0bea 0x1abc0a78734842f 0x18cc17c87890332 0xb2653a82c714e6))) (q (q (w 0xb24416825d0965 0x85c2fa84f70fbe 0x1e94593865f107a 0xfec41f88330f86) (w 0x12b45158a830ab2 0x210441a826b106e 0x23142418a0509be 0x112c2268811003e)) (q (w 0x72c0f383530886 0x6d43a340b38166 0x5a40b887df1056 0x169c2c582010016) (w 0x97c5fb85d50b72 0x5a40da87de842f 0x26c357800b034e 0x18bc1268789010e)))))) (q (q (q (q (q (w 0x17d410b85910afa 0x2fdc32f8a93107e 0x2044270814f04be 0x17542fa8b22842f) (w 0x92c25885ab107e 0x69c52d80870f86 0x68453d426b8906 0x17d447242c987b2)) (q (w 0x116c3e184b1107e 0xb240d483db0216 0x1c6c4df88d704d6 0x1d2c3a087450d5e) (w 0x204412f838f0a92 0x85c29b88330cba 0x2814420883707fa 0x2cc065883d0896))) (q (q (w 0x72c0f383530886 0x120c00f83dd118a 0x20b418c819884d7 0x6b40da81c10fbe) (w 0xff410b84dd04d6 0x11341ee8483106e 0x32c41e80b30886 0xd4c2258a051082)) (q (w 0x7c46281cb03ce 0x1aa446b829c842f 0x1e940a785f51706 0x138441f88330f86) (w 0x28ac541855907f6 0x210410b8533095a 0x120c0658a05107a 0x112c408801f118a)))) (q (q (q (w 0x72c0f383530886 0x2c9c09b883c8197 0x1f0c3d281b70122 0x92a09bca8307f6) (w 0x9ae1fe821784be 0x20d400f81cb026e 0xe8c03588110442 0x4de05981e70196)) (q (w 0x1ac09b855104d5 0x2cc06583a30442 0x7c0e5881103ce 0x2ce10f82f4803f) (w 0x92a00fc01f1061 0x32e10f898f0b9e 0x93209bc569007d 0x9ae2bc81e78ba2))) (q (q (w 0x2fd20f3c57d03cd 0x187c09b401f803e 0xa762778542826f 0x20fc3e18b391059) (w 0x193c4ee832c8593 0x11a62d1864a88b7 0x2102259c28d0285 0xc7c32c44dd8cb6)) (q (w 0x156608589a08a7f 0x12b6256836d1459 0xcb45cd82f909b9 0x7442a4874b0e02) (w 0x263c3d2882d1056 0xeec1f9825104ba 0x2cac2ea83dd118a 0x20dc40884830b7e))))) (q (q (q (q (w 0x171c41d8595095a 0x97c12644dd9062 0x93a31bc3fd0aeb 0xd431b8b2b0b52) (w 0x2dbc1b38af3005e 0x18642ca84ad09ba 0x171c41d801f0396 0xbd226ec8311022)) (q (w 0xbe4415821f160e 0x1d2c380832d1736 0x1e941f381d10a92 0x94412e825f105a) (w 0x247442085db0c6f 0x20442e3883b0906 0xbc4ff46879062 0xb1c3e188e106ce))) (q (q (w 0x4dc41e85f50c66 0x171c41d801f0906 0x72c1a984dd107e 0x1e0c418881104be) (w 0x2814420848311d2 0x20ec1a984490896 0xff41ee88310b8e 0xcea345c53b0396)) (q (w 0x192c2a482f9035a 0x1e043c38791126a 0x1524496864a8e07 0xcf419b81ad05f2) (w 0x16e43818633056e 0x17d4345882d0baa 0x20fc2418137107a 0x112c502884109ba)))) (q (q (q (w 0x171c41d83530892 0x1a1c1fe825f07ba 0x20c4408853b0396 0x1a2e236865e8d0f) (w 0x15fc126802f148e 0x210434386370af6 0xd4c224844b140a 0x20ec00f81cb0906)) (q (w 0x18de41888110b8e 0x1a2a343c5bf0bb1 0x7c29d8bcd08de 0x197a237c4dd0c6e) (w 0x27aa31bc5af0b02 0x20b427081bd029e 0xe8c41584430f4a 0x23e41fd825104ba))) (q (q (w 0x1410c821f0776 0x16c42e985d51082 0x16042bd8a0d06ce 0x18dc0e5865f0c4a) (w 0x20ec408846f106e 0x2f1400f88310b8e 0x20ec00f81cb0c6e 0x2c7a2bdc8310b8e)) (q (w 0x27ac0a18841052e 0x12fc46c8163056e 0x87c1a881bd1056 0x2c3c41687a50432) (w 0x94412e825f049e 0xbc01a80290aee 0x174c2ec88350066 0x1544299855306ce))))))) (q (q (w 0x72c241857b08da 0x20442e3883b003e 0x11bc41b84dd107e 0x23d43d240299062) (w 0x94412e825f105a 0xbc01a85f5049a 0x4dc1b387c3107a 0xd4c5158a831082)) (q (w 0x20dc01485bf0b7a 0x204426e883f08de 0x7c41885c71076 0x2cfa00fc4830396) (w 0xefc1d140298886 0x2d220e5c5b70b62 0x96c408446f8632 0x97f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(15,14564114486),(20,981904030141407383),(29,693282995252667918627511648273),(30,174),(31,1108019114164297941),(40,119311374540951),(46,1112517212877742250),(57,71031845175179849388621963),(69,1121531563454644411),(89,1058449279075868826),(100,2028448957264014187369993070764066),(101,8670911078028834889870),(105,916177787583101432530488442964),(155,133606435135701),(174,792729752825897095),(187,119859250954395),(188,3383607),(209,36572035410388215885144078),(229,1058470171877130378),(243,1112517215092334734),(251,1819509227992186914),(253,161630893957126),(267,96218677125262),(269,1342130966025822218),(273,8966176086144348250251),(275,128654538793115),(289,114852565094406981989965883),(305,16309248215),(309,1049463521774264462),(310,34458075451054093767082002),(311,1378164162030886930),(334,12987070831177367224400),(344,133606435119305),(356,6490985149463174725240367836741664),(403,129207784661197),(421,14794739153262386675778),(430,1468216364308684806),(438,1058473470882119885),(450,15839338672),(461,2150183031385254387290908018622474),(463,1108013066112016550),(480,62871706699349633019265160),(512,2028466291749516060052333485178886),(519,12470404365078758055954),(520,12470512451469814947858),(521,12470512453668838203410),(552,11806353092076122865689),(553,1121531562313826504),(556,1878064824006230098),(557,940931151596866714455803133984),(564,14020088509751536091179),(567,106113610784921),(571,8929224050653963935945),(579,1094477526137757862),(589,123709823836320),(590,136905506881719),(592,100059182145551),(597,9076892583234062663827),(598,1121525515402617049),(601,6973589919925296857224),(607,869294795520090166),(608,133606502392010),(617,503637179181652529255754080857739783372866),(643,2028478672963555933725056765018140),(651,121510733349021),(658,139103053611165),(662,1135030266232520860),(663,1094477526070509718),(671,139104597278877),(672,135255098466470),(684,3247018808625516978190),(691,23757406307),(698,96218408689806),(713,197919140020264),(733,1639370194860736556),(740,26106216526),(756,1139540461520126109),(763,13872496542212319518776),(765,29319845722928921511723030),(766,1675405039932162132),(767,1675407238955417684),(769,136905506955477),(781,16711925975),(796,9335174018565091754189),(816,14351864145614343323654),(817,13651153631026661179442),(818,14499438098204019736582),(819,14647012050793696149510),(820,1747451633954258978),(821,282280554242609088729612304402),(822,14942159955973048975366),(823,15089733908562725388294),(824,1842027226129039394),(825,3449143),(826,3514655),(827,3547451),(828,1445753894462185570),(830,3285257),(832,3350797),(834,3481873),(835,129206576586928),(839,3350805),(842,3449113),(843,3514649),(844,3547417),(846,68457777383735339923533166142359355421),(847,3416349),(848,3514653),(849,3547421),(850,3383583),(854,9187586568370538348697),(855,3547423),(856,1769969632091111458),(857,1787984030600593442),(858,1805998429110075426),(859,14499591248083033849922),(860,26307543118),(861,16309272759),(862,3186983),(865,3350823),(868,3350827),(871,3186995),(872,106115489857681),(873,1094504467595501786),(874,2892087),(876,1292586425543950368),(878,3547447),(880,1409681661901471778),(882,3350841),(883,3383611),(884,3416379),(888,14020088512500852293692),(890,3210003717241516040217),(896,3547457),(898,2028448957264014187361744988487686),(899,27112849486),(900,999917878961684615),(901,3187015),(902,14942313105852063088706),(903,15052993570294320398402),(904,12550750362),(906,3689569515315591921680),(907,12618009843415447429145),(908,262466865186225991416331452422),(909,3383631),(910,3481935),(912,3187027),(915,3383639),(917,1544788004676763680),(918,3514711),(920,3318105),(921,133606435258566),(922,1288072926284955665),(924,3514715),(926,1108013066850066607),(927,436897547668373521),(932,436896997308579865),(934,122408203798455938494070850),(938,1288059732145422361),(940,3579082725447983906838),(945,609139647531830052522932445385),(946,1292566082363998234),(947,11585118278274758623261),(948,11806208973589243494429),(949,121509995192496),(950,119306676412550),(951,3416435),(952,3449203),(953,1139539913509388492),(958,74357941011906633402073300),(961,3088737),(965,130307833028746),(966,3394610782210772647950),(968,3416445),(969,11326598117525976858630),(973,1107986675685277831),(977,1107986675685073031),(1006,138554170278089),(1020,1094478076094898330),(1033,1794263),(1036,1139547611432943800),(1039,135254494601427),(1040,129757204816048),(1122,14832836817),(1123,2629919),(1124,176473763954710),(1125,2842945),(1126,1292568831210160160),(1127,1288079525166710806),(1129,1292568830941724704),(1130,102816283074587),(1131,3449209),(1132,71334297747781722267123744),(1133,36574286156377732283760672),(1134,15839338695),(1135,16712098008),(1136,119311441690777),(1137,3247018815222586720270),(1139,36574286124865180886564896),(1140,1585320401054597185),(1141,2892063),(1142,194065949966350),(1143,3088695),(1144,309517654212968340240143351840),(1145,247613398103517356856353030178),(1147,1107986123713880115),(1149,1544801200426909752),(1150,1058448728514674830),(1151,9076626847213594812551),(1152,1094478076094898346),(1153,10551947485560669921312),(1154,792347517355601883927392223264),(1155,74357129229054504644845703),(1156,1288079525166710798),(1157,123154966519841),(1158,1094477525801844870),(1159,11437526296992653131814),(1160,11806479192865622130736),(1161,8707921645472109117579),(1162,1288082823433101326),(1163,2629947),(1164,37782510824073876493189162),(1165,8154325639884241059904),(1166,139103993397456),(1167,16712040624),(1168,1013430877135569050),(1169,9335174032860487762098),(1170,4612208486017445355549),(1171,2398346971950310670350),(1172,106115221545120),(1173,247613398103517356855010697234),(1174,3121505),(1175,1121531563521802441),(1176,1818839),(1177,3121523),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,1013431976446206112),(1182,3121473),(1183,309521584070549411513952895005),(1184,707150362641645626),(1185,3383643),(1186,29319845736440270149648410),(1187,2842939),(1188,2580767),(1189,102814874558598),(1190,3121499),(1191,139103322218696),(1192,100617126535338),(1193,29319845722916825407553568),(1194,36574286156372784414244886),(1195,12987070831176628568093),(1196,2629943),(1197,968375087236792470),(1198,1414228693312036890),(1199,2810167),(1200,1292563883072208918),(1201,3449175),(1202,2810143),(1203,3247018808625516986390),(1204,3088727),(1205,2547999),(1206,10588949044705714552854),(1207,9150548936445525671993),(1208,1107986125593895062),(1209,139103053766856),(1210,9150593984536427307062),(1211,2892119),(1212,9150593972441799458873),(1213,963876435813646394),(1214,14315123807345938333762),(1215,846779546028261515),(1216,1139547611231617208),(1217,16510623959),(1218,1121531563454693560),(1219,103366643826827),(1220,842269349062525062),(1221,8264983612170240573536),(1222,1058448728581857446),(1223,1062978718233223343),(1224,106115490054319),(1225,2580791),(1226,133606502391978),(1227,3416411),(1228,27808651550416138681237526),(1229,1108019114768220338),(1230,12765664863547799822362),(1231,2744607),(1233,450663675724193690750273634330),(1234,127556637876399),(1235,100617059385486),(1236,1134992872366907451),(1237,8929061886975671803965),(1238,136905708208329),(1239,9298212941231439749181),(1240,2398328957551801188366),(1241,1008926173768187931),(1242,14564270256),(1243,139103993274569),(1244,9298167939323382202461),(1245,3039547),(1246,6494024117452704669832),(1247,3383667),(1248,3039553),(1249,8634076146023963771018),(1250,37783211921949166198521888),(1252,16576823382),(1253,12550873242),(1254,3121529),(1255,1855518784631537696),(1256,1445688469694595098),(1257,19647258443769736931311642),(1258,609134509597087682599794770070),(1259,247607956756593337525648572422),(1260,1693481561117065272),(1261,13872496542762679066649),(1263,16576872534),(1264,9150639008432972570679),(1265,18136064257745605462638614),(1266,36573843362457421347078166),(1267,8633913992245169733770),(1268,1116976274834137143),(1269,37781330205425513064038426),(1270,846779545692643467),(1271,3121467),(1272,129207784136843),(1273,1062972671053398160),(1274,129207784038539),(1275,11806461178466844147744),(1276,1589837195895308344),(1277,139103993348266),(1278,96216797241383),(1280,1058448728581857422),(1281,139102985822269),(1282,139104597401820),(1283,13651108582383788974135),(1284,1445686270402904086),(1285,8191345281055680061587),(1286,16980476124),(1287,11585073225236054728730),(1288,15839396041),(1289,1121531563454693577),(1290,73148203431966121018425546),(1291,2028463815567242959403672777801746),(1292,1134973634403524686),(1293,1139544860908855483),(1294,1396207697464320022),(1295,9150449786876590481433),(1296,123709890977992),(1297,7084252354570109820987),(1298,121510599164104),(1299,134704336044232),(1300,134704738697416),(1301,123709622509772),(1302,136904298930380),(1303,136905708339416),(1304,13872496542762007986201),(1306,1693488158186733624),(1307,12953452704),(1308,15101231313),(1309,1013431976446238880),(1310,1094477526070542490),(1311,1013431976714641568),(1312,139104060407869),(1314,8043744272225300602907),(1316,1094477526070411414),(1317,8966117539351138853014),(1318,16309272791),(1319,1108019114164330709),(1320,1139544861244612796),(1321,9076798001593970139286),(1322,1292586425544015904),(1323,3579082729846030417942),(1324,999919527894032538),(1325,1288077324331466777),(1326,1094498968359362743),(1327,1107986675685048467),(1328,2842911),(1329,37781330205426611501801486),(1330,2028466290842674116885172300431366),(1331,1139516819335520401),(1332,1292566082363932698),(1333,36574286084332234618626073),(1334,8634076146574324023500),(1335,2066283061724913516558),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1339,1135035764528881872),(1340,16711811248),(1341,29319698144468883111936022),(1342,106115221422225),(1343,3394610777814538125334),(1344,136905574121656),(1345,123709622419609),(1346,13959503921),(1347,13872888358678435397681),(1348,931027631282565655659077173273),(1349,12765628834750780792861),(1350,16443203754),(1351,1292586425275514912),(1352,3579064711049474424846),(1353,2040030),(1354,1288061931168702486),(1355,10551947485560401297437),(1356,7933050323380293140618),(1357,702645114417455128),(1358,12765709902292852490266),(1359,35063091961364546388115530),(1360,135256239522002),(1361,1441240395807162424),(1362,75260244393928839265746976),(1363,16980345037),(1364,102815746965565),(1365,1292563883072307222),(1366,2066283061724913549334),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,12986944725439193096224),(1370,1558361475721682970),(1371,1139545961964257458),(1372,1139544311555875029),(1373,1139516820946133145),(1374,1292599619347955737),(1375,157239759601686),(1376,16712098014),(1378,8302034751047790174353),(1379,106114684551321),(1380,37782510927659966457446429),(1381,9076798002144061571207),(1382,9187586568370605449369),(1383,1013431976714731680),(1384,1108019114164265138),(1385,1013416031648415897),(1386,3579082725447983906830),(1387,130307900211400),(1388,16309379282),(1389,139104597278905),(1390,1288077325875019802),(1391,307044495029306091031447011394),(1392,11806479192865622130720),(1393,32040223766784440828968970),(1394,70730351792736861997449354),(1395,9076748444953826705555),(1396,129207784259659),(1397,9076815998398145806471),(1398,8670987639222433071242),(1399,8043744298621432561863),(1400,9076843043637826224327),(1401,1108013066850320584),(1403,16712106200),(1404,599233709365916789913845137612),(1405,9076816006644751515782),(1406,139103993200841),(1407,1121531563454644407),(1408,1558296054712582203),(1409,8966117539901095518355),(1410,129756130836625),(1412,1396163716999209010),(1413,73752592536779443454320793),(1414,1139544861982810325),(1415,1062978719844090060),(1416,1697892797673570336),(1417,8191340768109532520602),(1418,2312442308819152052944432278290450),(1419,106114683740217),(1420,1013431976244936864),(1422,869297544366366874),(1424,13651153631026661310546),(1426,1108013066850058414),(1427,1990878),(1428,1585381974309797920),(1429,16712040656),(1430,127557309046929),(1431,1135035764528775371),(1432,66497229585940075653529739),(1433,1012721393541574235948188811274),(1434,123617277192009961460531234),(1435,37782916774058281436413978),(1437,16980475997),(1438,135252212498582),(1440,1558314196654506013),(1442,32040186972370535933100038),(1443,1013431975707648145),(1444,106115489857689),(1445,1108019665060642899),(1446,1108019665059864627),(1447,10551947485558857768985),(1449,1135044011000307920),(1450,869298093987963025),(1451,86748101947868244244430873),(1452,1121502421899804825),(1454,1783485382936592428),(1455,1711498158918238300),(1456,37783211921963461326110746),(1457,36574249208860685067567129),(1458,37783211921963461326110749),(1459,1292583676697788442),(1460,1697910392007360544),(1461,103366643630131),(1462,9335174032860554952920),(1463,136903762043084),(1464,16712122584),(1465,2040024),(1466,34758794281953104350101526),(1467,1139544860908806301),(1468,91819019985034),(1469,1540279456911474713),(1471,1108013066850345174),(1472,4464503924086947323918),(1474,1843415),(1475,849303339624973870246088081440),(1476,1818807),(1477,269902968788159846498022473772),(1478,846853145309220565352855535686),(1479,3874266655027114606626),(1480,136903761952921),(1481,7626953570371634206016490371997718),(1482,1139516821147631786),(1483,3039579),(1484,74357129229057799958421639),(1485,11806479192865622065184),(1486,9187586561771388199062),(1487,1139547611433074871),(1489,135255098466502),(1490,1062978719844114637),(1492,12986944727638820380743),(1493,139104597278907),(1494,3579064714900986707993),(1495,16980467932),(1496,103366643867802),(1497,13873572905823675023432),(1498,102816619405466),(1499,15168364745),(1500,16980582616),(1501,139103993200745),(1502,93696068076206599713513494),(1503,1139539913912099028),(1504,1288077325875019790),(1505,517249969341432039186687935647780430217282),(1507,3394610777814538043406),(1508,139103993274572),(1509,29319698112935438443741216),(1511,109962371137673),(1512,12987052816778589241376),(1513,1089990971155439762),(1514,3039575),(1515,12618090910408166268950),(1516,12618090910408166268998),(1517,309521584070535900715876286496),(1518,8965964399367460831366),(1519,34759975017706602023297038),(1520,1562782060006162458),(1521,27808651491856697866321945),(1522,1139544861915709645),(1523,2066283061724913541134),(1524,139104530170044),(1525,139104530301116),(1526,1044956623813607624),(1527,16711925943),(1528,12765561280206010277917),(1529,116009685147786),(1530,15704965174),(1532,299610809205174961963494801433),(1533,37782510927659965920575517),(1534,9150404751430072582169),(1535,1058448728716075162),(1536,133606435012778),(1537,869290946491195534),(1538,14020088505352482938909),(1539,96768768458795),(1541,15089733922307694616582),(1542,123709890822301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452349,get4 s2452349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce226ec28105e5 0x35c0cf457b8632 0xe241a940d78336 0x15a409b8b7f0b03) (w 0x2c48684aa8c6f 0xbd407182f08957 0x1c0e04181968d17 0x175a3a3c157034d)) (q (w 0x178a3adc2510b22 0x7e44f2475d84ce 0x1e062c3858f0b22 0x1e161a9844909c1) (w 0x2a413cbd308fd 0x87438848d181be 0x1e1652c878491cb 0xcb247ac1ff0565))) (q (q (w 0x1fa247cc2fd038a 0xf2429549a18a32 0x17924e3c6590cae 0x99c15049dd84ce) (w 0xe241bf847e93ff 0xb4017858e9467 0x235c2fa86309487 0x11ec1af8784948f)) (q (w 0x1dbc2f347858902 0x27364e6864a94b3 0x2b5a53ac5f51149 0x1dc4eb4ac3936a) (w 0x160431f407780ea 0xa1c32b4ad7850a 0x18042f68ad70b82 0x190257ac617007e)))) (q (q (q (w 0x17b457a8b07850a 0x16da57ac6170c02 0xf258dc5b1077e 0x46422f4b1f843e) (w 0x21840df87a89647 0x211c0aa87e69673 0x2d0e2808544967f 0x11943be832715ad)) (q (w 0x17b42f5803f0cbe 0x4645374ad78c2e 0x17b456b8b0696a3 0x19c5bc4ad78c2e) (w 0x1a2c583c24b0492 0x27343184b5b85ea 0x7f409182b4939b 0x2df614885ec96f3))) (q (q (w 0x17542ed83c50b89 0x24962fa89249707 0x18ca5d0c3e70a8d 0x39c2734b6996d2) (w 0x2f16313858e974f 0x163a5e6c54106cd 0x15a42c44bd38ad2 0x302614682f097ef)) (q (w 0x10a2607c3550b1d 0xa146044c11888a 0x13bc27887f69813 0x228c24b87ce9827) (w 0x305e51c85da982b 0x175260cc2850569 0xf1c0cf4c1b8b7a 0xad260ec5210abe))))) (q (q (q (q (w 0x229260fc62903fa 0x304e60987eb0a02 0x1ee250cca19110d 0x2f5a610c7bd0bea) (w 0xe44200472b8e56 0x87c0e54401872e 0x2d2e2f98b4a9847 0x162a612c0eb0531)) (q (w 0x26e2613c61f0ad6 0x187c2f749b99826 0x137626e80e51827 0x18cc27484830ab9) (w 0x304626a8c109853 0x30ae29985350851 0x30b652182010499 0x30be04d80990015))) (q (q (w 0x30c61f883f706a5 0x30ce01580310499 0xacc1568c3591a2 0x25cc2954c378cba) (w 0x113c29283c3129e 0xe840b684e29873 0xddc00980429877 0xff61a883fc8087)) (q (w 0xa54546806d05e5 0x1240a24c3d8516 0xd3c51c87dc987f 0x195c61c865a9883) (w 0x310e2bc82489873 0x156a622c53314d9 0x16f432b4c479472 0x312e1ca84ca9893)))) (q (q (q (w 0x1cca626c3f906a5 0x1e121bec38906fa 0x1c2144c4f8a6e 0x12445354c5186ce) (w 0x16fc2cb835294d7 0x3156100800a98a7 0x315e42a84910f89 0x316641f84910f85)) (q (w 0x316e24584910fa1 0x316c3eb848d1159 0x223c24b87cc98b7 0x21f262ecc5b112e) (w 0xab262fc7cb091a 0x24cc3254c618516 0x22a424687d29267 0x1f5424688aa98c7))) (q (q (w 0x1a6034824898cb 0x91e10c8087048d 0x932489c2211225 0xf2c041406980d2) (w 0x6640cf865b00c6 0xd34541893a98cf 0x18fc2258ac298d3 0x179a561c6431706)) (q (w 0x31ae2038bd717aa 0xce23aac1af0ea9 0x2a32636c2dd061e 0x143c4904c6f843e) (w 0x31ce515856098e3 0x532012c0250095 0x17cc14c4c7581fa 0xd4a075c0eb04ca)))))) (q (q (q (q (q (w 0xd4425e4c778c26 0x11ac0144c79869a 0x11ae30e8b9e8053 0x11ba485c90b1671) (w 0x82c021446f83aa 0x82e0ea8c6c8087 0x2c3257fc61d15fd 0x4ac60f4b0d8c0e)) (q (w 0xe0e1c187629673 0x2c523b1c1af169d 0x12345d64b158686 0xe6e1a0839a969f) (w 0x18da5cfc1c917f5 0xa0426e46378c3e 0x199c34180968503 0x22bc0da87f689bb))) (q (q (w 0x2e660158b98975b 0x23ea5fdc1fd1679 0x2bc247dcbd90bea 0x2bc6399861f0ad2) (w 0x307e166831b066d 0x31b644583e70f79 0x31ee3cf83e70fcd 0x31f62d580710451)) (q (w 0x31fe12480690451 0x2c1a640c3bb0745 0x25343784c8380da 0x16bc0388224929b) (w 0x3b44794c858b62 0x23e04780aa81db 0x2e72643c2950c7d 0x189c47a4b9d8c3a)))) (q (q (q (w 0x322618286f091eb 0x223a5e6cbcd0b1d 0x322e455889b17ae 0x2262646c3950999) (w 0x21aa647c8950bea 0x87c5ad4c91975e 0x325606e81749927 0x139264bc53309c5)) (q (w 0x19c04e4c99883a 0x327606e82f29937 0x256a113c22705e5 0x16a42ea495b824e) (w 0x328620385e0993f 0x2d8a651c5211455 0x228a652c15709ee 0x2282653c7f509ee))) (q (q (w 0x1bca654c7f309ee 0x17d441f46b58d6a 0xbd403781748de7 0x42c5eb468b8d16) (w 0x32b662c88329957 0x2e9e0b88ba705e5 0x32be31084210bd5 0x32c60a981510cdd)) (q (w 0x93a659c6230bdd 0xc41574cb58136 0xaba65bc27f090e 0x19c0054cb984e2) (w 0xbe41784cbb81ba 0x2f5a65ec64b04ca 0x173432b4cbf8922 0x330e1b2858c9983))))) (q (q (q (q (w 0x3316016802b0565 0xab2663c0dd055d 0x332e3138cc983fe 0x193265cc6271971) (w 0x1bc25a5c4c91696 0x2c1a496c545125a 0x78c19e4ccd82e2 0x124408689e4999f)) (q (w 0x99c15149e58582 0x24ce49985e299a3 0xd9a669c31505e5 0x24f43784cd58a6e) (w 0x19746164cd7865a 0x336e10a88f299b3 0x21fa479c48511e5 0x5543f54cdd8a6e))) (q (q (w 0x33860d3890919bf 0xc6c671c9910079 0x339e3b886a899cb 0x180431f4ce98bc6) (w 0xe5444d4ceb8c2e 0xfcc1a94ced9102 0x337e0b18cde99df 0x29fa672c2d919c9)) (q (w 0x8641244cf1872a 0x20ca67ac1f919e7 0x1f3267bc7cd17ce 0x20a67cc1190212) (w 0x33ee0cf819900c6 0x1401682290495 0x33fe0ab87e099fb 0x34063e2810b1091)))) (q (q (q (w 0x33e43e1810b1065 0x6dc0dd87b29a07 0x14dc21087849a0b 0x341e08c82a48f0b) (w 0x2ada684c1550ea9 0x6e41954ab784f2 0x4940054d0b8576 0x19746644d0d8242)) (q (w 0x30f464e800a9993 0xab41578031052a 0x30f6145865d0522 0x1852687ca611681) (w 0xdd42c94d118896 0x277620389dc9a27 0x86c36487610b75 0x16c11883b50d93))) (q (q (w 0x1e3c17282e30c9a 0x24cc3bb89bf0cee 0x2a0a68ac2ff0bc6 0x345e25287e90a42) (w 0x2d9268cc25b0675 0x32ca5b2c30909ee 0x2f842654cb384fe 0x20cc6818b749a37)) (q (w 0x225c62e8bf896eb 0x21f25fcc7cd111e 0x347e4498d1d8b8e 0x1c323afc75f0b75) (w 0xb1c2284d2189f2 0x13f427c870e88a3 0x34961d085b69a47 0x3482559c4951565))))))) (q (q (q (q (q (q (w 0x9dc1794d2189fa 0x34a600e81fa9a4f 0x2a15fc2bf0ce1 0x323c3ae467182ce) (w 0x24f4194475d912a 0x34ae110824a927b 0x1fc0394d2d93ea 0x1ce0b683a10132)) (q (w 0x134a697ca431799 0x125427784fd137e 0x2f6c4e286f70926 0x15a42f644d38656) (w 0x34ce449861f1a63 0x273a69ac15f0cc1 0x2a0269bc6e712de 0x34746994a818b2a))) (q (q (w 0xf743434d33852a 0x19042418b9111d2 0x2464196896f04a2 0x1f3437789350382) (w 0xb8c37386f71a16 0x1a1e419885d05fe 0x13d411b83751715 0x192c319863109e6)) (q (w 0x25bc64786f11222 0x14cc4468a81112e 0x21bc32f8687111e 0x1bac46b86451122) (w 0xb8c373878f0dee 0xbfc419889504ce 0x1bc269cc89310ba 0x225c4b78c8f1852)))) (q (q (q (w 0x1902614c8950c8a 0x2a4c4b74d3b896e 0x34f632e885d1232 0x158428e838706a5) (w 0x12dc51d855d18ea 0x34f444781d71852 0x1bac46b8d390cba 0x1bdc68587cd0f1e)) (q (w 0x225413382e30dce 0x34fe419885d05fe 0x24644b785950c7d 0x345c0a34d4190ba) (w 0x345e0be81d7032e 0x24646a082bd13bd 0x1b40978d17111e 0x8a4002800900ca))) (q (q (w 0x342c3e68d3f0b3a 0x99c17186e70dee 0xa341498d33112a 0x19144198321052a) (w 0x864424885d05fe 0xc86698889280cb 0x45415280190351 0x5e437382e71816)) (q (w 0x125437b8d230d4a 0x25bc539832b138a 0x200c448886f112e 0x21740e082ff1066) (w 0x86419085f30c0a 0x2d763598b5c9a2f 0x192c326823709fa 0x1e3c343832d0be6))))) (q (q (q (q (w 0x1b9c15b82b90dee 0x225413382e31232 0x200c44881c11a2e 0x86442e82ff1066) (w 0x6b40cc4d179126 0x1bdc264832b09d2 0x1fa437786e70e72 0x3940b18b6505ce)) (q (w 0xbfc2998c2b111a 0x314c2ec4d3187fe 0x2c9a6a0ca391a67 0x224c10c8ad91a62) (w 0x1814305829712de 0x223c19085f310ba 0x16442c443219a2e 0x1d7464786310aca))) (q (q (w 0xb6c4ff889703f2 0x235c3228d39056e 0x1f3437587710ce6 0xb8c37386f71a16) (w 0x217417f889504ce 0x2a8c6144d319066 0x1852551c85d12de 0x2bcc58783510b2a)) (q (w 0x1c341b4865f0a66 0x10d42dc83b50e9e 0x192c32685650ace 0x34c42f985e30bca) (w 0x1bac37387710f1e 0xc8444a826705c6 0x22444378d17111e 0x217417f86451066)))) (q (q (q (w 0x187c190c8930432 0xbfc30c8aa28c2b 0x223a551c65d10ba 0x1bdc3c78aa31a7a) (w 0xb8c37586e711ae 0xc8430a889504ce 0x86442e82ff1066 0x18561fd85d88643)) (q (w 0x21240328d1d0641 0x176c128891080cb 0x1ccc3cc837b0e02 0x17cc1a98c530c96) (w 0x16e42df85ed15a2 0x25bc17f89950ad2 0x181456b432190ba 0xc8456bc5691547))) (q (q (w 0x1d42190c61f1126 0x1d7400e85671816 0x26fc4878cd105ca 0x200c43781790dce) (w 0x225413382ff0c8a 0xdd41da8b8a8ebb 0x1bc432582370872 0x1e3c48886330c62)) (q (w 0x323c3ae86f70efe 0x2244437889712de 0x225442e82ff0c8a 0x103c2f3475d9066) (w 0x302c2b28725081f 0x7e400e810f0b12 0x26fc1508cd105ca 0x13bc37b81790dce)))))) (q (q (q (q (q (w 0x704552832b09f2 0x30a62ca826705fe 0x17cc57985651a29 0x223c2568af7135a) (w 0x200c43785951852 0x30a644a82671126 0x34562df839d0b69 0x190c2778b91111a)) (q (w 0xbfc0e08595154a 0x345e2ca8642954b 0x1f34552888f096e 0x1d7461482b70576) (w 0x2a96419889310ba 0x1d7655286190eb9 0x147461843218642 0x2a0c552c5610aba))) (q (q (w 0x1ebc3f48c29968e 0x19468e83209a63 0x13cc20840659092 0x19bc26584cd0e4a) (w 0x43c08a80570b4a 0x250c467890905ce 0xc860b186a50dce 0x6f40d98d31111d)) (q (w 0x6e43e681ad0382 0x13ce33989fe8823 0x10a203bc0770151 0x2c52698c5f115a2) (w 0x314c60b4b1586de 0x15a44ca825d15a2 0x21f429c85c71126 0x1a9c37482e70432)))) (q (q (q (w 0x58c32e80871212 0x17cc5b04d39911a 0x2d862f885ed07fe 0x9341ee85790bb5) (w 0xc843a0825d0a8e 0x13bc5b085691126 0x58c2ee880310de 0x2b446a08c168643)) (q (w 0x171c449856904ba 0x34e4190888f10fa 0x16da190c65d111a 0x136626c800b0442) (w 0x9742f88cd9084e 0x21f42e388930ad2 0x2124593865d0642 0x2642190c0651066))) (q (q (w 0x171c449856916fa 0xbe4593865d10fa 0x340a190c0650642 0x180c51c4b6188de) (w 0x265c5a54d3994f2 0x2d844674b4b8f22 0x301e0438c0696c3 0x9326a0c1a705ce)) (q (w 0x7744904d43810e 0x5543f48d458a1e 0x76451b4d47829e 0x35026a4c0910f5e) (w 0x1c626a5c6af0cee 0xf5c02c83a90b42 0x151c327810f022a 0x1e3c4678909153a))))) (q (q (q (q (w 0x1b9c33a8739126a 0x13bc0b182e50dde 0x10141b7839a9a9b 0x17c2d283cd0752) (w 0x2a7426485450a8e 0x1ba44cb874105d2 0x1fa45b086a70d4a 0x22442778d4d060a)) (q (w 0x58c41982671006 0x2d8612e8a368737 0x233c6818d4f83c6 0x99c17286ef0cea) (w 0xe6c44781631066 0x11bc5ba4d519092 0x1fa40ee8339056e 0x223c6a882f9060a))) (q (q (w 0xe6e42481630736 0x17e41d880c11255 0x193c0c381a506de 0x19d42a385450c9a) (w 0x1bbc3a587990d42 0x55428082e51a96 0x21bc098846f0fd2 0x35243f443b19122)) (q (w 0xa9a2fcca95122a 0x1ba433982e319ea 0x21f42fc86a70d52 0x99c1d887cd1a06) (w 0x78c51b43b19066 0x1bbc33a81a51a06 0xec44478d4705ca 0x2124419826704ba)))) (q (q (q (w 0xe6e44a839b111a 0x33dc1d8c09110f9 0x11bc0ec82b70f5e 0x2254133833b066e) (w 0x1fa412e88491066 0x21241cd82f9060a 0x8640fc89e28737 0xe6a2fcc24b049a)) (q (w 0x1f32190c0650642 0x6ec1cdc7e908de 0x25240d5492b836a 0x33de0d68b6093c7) (w 0x1ebc0db81b10735 0xc821cdca3704b6 0x2232032c06519ee 0x1902190c1631a8e))) (q (q (w 0x13dc4464cf785b2 0xddc605870e9a8f 0x2ac08a84fd09f2 0xf9c49385470a92) (w 0x223c3d7887d0122 0x224443781d703a6 0x1bf434288331006 0xbfc19686ff126a)) (q (w 0x35460aa87e910ba 0x2bc4142838118e9 0x15a42e68b7f0e66 0x21f42e38893132a) (w 0x8646a88b270cba 0xb940aa87e905c6 0x94419686f70dce 0xe06132885d05fe)))))))) (q (q (q (q (q (q (q (w 0x340c6a8c2bb0545 0x1bdc0bc83810f9a 0xbfc1328833065a 0x1eba1c0c25110ba) (w 0xe046a9c1bd04be 0xe06424806510ba 0xe0410c8d1d0eb9 0xcb437b86e705c6)) (q (w 0x19413282511aa6 0xe06424885d05fe 0x336413d84d91541 0x21f42e388930ad2) (w 0x35344468b270cba 0x19413288331006 0x1366424885d05fe 0x58c1728d391a6d))) (q (q (w 0x223c5938533111a 0xbfc032826509b2 0x342a26cc84910ba 0x1f3468182bb1412) (w 0x7e44874a099066 0x336444b8673179a 0xb942b48d390dd6 0x14cc44681631a3e)) (q (w 0x704208888f0cba 0x34de42e82ff1066 0x43c15c825313ad 0x1bdc0d2832b065a) (w 0x1b9c04680890cea 0xbfc1728a630dde 0xe0469b84d89a73 0xe06424806504ca)))) (q (q (q (w 0x13664498d3d0d0d 0x223c0f084b7028d 0x34e44b787af09b2 0x1bdc0aa81b30656) (w 0xb8c69f86e70fd2 0xa2c142875d0432 0xa0c68e80df01b2 0x22444378a090702)) (q (w 0x19413288331006 0x366424885d05fe 0x1c12141c1150cc1 0x1104060801706de) (w 0x151c32683b3009e 0x61c0d381a50a8a 0x19d449a878f0312 0xb9437786e70d42))) (q (q (w 0xdbe18281550a02 0x29bc15b8319066d 0x20cc12e85f9010e 0xdbc3f4846f1a06) (w 0x21bc44888031256 0xadc6a48a6e8703 0xece12e833710fa 0xeca26cc25b16a9)) (q (w 0x340c419838105f2 0x24ac1b787e908de 0xe0643788911006 0xece0b184ef0eb1) (w 0x212403282650701 0x1d940d2438181b2 0xa1419c43218642 0x17e417c83208bf3))))) (q (q (q (q (w 0x212423781dd1a06 0x223c06c806504ca 0xa1c2fc46878702 0x3641908d0303c6) (w 0x1fa41828381111e 0x19413288490d0e 0x1940d6839a80cb 0xa144c8406581b2)) (q (w 0x1b9c6a040d9850e 0x16f468f43218d4a 0xe6e03288990703 0x17ba2fcc5f313b1) (w 0x176a343c943156a 0x195a3aec38d070e 0x226418f86090736 0xec43d7439b80ca))) (q (q (w 0x1bdc35281a704be 0x55442e82fd065a 0x21241cd82510fd2 0x50c013876c8763) (w 0x27661468293028e 0x1bda504ca611515 0xe144b943218642 0x25bc2ca8cea9517)) (q (w 0xc841954ab5856e 0xbf40328899156a 0x217442487e902aa 0x2fa2190c39b0762) (w 0x12405d439b863e 0x2ad62788bf08763 0x2d562e38baf1125 0x33ae032889910fa)))) (q (q (q (w 0x34de143828b0cb1 0x212413383211129 0x14cc27043219066 0x10cc1d487049a73) (w 0x43c08a80591a7b 0x2c0426485450a8e 0x1ce449a88cf1212 0x58c17286ef0cea)) (q (w 0x148c4468369111e 0x224443785190a4a 0x274269fc4e91006 0x13c33049d182aa) (w 0x2a540d3810f022a 0x62411a866902aa 0xb9437786a10cea 0x21bc196832b0572))) (q (q (w 0x217441988031122 0x1fa44e8815509d2 0x34f24e8c8331a7e 0x151c087811500ae) (w 0xba458084c90a8a 0x250c49a81a5034e 0x1bdc37f86a50dce 0x251c5804d3d82c6)) (q (w 0x198402b805905d2 0x6940d3810f022a 0x101424c4d3f82c6 0x265c3a084c90a8a) (w 0x225469f86a70d4a 0x19a40fb87311302 0x25bc15e82b90972 0x200c448886f056e)))))) (q (q (q (q (q (w 0x58c1b481311066 0xfe41d8449990ba 0x19a412a87af03a6 0x21bc0d38d3f010e) (w 0x9440b188031122 0x9541ca83ec8763 0x1b1c0fb871f0436 0x10cc1d4870d0d6e)) (q (w 0x13242a2854700be 0x265c3a082e91602 0xec435386a50dd2 0x58c69e8499065e) (w 0x148c4468369111e 0xbf43f485190a4a 0x224443789d105f6 0x13a442e88331006))) (q (q (w 0xbec21980c880bf 0xea4264829f0a8a 0x19cc3a08d0b065e 0x1a9469e8759132e) (w 0x233c53f86a70d52 0x22341b4888f02c6 0x21bc28c85250a46 0xaec27488031122)) (q (w 0x5543b28d088193 0x340c06487e905fa 0xc84675805f0f9a 0x19444c88331092) (w 0x148c5aa405f90ba 0x19444c81b30fd2 0x17c0e0888f10fa 0x17cc502405f90ba)))) (q (q (q (w 0x157c2578c308193 0x180432c429f8aba 0x1bdc3738a0e8643 0xce40f187cc86d3) (w 0x2b4a1d8c2b70582 0x97402f443385ae 0x1cc614886588933 0x17c032831b1131)) (q (w 0x34244d0888c8ecb 0x15143a586af119e 0x20cc3e68d0318ba 0xcdc16b888f09d2) (w 0x2264424892b0eca 0x33ac24c805f00ca 0x2c9c44a4803911e 0xec40d681e316ea))) (q (q (w 0x143452287650676 0x126467588030a46 0x19444c88331092 0xcea1d8c89700be) (w 0x974401854f0636 0x19444c83b119d6 0x19444c8ce500be 0xf74595405f80be)) (q (w 0x120c32588e90b72 0x165454086430be6 0x17cc2418af680cb 0x16e41ee864b11d2) (w 0xec62ca891f0bb6 0x165424ccac3123d 0x200e31589df0ecb 0x17644da83c906a5))))) (q (q (q (q (w 0x268635789089257 0xa0a4e8c15b1a69 0x12542a14283821e 0x17e02f881a948b) (w 0x1622561c56915e9 0x187c2b485ed0bf2 0x2b4e2de85d88bf3 0x19a2495c4491255)) (q (w 0x253c2ae4af58506 0x13bc0b18b4a96ab 0x17c0ff85f896eb 0x15a469789a68bf3) (w 0x99448c821903fe 0x1bec46b86230bf2 0x223c17f81c10656 0x225c68f805f1092))) (q (q (w 0x159a2fcc8991036 0x3484325874f0b3e 0x134c37c84950f22 0x70419589c517b6) (w 0x212444782ff112a 0x17e4647886f1122 0x2f32269c8971132 0x224c091859f8ad2)) (q (w 0x21f42e381ff11ea 0x1f3415b805f0c46 0x134c40d8897058e 0x1e641288d4a8bf3) (w 0x13bc0b186f119ae 0x17a66bc1c105fe 0x16e44994ceb9712 0x2f3411085650b6a)))) (q (q (q (w 0x48c13288d10742 0x7fc47a8cc91126 0x1974446887d0b8e 0x223c02f8ceb19ae) (w 0x225c44a884905fe 0x1f342fc8c8f1036 0x225c26982b7058e 0x25745ba44d39132)) (q (w 0xfcc62645f982c6 0x1e4449a806487e7 0xcb416886f90dfe 0x226417f888f04a2) (w 0x17c269861d1092 0x1e4449a83b080cb 0xbfc44786f90dfe 0xcac15b88028763))) (q (q (w 0x226417f80650762 0x269a032c4d31092 0x30d21d8c0870432 0x7fc47a82ad00d2) (w 0x704032885c89a7 0xb9a032c88f10ba 0xec60b189090762 0x17cc1288a8b0ca9)) (q (w 0x23641ee88e717f2 0x16f41678c5d0a72 0x225c02f888f0cbe 0x30da32acd1f056e) (w 0x21f2401c1ff1226 0xcb437f89351742 0xa2c6644933911e 0x13a449982f90cae))))))) (q (q (q (q (q (q (w 0x94412f87af175e 0x17c32f85bd1006 0x15ac660873c9007 0xab413a828b050e) (w 0x195440181ff09a6 0x195602f862700be 0x200e148828d0cad 0x1956032865510b9)) (q (w 0x195402f859508d5 0x2842032c81b00ca 0x10ec2ff446b87f2 0x176a2ffc6310c6a) (w 0x66232ac59707f2 0x11ac2f4493381fa 0x223c0e080648bd3 0xa34156406590ba))) (q (q (w 0xec4424495d850e 0x1bdc37386a500be 0x2a2e2998b888763 0xcac12882b709a5) (w 0x2dd631382ff1736 0x17c54583b11119 0x226417f806516ea 0x206c02f885d1092)) (q (w 0x7fc60c88f48763 0x1a9446781051036 0x2a2e424888d00be 0xadc40d84d300bd) (w 0x1bdc196832b04a2 0x194299885d1516 0x196a545cceb0cba 0xbf43f485230702)))) (q (q (q (w 0xec4032885d1092 0xa7a1c0ca8b05f2 0x10441c0429f83c2 0x50426943b190ba) (w 0x20440d825f017a 0x19740d6805f1506 0x6e43e681b30fd2 0x21740de87af07f6)) (q (w 0x31d20a0c0650702 0x14841a98049059e 0xfec0a085630a3a 0x6e43f487af0f9a) (w 0x17c1d881b3037a 0x21741c081ad00ca 0x5060d987e880cb 0xe0645d85c71111))) (q (q (w 0x221a1d8c2bd0655 0x1f7a208c8b90b8e 0x1e4c1374a8b857a 0x230c27788a28f27) (w 0x2e862e3883a96eb 0x1dfc19586470c65 0x216c2e388648c8f 0x179620385e497f3)) (q (w 0x23fa4f6c21d13d9 0x25ac68348ff8cba 0x122c1f3888892d7 0x59261ac5450a8e) (w 0x2f320b2c6670d36 0xd0c231469b83fe 0x93401e4c37867e 0x94404381f9189b))))) (q (q (q (q (w 0x7c406787929983 0x1e4e583803c819f 0xcba66bc2490079 0x34d615c8ceb84aa) (w 0x2b7269ec24f0079 0xc2a69fc1191556 0x15a458d430b8d6a 0x3506666803c8d6b)) (q (w 0x20a26a4c3090fcd 0x20a62e388bd043e 0x15226a5c21f0e21 0x87c65a4d4d87a6) (w 0x354e0fc88fc996b 0xd5c24483e314f5 0x355e12f8a789aab 0x15126acc0871781))) (q (q (w 0x122c3dd4d5b8916 0x2f4261acc350a8a 0x2f426aec7f518f6 0x357428088c318da) (w 0x101c5a04c35986a 0x295e0ab8a569abb 0x64e0c9818d05e5 0x152427783e710fd)) (q (w 0x2ff43e14d5f8a8a 0x287c3e34bfd93d2 0x115c68149e993d2 0x35862e387d2943f) (w 0x19743cd4d638f96 0x183c16d86408f37 0x13c452a4d658cba 0x1c7c1f64a55952e)))) (q (q (q (w 0xc5461e865687db 0x197416782ae8e3f 0x295e2788a569acf 0xbc26b4c9651781) (w 0xaf43d24227844e 0x16ac3c54d6b8f76 0x13bc3d8478b80e2 0x28243a34d6d8f7a)) (q (w 0x13fc27d870e9413 0x35c62e388749adf 0x18ba6b3c2711acd 0x20d26b9c5730ade) (w 0x341a6bac88d0232 0x9e41134d7792b2 0x7046bb832e9af3 0x1400381749aef))) (q (q (w 0x35f659a8d229af7 0x5ea491c65d1245 0x20aa6bfc005000e 0x12c0a64d8182c6) (w 0x144c07f81969b07 0x361607e81428a27 0x361e07e831f0331 0x348a6c4c4e9175d)) (q (w 0x1a4408e4d8b9816 0x1a4632e8d2e823b 0x2612522c3e31489 0x16fc582498585b6) (w 0xaf42458634960b 0x363618987e69a5f 0x2222545ca8b0fe9 0x179a6c7c831057a)))))) (q (q (q (q (q (w 0x227a6c8c267080e 0x17b26c9c8bd09de 0x1ab26cac65d050a 0x1b8416546ad8cba) (w 0x303e0fc8c0e8dc3 0x2caa6cbc1b50fc5 0x339445d4d998b86 0x1b643a34d9b917a)) (q (w 0x6fc3cf4d9d89e2 0xa542f64d9f836a 0x12ea6d0c65d050e 0xc345a44da38886) (w 0x29f60ef8a7c9b4b 0x2a526d3c5691b41 0x6c43f64da9836a 0x29560da8a549b57))) (q (q (w 0x5d6179898702e9 0x36b60e081bb0f8d 0x36be0dd81b50f7d 0xce419b826103d1) (w 0x1f2c24b88889b63 0x228c0b188549b67 0x36de24b88549b6b 0xf9c3dd84970f39)) (q (w 0x36e62a285471b66 0x230a6ddc2d11031 0x1f126dec7d9092e 0x337443e4db79b6e) (w 0x317429b8c149b7f 0x2cfc52d4dc18a76 0x14043fa4dc38f96 0x1f9c280888a9b8b)))) (q (q (q (w 0x15142778c6c9b8f 0x13bc6de4dc98a92 0x37144614dcb9b72 0x372e6e58dc89b8b) (w 0x37360df81bb0f39 0x226444b8c8f0c99 0x37460ec86d09b9f 0x374e5eb8965119d)) (q (w 0x35b44528c151abd 0x229260acdb91b96 0xa626afc85702c6 0xf0c2944d6d8206) (w 0x4ae095800a9bab 0x375e44383e70f71 0x1f846ecc1571095 0x297e08f8a5e9bb7))) (q (q (w 0x377654a88cf0fd5 0x377e636850118f5 0x287a631cc631125 0xb445ce4a1f8536) (w 0x327606f8c9c973b 0x1e12661c6251985 0x15c45c547858c42 0x2d762b88b5c9717)) (q (w 0x313a614c1d31851 0x6d41b74c4f8c4a 0x15a430f85ea86df 0x32de3118cb69bc3) (w 0x22a39ec6270e79 0x189c269408b8c2e 0x295e0da8a5689a7 0x36720e4c1c91591))))) (q (q (q (q (w 0xd3c1fe4ac9836a 0x11141a88ae487fb 0x209a572c9c30856 0x31da413cb99005e) (w 0x25cc63bc659154e 0x378e248879c9b3b 0x1f826f2cc571091 0x1e7a6f3c84b09ee)) (q (w 0x6bc3fb4de9836e 0x37b60d78a949bd7 0x30c46f7ca830ac1 0x142e14f85090a16) (w 0x2a6e54d81af1bd1 0x37a62ae84af159d 0x1f4a6f8cc3710dd 0x157a6f9c8930922))) (q (q (w 0x9f40054df58a1a 0x2124245884c9bef 0x37e06f812c9093 0x30126fcc4d30079) (w 0x1d740254dfb8f22 0x367c6d587b28ebb 0x37f65b0803c9b57 0x37fe457848b1131)) (q (w 0x6a2700c1ff18fd 0x38163c48e038d5e 0x1eea703c1af0fd9 0x2d345f84e09836e) (w 0x2d36373894305ca 0xb9226fc42109bd 0x382e1828bf182aa 0x38363ea81af0fe5)))) (q (q (q (w 0xfc46188a2b13a9 0x275627b8c8887e3 0x19ba169c2d30679 0x2152044cd6f0112) (w 0x97460f4c899092 0x8fc1784c1f807a 0x34ae04c8d2a9adf 0x1f52707c4f10e55)) (q (w 0x13a42fd4e11858e 0x17ee27384e307fe 0x3492709c0dd0015 0x105c2f74d258442) (w 0x365e0e08d969c2b 0x50a70bc1c110b5 0x365a3b6c1470eda 0x14643fa4e198ce2))) (q (q (w 0x7c40f985e69c37 0x7ce04c821683e3 0x2b9a675c2c519d5 0x9445cd40e781ce) (w 0x21ac28087e295cf 0x387e245892c9c3b 0x17c2710c3051259 0x2172711c0e301ca)) (q (w 0x5ac70c4e258382 0x293c2944e199b2e 0x2e40248cee9c4f 0x1fc04c89bd0a26) (w 0x17e2289c25f03e6 0xb924dec6e905fe 0x1bfc377832b11ee 0x33be0dc87ca91ef))))))))) (q (q (q (q (q (q (q (q (w 0xbda413c007104d 0x181c70a4e29843a 0x385621285f08c0f 0x38ae3f38e0b108d) (w 0x33ca4ddc9bb141d 0x1a2c2db4e2d84a2 0x38be24887ca8d17 0xc24718c5f51389)) (q (w 0x514147814a9c67 0x33444c98a0e9c6b 0x38e64f4882c9c6f 0x38ee17386e7139d) (w 0x1e7a71ec0910f3d 0x132271fc1bd0366 0x2443de4e4182c6 0x233c5308e409c87))) (q (q (w 0x37561fe8dd49c8b 0x2f8a723c25d0079 0x20dc45487d119da 0x373468287d097c7) (w 0x373670b888099db 0x22a470bc1c110c9 0x392e0e0885e9c93 0x1faa726c7011735)) (q (w 0x6bc3e34e4f8366 0x6e43df4e518fc6 0x5641828d1a9ca7 0x395e04889149cab) (w 0x1e02465c8cb065d 0x18844c14e598582 0x342c08488c89cb7 0x227c2e3887e9cbb)))) (q (q (q (w 0x39865308c4a9cbf 0x1d0c380879108b5 0xbfc1f385470e96 0x337444d885f0f62) (w 0x337637c8ae088b7 0x22046c78e63937a 0x26f435387349ccb 0x58c2e388a90f6e)) (q (w 0x1be45738c7e9ccf 0x220473289bd03fe 0x116c5fc8b531cce 0x3754485803d149a) (w 0x396c170862109d2 0xf0c222852888b7 0x17cc2dc85d90bde 0x1934327825f04ca))) (q (q (w 0x19dc3c7803d05ca 0x58c625873b1286 0x2e0a573c4e91c92 0x392c44d4c4b8b2a) (w 0x26f415e8cdc9ccf 0x171c454883b1176 0x86471d49bd9cca 0x134c0ff82b70492)) (q (w 0x58c17f803d137a 0x26f45738dcc937b 0xf412f8bf905fe 0xf412f8c4b1cbe) (w 0x116e72d862108b6 0x1b4c2b483c91c4d 0xf9c36c8734937b 0x1dae1e1876a95cf))))) (q (q (q (q (w 0x396c31089bd08b5 0x58c5f08e4088b7 0x312e2e38e4897c3 0x337618c8dd10f49) (w 0x28da713ce470ed5 0x3642f74e3b84c2 0x1dac2948445089e 0x188401e825d0a53)) (q (w 0x22f222dce5b08b6 0x26f4732c88b0b8e 0x116e22d8e5b0c42 0x17e2734c3f70ac1) (w 0x188467b45f98dd2 0x394e0d98e5299ef 0x1eb21fbc3f71589 0x241a562c85b037a))) (q (q (w 0x6cc3f6436186c2 0x22a2483cd9710c2 0x2c52735c8810b8e 0x151c2a280c1087a) (w 0x19d449a81871bba 0xe4c17386ef0d42 0x58c72084cb0b4a 0xb9c1288c068183)) (q (w 0x1abc33b832d19c2 0xbf4060873b0e02 0x58c44187e7110a 0x134c41d40c1807a) (w 0x1bdc19582b7057a 0x1dac1a9844f169a 0x1edc17e825f0caa 0x171c57387f11176)))) (q (q (q (w 0x2fe401e8e6b0182 0x115c0b185dd09d2 0x692060c5350c42 0x28c04b439392c2) (w 0xcbc48485470d06 0x1c0435787410cce 0x2c39d8943009a 0x11f41ff84251c82)) (q (w 0xe4c082810f022a 0x363c418803d0402 0x58c400886d0c42 0x18842c689a503f2) (w 0xf4440835f0b2e 0x13a442d85250a6a 0x25e52680c108b6 0x149421ec25f0ca9))) (q (q (w 0xf40b18ae70f6e 0x25c060845b0b8e 0x13a452685351cd6 0x242c21e803c812f) (w 0x4840a246678a6a 0x199c292468381e6 0x14d404b890708b6 0x171c44f4097949a)) (q (w 0x25e04b8e5e8ccf 0x14aa1c2c5bd0709 0x1b4c2b483c91572 0x14924b0c45b0d43) (w 0x14d44b08ab98562 0x25e04b845b149a 0xe124b0c53b12c1 0x248a58ac03d04be)))))) (q (q (q (q (q (w 0x271a239c473050a 0x15dc23e8445051a 0x18f429a86211b2a 0x260423986210c02) (w 0x11cc2cc852488e7 0x25c31086010c7a 0xba204bca4d08b6 0x79473444739292)) (q (w 0x14ac06c86068b33 0x14d4310825d0ed6 0x389c2954c07807a 0x116c60380969c4f) (w 0xc6c61c4c07949a 0xffc4a18e409cd3 0x2f8c6dc85ef0e82 0x7640ea860901b2))) (q (q (w 0x13a412e833b035a 0xc7452685350c42 0xf422d8097180e 0x34646764be39cbe) (w 0x16f45f54e6d835a 0x2f8a738c31d1cdf 0x116c603831d1cde 0x307c22d4be3812e)) (q (w 0x307e0b182e4980f 0x2f8e5f18c07012d 0x25c5f1860119ed 0x1a84060409788b6) (w 0x25c2a5890708b6 0x258433340c1949a 0x152c060887f1136 0x39aa060c097149a)))) (q (q (q (w 0x2ff41974667936e 0x17bc13a8bf912c3 0x24ac2e982510ca2 0x1d2c3808389118a) (w 0x199c2418dad0a8a 0x304292852711c2 0x29342a5862108ca 0x26dc274845b012e)) (q (w 0x25c22d80c10a4a 0x29342a58e268183 0x199e06080970892 0x3042928e471369) (w 0x30604b866708b6 0x17ba333c1591699 0x18043108287103e 0x18042518449138e))) (q (q (w 0x149404b80c108b6 0x116c04b80c1094e 0x3067298e50812f 0x116e31089830a59) (w 0x21aa251cd491115 0x1f3a253c7f70366 0x6bc3e5452d858e 0x55c3aa481f8fce)) (q (w 0x1f5c3fa883f169b 0x211c2e3885097c7 0x301c13c8192980f 0x2f764f68bdc99ef) (w 0x33de22d809719ed 0x27e26a4c097180d 0x389e4448c151b66 0x93426482511195))))) (q (q (q (q (w 0x51423e802307fe 0x2c1b28201024a 0x53c0b58167031e 0x9e4179418f89d2) (w 0x63c728cd8d1197 0x5f431085911c4e 0x330666081a8831f 0x1abc36e82a5065e)) (q (w 0x1f2c3a581090e02 0x63c53b4e27982a 0x116c4c18dd51b1e 0x94c57a418f8c42) (w 0x1abc69a832f0352 0x151c0b0874b0e02 0xaf41f3809115ce 0x22c445d87b71076))) (q (q (w 0x29de2e38d711012 0x235c197875b0c69 0xf243a587450e02 0x389c24188e11b92) (w 0x22246c78831031e 0x13a45fc8e6b14ee 0x260c6ea8cf71a92 0x874604418f8c42)) (q (w 0xad424381290016 0x188413f81ff1672 0x37545a98d49031e 0x5720c7c6211306) (w 0xc4c5ee415d8402 0x1d6e12f815d1296 0x63e22d8d49031e 0x35240c7875b1215)))) (q (q (q (w 0x397c310845b1306 0x39840d3418f807a 0x1fe4036867088b7 0x14d4294406d9202) (w 0xf4310865f04ba 0x8042c7418f831e 0x19c45ee452986ca 0x396c4de467193da)) (q (w 0x2d6a0c7c18f0c42 0x1d6e195825105f2 0xef61e483bd131d 0x1fe6222844f1965) (w 0x1e9a4dec4450115 0x1a840c74a778122 0x2bd66a486a19cb6 0x151c1f38b150f4d))) (q (q (w 0x94419786ff126a 0x14940e0884d070a 0x13a442182bd15ea 0x20ac6a48847031e) (w 0x25c72d884d10aa 0x25c7388af4812f 0x35245618d49031e 0x28244324097831e)) (q (w 0x235c2ff4ac38fc6 0xcbc1a586fb0ef2 0x9442c88493092a 0xf243b585d311b2) (w 0x220c2ffc3a70786 0x9e4303477990da 0x363c3bc8b158a56 0x1774440885b1112))))))) (q (q (q (q (q (q (w 0x63c48386210c8a 0x7ca3bcce5b012e 0x14ac303890d043a 0x1edc12f815d0ed6) (w 0x208c3f8815715ce 0x18842748e6b0b8e 0x396c04b8907031e 0x21c42ff41f38ef2)) (q (w 0x226c15e8b15113a 0x241c0f988a310be 0x63c32286210bba 0x7ce5fa8e5b012e) (w 0x7ca2ffc75b065d 0x70445641f38d42 0x1a860e088368c0f 0x19c410085971985))) (q (q (w 0x149401e875b862e 0x7ce0c7809703e6 0x1884199876b1629 0x35e2199c3111b62) (w 0xc44199833b04ba 0x63c04b81f30a6a 0xb5c4c84333949a 0xccc01e83110ef3)) (q (w 0xcce0c7809703e6 0x25c199875b0a49 0x2e52199c03d031e 0x7cc01e821f04f2) (w 0x7ce199818f012e 0xcce55b85a91005 0x18044de8315138d 0x7cc04b8a4d0a6a)))) (q (q (q (w 0x2d6c01e4097831e 0x18845b7892e8eb7 0x25c29285270c02 0x1aec04bc18f03e6) (w 0x14ac1e4871e83e7 0x7cc3fc85350a57 0x180604b8d49031e 0xc5c0368b390079)) (q (w 0x63c6a4827f0c02 0x2ae457a4601812e 0x14aa38fc601031e 0x14d40c780970ff2) (w 0x24041998cb68a57 0x7cc295831700da 0x63c31086010e3e 0xfec71f4097812e))) (q (q (w 0x22220c7c1ad0ac2 0x27bc3b341f39432 0x328c23b433393aa 0x27bc378452b981a) (w 0xf3456a460185ca 0xf4c2a3471f87ae 0x250c3578741034e 0x1c7e38f84cb0e76)) (q (w 0xad459c81290015 0x9944e946298c52 0x7fc47a82b5056e 0x2c015824e8ecf) (w 0x209213ec27d0556 0x92c01e47f984ba 0x3952480c0871047 0x185c509490d89ee))))) (q (q (q (q (w 0x26f64b28462925f 0x147c4a78a2d125d 0x21f45a88830925f 0x214450487e0938f) (w 0x2c3a4e9c84b108e 0x19022e5c3ef0b96 0x33fa4f7c65d0aa6 0x6a2504c1a5119e)) (q (w 0x11643534a138122 0x1a2e10f868a88b3 0x14aa413c02b104d 0xfbc6cc452b8a1e) (w 0x24244638ae09433 0xb446308640956f 0x23e446381a69573 0x24ac2b04ad582aa))) (q (q (w 0x19042cd8a2695eb 0x13b42a3459b8c86 0x5540d34a2787be 0x2e5649a8548962b) (w 0x2a025eec25f0f71 0x4b2651c2d118c2 0x1c1265bc0050012 0x1c1267bc43501a2)) (q (w 0x2bda21fc43f0186 0x30c0d2460d8c1a 0x2092061c107026a 0x1f543dc8ac704b6) (w 0x219c0d681bb037e 0x166460641078382 0x24ac2af47058aba 0x22ac382826107f6)))) (q (q (q (w 0x1ee2382c1ad020e 0x38343ea8705036e 0xf243fc85d88e0b 0x6b42b0855f1506) (w 0x1fe638281071156 0x157460681b10fe5 0xfec51c87b9095e 0x22ac0d68c690ff2)) (q (w 0x16d2257c705020e 0x6f44334705878a 0x1fca3fcc7b9095e 0x41c45581b31852) (w 0x1fe63fc84af10ce 0x320a67fc2bd1079 0x4f405e4c838012 0x1f5209ec081032e))) (q (q (w 0x12bc43387f90372 0x7845418562895f 0xcac1038b348ff3 0x2f5c42f4d35865e) (w 0x32ce1ff8cb29a93 0x270a6b8c1b70f8d 0x37da6bcc17101c2 0x7f615982af03fa)) (q (w 0x32fc2fa89691461 0x32ce2f98cb29b33 0x28c26d8c1ff1789 0x5c429c4dc98bea) (w 0x308c4f6868a9bab 0x80c575468b8a66 0x26f40d54aeb8cba 0xa9c60784629bef)))))) (q (q (q (q (q (w 0x303e32e867312c6 0x389e32e83550b19 0x394e13381551a7d 0x133272ac95f08c1) (w 0x183c5b64e61880e 0x2f542314b6d8cba 0x26ee4dd89dc97ab 0x2dfa737ca610999)) (q (w 0x2b32738c5950c32 0x39bc54b4acd8c3a 0x7fc01e4e7382ae 0x39de12f803c9ceb) (w 0xe2431f4e798bb2 0x1c0e00487028713 0x2a9a71ccbfd1c71 0x76c2ae4e7b8a3e))) (q (q (w 0x1cf401e4e7d8a46 0x3a0647e803c9cff 0x2caa5aac93b16a9 0x28444a74e839472) (w 0x2bf2742c55b0ca2 0x114a743c94f0aae 0x6e44304e898c32 0x39bc4844e8b9b5a)) (q (w 0x18347414e8d82c6 0x337c5348ddc9d07 0x2c20e84549d1f 0x1da43f64e918526) (w 0x212a749c861109a 0x30e26eecddd1412 0x18746dd4c398b7a 0x39760dc8e5c9b77)))) (q (q (q (w 0x161a74ac21f0bfd 0x1df274bcaf306f6 0x1974369851b0ca2 0x1b4e2b485350a66) (w 0x2dea74ccd8f10b5 0x36843454b7b8922 0x99c418468b8ad2 0x3a760dc8a5a9d37)) (q (w 0x1c04357832b11aa 0x2f9451648d58372 0x183c32e86410a96 0x3a7e0d987e697cb) (w 0x197414a82870bdd 0x1efc0858a129d43 0x3a9647a803c9d47 0xf2073c0e70259))) (q (q (w 0xc3c26c4cc99992 0x25bc49e8dce9d4f 0x7fc2bc85830c7e 0xe3c59b493d90ba) (w 0x24f42d885b70b72 0xbdc44c814f09ee 0x30245468287062a 0x25ec128821f05f2)) (q (w 0x1a943a342f785c2 0x21c0d9832d0dee 0x87c17c82f7049e 0xb844bd885d04a2) (w 0xacc028864285ef 0x9741868b5a80a3 0x3a5401e493d843e 0x2cde2e88c4292f7))))) (q (q (q (q (w 0x14141ba8269142d 0x18c42f185e10a06 0x323c17b8dcf17b6 0x225c4378891112a) (w 0x1e4437b89bf1132 0xca437d88d70df2 0x7142b4825105f2 0xbc418983150fd2)) (q (w 0x97442e8565043e 0x2ea0e2c25f0f5e 0x349a17bc09b008a 0x27b417b800b1296) (w 0x21740a081ad04be 0x1fa20a0c1ad1a32 0xc3442e81b30626 0xb4c02f41418282))) (q (q (w 0xc3436842d380ca 0xfec4478e250653 0x97c0d682d30282 0x6e4194885c8283) (w 0x5060a087cd035a 0x6b40a08dfd00c9 0x6444e54141807a 0x20454187f918ea)) (q (w 0x6f4237885c8323 0x1fa2169c1410f5e 0x5043d782d30362 0xb4c0db87cc85a7) (w 0x37a20a0c1410f5e 0x1512169cc69181a 0x234c0d3432989de 0x1b461468c868a07)))) (q (q (q (w 0x2b4407284db0851 0x9e46d082f30be2 0xfde25a83f68be3 0x263a25ac29f129e) (w 0x195a2e0c5c1073a 0x27ea469c315151a 0x165c60b49fb843e 0x2e3a50bc94f0a36)) (q (w 0x27ec68f4b8f8426 0x2dfc57b49fb80be 0x310e44b859513be 0x225c31d89ad08a5) (w 0x35bc24c445393be 0x310c22982950516 0x277c2c489fb00be 0xa82229c8970b2a))) (q (q (w 0x1be40bc8791197a 0x21744b7832f0dee 0x176c0fc825104ba 0x16e441981410b12) (w 0x126602f821f0b62 0xbe4186896f1399 0x17c2c885cd16b6 0x126231dc5b90c56)) (q (w 0x135c50544999d2e 0x2c1d18bff01ca 0x2d6c01689f5050e 0x16dc2e78a01131a) (w 0x197410f85b11636 0x27c40b78c2289af 0xbe418480b30fd2 0xcbc37c87910c96)))))))) (q (q (q (q (q (q (q (w 0x94412e885d12de 0x16c42dc862b0282 0x176a4e6c05f043e 0x273431d849909ae) (w 0x18ac02f821f0b62 0xb4a24cc8991a3e 0x323c24c42d383ae 0x712229c9fb08a6)) (q (w 0x21744b7832f0cf2 0x20cc0a0825104ba 0x351a0e2c05f0aca 0x1fa45ff89c5199a) (w 0xc4c143885d12de 0x7145ad82f9061a 0x22540a08899191e 0x30245468a81112e))) (q (q (w 0x17c229856b043e 0x7142de88d2838b 0x17c229856b043e 0x9442c888da838b) (w 0x1392229c5d90ba6 0x71440d449982de 0x232c6088c12838b 0x347a26bc28104f2)) (q (w 0x394214463b843e 0x132a26ac44509aa 0x2c9a2d0c64f0b42 0x347444981c51b4e) (w 0x206e4fc8b428cf3 0xf413c863b05e1 0x17e02f81c50cf2 0x20c441d84071919)))) (q (q (q (w 0x27720e2c83d106a 0x4645918cd10c5a 0x1dc44b1873b0dba 0x157231dc4070e6e) (w 0x241442f46799442 0x1214244870e9067 0x1bdc3bf8a8891b7 0x3c11989d6920b)) (q (w 0x4e419780c30422 0x340c4d8496f8352 0x95433449cd9c72 0x25f24ebc32d04a6) (w 0x72a4efc3e907d6 0x189c4b849fb8ad2 0x282e0d9876892e3 0x9f24b7c96f0655))) (q (q (w 0x9f6155824f00ce 0x346a155c4071579 0x393c42f4a8985fe 0x22f427b87f09823) (w 0x215415e88429887 0x32360ab87f0990f 0x20ce4258c111065 0x323e43481b30fe9)) (q (w 0x2f0265ec30d0865 0x2d7268dc83d095e 0x186468b4d1d876a 0x1e4423482e29a2f) (w 0xcdc4bc44698dd2 0xd8c2c54d47856e 0x18cc2ef845e86c7 0x1d5435488d712c6))))) (q (q (q (q (w 0x35be24881091a7e 0x382a687cd0f1699 0x8440204da79292 0x84630f8bf68083) (w 0x257e230895f19a1 0x373e2488bf7821a 0x278e705815513c5 0x2566668895915c1)) (q (w 0x345a712c3d908c1 0xaf43ea88bf1722 0x118a727c2b70576 0x1840424ea98232) (w 0x1b1e363821a9d57 0x30fa1e0c3bb0781 0x4244d84c3f83a6 0x24d42a34ead8576))) (q (q (w 0xaec0dc8be69d5f 0x51c1c58a249d63 0x2b40a3438b8286 0xaf441a40ad8292) (w 0x3ace3938716944b 0x2f0275ac1df0179 0x24aa75bc119137a 0x3a2c3e8492b918a)) (q (w 0x12343ce4eb99b5a 0x35266a4885c9d77 0xeec3824ebd90ce 0x2f3423a8bc48777) (w 0x6b405a890a8e0b 0x3afe1318096816b 0x3b0642b8b150fed 0x16bc10c838f1219)))) (q (q (q (w 0x122c5a145af8b62 0xb3412e84d2921b 0x38ec67642cd807a 0x37e441f4e3b835a) (w 0x3b0e4b8803c9bf3 0x112c4da8a390979 0x112e5408d1714f2 0xadc128813108ae)) (q (w 0xb1c15b82511bf2 0x1b2c12b4df98576 0x43423042578d62 0x1c9c23146cb891a) (w 0x3b1e51686429d8b 0xf26d3cda71529 0x37ec3534ec984b6 0x2d2e5a586f89bf7))) (q (q (w 0xcac4348a310f8d 0x1aa435288d70dee 0x3b3624588ba9d97 0x3b3e39786af0355) (w 0x38fc3f181b10f51 0xdb61a8836c9da3 0x14a226fc53709bd 0x4c474545298c4a)) (q (w 0x297e1678a5e9d17 0x37d228ac515154d 0xd341b04df58a66 0x2ae630e8ab886c3) (w 0x328a6bcc0091af1 0x19742f84ca38c3a 0x3ab60dc8eac8be3 0x2b8a573c1bf15cd)))))) (q (q (q (q (q (w 0x14d46394ae383de 0x2b560d98ad498e7 0x373a5c7c56f171d 0xbbc13e4dcf8582) (w 0x1c1632e870484fb 0x3a421f8c53507e1 0xd0c67b4e91852a 0x4f60e9813c99ef)) (q (w 0x34d2289c1d30a25 0x18740284d3583da 0x6460e9819080a3 0x1d9a0b6c16d0a25) (w 0x23340d345138c4e 0x59402a8bc08ecf 0x3b4e1aa8462919b 0x304a76ac6dd1611))) (q (q (w 0xc441798a1b09aa 0x3b662458b689daf 0x532714c1731c51 0x24dc6ad4edb83d6) (w 0x3b762998c46926f 0x2da26a1c2511a85 0x7742ae4edf8582 0x110c5e48c449dc3)) (q (w 0x37d42998acf07de 0x37d618d8be8988b 0x2ba26ecccdf1bb1 0x9442694ae98432) (w 0x138c4a087e09dc7 0x250626184e90a02 0x228a772c40716cd 0x381c3e8452d8a5a)))) (q (q (q (w 0x171c6464daf9b5e 0x1c7a646ce5f0e3e 0x314c4ca4e0782ae 0x2656399800b0442) (w 0x109423884170a52 0x2b1a773cde10ad2 0x3b9c01e4ee984ba 0x109423889949dcf)) (q (w 0x15a4294860b15b2 0x3b9e01e89959dce 0x3924775c4f11c0d 0x196418f831b0fe2) (w 0x232a776c5c70c12 0x53c0b188510626 0x171c72f871f191a 0x3ba67748e3a991b))) (q (q (w 0x364c64681ad1c92 0x3b9c72f8e6b1dda 0x14d429b85c7007a 0x3ba46e64c8d9d7e) (w 0x33cc5f04ee7835a 0x368442383ff0af2 0x97417c830d1d42 0x27e64fc832897c3)) (q (w 0x1de419b8db3056e 0x16442ca838117c2 0x13bc01e825d1706 0x53c3c64be19cca) (w 0x93411480871396 0xffc2bc824900d2 0xa4414285ef0bda 0x53c0ab8e508453))))) (q (q (q (q (w 0x235c51a85ee8bdb 0x69c3c686a907fe 0x80470a800a946b 0x92c126821d0af2) (w 0x9e42f68a35010e 0x3b9c29b887f0c42 0x164429a8c8d007a 0x1be251ac5950702)) (q (w 0x398c42345f98bf2 0x8a42698d8f146a 0x13bc3108b830b2a 0x3b9c5f0885b1cca) (w 0x21fc29a8881007a 0x2e6a114cc8d0a6e 0xcb22fcc2ff0bf2 0x17cc3434a359696))) (q (q (w 0x363c19784530dee 0x9ac2ca85cd0702 0x90431485291986 0xbc44c38671047e) (w 0x17b451a82f90946 0x9442fc884704f2 0x13bc5f0885b0452 0x14dc43f86211cca)) (q (w 0x323401e8ee71102 0x363c4e742298a6a 0x260466584f10cce 0x11943f3884710b6) (w 0xc7c18a831b051a 0x34dc32c85ef05f2 0x188477382290c12 0x220429b887f1d7e)))) (q (q (q (w 0x265401e8c8d0a6a 0x6640604229807a 0x42441a4241835a 0x18c0cf44658f9e) (w 0x2152031c17b02ee 0x12a0bbc7c5058e 0x17b60a4814703be 0x17e643f8163108d)) (q (w 0x1a1e66f8a6919c1 0x26566708ddb034d 0x2724e7c06702f5 0x241a51ac0070012) (w 0x21a25a5c1ad0336 0x321c41546078c0e 0x321e15e8ae097c3 0x216c3e582ff1cb9))) (q (q (w 0x323641885f9108e 0x3a521d9c1090765 0x13bc4454cc38dee 0x341450987b299c3) (w 0x1f84184885699e7 0x18c0cc49a99352 0x3386670887e80c7 0x3416676846f1b55)) (q (w 0x2d72478c2ff11e1 0x251c1744e158476 0x39462038267099a 0x13a42778a0510d5) (w 0x179c1328970940b 0x23fc0054e638aca 0x23fe32e82cf14be 0xba417f82671181))))))) (q (q (q (q (q (q (w 0x31f42ea4ebf85ce 0x32a665488c098fb 0x112622488c517d9 0x19603282cd00bd) (w 0xe8423d8e1309c1 0x8a426f84211596 0x185e30b8984918b 0xb8c02d822b15c5)) (q (w 0x170c32d498585ca 0x141a571c52506a6 0xc3419d4507876a 0x39f451f8a2897db) (w 0xfec6394a298a46 0x99c1994a3f968e 0x384e2038a6a8667 0x34ee30e82d51a75))) (q (q (w 0x3462530ca610ec5 0xc6c2194d198636 0x20ec4fb88ba8867 0x16d445c49f790ca) (w 0x20d273ec38f072a 0xbf43f84ee79ca6 0x4146b38d749dd3 0x148c6b3c9950352)) (q (w 0x5d2776c5330a6a 0x3bbe0a6828901ea 0x3bbc1c6891d1cbd 0xcb442582b705f2) (w 0x2441288ad5065e 0x21fc3f5885f1822 0x3bb435286f7142e 0x152c2a7854d0122)))) (q (q (q (w 0x253c2918c1110fe 0x3aac05e4eed8a66 0x3bbc4254ef18176 0xcb415b82f905fa) (w 0x304442f87eb065e 0x3bcc1288ef09de7 0x14d46b386a50dee 0x152c2a7854d0a3e)) (q (w 0x1ec402485231822 0x359e299894f1dda 0x21c05d825f1039 0x3bb43d880491ace) (w 0x153c2a68533129e 0x153457e894e903b 0x101c1eb88869acf 0x6cc26484cb0e8e))) (q (q (w 0x3bb64a186a502ae 0x359c778c5c70fe1 0x148c2748eed0fce 0x3bd677887e69de7) (w 0x5d277bc1051c69 0x148c7554ef9993a 0x272c3f04eab8a3e 0x3bee0a7815702c6)) (q (w 0x4bc004825f013d 0x14d471a82cf0056 0xcba04fc54b0a9e 0x27c05e4efd8366) (w 0x27e2a7854d1d56 0x2471a82cf025d 0x27c05b8085000a 0x153428f85230a6a))))) (q (q (q (q (w 0x2ea04fc54b0a9e 0x26401e40b79cee 0x3d405b802b0016 0x153404f814d0296) (w 0x2b0a04fc54b0a9e 0x1ea442d809115fa 0x148c768854d09d2 0x31244e940b7929e)) (q (w 0xbf40a68eef052e 0x3bf419682b705f2 0x2b0e3a386a50dee 0xbf47778a77108d) (w 0x3bf419682b705f2 0x4140d286a50dee 0x55c05b8ac31c6a 0x152c2a784e90a66))) (q (q (w 0x9442918ed1103a 0x33c43f84a77813e 0xa5c08287e11892 0xbe40a6814b1dde) (w 0x2b0e197832d056e 0x153c3528ef71425 0x27c3cf8ed10a96 0x2b0a678c5230fce)) (q (w 0x1f9c3f18cf10dee 0x153c274853314ee 0x148c768881d0a96 0x3bba53bc09f04a2) (w 0x4ba561c14d0526 0x3d401e8c3309a6 0x152c2a7814d0296 0x20aa0a5c53514ee)))) (q (q (q (w 0x341c3ef882d0ed2 0x313415b81f90552 0x1aa435286730dee 0xa3c0a281051412) (w 0x153c29a80650296 0x27c768881d0a96 0x272a154ca770a46 0x8745618e35192a)) (q (w 0x29dc154803d0496 0x148c2a5854f0a66 0x4bc167814a8553 0xaa451a8e350056) (w 0x152c2a78535013e 0x52e37b8768813f 0xaa60488bbf13a5 0x274e0ab81630fc1))) (q (q (w 0x214c04884070f19 0x52a504c8470f4e 0x1244a7414b9de6 0x12415487a694ef) (w 0x14cc423894f071a 0x27c28d852309d2 0x94456a87f08553 0x24422d85db123a)) (q (w 0x101c36987b89587 0x13a422d878d0f6e 0x23dc3d2445b82c6 0x29fc39c81050232) (w 0x116c1eb865d0996 0x13a4561879f05fa 0x148c40e81630a9a 0x116e04f8049071a)))))) (q (q (q (q (w 0x23e437b86671de5 0x176c2e982510ca2 0x116c3f387ad05fa 0x153429184e90cba) (w 0x27c024838d103a 0x1946128875c88b7 0xaa429a845b00c9 0x12405b42a9929e)) (q (w 0x27c40e82a9129e 0x148c53b8ed08553 0x1bdc328832e88b7 0xa4426a85ef1de6) (w 0x17c0a382f3056e 0x297c07a8277193a 0x14d432e800b062a 0xaa440e854b0a9e))) (q (q (w 0x253c023804908b6 0x4bc1c544d5813e 0x5d41448271050a 0x14d426a8009062a) (w 0x153c28f85230a66 0x253c023845b0552 0x253c02480b7013e 0x11e219881d013e)) (q (w 0x1f0204fccdf1bb5 0x6945bd8a9b1a32 0x1cec39b86af12c6 0x340c02f84e90992) (w 0x148c2a78047059a 0xd5c20040b78a6a 0x2ac44cb835b0996 0x1f5456e84910d4e)))) (q (q (w 0x221c459880b107a 0x13a405b84071c1a 0x148c02382cd00be 0x3b945f141758a6a) (w 0x17c2748175117e 0xce477d82d9059a 0x153c29a80470636 0x6bc72241758a46)) (q (w 0x2dc3fa87d710aa 0x5d42f78ed707fe 0x340c274865d1df6 0xa441428523008e) (w 0x153c18d833905b2 0x5bc2cd0a6a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(15,14564114486),(18,109961297395849),(20,119861331779735),(29,693282995252667918627511648273),(30,174),(31,1108019114164297941),(32,9740205157030922625030),(33,1188999232510689289),(35,1139534415749947545),(40,75264192524140601371189414),(46,1112517212877742250),(47,14362787926),(49,544759510679549847462585991314),(50,14362820694),(52,96768768655499),(54,8965964399369407144070),(57,8670956099179688108171),(59,24846642980786600659939959261794974269450620092422),(68,136129065544266653944101778672672598777862),(69,136905506832571),(71,673463562802440916150167601159),(75,133605495619799),(79,119859250954267),(86,65288783350142316842197135),(89,1058449279075868826),(90,67706930240855147390500897),(91,9335065933823570616411),(96,105563586494497),(97,86448526675474819022266387),(100,139103993299061),(101,8670911078028834889870),(103,34456821090471478885957638),(105,916177787583101432530488442964),(107,8117414157133615882380),(108,12953477295),(111,963868736749756550),(115,609131184645111239963598577798),(117,846777892867563541),(118,16616891588724640494861850376637980693),(131,133048558166049),(142,118477903405421912725274630),(149,968374535333232778),(155,133606435135701),(158,4462667441652123926058495919726737),(160,14362001441),(165,2821373698334364201826277792594675049286598685),(174,96768768483463),(178,1825580289944514897476308764278790),(182,8080462120541505069195),(187,9150422813657874776121),(188,3383607),(199,8302034751044299792417),(200,557135888720830517252931559560),(201,995398333932773533),(209,36572035410388215885144078),(226,856727655831627946571497652250),(228,4612122915974116999197),(229,1058470171877130378),(243,1112517215092334734),(248,203417369329699),(249,1135043461780512846),(251,1819509227992186914),(253,161630893957126),(254,74355837817346210112127114),(261,1121502422637977753),(264,133606435258534),(267,96218677125262),(269,1342130966025822218),(273,8966176086144348250251),(275,1053945679448522926),(276,16309280983),(288,66498004475290311619412001),(289,114852565094406981989965883),(291,792729752825061391),(299,3689637072059050033186),(305,16309248215),(309,1049463521774264462),(310,34458075451054093767082002),(311,1378164162030886930),(318,6899906540717217112215),(320,1099011912359174291),(321,14351864157160289263626),(334,12987070831177367224400),(335,1013431976714248337),(341,10588976097092220674073),(344,133606435119305),(351,123617129618052973334986786),(356,6490985149463174725240367836741664),(358,1581239),(361,123709957578905),(379,62870636662092568835793031),(389,307039355139028683867243692060),(400,1139547611231649980),(403,129207784661197),(404,12987070831177367224352),(409,37783396492986988307603485),(421,14794739153262386675778),(430,1468216364308684806),(432,9076798001593365766279),(433,1044959371854135431),(436,11843327642267988451354),(438,129208187363533),(439,309515236545801054768156917789),(446,133606435135689),(448,16644915320),(449,74357867130350348141207753),(450,139103993143472),(452,9187586568370672705720),(453,66800678634040638034854036),(457,2066283055127843782678),(461,139104530170013),(463,1108013066112016550),(472,11806461178467179749408),(473,309514329630138465306879983641),(477,129206643695786),(478,1058467422225785007),(480,7564079388915934544008),(502,14462612188244159823888),(504,74357239909521693131063441),(505,14228791441),(507,1013431975439179921),(510,123159598211216),(519,7505328435577908255056601729613842),(520,16242262130),(521,12470512453668838203410),(537,139103321989273),(542,13490315409),(543,16617236399593237087901235419493253126),(548,127558181658824),(549,1121513967308898456),(552,11806461196059701379097),(553,71334297747797115429912608),(556,1292596872448065618),(562,981884784526180375),(564,126035128903319903525101618),(565,15839338641),(567,12953297049),(569,1292565532004139034),(571,8929224050653963935945),(579,1094477526137757862),(588,8117553796212875288733),(589,123709823836320),(590,136905506881719),(592,100059182145551),(593,1134992873239355453),(595,1135012669683630113),(597,74357904041853441945976966),(598,1121525515402617049),(599,133055806062625),(601,6973589919925296857224),(602,1139534415682281617),(607,869294795520090166),(608,133606502392010),(617,101167352119471),(619,9003105604190109925563),(620,869298093920854161),(622,193138594659002634868287946758),(623,1094495670428688586),(633,15532676456459941634086),(641,2398328957551801221134),(643,2211030263823540322784191168659484),(645,8302034752693836390545),(649,453138950417373309717425946650),(650,16980336845),(651,121510733349021),(658,139103053611165),(660,124259243778183),(661,8929237563652204847261),(662,9150566928847628410937),(663,1094477526070509718),(671,139104597278877),(672,135255098466470),(684,3247018808625516978190),(691,23757406307),(698,96218408689806),(701,106115221422237),(704,128107668996300),(713,197919140020264),(716,8302034751047320739985),(717,9187586552977107288248),(719,9076892588181529346182),(720,940939006552453628518105317402),(727,71335294344860006166781981),(733,1639370194860736556),(736,9335110967619747274927),(740,26106216526),(741,8671019177616581804241),(754,13651113095329869389874),(756,1139540460714565777),(758,534850550383536969121187135622),(760,1094498969231999163),(763,13872496542212319518776),(764,119859250315291),(765,4503237210804313755287719671758870),(766,1675405039932162132),(767,96720965439677298989531168),(768,309521584070553912365539541018),(769,136905506955477),(771,1117015865776078881),(774,139104932790485),(778,129757473013905),(779,136905506881689),(781,16711925975),(788,7932924208295196278922),(795,1094503916631670988),(796,9335174018565091754189),(797,104878779481598909382877239),(803,8357145076113027251948350610014240),(810,13490323601),(816,14351864145614343323654),(817,13651153631026661179442),(818,14499438098204019736582),(820,1747451633954258978),(821,282280554242609088729612304402),(822,14942159955973048975366),(823,15089733908562725388294),(824,8965964399368870273158),(825,3449143),(826,3514655),(827,3547451),(828,8302034752697594871968),(830,3285257),(832,3350797),(833,65289927079803932852248712),(834,3481873),(835,65892212823396703455674382),(837,8966176089445299085487),(839,3350805),(840,1017936125694886031),(842,3449113),(843,3514649),(844,3547417),(845,9076816015440911655046),(846,68457777383735339923533166142359355421),(847,3416349),(848,1008906376451637281),(849,3547421),(850,3383583),(854,9187577549626411516057),(855,3547423),(856,1769969632091111458),(857,1787984030600593442),(858,133606435037354),(859,14499591248083033849922),(860,26307543118),(861,16309272759),(862,3186983),(865,3350823),(867,1819512526527094794),(868,4021867631413578522634),(869,12618009843414642122777),(871,3186995),(872,136905708339389),(873,9335147005214201733341),(874,2892087),(876,1292586425543950368),(878,3547447),(880,297135834935421602510680637464),(882,3350841),(883,3383611),(884,3416379),(888,14020088512500852293692),(889,9150404784419448447030),(890,3210003717241516040217),(896,3547457),(897,544755278406032920444407013520),(898,8338932724650076201094),(899,27112849486),(900,999917878961684615),(901,3187015),(902,14942313105852063088706),(903,15052993570294320398402),(904,12550750362),(906,3689569515315591921680),(907,12618009843415447429145),(908,262466865186225991416331452422),(909,3383631),(910,3481935),(911,3579082731498452025370),(912,3187027),(915,3383639),(917,284755528881373903497283764246),(918,3514711),(920,139102986404025),(921,133606435258566),(922,1288072926284955665),(924,3514715),(926,127558516924591),(927,436897547668373521),(931,1288079523354746894),(932,436896997308579865),(934,122408203798455938494070850),(938,1288059731944095769),(940,3579082725447983906838),(941,103366643810474),(942,96766688043142),(943,1819514179955556396),(945,1288079527045734425),(946,1135044011805311152),(947,2398346971950310703118),(948,11806208973589243494429),(949,14832738480),(950,55616491349509745386061958),(951,3416435),(952,3449203),(953,1139539913509388492),(956,106115489980569),(958,74357941011906633402073300),(960,609134810942670958924904456214),(961,3088737),(962,1094495120403939478),(965,15906463915),(966,3394610782210772647950),(968,3416445),(969,96768433021074),(973,1004403884255756423),(977,1107986675685073031),(1006,138554170278089),(1020,8302025739450220486801),(1025,16980476089),(1033,1794263),(1036,1139547611432943800),(1037,309521583664748076135027572765),(1039,85772108152865),(1040,129757204816048),(1041,11812552846),(1043,74357867130350348140667015),(1044,1135009921911193679),(1049,96722109214379864847237176),(1060,8265105217604838694970),(1122,74357904082386390496248023),(1123,2629919),(1124,176473763954710),(1125,133603280773274),(1126,3189129079498663883898924197570814065795809286),(1127,1288079525166710806),(1128,98416425255046),(1129,139104060137642),(1130,130873119857255742324539417),(1131,3449209),(1132,71334297747781722267123744),(1133,123314123386405015691821122),(1134,15839338695),(1135,16712098008),(1136,119311441690777),(1137,3247018815222586720270),(1138,102816082509963),(1139,36574286124865180886564896),(1140,1585320401054597185),(1141,2892063),(1142,194065949966350),(1143,3088695),(1144,37782916774043986778521632),(1145,16617317561422626556932412917332377634),(1146,101167352111254),(1147,8681480432176133911903036615426074),(1148,11806208973588706598929),(1149,309521584070549424160954171448),(1150,1058448728514674830),(1151,1004403333962866826),(1152,11812552719),(1153,10551947485560669921312),(1154,124527033810825405953998873),(1155,123158188490785),(1156,1288079525166710798),(1157,123158188392481),(1158,106390084357094681826557981),(1159,11437526296992653131814),(1160,11806479192865622130736),(1161,1062978716488294539),(1162,1288082823433101326),(1163,2629947),(1164,37782510824073876493189162),(1165,8154325639884241059904),(1166,139103993397456),(1167,16712040624),(1168,1013430877135569050),(1169,9335174031209878143154),(1170,37783396492986989851140125),(1171,2398346971950310670350),(1172,106115221545120),(1173,14832836784),(1174,309521584070576447957808676896),(1175,1139547611231690973),(1176,1818839),(1177,8117414157133615939737),(1178,3514721),(1179,11843354684208932642848),(1180,1445708812874547232),(1181,1013431976446206112),(1182,129205569806511),(1183,309521584070549411513952895005),(1184,4503237210805494513561964932472890),(1185,3383643),(1186,29319845736440270149648410),(1187,2842939),(1188,2580767),(1189,102814874558598),(1190,12802603403636021887036),(1191,139103322218696),(1192,100617126535338),(1193,29319845722916825407553568),(1194,36574286156372784414244886),(1195,12987070831176628568093),(1196,309519768837001462063827255318),(1197,968375087236792473),(1198,135252615291046),(1199,284752808613717738307371589654),(1200,96723215973969593341706272),(1201,3449175),(1202,2810143),(1203,3247018808625516986390),(1204,3088727),(1205,1292580925569687590),(1206,10588949044705714552854),(1207,29233222134314316329596799643072931738253458063370),(1208,100617260753046),(1209,139103053766856),(1210,9150593984536427307062),(1211,2892119),(1212,9150593972441799458873),(1213,11806974655895244832800),(1214,14315123807345938333762),(1215,846779546028261515),(1216,1139547611231617208),(1217,16510623959),(1218,777458384895057663468281143336),(1219,103366643826827),(1220,842269349062525062),(1221,8264983612170240573536),(1222,1058448728581857446),(1223,1062978718233223343),(1224,106115490054319),(1225,2580791),(1226,10552519497145680920590),(1227,3416411),(1228,27808651550416138681237526),(1229,1108019114768220338),(1230,12765664863547799822362),(1231,2744607),(1232,1950108670390173710),(1233,450663675724193690750273634330),(1234,127556637876399),(1235,100617059385486),(1236,1135009371148263485),(1237,8929061886975671803965),(1238,136905708208329),(1239,9298212941231439749181),(1240,2398328957551801188366),(1241,1008926173768187931),(1242,14564270256),(1243,139103993274569),(1244,1135030266030686301),(1245,287236849089221411937397956634),(1246,1292580927314640918),(1247,3383667),(1248,3039553),(1249,8634076146023963771018),(1250,37783211921949166198521888),(1251,64684246315537051739750414),(1252,16576823382),(1253,12550873242),(1254,5030567478077583048824486516490254),(1255,981886983751221391),(1256,14351864159359312551942),(1257,102265051111451),(1258,114852565094406981922807837),(1259,960738188240665845361017094161),(1260,6973621448971180490896),(1261,13872496542762679066649),(1262,111829918476942290041921591),(1263,117269494288329120636485649),(1264,9150639008432972570679),(1265,4611951758295139794958),(1266,4464580488031405129753),(1267,8633913992245169733770),(1268,1116998270905163831),(1269,37781330205425513064038426),(1270,846779546028187787),(1271,9187577550726460014753),(1272,129207784136843),(1273,1062972671053398160),(1274,129207784038539),(1275,792356587177400500631468638240),(1276,309521583664748077786442694688),(1277,1094503916698419338),(1278,96216797241383),(1279,11437499272096421175334),(1280,1058448728581857422),(1281,139102985822269),(1282,73753145830951484157288512),(1283,13651108582383788974135),(1284,4908803681303042520969108871446554),(1285,1441187618846343197),(1286,16980476124),(1287,11585073225236054728730),(1288,15839396041),(1289,1288072926284922897),(1290,73148203431966121018425546),(1291,139103322218672),(1292,139104932864205),(1293,1139544860908855483),(1294,1396207697464320022),(1295,83568722632727),(1296,123709890977992),(1297,7084252354570109820987),(1298,8043600137796039745593),(1299,12986944727088460570656),(1300,626471714886888559583406825617),(1301,123709622509772),(1302,136904298930380),(1303,136905708339416),(1304,13872496542762007986201),(1305,9076847545038497456278),(1306,9866182799),(1307,12953452704),(1308,15101231313),(1309,1013431976446238880),(1310,1094477526070542490),(1311,8302034750494813167761),(1312,139104060407869),(1313,135255097991303),(1314,12987052816778924777545),(1315,15532721526545035624504),(1316,1094477526070411414),(1317,8966117539351138853014),(1318,16309272791),(1319,1108019114164330709),(1320,1139544861244612796),(1321,9076798001593970139286),(1322,3579078226250094272541),(1323,436899197539819542),(1324,1878064273109434418),(1325,1288077324331466777),(1326,1094498968359362743),(1327,135252212392083),(1328,1562799104315334681),(1329,37781330205426611501801486),(1330,2028466290842674116885172300431366),(1331,1139516819335520401),(1332,1292566082363932698),(1333,4464634531228745654297),(1334,8634076146574324023500),(1335,2066283061724913516558),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1338,9298140864396686942298),(1340,16711811248),(1341,29319698144468883111936022),(1342,106115221364881),(1344,16712106168),(1345,123709622419609),(1346,13959503921),(1347,13872888358678435397681),(1348,309512818472836928721450778650),(1349,9150404801458388541468),(1350,16443203754),(1351,1292586425275514912),(1352,3579064711049474424846),(1353,2040030),(1354,1288061931168702486),(1355,10551947485560401297437),(1356,7933050323380293140618),(1357,85772108693537),(1358,12765709902292852490266),(1359,35063091961364546388115530),(1360,135256239522002),(1361,136905507037410),(1362,8302034751044568981649),(1363,16980345037),(1364,102815746965565),(1365,1292563883072307222),(1366,2066283061724913549334),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,12987052816778052313120),(1370,12765583798204147130397),(1371,37782289463144991978422286),(1372,136903694672038),(1373,1139516820946133145),(1374,1292599619347955737),(1375,157239759601686),(1376,16712098014),(1378,105562780581921),(1379,106114684551321),(1380,436899197002948622),(1381,9076798002144061571207),(1382,1121530462130856089),(1383,1013431976714731680),(1384,1108019114164265138),(1385,139103993200816),(1386,2398342468350481932302),(1387,16712098027),(1388,16309379282),(1389,139104597278905),(1390,1288077325875019802),(1391,307044495029306091031447011394),(1392,11806479192865622130720),(1393,1139527267380592797),(1394,599233709365912283561411625098),(1395,436899746691629073),(1396,129207783481387),(1397,1017936123614609543),(1398,8670987639222433071242),(1399,8043744298621432561863),(1400,1094503917638303944),(1401,1108013066850320584),(1402,8302034753796569432224),(1403,16712106200),(1404,599233709365916789913845137612),(1405,9076816006644751515782),(1406,139103993200841),(1407,136905506832567),(1408,1558296054712582203),(1409,8966117539901095518355),(1410,129206375022737),(1411,792729753094414482),(1412,1396163716999209010),(1413,73752592536779443454320793),(1414,1139544312226996437),(1415,1062978719844090060),(1416,1697892797673570336),(1417,8191340768109532520602),(1418,1288061931168702478),(1419,106114683740217),(1420,1013431976244936864),(1421,129207784546474),(1422,869297544366366874),(1423,15772115115),(1424,13651153631026661310546),(1425,1540279456911474743),(1426,1108013066850058414),(1427,1990878),(1428,1585381974309797920),(1429,16712040656),(1430,127557309046929),(1431,1135035764528775371),(1432,66497229585940075653529739),(1433,1012721393541574235948188811274),(1434,123617277192009961460531234),(1435,1049463521774264490),(1436,968374537145409671),(1437,16980475997),(1438,135252212498582),(1439,102265051004955),(1440,1558314196654506013),(1441,12987070831177165439005),(1442,32040186972370535933100038),(1443,1013431975707648145),(1444,106115489857689),(1445,67707963330606158870315041),(1446,1288079524898250777),(1447,436896997980028953),(1448,3209985700644520198158),(1449,1135044011000307920),(1450,1139534415682797728),(1451,86748101947868244244430873),(1452,1121502421899804825),(1453,846779546095444138),(1454,4021867631413578498082),(1455,1711498158918238300),(1456,12953444512),(1457,36574249208860685067567129),(1458,4612208486017445404701),(1459,1292583676697788442),(1460,36574286124867380446691360),(1461,103366643630131),(1462,1139547609889472728),(1463,136903762043084),(1464,16712122584),(1465,2040024),(1466,9298276025712023183453),(1467,1139544860908806301),(1468,9076622340865188372615),(1469,1540297598853333017),(1470,1108019114164035762),(1471,1108013066850345174),(1472,4464503924086947323918),(1473,138554170474672),(1474,1843415),(1475,849303339624973870246088081440),(1476,1818807),(1477,32947139672586426409041964),(1478,846853145309220565352855535686),(1479,472917546581196834),(1480,136903761952921),(1481,7626953570371634206016490371997718),(1482,1932097572362125344),(1483,3039579),(1484,9076798001593969664135),(1485,11806479192865622065184),(1486,136904768413846),(1487,4612122915974116933661),(1488,128655074910262),(1489,135255098466502),(1490,1062978719844114637),(1491,8191340768108727459987),(1492,12986944727638820380743),(1493,139104597278907),(1494,1135030261869674529),(1495,16980467932),(1496,103366643867802),(1497,13873572905823675023432),(1498,102816619405466),(1499,15168364745),(1500,16980582616),(1501,139103993200745),(1502,93696068076206599713513494),(1504,1288077325875019790),(1505,517249969341432039186687935647780430217282),(1506,124258102993062),(1507,3394610777814538043406),(1508,139103993274572),(1509,29319698112935438443741216),(1510,1108009767509737606),(1511,109962371137673),(1512,12987052816778589241376),(1513,1108019114768122022),(1514,1670883296013762582),(1515,12618090910408166268950),(1516,12618090910408166268998),(1517,309521584070535900715876286496),(1518,1089968428347703312),(1519,34759975017706602023297038),(1520,9150449853955188408377),(1522,9335174026811965956280),(1523,2066283061724913541134),(1524,139104530170044),(1525,139104530301116),(1526,106115422879904),(1527,16711925943),(1528,1414163272303001629),(1529,116009685147786),(1530,15704965174),(1531,284752808613717738307371589657),(1532,15705047104),(1533,1107986125392363655),(1534,1116992773347090489),(1535,1058448728716075162),(1536,133606435012778),(1537,869290946491195534),(1538,14020088505352482938909),(1539,15704997946),(1540,12550873258),(1541,15089733922307694616582),(1542,123709890822301),(1543,1042413825614738133139142885398),(1544,981890282352754721),(1545,134156727763122),(1546,871585959134110364018242494496),(1547,127558450053296),(1548,1107987225440993430),(1549,139103993397424),(1550,68010268631032906560807060),(1551,1414180314800414770),(1552,9298248963432396005392),(1553,8670987648018593210506),(1554,1098981675520901141),(1555,1112517766391840934),(1556,1013431972486389905),(1557,1013432525933666450),(1558,1108009764959674503),(1559,96217066512527),(1560,123709286916241),(1561,96768768532615),(1562,871585959133831136440144814112),(1563,188022327369750),(1564,1139539912368390332),(1565,8670969634721742692491),(1566,134705141211319),(1567,65289410557456870878118033),(1568,138554170417353),(1569,9298212941231439978587),(1570,9335065932174169153696),(1571,1013431976714764500),(1572,139104597401788),(1573,1053965470992556065),(1574,11812520078),(1575,986406529988247702),(1576,8043744303020015943879),(1577,130307900383444),(1578,96218475806858),(1579,9150422813659485626426),(1580,9150404799260976144438),(1581,1117015863091470423),(1582,1117015867252736089),(1583,963853889651286094),(1584,1108020210857074854),(1585,8634085150470546735193),(1586,8929233021562488823895),(1587,76472675504782428916056208),(1588,1013431975439237273),(1589,34760233285634986286137366),(1590,1134986279256858705),(1591,134705946517679),(1592,1013430323420307610),(1593,1013428127618662560),(1594,7969822190145430036616),(1595,139102986502332),(1596,1008925627905581208),(1597,702640713217220636),(1598,1044946726463865003),(1599,1053944579198673062),(1600,119860794843274),(1601,96768768565387),(1602,1062978719843827886),(1603,96718677800160054364004384),(1604,9150593984536695742522),(1605,846824135148410040490903928854),(1606,65893541556491190939918414),(1607,1116998271174115361),(1608,1058466871597039680),(1609,1058449279075877039),(1611,1013430877135913114),(1612,8117553797862142460051),(1613,85221816000646),(1615,1058473471016042667),(1616,13651113095330339184727),(1617,16711606438),(1618,37783396492986990186438681),(1619,9150566931049000927325),(1620,9298249004116675018845),(1621,12618090910408166268953),(1622,9150548930945954291766),(1623,1099011914909573335),(1624,15089733908563463725062),(1625,1094477526070108243),(1626,8670811983992216232071),(1627,117657945956491),(1628,102816686727318),(1629,85222285762694),(1630,123708011667609),(1631,103367622207080622914215958),(1632,1288056434080350230),(1633,124528030232290790432243744),(1634,1107986675684991111),(1635,9076626847213796155539),(1636,122607896027314),(1637,101167352135855),(1638,8080516174183870578843),(1639,1013416031379914905),(1640,11437499272096421175318),(1641,139100771729562),(1642,1004423126850265222),(1643,11812552870),(1644,1017936123144822919),(1645,2028448957264014187374391117234185),(1646,869294794177167376),(1647,119857236893723),(1648,1135026959375114318),(1649,12953551032),(1650,16980582593),(1651,3039519),(1652,1292596872448065586),(1653,11806461178465904492561),(1654,123155504037921),(1655,83568118734881),(1657,86446460892362136071905302),(1658,96768767647783),(1659,2028471242300489109506482273075206),(1660,117657945169943),(1661,66498447197151379519078544),(1662,8633913992795529732231),(1663,8929043853335708835897),(1664,963872585039691799),(1665,117659959230487),(1666,123158255501345),(1667,1396163716999208998),(1668,1288061932712206361),(1669,1441187618913443865),(1670,118207768879242),(1671,4612095891077146583065),(1672,1135043461982863577),(1673,197919140159528),(1674,129207314784426),(1675,16711876792),(1677,86447125326476841899974670),(1678,4021867640759427334178),(1679,15705227350),(1680,122408351372412926619615298),(1681,123315045737123898500644930),(1682,1058470171944280203),(1683,103366643630227),(1684,161630893957143),(1685,1058442681200550027),(1686,1058470169058599051),(1687,113643491624268673533354039),(1688,74357904041852894002430098),(1689,1058474019765485744),(1690,1012731670813146649329471381536),(1691,16980345011),(1692,1013430877135978650),(1693,1121530462734835865),(1694,11409866894),(1695,3209985700644520198170),(1696,986391134543888539),(1697,96218407903247),(1698,1013430325634900122),(1699,74961665804228828026634297),(1700,846816881224440323224990384150),(1701,129205167055002),(1702,12986944725439192760335),(1703,123708011569305),(1704,11437274089915626496022),(1705,1058448728514478119),(1706,3579060206902842753046),(1707,136903157735569),(1708,1288108114348269600),(1709,12987052816778924843040),(1710,12765709912188457246749),(1711,1135026965348057115),(1712,128653061644312),(1713,15704719384),(1714,1139547609889439897),(1715,1139539913442320605),(1716,1544782504635138062),(1717,9150404794861318774800),(1718,9002970478057333604509),(1719,2454456314547090618430857861611545),(1720,864774695634083857),(1721,206716307021912),(1722,981902378725490711),(1723,29319661151888348744646694),(1724,8634076146022420242579),(1725,119857237680263),(1726,20771215915288153484462613428554760226),(1727,119859250946183),(1728,837769592356388891),(1729,534850550051387489403224064134),(1730,6789122481387425939592),(1731,9335043381186522202265),(1732,16980467805),(1733,20771215915288153484462610128207831046),(1734,103916398821404),(1735,1116992768381034553),(1736,111829881506892948957519927),(1737,9298212975316300472413),(1738,1099011914909606073),(1739,105563586043937),(1740,309521584070549423609117614102),(1741,1053948423999258730),(1742,139102919393468),(1743,85771571437601),(1744,133605831205053),(1745,9150593986187843231944),(1746,106115422748825),(1747,4611951758295341178902),(1748,1288082823701569558),(1749,123155772473377),(1750,105563317608481),(1751,123155772538913),(1752,124258102993071),(1753,1116976276981882958),(1754,1117012566838542363),(1755,9150422813660022513722),(1756,106394622395774242019573792),(1757,139104932790455),(1758,9298275989428407902297),(1759,122601586999374),(1760,9150589446846235230297),(1761,86445058993886516537311264),(1762,9298275991627162722397),(1763,1134992874514653262),(1764,113643639274792352479641625),(1765,871585959133813122041635364896),(1766,123158187851809),(1767,36574249186331140179812377),(1768,106115489833105),(1769,34759975017706603835293718),(1770,8265145765399077544083),(1771,1089950282312065105),(1772,981886983817371675),(1774,10552519497145680920598),(1775,9297861653862831333457),(1776,134156727967954),(1777,5608458783280471924752),(1778,9150548933144977547322),(1779,8043618171438351753274),(1780,1013431976714305689),(1781,1134992876326101017),(1782,1288061930967343126),(1783,8302034746649475285145),(1784,188030850195478),(1785,8634040080387332194393),(1786,139104530170049),(1787,3210102802479558344718),(1788,391848905534742553),(1789,10588994107642506338333),(1790,1581216),(1791,9298167937122211668057),(1792,1053944579668443311),(1793,238046415077390),(1794,207260089499662),(1795,3579082731498452025373),(1796,1116971880478416921),(1797,1414199006430904349),(1798,1089956881932107809),(1799,284755528844466903997535723542),(1800,8928908745346887721017),(1801,36574286205931623916429337),(1802,4021867631414719348770),(1803,1053947873035296801),(1804,7084391982655930638369),(1805,9335169515515353694236),(1806,9298023790046486437952),(1807,309521584070576447957741568032),(1808,2535600816706162261670368614023197),(1809,1108019114163789971),(1810,12617969311018599497743),(1811,127558315458631),(1812,986391134678147211),(1813,11585393033590585540658),(1814,96218407903275),(1815,684613669787197518),(1816,309521584070553915114385768480),(1817,309521584070553915114117136413),(1818,972865490711134344),(1819,34758831188952601950634006),(1820,1116998272919207993),(1821,123158255566881),(1822,702640712008826895),(1823,85771571175457),(1824,1558296054712647739),(1825,1134986279256711183),(1826,3394610782212584636438),(1827,1581233),(1828,1053965470992777249),(1829,981890278393331745),(1830,15975443353523980730400),(1831,8929142928675931889719),(1832,284753715308100463677694885914),(1833,34759827313132582266470429),(1834,1400667868462891030),(1835,10551974502760118951953),(1836,609134810942670958924837101590),(1837,16309297367),(1838,292766964819116057),(1839,15705260122),(1840,12765664862997775466522),(1841,111834013960417611940257874),(1842,16913350780),(1843,1008926176184057889),(1844,1139540462124204225),(1845,15705309280),(1846,8265010643115799937057),(1847,1292583126337929242),(1848,136904366039254),(1849,27506272499037494252404765),(1850,1499303),(1851,1450129),(1852,15839395985),(1853,16980385997),(1854,73148719715562470901407819),(1855,15571108023),(1856,129205166981262),(1857,1139547610761928920),(1858,9335156006915696951504),(1859,1139539913442304161),(1860,136904366014664),(1861,123158187483161),(1862,3357676757270472687630),(1863,65892212823396703455674390),(1864,66499000725603519577538694),(1865,792349332072929274772731658272),(1866,96722736381154319414001696),(1867,1108013066850320593),(1868,1116998272918601785),(1869,819718359335002163),(1870,1288077326546059289),(1871,85767141990433),(1872,133605629771965),(1873,708148856186404542788254531601),(1874,12349530262),(1875,869297544165040273),(1876,1540278906820018231),(1878,292764215570276366),(1879,1932097572630560800),(1880,292764215704494094),(1881,15237447501882203758617),(1882,62871263855890825760309384),(1883,3210102802481504583694),(1884,123158188458017),(1885,5608458770086332391440),(1886,846824134927031085112714854422),(1887,777502515926371432365142917146),(1888,86447494099214436525146126),(1889,12282380438),(1890,1860034480363323414),(1891,9187586561774139834552),(1892,12953460881),(1893,5821665632541562634455208732065824),(1894,9150638961153368858711),(1895,188567989174286),(1896,105563586428961),(1897,1540340479806816278),(1898,1950106471165780018),(1899,76473561196225635710099634),(1900,36574286124867380379582496),(1901,4543794599350173905209930653237384),(1902,1013430877136027860),(1903,299616551934913580619228512281),(1904,8302034753247350628509),(1905,101167352111153),(1907,4422015938530302150540027486273565),(1908,8633778846316418801723),(1909,436899196935864349),(1910,124830519513723337047547933),(1912,128653330079772),(1914,15704752156),(1916,8043627195683594010775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452349 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b5c1ff8abd1bb9 0x5d6166805f0bde 0x212c179814f1add 0x6bc0ba88a11dce) (w 0x1fac41a88a30f9e 0xb641428291016e 0x197418d8339056e 0x11c1668d0300be)) (q (w 0x14d429985230a9e 0x26ac6fc832c816f 0x1f543f988530ed2 0x1bdc264840710ce) (w 0x377435386a5132e 0x13a429a806513a6 0x148c02380b70182 0x2d9c0d241758a66))) (q (q (w 0xaa40ab8ef48553 0x340c72f8411080e 0x89a1adc0c100be 0xd6c1388ef912e2) (w 0x2dc27485330a6a 0x359c18a8523008e 0xd6c30484d686b7 0xb7a1adc535062a)) (q (w 0x38406d82991d86 0x36e30485ef0852 0x2fe46ee88c712c1 0x94406d82751a06) (w 0x2dc060892f142e 0x14d41ad8523008e 0x36e28d865d0a66 0x153406d86531421)))) (q (q (q (w 0x212a06dc6d3129e 0x1fac45088351ca6 0x206468182b702ea 0x152c299865d1b76) (w 0x148c02380b70182 0x36c29a835b00ca 0x228c6b788348533 0x5d43f587cf1142)) (q (w 0x14cc6818e39013e 0x148c02380b70182 0x36c29a835b00ca 0x231c41944018532) (w 0x30429981751bba 0xd6c2918047016e 0x52c3df445b81b6 0x42c68087cf0f8e))) (q (q (w 0x2dc060853308b6 0xd6c0328523008e 0x23da0a5c0db0a6a 0x101c26482fd0e72) (w 0x34043e787c70f7e 0x19406081050216 0x14b442f445b813e 0x19740a5845b02ea)) (q (w 0x11c29184e90a6a 0x14cc06d835b016e 0x219a0bac4010532 0x52c0ba88bf1c22) (w 0x11c05b80db0532 0x1e6c05f800a808f 0x8ac65b826504da 0x1bd447b832d183e))))) (q (q (q (q (w 0x22d445187f505fa 0x19d432e8e3902ee 0x1a9437b86a70dd2 0x30404f806514b6) (w 0xb1c16182bb056e 0x248c459826c816f 0xab40968bf3017e 0x8ac65b82650f36)) (q (w 0x1bd447b832d183e 0x1ba433a865d05fa 0x296c35286f70d4e 0x18e451640db80ca) (w 0x214c096c9810aa2 0x4b43f9414b808e 0x27c023814b01b6 0x2dc16182bb0182))) (q (q (w 0x36e15b85350a66 0x4b6023812d1079 0x260447b802915fd 0x36c3f588a105fa) (w 0xaec05b812d0296 0x296c33a865d056e 0x14cc04f853500ca 0x282c42a40b78182)) (q (w 0xc842f98a310fea 0xcac17c89ab0cb2 0x1aa446b8047016e 0x19452d86a50dee) (w 0x304299809f0a6a 0xf545dc8888816f 0x32fc26684630906 0x20d206dc40717ae)))) (q (q (q (w 0xaec01e832d1dc6 0x212c41982fd056e 0x42c05b80db0fd6 0x1aa44b186a7132e) (w 0x19452d86a50dee 0x304299809f0a6a 0x265c08580da816f 0x296c35489630d4e)) (q (w 0x2fe2096c53500ca 0x11c05b814b975e 0x171c5d787d2816f 0x11c05b81758f96) (w 0x26ec6658830816f 0x34dc299887f110e 0x332c41d4299808e 0x16f444f88b91376))) (q (q (w 0x34dc14882990b8e 0x17cc29a80650a66 0x11c32d803d0cb2 0x2ebc7748bf88533) (w 0xbf442d42c38b8e 0xa64161835b8fce 0xa660238533013e 0x211c2e385bd10a1)) (q (w 0xa66023865b0532 0x44402b85a50e31 0xb9c26683ab022e 0x250c7768ddd132a) (w 0x6cc40086a50dce 0x21fc44384070fce 0xb0e25b8d1680af 0x94401e84d31b1e)))))) (q (q (q (q (q (w 0x1bdc505832d056e 0x1943f381b300ae 0x15e299809f0a6a 0x283c1338c0f0dd5) (w 0x48c5e643ab8232 0x6cc41d81ff0a26 0x104420387f10756 0x19745d7856b1cbe)) (q (w 0x171c01e82f900ca 0x27c29a804700ae 0xa6417c80b70a66 0x171c5d7885080af) (w 0x52c0238057108e 0x30c43fc4057808e 0xeae1fd87f88533 0x2b7426683d71061))) (q (q (w 0x100633a8739132a 0xcac74c82bd1741 0xe045fc84010dfe 0x3b4401e8ccb1cbe) (w 0x2a0c1ff859b0756 0x19642f782f9051a 0x16f42e18d370c12 0x14d403280470cba)) (q (w 0x15c05b8533013e 0x241202bc047141a 0x37d402b40b78922 0xb044444401808e) (w 0x207c3e58ce51ca6 0x1f9c42388871062 0x15c166853500ca 0x2c5c507445b8802)))) (q (q (q (w 0x19cc35386e919a2 0x10cc02b44d58d52 0x146c2e3845a8a37 0x101c60786a88a3f) (w 0x1fc444f875504ce 0x27c28f87d31172 0xb3468180650a66 0x15ac28d853500ae)) (q (w 0x29840e2451f8802 0x147c3e188350fbe 0x15c166853500ca 0x146c2008533013e) (w 0x120c5b68c58838b 0x101c354896308be 0x20f441a87df0ec6 0x280c4ee451f8f86))) (q (q (w 0x14b63b786e9141e 0x166e18d85bd0cb5 0x2a6c0438c030079 0x169604f8ddd0356) (w 0x15c023859b0389 0x21542418b6c838b 0x212c4298cbf17ae 0x1aa44b181c50f8a)) (q (w 0x100403280470b4a 0x15c1668d030a66 0x21420e2c51b0a6a 0xb041ca885517ca) (w 0x101c1c98e73056e 0x214c3f0882b035e 0x14cc04f87c51096 0xb3468180650802))))) (q (q (q (q (w 0x146c22d853500ae 0xa9a1cac1c503f2 0x116e133852d0dae 0xe4c1608ce5117d) (w 0x11c22d87d51c1a 0x1942008533013e 0x14d402b82cd1a06 0xe540e281f90a36)) (q (w 0x22844b68dec88b7 0x14cc22d87eb0f9e 0xb3428d8d030802 0x7140fc853500ae) (w 0x146c681851f072a 0x14cc02b82cd0802 0x15e29a8065008e 0x14cc20880db1cbd))) (q (q (w 0x1a9c4cb853500ca 0x2eba06dc6a912c6 0x397a06dc0db008e 0x11c06d8163175e) (w 0xa5c0cc40db8a66 0x1ec40ed831f0cb2 0xb3442f81b91426 0x53c2fc8163106a)) (q (w 0x71602b80470a66 0x18c0cc8cc71059 0x196414882970672 0x6940d68d37063e) (w 0x197406d81c51d3a 0x14d403280470a66 0x3740cc40db80ae 0xa4414b82af00c6)))) (q (q (q (w 0x6b469b831f0cb2 0x118a0e2c7cf119e 0x258c266839587aa 0x71435386a9132e) (w 0x1f0c3ea8163080e 0x197406d87cb0f9e 0x1942998057008e 0x42c0ba40db8a6a)) (q (w 0x14d4032804701b6 0x36e02b80470736 0x5d602b80470735 0x52e02381b90295) (w 0x58c668852d0dad 0x228a0e2c7cf0faa 0x2f9c0b183d91b9e 0x3972200c2671a7e))) (q (q (w 0x10440b185bd1482 0x52c20088a110ce 0x4b20a5c0470a66 0x216c2fc88870372) (w 0x11c0e2814b10fe 0x19450f817513d2 0x36e29980db0a6a 0xc740ee87310671)) (q (w 0x15c02380db025b 0x15c023853f0c1e 0x16f45e48e8281b7 0x211c2e388511432) (w 0x5d4429414b81b6 0x21540bb8b8717ae 0x210c0dc814b18ae 0x212c3e28065008e))))))) (q (q (q (q (q (q (w 0x14d406d8d010a66 0x36e02b8047025a 0x67c63380810531 0x15c06d81d7008e) (w 0x20b40de87a4825b 0x217c0de87b08297 0x5de6c0883482eb 0x3f432c86130259)) (q (w 0x15c06d8047063e 0x165c11f85da80af 0x184c51c83530a82 0x2ebc32c82f10ad6) (w 0x19745538d37062a 0x36e01e8057008e 0x4b606083ab1da1 0x2a5a02bc31500ad))) (q (q (w 0x7163f8883b0366 0xa663a38bc10fbd 0x36c023805717d1 0x15e31387a2808f) (w 0x15a06dccef10b5 0xa4456d405785aa 0x11841e788e88803 0x1a943a086a912c6)) (q (w 0x176459b85b088b7 0x554289451b8baa 0x2154166886905fa 0x5540d281050fea) (w 0x1c7a28fc7f510aa 0x222445688a309e2 0x2b7403285350a6e 0x21540aa851f107e)))) (q (q (q (w 0x117a28fc03d0fea 0x14b63938179177a 0x29e229fcd350549 0x21322cdc91f078a) (w 0x16963f6886115aa 0x8a420b849f08f5 0x21c6a988428ca3 0x245446782a50ca7)) (q (w 0x21aa333c6af0dba 0xca431a83dd1776 0x199c3a587890a92 0x3a2c71c8869092e) (w 0x1f1c41681090a76 0x6402a81648ccf 0x69406182a519a2 0x1abc34c86dd122a))) (q (q (w 0x17d45a186330f12 0x15241ee891d10d6 0x3a2c24b87ff10b2 0x194a369c1090a76) (w 0x1b7448a82a519a2 0x1b4a329c1090d5e 0x1d2c3c486350b22 0x21a424b86670ca6)) (q (w 0x194e3e38e39105a 0xf2333c373087d 0x187c5e946538ca6 0x1bd61148a4c8da7) (w 0x288238ccb3311b5 0x2e943b9473187ee 0xb4c6b847638b7a 0xb4c3ce47738f52))))) (q (q (q (q (w 0x1dce3b981b9037a 0x1e8e203863b1c81 0xd4a3e0c5f513b9 0x247209bc13706fa) (w 0x58c26647f99872 0x13a42778c909033 0x178c2038a74903b 0x3284448481f8bce)) (q (w 0x15cc2b6889d1166 0x2246245845c9067 0xaa245cc2710569 0x2abc45548e9880e) (w 0x228c65587d6923b 0x1f5a491c897117e 0x231c467492f8372 0x260615b896d95c2))) (q (q (w 0x26563ec8d5f14b5 0x34c407280e11491 0x274e13f862314ba 0xfde29983f70cf1) (w 0x23d225ac0470969 0x171c3f34679824e 0x1c9c38086469407 0x48c5fd46478e5e)) (q (w 0x287e27a870e9433 0x3662520c109119d 0x9d46984a4d858e 0xe601c808e94bb) (w 0x252a047c30d0ef1 0x69c043824d0402 0x372c7354a61829e 0x2c7453086a50e82)))) (q (q (q (w 0x2986322808f01b2 0x7a24fcc49713f1 0x29860d6808f14c2 0x298418682d91321) (w 0x1aa452388aa94c3 0x26cc4c587550502 0x1fb441b87d1115a 0x206c2e38db28503)) (q (w 0xe044fc87d30f7e 0x9240fc83929037 0x1f444d982810212 0xa440ae881b106e) (w 0x6b42c882cd05b2 0xadc53081df1d4e 0x130c5c18a370662 0xc344c842818c8a))) (q (q (w 0x2344e842818502 0x2dd2198c1a9034a 0x28fa40dc4e9175e 0xb04555498b83b6) (w 0x2c723aac1090eaa 0x28846f449f982de 0x22fa51fc53318d2 0x157a523c9c90916)) (q (w 0x34bc41e4a6195ea 0x29de472882494eb 0x23f2140c25d0501 0x2ffa53fc0310056) (w 0x29fc00588d101ba 0x29de53b8a9b904a 0x27c447e85830cbd 0x209454d8a7700ce)))))) (q (q (q (q (q (w 0xb041524a778822 0x2cac11f83ba954f 0x18fa1ddc5bf0b36 0x197410f8c09151a) (w 0x382c4a48b149557 0x7844ab88aa957b 0x221c1e980910f72 0x24d458a8d090faa)) (q (w 0xb9c41e86ef0cea 0x92c126821903fe 0x55418281ad104a 0x255e42988c10fe6) (w 0x1a94443873517b9 0xc14412832d0dee 0x219a561c25102aa 0x255c5618adb84ba))) (q (q (w 0x1fcc46081ad104a 0xcb456d495790a6 0x6b4561c82504a2 0x2b6e46087f3060a) (w 0x14c03c85a30d91 0x1e60c4864f045e 0x27432f85831a49 0x140445581e50a66)) (q (w 0x1fcc46088251952 0x1a043b045a3805a 0x14c1dc807b0b76 0x6243278079045e) (w 0x221c20885c70b46 0x2b6c12487910d3e 0xb9c10c86a50dee 0xc140aa86a70dd2)))) (q (q (q (w 0x6b40438b151182 0x272029c8250fe6 0x96410d80a1009a 0x1b3411588870b8e) (w 0x8ac10786b30d8a 0x14c433832d0656 0x86456d8249005a 0x1a9437486f705ce)) (q (w 0x255c0438b150d4e 0x2094459880b02aa 0x214c3f98305035a 0x284c44340539182) (w 0x27ac43340798212 0x1ee412825104ba 0x2b7444a89c91305 0x1bbc33a82cd107a))) (q (q (w 0x774029421b85ce 0xbe412e833a84b3 0xb8441282590436 0x166c45f421b8c8a) (w 0x134c41e8e4f057a 0x1bdc2d1c32b056e 0xbfc12882e70dce 0x86c433868193d6)) (q (w 0x1a04412421b904a 0x76439a87b88d03 0x19d403d8a3700a6 0x191417082e70dde) (w 0x1ee443868110ce 0x123445088131129 0x7543ea83b30e7e 0xb3441e88870676))))) (q (q (q (q (w 0x209426c8dd70f72 0xbe418287f304ba 0x2094340886700f6 0x22fa03dc21b1156) (w 0x2b4c20843b399fe 0x1a066c485468c8b 0x39a22d1c5a31049 0x1ace2de8ad3070a)) (q (w 0x2b0c2d188670822 0x230417386e70dee 0xe1461c45a380f6 0xbe432284110d8b) (w 0x1bfc75788aa8c8b 0x20f4727832f07ea 0xa2c1a684e91996 0x312461c8baf1006))) (q (q (w 0x9441ee85cf0822 0x1b26412825d10ce 0x3124508861315c5 0x184e36484110b7a) (w 0x191412e88671356 0xb8441285a305f2 0x20f203dc07b1182 0xadc4128e4f1996)) (q (w 0xb5430e82ae8b47 0x1b266a588528c8b 0x58c3f9831310a5 0x214c20880b302ae) (w 0x1b360a7882502c6 0x255e412828717fd 0x6a437f83d31729 0x122c15e845b0656)))) (q (q (q (w 0x219c41e88bf0232 0xc7c18c84d30eca 0x1fcc17c8825051a 0x19744ab885302aa) (w 0x14dc44a8411029e 0x221c29988ab020e 0x219a4abc6cd1142 0xadc19b84d314ea)) (q (w 0x15243a288d70c6a 0xf742c888bf0916 0x20942ec85d5123e 0x314c28b8c98923f) (w 0x3a5c2ed49838b2e 0x16a466c800b1306 0x197441282210f16 0xcdc43349838a6e))) (q (q (w 0x19cc15282b71c9e 0x20f408c8bc10d52 0x92448081f903fe 0x1fcc48f85bf1306) (w 0x255c649885302aa 0x10444558895020e 0x1b3445085330a6e 0x23d248fc14f104a)) (q (w 0x1f5441e8957859e 0x2094082810b0232 0x221c44a8a131307 0x8e44794a758a6e) (w 0x26c42a38215076e 0x2a42a48d55124e 0x260c34287410156 0x1aac352809107ce)))))))) (q (q (q (q (q (q (q (w 0x29d444388ab112a 0x1b3445085330a6e 0x9743dc8867037a 0x22cc43b880b04be) (w 0x85648f8251104a 0x345a366c3130165 0x122c45f88f385b6 0x247e29d848318ca)) (q (w 0x259c53ac3cf155d 0x221c10a8983123e 0x2ebc460491f820e 0x228438f84e909de) (w 0x41c48f88950a6e 0x221c2088107842a 0x87c10d8852923f 0x96210dc8250432))) (q (q (w 0x219c19b833d061a 0xe4c13282b70b46 0x7fc2df883d054e 0x86c124851b03f2) (w 0x8540d286a90ce6 0x209420880471182 0x22ac29a88951306 0x30341d54215923e)) (q (w 0x1ee4582865504b3 0x6e40de87f30faa 0x6b451b88670366 0x104448f88ab042a) (w 0x32e454083b2842b 0x214c4f68c6f1536 0xbe418482ff0fe6 0x260c4d88927056e)))) (q (q (q (w 0x230444388950122 0x6f412880470a6a 0x97c3dc825d10ce 0x22aa10ac215104a) (w 0x10444438215020e 0x8564c1891c820f 0x346a1d9c1070cbd 0x186452345a3810e)) (q (w 0x3a545708852923b 0xaf408384af104a 0x22540838930923f 0x22fc30e81fc912b) (w 0x209415c82c5107a 0x7f60838a77056e 0x2b4a30ecbef117d 0x97c6eb46c58d8a))) (q (q (w 0xc7c3094983904a 0x1b12309c107095e 0x1adc35c4a4785f2 0xdac1e783af086a) (w 0x118422f85491ab6 0x1aa435289630e82 0x41c25788b310ee 0x1e2c2ea46b99392)) (q (w 0x214c0b188a10bf6 0x9341258a010afa 0x1ae456e81a9010e 0x272445f883d0232) (w 0x209430c8627123a 0x10442ce8107095e 0xf3c55846b98766 0x272441e82150f17))))) (q (q (q (q (w 0x41c2578627123a 0x221c35c814f0a76 0xddc66d42158766 0x151c21c83b70472) (w 0x1a1454880a90156 0x69c35287410d56 0x214c4f681fc8473 0x2e7c5cd8d7d0fe6)) (q (w 0x13a429e8baf1182 0xcbc45988771016 0xbe4128825d10ce 0xfac08384af1586) (w 0x854412825f0f72 0xb1430e883c83fb 0x974433832f0572 0x94408384af104a))) (q (q (w 0x18b432442b9842a 0xb1645988771786 0x16f432b8c6f1355 0x385416288c10c26) (w 0xfa40fe85450572 0xcbc17c823907d6 0x1e4437b87411586 0x202c0d386a70d4a)) (q (w 0x41c25788b310ee 0x974433859d04a2 0x854412825f0f72 0x8e6048888683fb) (w 0x854412825f0f72 0x446c541fd83fa 0x2ac2a4854706ee 0x1bfc4938685126a)))) (q (q (q (w 0x23045cd82ff0dfa 0x202c0aa87f30c26 0x41c25788b310ee 0x219c4c181fd04a2) (w 0x97c3dc809104ba 0x1b244438215104a 0x4641281fd029e 0x24d427c89df0a91)) (q (w 0x2e6c17f86ff12a6 0x46008841083fb 0x32d210ac091156d 0xaf469f42b98402) (w 0x9740a7826510ce 0x12bc64980b305e2 0xb16412821f020e 0x41c257814f15b9))) (q (q (w 0x247c37b86a50e22 0xc5418688c110ce 0x2e2445f883d058a 0x2094083821f1526) (w 0x7e468342c5912a 0xddc2d1824e86ef 0x1bdc0bc86a5112a 0x2a4c45f82bd0656)) (q (w 0x219c17c84af107a 0x2d521bbc825020e 0x1ee21d9ce7b1792 0x1fcc0488c7103b6) (w 0x58c0aa88a1110e 0x1bdc35288951a36 0x2a4c45f82bd0656 0xbe441e80111156)))))) (q (q (q (q (q (w 0x86403d814f10ce 0x214c08384af06ee 0xdde0838b89058a 0x14c51b45a38632) (w 0xddc12e85a30636 0x16c21bbc2c5104a 0x346a2d1c5d50af2 0x393c19586f70d4a)) (q (w 0x21c41e85a30b7e 0x12bc124824b03fe 0x23041828895020e 0xcec43387f310a6) (w 0xddc16286c500a6 0x24ac49d45a3904a 0x56445089211442 0x14c2d1821b029e))) (q (q (w 0x41c25786c51182 0xb1442980111156 0x1ea10dc7f306ee 0x41c257821902aa) (w 0x155c742407b90a6 0x2ebc73d8bc91892 0xddc162810700a6 0x132a029c0111156)) (q (w 0x221c45081591cfa 0x15842748a210b9e 0x22ac083893b0aba 0x99461245578022) (w 0xb7c08682a3026a 0x16441b68a830faa 0x155c2418d110c6a 0x2a4c41e88bf057a)))) (q (q (q (w 0x5e442988951712 0x1a5446b86f71286 0x12bc128832d0df6 0x1ec12e88671356) (w 0xecc3f9821b06ee 0x41c00888ab00a6 0x3032029c2c5104a 0x33ea03dc92b1276)) (q (w 0x15741a8844d07f6 0x41c03d8acf0abe 0x14c1bb80111156 0x29cc07582a280f7) (w 0x12440bc8695026a 0x22fc37b86fb021a 0x2e6c41e82df1c72 0x219c5c48a9305fe))) (q (q (w 0x230403d825104ba 0x225425788250766 0x1f541bb82c510a6 0x22ac083805305a6) (w 0x8e44e6407b8022 0x115c2578b891526 0x1ee408382d3112a 0x1ec0ee886703b6)) (q (w 0x3ae00888ab00a6 0x20f419588c700f1 0x2a4c45f8b89058e 0x94436288c105fe) (w 0x7743dc886701d6 0xb4c3ea807b03b6 0xb14429837700a6 0x444558107095e))))) (q (q (q (q (w 0x78c6f740118822 0x1e66048cca80a7 0x32da03dc21f04e2 0xb3c4d2865f08ea) (w 0x25c431385b50b9a 0x1ac66581ff0492 0x3b3a075c00b134e 0x41e42f8ebd02c6)) (q (w 0x3ac004825f0139 0x3ae0ff89a70492 0x218475c88ed1ab5 0x139427384e90a66) (w 0x2f3416885ad10d2 0x21740828ccb0c4e 0x37407081ff0c52 0x3ac110800b023e))) (q (q (w 0x21a210dc2cd12e2 0xb3442e849105a2 0x8e44cd81068473 0x1ec42186270436) (w 0x7fc31481051996 0x2c08f87c701c2 0xb344b880eb0442 0x9044674107810e)) (q (w 0x1cbc5b186af09d2 0x124442f8ebd02c6 0x8e6008885d0f8e 0x216c048825f0f51) (w 0x21a46f082390436 0x934168829112ba 0x37408f80d5020e 0x884314800b01c2)))) (q (q (q (w 0x210c0ff862701d6 0x25c408282cd00f6 0x6dc0d440d59996 0x118412f83d90f52) (w 0x1e243bf86af0e4e 0x216c43484910c6a 0x1f1c42e859105a2 0xcc0918b390b1a)) (q (w 0x41415b80d51866 0x189c16689711996 0x381431740d583fe 0x21ac04881b70bea) (w 0xb3412f8c490f52 0x216c2c685910216 0x2c1438c330066 0x7fc313828b167a))) (q (q (w 0xb3442e801101aa 0x41e13980d481d7 0x41c59e8cb701d5 0x3ae09881ff0c4e) (w 0x7fc0758ca310d1 0x2ae443440eb859a 0x7fc07584830922 0x2052075c2cd10ba)) (q (w 0x284a083c2cd020e 0x1ddc0ca86af035a 0x17d44f185e30fc6 0x1ea4434886b0aca) (w 0x2f340438cbb00c2 0x97c6518c4910b6 0xa240828221134e 0xa2c59e800b050e))))))) (q (q (q (q (q (q (w 0x99442181ff020e 0x1f1c50c801101aa 0xb3440a807b01d6 0xa1426940eb8c4e) (w 0x205406a80eb020f 0x9d406a40eb859a 0x1ac2e685b28437 0x1cf429482730016)) (q (w 0x33a2035c9a701aa 0x21a443581a90bea 0x328c62487a9036e 0x234409380990f8e) (w 0xa1459e8cc5020a 0x7fc313828b050e 0x86c00880d504ca 0x1ac2b28087059a))) (q (q (w 0x4ac59e406b934e 0x189c035822104e6 0x3ac08380d503fe 0xb3440a80d50436) (w 0x3561668bf900d7 0x2e02075c2751995 0x23340d2410787fe 0x86e0ee87be8257)) (q (w 0x18da11cc25d1705 0x42139c569064e 0x13bc54442c58da6 0x13ac276897c85bf) (w 0xece0e087d086ef 0x3b5a09bc1371189 0xbbc19b86f50522 0xc44465831116b6)))) (q (q (q (w 0x104625087a485df 0x11363dd80911111 0x286a177c25d05dd 0x23a472f44a1942e) (w 0x7a432a8d9d0022 0x12840d6805f1a06 0x53c50d84e9031a 0xb5c19d89cb0522)) (q (w 0xcdc1668c09043e 0xf418882ef04ba 0x1f3c24888a2831b 0x7a62308463080e) (w 0xbbe3e8810d1915 0x16442a286351159 0x7e42c588d70e82 0xe4c1aa86a90d4a))) (q (q (w 0xc466d78ab115ba 0x14340238c4516a9 0x12be59380108943 0x2cb2273c4d50349) (w 0x339c0d5455787f6 0x158608c81631b22 0x11f623e865d08f1 0x1fd22d1cb8519f1)) (q (w 0x2b4400845b182aa 0x16d656080108b67 0x13dc32782370e29 0xcb410783151186) (w 0x1a943c886f70bfe 0x69c45182f90d4e 0x97c0438ccd1926 0x22d44348c8f042e))))) (q (q (q (q (w 0x1fd410f80a1101a 0xc346494217829e 0x1fd210bc21704b6 0x1cfc18488ad03ae) (w 0x50c37b8483065a 0x69c3eb86a50292 0x21a446181bd1d62 0x302414480d91892)) (q (w 0x2224138883f0516 0x324c1288265043e 0x26c01187bb14fe 0x21c17580e30016) (w 0x38e6a58067029e 0xbae43481bd0ecd 0x352c04d894b042d 0x94412e82ea842f))) (q (q (w 0x85c3dd8a35160e 0xbc417c814f010e 0x38e6a5821f01c6 0x39422a42178702) (w 0xbae07d8711151a 0x12941fb8097053d 0x3b440d683f78a6a 0x142a2ffc9070182)) (q (w 0x30476881ad0a66 0x314c52783aa8a17 0x97c57985d9160a 0x205430f8569087a) (w 0x3b442ff83fb17f2 0x17fe48385d98182 0x29e4416833310d1 0x21ac40a825f01aa)))) (q (q (q (w 0x28fc42f83fb096a 0x241c0608ed1035a 0x17fe2ff80110fc6 0x812309ce9f10b5) (w 0x97c0388225187a 0x1ad426086d30efa 0x19742b485bf160a 0x8161a6836706a2)) (q (w 0x8141d58a4f06a5 0x97c17b843d0ad2 0x184c2e3803d0fe2 0x28fc0d983fb0cba) (w 0x3b44060890707ee 0xf2473c4205835a 0x81414f818f1506 0x3b4448383fb0182))) (q (q (w 0x2fe43458814831f 0x241c0c785d8840b 0x240c2dc8dfa831f 0x1ac4218b0f105a) (w 0x8a442e82050ad2 0x21ac299885f09ee 0x21a21fbcbf9008e 0x8a442e848b1546)) (q (w 0x38945e045d98ad2 0x1d2c3a086af0e4e 0x2ebc70e461d8232 0x216c30e854509d2) (w 0x218442e882d0bb2 0x17665fc806b0452 0xfde3f1818f07ee 0x16ba2ecc18f0bb1)))))) (q (q (q (q (q (w 0x210c2b48af118a6 0x14cc42f8229040a 0x17645fc804710d6 0x1f8c1fb834d06a2) (w 0x7fc2ba87b687ef 0x1d1c0e28735010e 0x2d720e2c7f102ae 0x29c41968235041e)) (q (w 0x1e4437b81890c9e 0x71435386a50d3e 0x1fc44d78c4302ae 0x168211ac5c71012) (w 0x23d22d0c9970f22 0xadc41885af820a 0x1a9c5388a97034a 0x13dc0ab85a10df2))) (q (q (w 0x8d425187e7110a 0x399472f803d1a3e 0xfdc114818f074e 0x363a1d3c0470a66) (w 0x29c40d282b70b5e 0x55c2d086f90d4e 0x128c3f3888509ee 0x1a722d0c03d1cca)) (q (w 0x1fc40e283470d4a 0x8d4458880910ea 0x180c1c085a10b8e 0x347c01e8c4106a6) (w 0x63c1d38e651cbe 0x11c29983f70452 0xd442e68b0e838b 0x80455082110852)))) (q (q (q (w 0x8a432e8007185a 0x173412542118ad2 0xd4411089f5161e 0xa2c13d877d0016) (w 0x8d6114865d0ad2 0x2bc41a7828b0ef9 0x8a432e8569046a 0x305c2e58d32868f)) (q (w 0x34c400489fb047e 0x8442cf834715a2 0x14cc114865d007a 0x8a42f843478ad2) (w 0xd1c0e243a78ad2 0x167e1d987c6868f 0x32022d0c25b16b1 0x1974517406f80de))) (q (q (w 0x17662ff88428b5f 0x2bda2ffc15d0079 0x345a31bc5510522 0x33ea31bc6370aa2) (w 0xa3c146819f078e 0xe1c0128146851f 0x1e72012cc7501fa 0x37da1e3c1bd0372)) (q (w 0x394381465587aa 0x33ec14a8455085e 0x14cc217c3510206 0x28e42aa85510a9a) (w 0x195473046578a6a 0x1e7c31d81190122 0x101c0b189250fbe 0x46413389e28d3b))))) (q (q (q (q (w 0x1a7441f87f5089a 0x19431b80110cae 0x2d841a3469d8a6a 0x41c3e946b58aaa) (w 0xa3c305802508aa 0xe043db80910206 0x18dc2aa85510a9a 0x171c51c853500ca)) (q (w 0x15542a6828e820f 0x15a42e58af08d73 0x1a7435a81070b97 0xd3c29a8533007a) (w 0x9464641079472 0x14cc01e86b91252 0xf234ec5550aa2 0x1a76083869d0d6a))) (q (q (w 0x1f2c17c80ff19f5 0x249470989bb0fce 0x1a7400881f3080e 0x58c08388891062) (w 0x18dc2aa854d008e 0x28e41a8853500ca 0x99c4f187ea820f 0x2442e58011085e)) (q (w 0x1ec441a8d751cbe 0x14d4299810710fe 0xd3c2aa85510a9a 0x159460741079472) (w 0x1aa420382670ac2 0x46404881ab0022 0x39944528d5f0b96 0x41c420888b0f7a)))) (q (q (q (w 0x14d403280470a66 0x2822083ca39069e 0x27c3f08de70362 0x171c42885cb085e) (w 0x215c423884b0f4e 0x1942aa85510a9a 0xd3c29980470a6a 0xe54730469d9472)) (q (w 0x1a9c354899712c6 0x4b428981051bba 0x153406a82ff085e 0xb341a885550aa2) (w 0x101c34e8163020e 0x28e429a80650022 0x852096c03d0a66 0x2fe407581bd056e))) (q (q (w 0x172c2e382cd0f6e 0xd3c29a8533025a 0xf434e81071472 0x1a1c7168ad4825b) (w 0x7fc2e5842f0fd6 0x217c0ba809105fe 0xf409687b11cbe 0x15542a8854d0a6a)) (q (w 0xb3451c834f0a66 0x1f9a096c69d020e 0x442038925085e 0x1942aa85510a9a) (w 0x21fc31b88890a6a 0x28e434e8533025a 0x1e6c07382ae825b 0x9d414780250bde))))))))) (q (q (q (q (q (q (q (q (w 0x197409683470c16 0x15542a8854d0a6a 0x1a7408382cd1472 0x4041678d82804b) (w 0x101c5c087d91432 0x2442e5803d0022 0x222c3de8e65114a 0x1a7408380251186)) (q (w 0x154402385330cba 0x14d403286370aaa 0xad2012ca39069e 0x39e32e8145179e) (w 0x101c2178b650f3d 0x172c3d480111842 0x1edc1fa8a3916c2 0x1ef43d885c7007a))) (q (q (w 0x11c29987bb0f5a 0x18dc2aa85510a9a 0x263a083c53500be 0x1c4458385cf00de) (w 0x15442a6853305d6 0x94037ca39043e 0x131c29f8a1e825b 0xd5c4cb86730dee)) (q (w 0x1a9c35486a507aa 0x6f415e8bc11d6e 0x2d8408c843110ca 0x20ec45888751472) (w 0x17c2aa812d1cca 0x171c29a81070122 0x19aa10ac047007a 0x26c45a8825304aa)))) (q (q (q (w 0x46443281bd057a 0x20ec40488b116c2 0x1bc29a805f05c2 0x155410a84070812) (w 0x41c048805f004a 0x41e01e85c70a6a 0xf4083806f1175 0x41e01286370b8e)) (q (w 0xf210ac5331cbd 0x41c10a82af80de 0xabc0124107804a 0xa3c13c8d6c842b) (w 0x7140be8d8d0c16 0x15542a6803d16c2 0x94083856b1472 0xad629a85f0851f))) (q (q (w 0x7e401e86910499 0x4644448e9912aa 0x32f429a805f1062 0x440f98e130f96) (w 0x3a5c2c885d1056a 0x94023865d051e 0x14cc43f853500be 0x41c41886371112)) (q (w 0x33ea083c03d025a 0x15542a680ff1b1a 0x5f451c83ef004a 0x2dec6598a30825b) (w 0x9fc46a872f0f12 0xb1c6cc828f8022 0x101c5b242b58216 0xd1c3f3801103e6))))) (q (q (q (q (w 0x14cc43f80471116 0x4b442d853510fa 0x222442d82b50f96 0x14cc445887f10fa) (w 0x9431b8535008e 0x1e32096c107059a 0x11343fa8ca702ae 0x2d9410a87f085d7)) (q (w 0xb3476882eb0bea 0x101c31b8533020e 0x195c09680110b8e 0x171c10a88bc85d7) (w 0xbae096804705d6 0x2c4a58b311479 0x3fc0738123023e 0x15442a683f51472))) (q (q (w 0x9fc16683470aaa 0x397a073c107004a 0x14cc01282eb055e 0x85444940e781ce) (w 0x14d409680e70b8e 0x1f4a073c10701aa 0x39c01285c700de 0x197445c406f825a)) (q (w 0x85608381ff004a 0xad445d82170195 0x32dc2e3806f1902 0x41c06a8025042a) (w 0x39c29985350c6e 0x1a2c45e406f825a 0x12445ef85c70022 0x9403788c30fb2)))) (q (q (q (w 0x18dc08380d5078e 0x4b404880e7008e 0x32e3528cc280df 0x4142e38a131126) (w 0x225c3e682c7042a 0xf1c012803d00de 0x18dc083812d01aa 0x1e72037c0e70a6a)) (q (w 0x1ebc3dd87bd056a 0x940378535008e 0x39c31b810701aa 0x30cc51a800a804b) (w 0x7fc10a8069049a 0x42c4d8803d04a2 0x1ec43e782c70122 0xf1c012888d1146))) (q (q (w 0x14d429980e701aa 0xfec09681070c6e 0x83c1338984804b 0xf641e98a7a80df) (w 0x1234073c45b0352 0x1b64509412d8216 0x33845b4421587ce 0x264c17442af83e6)) (q (w 0x7cc6e38b68856b 0xd5e210801085d7 0x421cac6230021 0x9d400843ef8c42) (w 0x9e613c801084eb 0x4213dc27b0021 0x182400843f58c0a 0x10862f580108813)))))) (q (q (q (q (q (w 0x42217c5ef0021 0x17742b5453f8ad2 0x10b62ee842c8a9b 0x4220bc4170021) (w 0x107c008441b8836 0x10ae2ee842a883f 0x42213c4270021 0x187c0084425884a)) (q (w 0x9fe13f80108aa3 0x422aacaa10021 0x14bc00845698d76 0x15ae57f80108a5f) (w 0x422e5cad90021 0xac400845cf8c06 0x174639980108563 0x422f5ca4f0021))) (q (q (w 0x130400845ef961a 0x11de2ee84768983 0x28522f8c5dd15f1 0x17741c146038bba) (w 0x18163be80108707 0x4224ec49d0021 0x2c0c008403f807e 0x12ae25580108c13)) (q (w 0x421bec37d0021 0x1774610460b96fa 0x188657880108c3f 0x42311ccaf0021) (w 0x22c0084487890e 0x98e13180108117 0x4231bc7850021 0x34c400843218642)))) (q (q (q (w 0x19ae60080108caf 0x42343cd950021 0x1774413469d9b42 0x1ae671180108d6b) (w 0x4204bc0970021 0x137c00846718ce2 0x1b6036801089bf 0x4235dc8cb0021)) (q (w 0x17740f946c991be 0x1b4e2ee8ae483e7 0x4236ccc130021 0x135c008468b8d16) (w 0x1c0e750801089af 0x42399ca490021 0xe6c008473d9bea 0x1d1e2ee8ebe8737))) (q (q (w 0x42114c2290021 0x297400846f58dea 0x1df62ee88328ecf 0x423c2c5dd1245) (w 0x292c00842238446 0x194632880108f5f 0x14aa3dcc9d30021 0x3ac008452b8bba)) (q (w 0x1f5672d801081d7 0x42139c2730021 0x17741774137826e 0x1fce5f5801085df) (w 0x4230bc6170021 0x63c0084205840a 0xfde1fb8010831f 0x420e2c1c50021))))) (q (q (q (q (w 0x8d400842118422 0xe9e1d38010846b 0x421a3c3470021 0x1774157401195ae) (w 0xbae2ee82ea855f 0xa7a2eecd6b0f51 0x41c2b1429f8e62 0xa4463041078aba)) (q (w 0x9743b247318cba 0xaf4719480b99ca 0x363c0f98630904b 0x5e4668482790b6) (w 0x228a419cc070dee 0x67241ec89b0916 0x25dc5ec40f981f2 0x35c0bd819a90a7))) (q (q (w 0x5ee0f185a281af 0x296a42ec1b50fe1 0x16e432542ab8556 0x21de25a87a490cf) (w 0x17d437885070c95 0xc7426c88108a0f 0x20b43d287df110f 0x70e0e781cd0386)) (q (w 0x148c0e6c1af0fbd 0x70e3e181c3106e 0x6d40d88877106d 0x2d2243bc1c3039f) (w 0x148c350882d063a 0x6b40e188770fbe 0x1a84443882c8387 0x73c3ef4877896a)))) (q (q (q (w 0x7343e141cf90ee 0x28a432c41cd839e 0x20b40238b47063a 0x7340dd81b9106e) (w 0x70c0d681cf0f86 0x2a0c09f8c1c839b 0x20dc0838339008e 0x6dc0df831d0f86)) (q (w 0x1e940e181ad0296 0x6c43ef413f839a 0x4fe0e687a5027e 0x1e940e1c2d714f9) (w 0x1f7c0d787c30362 0x7340d9882c839b 0x1a8441641cd8fbe 0x53243bc319039f))) (q (q (w 0x1a82443c1ad003e 0x221a446c82d1852 0x2232443c1cd01fa 0x221e44381cd05ae) (w 0x732446cc290399 0xcd243bc88d10ee 0x1a84416813b097e 0x221c43b81ad111a)) (q (w 0x7c16b81468277 0x4ec44686a1105a 0x3f40e6413b835a 0x6b42bd413b8276) (w 0x52c25fc2d7039a 0x73a09dc13b0297 0x12dc30b41cf897e 0x15ee0728c2a897f))))))) (q (q (q (q (q (q (w 0x1a860a5825f1021 0x2f1c21784070ca9 0x2c41580e102c6 0x1fc0c880870056) (w 0x2ec08282850522 0x12461f8c75017a 0x7c2b184e9181a 0x19740e681ad01fa)) (q (w 0x14cc41a80251062 0x4ec0e7853500be 0x20b205dc6a10296 0x1f0c0dc81b719ba) (w 0x19c205dc1cd0176 0x10f460640bd85ee 0x7c2b1813b807a 0x2a920a5c02503b6))) (q (q (w 0x52c00f819183b6 0x73605d82c88297 0x21020e7c14b0f49 0x345c30682b715c2) (w 0x291c42042c98176 0x38e40e682510656 0x20b405d82c912c2 0x25ec5498e388593)) (q (w 0x311c41682c91056 0x20ec00f80bb1dc2 0x2f7a164c2d30b8e 0x143c5b98835195a) (w 0x284c35286f70592 0x1f0c498805f1a06 0x1e9400f80bb05a6 0xb26418814b0822)))) (q (q (q (w 0x2dcc50886f316bd 0x9400f84e9181a 0x183616480471082 0x1f0c05b8b71107d) (w 0x41c0ee81d7105a 0x7c05d878f0c1a 0x17c012865d0296 0x20aa306c2c90a6a)) (q (w 0x1cd4484814f1a96 0x14cc41a860d0d4a 0x52c3d284110592 0x20c42e3883b1022) (w 0x143c04b42c98176 0xb2400f86c88c1b 0x1a860a584108ce3 0x21de41580bb1212))) (q (q (w 0x13840a78735039d 0x143c05d805f06ae 0x340a0e7c2c90a66 0x115c35081a905a6) (w 0x21dc41a8533039e 0x31d20e7c8310176 0x28fc0a582110eba 0x171c41d881105a6)) (q (w 0x75c41882c9003e 0x2e6c0e682b704a2 0x73c35286f715c2 0x20ac33880bb105a) (w 0x183400f8ee0839b 0x20ea0e7c2c90a6a 0x2e042e383ff0b96 0x73c02f846f0f86))))) (q (q (q (q (w 0x7340a587a50822 0x20c4338883f0592 0x73e291839a839b 0x7360e688410592) (w 0x165c345853f1649 0x24ec418865d1742 0x73400f8107181a 0x20ea083c14b0592)) (q (w 0x171c35288111986 0x2e1405d8d031426 0x1e940e68e391062 0x75c0ee882d0296) (w 0xb242da814b820e 0x8442a986c88423 0x41e164814b020e 0x3bd20a5c30f0d75))) (q (q (w 0x2e8a108ce5f09e2 0x212452a452391ba 0x17c3f0884b109a 0x18d41c045b58536) (w 0xbf41b4460d8f12 0x219442881590ed2 0x3a4a0acc89f0fe2 0x2c44318467192f2)) (q (w 0x3a64444885b0d17 0x1a2e15e868a8d43 0xa823b4c25d0d89 0x242a408c2a31a52) (w 0x312c6e648499a0a 0xc7c2f485bd10ef 0xb5c1c545e99216 0x3cc0ca80dd0717)))) (q (q (q (w 0xc745338ced0106 0x240d685270bd2 0xd4c0248eb48a4f 0x1b62443c26107e6) (w 0x6343f0888d8f46 0x234409080e10fd2 0x33943fa8009000e 0x1fa407b838a8fd3)) (q (w 0x221c22785110fd6 0x1fa600484e9010a 0x170e13085c31041 0x5040c6888d0b69) (w 0x22b41c588d10242 0x111422785111136 0x1fa444381b501ee 0x21400384e91b5e))) (q (q (w 0x240d68dab0b86 0x241c166813f19ca 0x2b1c6d740858a4e 0x6b44838dab04c2) (w 0xc74736803c81ef 0x9e436c413f81ee 0xe2e2f480f684f3 0x3dc1c5846f027d)) (q (w 0x2e344b281a681ef 0x302c33787210126 0x44408b870f12fa 0xd4c57e8840827f) (w 0xf7409f843109f2 0x356c5598549075e 0x2ec41787fb1072 0xc9c131805f0986)))))) (q (q (q (q (q (w 0x148c1a9413f8a7e 0xc9c2a885bd0bde 0xffc2aa438b8a7e 0x4fc3a0872708ba) (w 0x9cc364883f12ea 0x98c02f85510a7e 0x2eba09fc82b0a76 0x9b470542738a1a)) (q (w 0x95437482731082 0x1cd456a86a704a6 0x78c3d28411105a 0x2ec41c8a3f053e) (w 0x98c02f81111a06 0x41c3ef81550a66 0x4fe09f88371056 0x165c1a9841b0aa9))) (q (q (w 0x154429f85d1064e 0x2eca09fc13f06aa 0x20e469086f30eae 0x252a131c83f105e) (w 0x97c2cd426d8572 0xbcc144819884e7 0x148e2fa8a6a853f 0x151a175c2eb1111)) (q (w 0x22bc3de8c6d038e 0x230c6e78856838f 0x2f62293c8410fb2 0x250c4b187411752) (w 0x214c14e45c38e6e 0x170c26383cd07aa 0x31b214ec4ef080e 0x15321e6c3dd1aae)))) (q (q (q (w 0x80447e44c79556 0x1ba41718c068b87 0x2d122f4c2a70dae 0x118c6c8811b0226) (w 0xe5c1ea872d0ee2 0xba472886ef0dd6 0x1532089c267080e 0x46e0058bcd0442)) (q (w 0xe5e735848b0701 0x12ee25d859b06a5 0x1a422cdcebb0f65 0x924126821f0a9a) (w 0x1a4636a85488bdf 0x26d453c83fd0975 0x24d42a282ee87fb 0x2dd445642ef8e5a))) (q (q (w 0x310c27b8a028dab 0x171c25147379cca 0x39c44d647e9935e 0x1522410c6191d12) (w 0x288c435485387ce 0x24dc1d848879352 0x2256187833a911b 0x228622f89690c69)) (q (w 0x65e0d681971da1 0x22ae46781631cdd 0x65e0338061032d 0x230a459c9890079) (w 0x26a442148bf9bfe 0x79c01e4887910e 0x230615d895883cf 0x58c50789470999))))) (q (q (q (q (w 0x22944558856918b 0x20d4455882a9197 0x18d42fa88be919b 0xe7430148d58c62) (w 0xa14305460386a2 0xd346068ace91bb 0x43455348df86a2 0x23b62f9842e91d3)) (q (w 0xbca48ec9791611 0x247e58482650626 0xebc09a86670271 0x182438181988ccf) (w 0x2c82304c169084e 0x21b2381c343068a 0x24c40c649218b8e 0x216423787c89247))) (q (q (w 0xf6a494c1c10376 0x2441f38e57133e 0x374249bc341067e 0x1f2449b87ab0632) (w 0x324a49dc86d08de 0x14dc6f849478626 0x58c37b88710e4e 0x25860848e5d1a16)) (q (w 0xbe417f86c510f5 0x97c4a3884512c2 0x248443a89370f56 0x24de49d885910da) (w 0x13a428c8a9f10e1 0x16f42f9865b0fe6 0xd0c1a283411892 0xf9c38d83da8fe7)))) (q (q (q (w 0xcb43d586f70122 0xd0419f825104be 0x21c429b886e92c3 0xd0419f8e8d1d6e) (w 0x5a40cc49658686 0x58c16f49698a2e 0x3cc4b4887085bf 0x74c21e800b05be)) (q (w 0x1eac10c82210402 0x21c0488901049a 0xd0417f896112ca 0x24ec42c892910da) (w 0x1fcc43d89370f92 0x21c216fc92110ea 0x5bc3d58ae709de 0x324c059825f029e))) (q (q (w 0x1fcc43d82df108a 0x2ce436892110ea 0x8a418988c51089 0xd0c1a084c30a72) (w 0xb7e43980b305f2 0x97c1d8876510f1 0x1eac380831f051a 0x3adc61b80910e5e)) (q (w 0x21c429b886f0232 0x216405982f905be 0xd0c19f89291276 0x2ce439886d0cba) (w 0x97c54a8a011089 0x24439787ab0d5e 0x46475b8c37010e 0x21c216fc343067e)))))))) (q (q (q (q (q (w 0xb7c43785371dd6 0x21d405987e5036a 0x205c439886d1242 0x58c36688448167) (w 0x205c3f284cd029e 0x266439484f7132e 0x21bc4388119186e 0x11c29a853310f6)) (q (w 0xd0c1a0833f0166 0x2982059c92110ea 0xfec0ed86cd84be 0x3adc498886e83b7) (w 0x1eac04881b70ecb 0xcfc16987c903b6 0x1d920edc0b30686 0xd0c19f80910362))) (q (q (w 0x288420a8d388ecb 0x3974438886f029e 0x1f241848d0f05be 0x784629887b10b2) (w 0x176c56981ad03ca 0x97c21e8a610c2a 0x1f943b287ab07f6 0x248443a834303b6)) (q (w 0x2cc49841db8166 0x6d416f886f03c3 0x21cc49088750fca 0xb6440542df83b6) (w 0xec41288a468c2b 0x1a2a3b2c2bd065e 0x164417c85250192 0x16f42ea86c5070a)))) (q (q (q (w 0xd0c1a28a068193 0x97c50084af108a 0x21c048876f0f56 0x46461b8eb70e52) (w 0xb7c49481e110de 0xd0c19f81db10e6 0x21b4059892110ea 0xd0c1a088188167)) (q (w 0xd4c227813683b7 0x14fc15883270c46 0x2cc40b41378c4a 0xd0c19f88908167) (w 0x3ac13a860a83c3 0x21d440b80eb8a7e 0x2cc41783950b8e 0x9432f42b190da))) (q (q (w 0xd06274854285bf 0x1f2416a88f5102d 0x784082848d10f2 0xcfc4378df108ba) (w 0x786059882f0686 0x138219fc2fd17e1 0x1eaa1cac39d1532 0x134c082825f1426)) (q (w 0xb3442c81c111ea 0xa1443980b3105e 0x1ddc357886d102e 0xd0c1a282650bce) (w 0x350c0d443458562 0x113e38086af065e 0x269c12880871361 0x4a4005822100d2))))) (q (q (q (q (w 0x113c39781e11672 0x25c46658105056e 0xb3442c81c1068a 0x2cc41781ff10e6) (w 0x4a64908875102e 0x7860598b89105d 0x1f94138831305e1 0x17d443a8b65043e)) (q (w 0x21c4436887b0b8e 0xd0c0f08533008e 0x21e409482cd10b2 0x2cc41788170562) (w 0x76c5cb870283c3 0x14cc023887110f6 0x211432f82b10252 0x20bc43c862703c2))) (q (q (w 0x12b45b940b38166 0x171c43a81db8b2a 0x2ce43680b30252 0x4a6457818d10c1) (w 0xb140f0c2010079 0x14fc11a86568403 0x16cc69942358aa2 0x240e5823f04f6)) (q (w 0x1bd42578025046a 0x174429f855115f6 0x3212100c201058a 0x1ee457681cb0b56) (w 0x243b342358452 0x14fc2a88229046a 0x12bc162820103fe 0x2421485548403)))) (q (q (q (w 0x15441a9835f0746 0x80429f8b1b0cd6 0x19ac20b8aee846b 0x8d41a782011636) (w 0xa2c2d9427b8a7e 0x14fc2a88421046a 0xcb4421423584f6 0x1a9437486f705c6)) (q (w 0x119c628427b8d4e 0x2a158c2010b96 0x172c6288365084a 0x80429f8b0f069a) (w 0x1c611a84c100e2 0x14fc0388351161d 0xe9c1268aec80e3 0x1452180350b9a))) (q (q (w 0x156c11483670c42 0x1c42d5834f0402 0x14fc01f85eb046a 0xd62a882df0aa2) (w 0x172c62882290ab5 0xd4c1e483c50562 0xfe01a80710402 0x195c3dc80090449)) (w 0x181411f828b164a 0x15041bf835f182e 0x8d4100853f0aa2 0x1ac03f006a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(8,16712032370),(15,14564114486),(18,15101321425),(20,119861331779735),(26,129207717544050),(28,673463562802440916150704545799),(29,693282995252667918627511648273),(30,174),(32,9740205157030922625030),(33,1188999232510689289),(35,16980386015),(40,75264192524140601371189414),(41,8302034746649475555481),(43,136901479833735),(46,1112517212877742250),(47,14362787926),(49,544759510679549847462585991314),(50,14362820694),(52,96768768655499),(53,15772082240),(54,6936818045460960821362),(55,6368961373795883989433495803322417),(57,8670956099179688108171),(59,24846642980786600659939959261794974269450620092422),(60,842273747579035818),(61,129205167120559),(66,1139533865859309601),(68,136129065544266653944101778672672598777862),(69,136903292051570),(71,106115422871705),(75,121510666362994),(79,119859250954267),(86,65288783350142316842197135),(89,67),(90,67706930240855147390500897),(91,124527033810824856198184985),(93,12214255649),(94,34563741446456073095415040207144231026),(96,105563586494497),(97,86448526675474819022266387),(100,626468690764265824175046189088),(101,86749098369333628722675744),(103,34456821090471478885957638),(105,916177787583101432530488442964),(106,1499200),(107,544759510679549847462585925770),(108,12953477295),(109,105563317452833),(111,963868736749756550),(113,9150643509288452087928),(115,29319698144468333020577814),(117,1108014713231761522),(118,16616891588724640494861850376637980693),(123,16980377633),(124,8117414155484147114124),(131,123707273224246),(137,156547502900490542706326132958467671212058),(141,609131183316887110515103416435),(142,118477903405421912725274630),(148,8265105218154795892800),(149,3189129079498663883898924197570814065460264966),(150,3579060206902305882137),(155,129207314866290),(157,123709890470033),(158,4462667441652123926058495919726737),(159,581898014015761143379503005719),(160,14362001441),(165,869297542957056114),(172,38884340917427581238689006064270499872),(174,96768768483463),(178,1825580289944514897476308764278790),(182,8080462120541505069195),(186,981890281547448353),(187,981886985562406939),(188,3383607),(189,1013416029835419671),(198,139102583791803),(199,105563586183201),(200,1013431976445845649),(201,995398333932773533),(203,66498004295140828362399777),(209,36572035410388215885144078),(225,12953264273),(226,8634089659020661194866),(227,106394770293986006678601757),(228,4612122915974116999197),(229,1058470171877130378),(230,1013412182954844214),(231,139103321694322),(237,16712032481),(240,1368199),(243,135805324107918),(244,846825948315481241548315213846),(248,203417369329699),(249,1135043453391888462),(251,1819509227992186914),(253,161630893957126),(254,528139004677211781937263213393462801203217),(258,8302039241451868405824),(261,1121502422637977753),(264,1053962170041901149),(266,3579082724898228060177),(267,1116995523670302840),(269,8301904116418267545624),(273,8670956105778502656114),(275,1053945679448522926),(276,14967038066),(284,1135035764528652463),(288,66498004475290311619412001),(289,114852565094406981989965883),(291,792729752825061391),(299,3689637072059050033186),(300,8301953677454981931153),(305,62478746290120709115673485226734583862),(309,1049463521774264462),(310,8670811983991612334225),(311,1378164162030886930),(313,136902956408977),(314,12282388594),(316,134154512982130),(317,710635617851608818881090895904),(318,6899906540717217112215),(319,102816619585650),(320,70730425458098372764213339),(321,14351864157160289263626),(327,463044887513605116125365338137),(332,86444911419900391755874318),(334,37783175050993312446734415),(335,8117414171977224265882),(340,3394610782210772647958),(341,36574249204354882725953561),(343,41875712444584986988392238206501191712),(346,1400651923061030938),(348,1058448728514502791),(351,123617129618052973334986786),(353,136904298659993),(356,1013409982253522998),(358,1581239),(361,123709957578905),(373,5111781285532056648456095901614112),(375,583961764442307558823894739001171610361888),(379,62870636662092568835793031),(389,307039355139028683867243692060),(392,2765600057099042112158794541971789575086096406),(400,1139547609687883890),(403,129207784661197),(404,12987070831177367224352),(408,963203791195364248659031146513),(409,37783396492986988307603485),(415,1414166021082071069),(416,1585388571379564624),(419,1013432524591038578),(421,14794739153262386675778),(427,120410953375858),(429,864776895597092923),(430,1468216364308684806),(432,9076798001593365766279),(433,1044959371854135431),(436,11843327642267988451354),(438,129208187363533),(439,309515236545801054768156917789),(443,117269494288334069109948482),(446,129207180533874),(448,16644915320),(449,74357129242571351579500659),(450,139103993143472),(452,9187586568370672705720),(453,139103993290866),(457,2066283055127843782678),(458,4766915968734585979564082393727114),(459,1117021365481447511),(461,139102986150002),(463,1108013066112016550),(467,129207583072370),(469,1013430876128878737),(472,11806461178467179749408),(473,1008889883777048600),(477,1121525513590268071),(478,1058467422225785007),(480,7564079388915934544008),(483,83572547919905),(486,9298280505672418992209),(502,14462612188244159823888),(503,16577650802),(504,74357239909521693131063441),(505,14228791441),(506,16712114290),(507,1004408280489803840),(510,9187487474335262048400),(512,16980345017),(516,16980549746),(519,7505328435577908255056601729613842),(520,100065222246415),(521,12470512453668838203410),(525,120410819158130),(527,117112149532786),(530,118211661160562),(531,120410684416114),(533,963886882650996851),(534,981901281160478835),(535,1108019662846050418),(537,139103321989273),(542,13490315409),(543,16617236399593237087901235419493253126),(548,127558181658824),(549,1121513967308898456),(550,136349106503695),(551,130872677081342682534772758),(552,11806461196059701379097),(553,71334297747797115429912608),(556,1292596872448065618),(557,86744006622064544204726294),(562,981884784526180375),(564,126035128903319903525101618),(565,15839338641),(567,12953297049),(569,1292565532004139034),(571,8191336272207493537907),(574,972895731106496662),(579,842274297670320242),(588,8117553796212875288733),(589,123709823836320),(590,136903694671986),(592,139103322202272),(593,1134992873239355453),(595,1135012669683630113),(597,74357276821012142955217010),(599,1818738),(601,6973589919925296857224),(602,139103321661585),(605,8265118743802991411376),(607,136904298406002),(611,75264192582700590867800179),(617,101167352119471),(618,710635919714376543991970873366),(619,9003006521148272238706),(620,869298093920854161),(622,193138594659002634868287946758),(623,990912328974811250),(627,477898052143236709364678213654),(633,15532676456459941634086),(641,2398328957551801221134),(643,4237311749011185027091816076414821594164592668),(645,1013430325567782945),(649,453138950417373309717425946650),(650,16980336845),(651,121510733349021),(653,1062978716488294570),(655,86447346691911527884062752),(657,37783396492984790827851801),(658,139103053611165),(659,5111781294601472406989464989786182),(660,124259243778183),(661,8302034753797039038579),(662,1022573837773095336522956595222),(663,842273746773524594),(671,15772442738),(678,15705333875),(680,2023538),(683,127558449897617),(684,3247018808625516978190),(688,34760233285634434651316238),(691,23757406307),(692,14899667058),(693,136903292018802),(698,96218408689806),(701,1013432525933666459),(704,128107668996300),(713,197919140020264),(716,8302034751047320739985),(717,8264825971336050040848),(719,1008911879848075288),(720,9187347839653445312657),(721,123705259122711),(722,554655172902083275096796045326),(727,136904768741592),(728,1116978477548396571),(730,554663031953063579293235757111),(733,1639370194860736556),(736,9335110967619747274927),(737,1058448728514478215),(740,26106216526),(741,15772303474),(743,136904298897522),(748,864793393506025505),(750,9150449851753615007760),(754,13651113095329869389874),(756,579412155650027063224675123222),(758,534850550383536969121187135622),(759,67405510492249023264899187),(760,579423041886100378984556101747),(763,13872496542212319518776),(764,119859250315291),(765,4503237210804313755287719671758870),(766,1675405039932162132),(767,11812348039),(768,309521584070553912365539541018),(769,71032583247640519962632307),(771,1117015865776078881),(772,66499000473371151367823474),(773,1108009765563678834),(774,15939103901042480971832),(777,105563585888289),(778,136905708019887),(779,136903694426226),(781,16711925975),(782,13023797680640209903648),(783,9297807598024261525520),(788,7932924208295196278922),(795,986406526230118514),(796,9335174018565091754189),(797,104878779481598909382877239),(802,1121496924475826326),(803,849264650346164774728439889952),(808,9076766475293241294962),(809,614089290961820438821230878784),(810,26297162198471876909645838),(816,14351864145614343323654),(817,13651153631026661179442),(818,14499438098204019736582),(819,209530010150096005081521412084636491548285924710367238),(820,1747451633954258978),(822,14942159955973048975366),(823,15089733908562725388294),(824,6490985159134950370192605347315744),(825,3449143),(826,3514655),(827,3547451),(828,968375087236767897),(830,3285257),(832,12987647367796375552032),(833,65289927079803932852248712),(834,3481873),(835,1099002568859132018),(837,36574286156377732552253472),(839,3350805),(840,1400672816332406816),(842,3449113),(843,3514649),(844,3547417),(845,9076816015440911655046),(846,124259780763762),(847,3416349),(848,614076294640027436117242904608),(849,3547421),(850,3383583),(854,9187577549626411516057),(855,3547423),(856,1769969632091111458),(857,139103993077936),(858,74357129242571347149774963),(859,14499591248083033849922),(860,1108009763550158962),(861,103366643630194),(862,3186983),(865,3350823),(866,139103993036976),(867,1819512526527094794),(868,16711876722),(869,12618009843414642122777),(870,8302034746647529128081),(871,3186995),(872,136905708339389),(873,579423041849184339849221587059),(874,9298276029017134923869),(876,134154512908402),(878,3547447),(880,297135834935421602510680637464),(882,3350841),(883,3383611),(884,3416379),(888,14020088512500852293692),(889,9150404784419448447030),(890,1761394),(896,3547457),(898,8338932724650076201094),(899,27112849486),(900,999917878961684615),(901,3187015),(902,14942313105852063088706),(903,15052993570294320398402),(904,12550750362),(906,3689569515315591921680),(907,12618009843415447429145),(908,389299645075115024828657456275669410496522),(909,3383631),(910,3481935),(911,3579082731498452025370),(912,3187027),(915,3383639),(917,284755528881373903497283764246),(918,3514711),(920,134705141178534),(921,842273745968218226),(922,1288072926284955665),(923,1135035759427559515),(924,3514715),(926,139102986444914),(927,436897547668373521),(931,777502511240898437642916806682),(932,436896997308579865),(934,122408203798455938494070850),(938,4464359791306953932825),(940,3579082725447983906838),(941,103366643810474),(942,96766688043142),(943,1819514179955556396),(945,1139539913509413082),(946,96723400680084068257685536),(948,1139539911294550191),(949,14832738480),(950,55616491349509745386061958),(951,3416435),(952,3449203),(953,8302034737850228015137),(956,106115489980569),(958,1666451723256750181),(960,609134810942670958924904456214),(961,3088737),(962,846825948315760485068392259672),(965,26599578129825671523074074),(966,3394610782210772647950),(968,3416445),(969,96768433021074),(973,1004403884255756423),(977,36574249208860685067837495),(983,8191340775807120490610),(992,916113412467674390415538610231),(1002,15101255794),(1006,138554170278089),(1012,1135035759427330109),(1020,1139539913911894204),(1025,16980476089),(1029,1121531560098988207),(1032,11438305414780385902632),(1033,1794263),(1037,9150643526327190954077),(1038,8670834459104500211776),(1039,916151799441142539984130727986),(1040,16711958742),(1041,11812552846),(1042,309521584070553915114050027549),(1043,7626810007713313096615689295036494),(1044,1135009921911193679),(1049,97024930938033243708383254),(1054,9150593986729276547159),(1060,15033565217),(1065,12986944725439192760337),(1070,1053928081825996833),(1075,1711498158918238268),(1083,128657894408225),(1091,1135012671697158205),(1094,299610809352780439751368302624),(1098,869297544232173725),(1104,36573843362474465589395478),(1109,3357676757270472687638),(1113,102815814008966),(1116,1107988324952621206),(1119,9298276029016866521177),(1120,309519768837001461512527880214),(1123,2629919),(1124,176473763954710),(1125,623987673119747942697870295062),(1126,539798078894022058797917536278),(1127,1288079525166710806),(1128,98416425255046),(1129,139104060137642),(1130,7626810007714493832351594782195768),(1131,3449209),(1132,71334297747781722267123744),(1133,123314123386405015691821122),(1134,135255098335346),(1135,1013431975707672733),(1136,119311441690777),(1137,3247018815222586720270),(1138,102816082509963),(1139,36574286124865180886564896),(1140,11437526309087280939033),(1141,2892063),(1142,1108000969000394866),(1143,3088695),(1144,37782916774043986778521632),(1145,16711876761),(1146,101167352111254),(1147,8681480432176133911903036615426074),(1148,11806208973588706598929),(1149,309521584070549424160954171448),(1150,1058448728514674830),(1151,1004403333962866826),(1152,11812552719),(1153,10551947485560669921312),(1154,124527033810825405953998873),(1155,123158188490785),(1156,1288079525166710798),(1157,123158188392481),(1158,106390084357094681826557981),(1159,11437526296992653131814),(1160,11806479192865622130736),(1161,1062978716488294539),(1162,1288082823433101326),(1163,2629947),(1164,37782510824073876493189162),(1165,8154325639884241059904),(1166,6288161063098433647891450694131762),(1167,93698650809567138143469623),(1169,139103120662715),(1170,37783396492986989851140125),(1171,2398346971950310670350),(1173,14832836784),(1174,309521584070576447957808676896),(1175,1116976278525190177),(1176,1818839),(1177,8117414157133615939737),(1178,3514721),(1180,1445708812874547232),(1182,129205569806511),(1183,309521584070549411513952895005),(1184,4503237210805494513561964932472890),(1185,3383643),(1186,29319845736440270149648410),(1187,1058448728581857437),(1188,2580767),(1189,102814874558598),(1190,12802603403636021887036),(1191,139103322218696),(1192,100617126535338),(1193,29319845722916825407553568),(1194,36574286156372784414244886),(1195,100617059246230),(1196,309519768837001462063827255318),(1197,968375087236792473),(1198,135252615291046),(1199,284752808613717738307371589654),(1201,3449175),(1203,3247018808625516986390),(1204,66196068168295132548989075),(1205,1292580925569687590),(1206,37782289463144991978422294),(1207,29233222134314316329596799643072931738253458063370),(1208,100617260753046),(1209,139103053766856),(1210,9150593984536427307062),(1212,9150593972441799458873),(1213,11806974655895244832800),(1214,14315123807345938333762),(1215,846779546028261515),(1216,55917431253058330896367638),(1219,103366643826827),(1220,842269349062525062),(1221,1013431976378736785),(1222,1058448728581857446),(1224,106115490054319),(1226,708177872841491408119566884896),(1227,3416411),(1230,12765664863547799822362),(1232,1950108670390173710),(1233,450663675724193690750273634330),(1235,100617059385486),(1238,136905708208329),(1239,9298212941231439749181),(1240,2398328957551801188366),(1241,1008926173768187931),(1242,14564270256),(1243,139103993274569),(1244,1135030266030686301),(1245,287236849089221411937397956634),(1246,1292580927314640918),(1247,3383667),(1248,3039553),(1249,8634076146023963771018),(1250,37783211921949166198521888),(1251,64684246315537051739750414),(1253,12550873242),(1255,981886983751221391),(1256,14351864159359312551942),(1258,114852565094406981922807837),(1259,960738188240665845361017094161),(1260,6973621448971180490896),(1261,13872496542762679066649),(1262,111829918476942290041921591),(1264,9150639008432972570679),(1266,4464580488031405129753),(1267,8633913992245169733770),(1268,1116998270905163831),(1269,37781330205425513064038426),(1270,846779546028187787),(1271,9187577550726460014753),(1272,129207784136843),(1273,1062972671053398160),(1275,792356587177400500631468638240),(1276,986394433817034909),(1278,96216797241383),(1279,11437499272096421175334),(1280,1058448728581857422),(1282,73753145830951484157288512),(1285,1441187618846343197),(1286,16980476124),(1287,11585073225236054728730),(1288,15839396041),(1289,1288072926284922897),(1292,1107986125392388231),(1293,1139544860908855483),(1294,1396207697464320022),(1296,123709890977992),(1298,8043600137796039745593),(1299,12986944727088460570656),(1301,123709622509772),(1302,136904298930380),(1303,136905708339416),(1304,13872496542762007986201),(1305,9076847545038497456278),(1306,9866182799),(1307,12953452704),(1308,15101231313),(1309,1013431976446238880),(1311,123709756276889),(1312,10551947470167238508569),(1314,12987052816778924777545),(1318,309521584070549423609721593878),(1320,1139544861244612796),(1321,9076798001593970139286),(1322,3579078226250094272541),(1323,436899197539819542),(1324,1878064273109434418),(1325,1288077324331466777),(1327,135252212392083),(1328,1013431975909130400),(1329,37781330205426611501801486),(1330,2028466290842674116885172300431366),(1332,1292566082363932698),(1333,4464634531228745654297),(1334,8634076146574324023500),(1335,2066283061724913516558),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1338,29319698108435135740461078),(1342,106115221364881),(1343,1058448728514551943),(1344,16712106168),(1345,123709622419609),(1346,13959503921),(1347,13872888358678435397681),(1349,9150404801458388541468),(1351,1292586425275514912),(1353,2040030),(1356,7933050323380293140618),(1358,12765709902292852490266),(1364,102815746965565),(1366,2066283061724913549334),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,12987052816778052313120),(1370,12765583798204147130397),(1371,37782289463144991978422286),(1372,136903694672038),(1373,1139516820946133145),(1374,4611951758295341178894),(1375,157239759601686),(1378,105562780581921),(1380,436899197002948622),(1381,9076798002144061571207),(1382,1121530462130856089),(1385,139103993200816),(1386,2398342468350481932302),(1390,1288077325875019802),(1391,307044495029306091031447011394),(1392,11806479192865622130720),(1395,436899746691629073),(1396,129207783481387),(1397,1017936123614609543),(1401,1108013066850320584),(1403,16712106200),(1408,1558296054712582203),(1410,129206375022737),(1411,792729753094414482),(1412,1396163716999209010),(1413,73752592536779443454320793),(1415,1062978719844090060),(1417,8191340768109532520602),(1418,1288061931168702478),(1420,1013431976244936864),(1423,15772115115),(1425,1540279456911474743),(1428,1585381974309797920),(1429,16712040656),(1430,127557309046929),(1431,1135035764528775371),(1433,1012721393541574235948188811274),(1434,123617277192009961460531234),(1436,968374537145409671),(1437,16980475997),(1438,135252212498582),(1439,102265051004955),(1440,1558314196654506013),(1441,12987070831177165439005),(1445,67707963330606158870315041),(1446,1288079524898250777),(1447,436896997980028953),(1448,3209985700644520198158),(1449,1135044011000307920),(1450,1139534415682797728),(1451,86748101947868244244430873),(1453,846779546095444138),(1456,12953444512),(1458,4612208486017445404701),(1460,36574286124867380446691360),(1461,103366643630131),(1463,136903762043084),(1465,2040024),(1467,1139544860908806301),(1468,9076622340865188372615),(1469,1540297598853333017),(1471,1108013066850345174),(1472,4464503924086947323918),(1473,138554170474672),(1476,1818807),(1477,32947139672586426409041964),(1479,472917546581196834),(1480,136903761952921),(1481,7626953570371634206016490371997718),(1484,9076798001593969664135),(1485,11806479192865622065184),(1486,136904768413846),(1491,8191340768108727459987),(1493,139104597278907),(1494,1135030261869674529),(1495,16980467932),(1496,103366643867802),(1497,13873572905823675023432),(1498,102816619405466),(1499,15168364745),(1500,16980582616),(1504,1288077325875019790),(1506,124258102993062),(1508,139103993274572),(1509,29319698112935438443741216),(1510,1108009767509737606),(1512,12987052816778589241376),(1514,1670883296013762582),(1515,12618090910408166268950),(1517,309521584070535900715876286496),(1520,9150449853955188408377),(1523,2066283061724913541134),(1526,106115422879904),(1529,116009685147786),(1530,15704965174),(1531,284752808613717738307371589657),(1532,15705047104),(1533,1107986125392363655),(1534,1116992773347090489),(1538,14020088505352482938909),(1539,15704997946),(1540,12550873258),(1541,15089733922307694616582),(1542,123709890822301),(1544,981890282352754721),(1546,871585959134110364018242494496),(1547,127558450053296),(1548,1107987225440993430),(1549,139103993397424),(1553,8670987648018593210506),(1555,1112517766391840934),(1559,96217066512527),(1561,96768768532615),(1562,871585959133831136440144814112),(1565,8670969634721742692491),(1567,65289410557456870878118033),(1568,138554170417353),(1569,9298212941231439978587),(1572,139104597401788),(1574,11812520078),(1575,986406529988247702),(1577,130307900383444),(1578,96218475806858),(1579,9150422813659485626426),(1580,9150404799260976144438),(1581,1117015863091470423),(1582,1117015867252736089),(1583,963853889651286094),(1585,8634085150470546735193),(1589,34760233285634986286137366),(1590,1134986279256858705),(1591,134705946517679),(1593,1013428127618662560),(1595,139102986502332),(1596,1008925627905581208),(1597,702640713217220636),(1598,1044946726463865003),(1599,1053944579198673062),(1601,96768768565387),(1603,96718677800160054364004384),(1604,9150593984536695742522),(1607,1116998271174115361),(1609,1058449279075877039),(1611,1013430877135913114),(1613,85221816000646),(1615,1058473471016042667),(1617,16711606438),(1618,37783396492986990186438681),(1619,9150566931049000927325),(1622,9150548930945954291766),(1624,15089733908563463725062),(1627,117657945956491),(1632,1288056434080350230),(1634,1107986675684991111),(1636,122607896027314),(1637,101167352135855),(1638,8080516174183870578843),(1639,1013416031379914905),(1640,11437499272096421175318),(1641,139100771729562),(1642,1004423126850265222),(1643,11812552870),(1644,1017936123144822919),(1646,869294794177167376),(1647,119857236893723),(1648,1135026959375114318),(1649,12953551032),(1650,16980582593),(1651,3039519),(1653,11806461178465904492561),(1654,123155504037921),(1657,86446460892362136071905302),(1658,96768767647783),(1659,2028471242300489109506482273075206),(1660,117657945169943),(1662,8633913992795529732231),(1664,963872585039691799),(1665,117659959230487),(1670,118207768879242),(1671,4612095891077146583065),(1673,197919140159528),(1674,129207314784426),(1678,4021867640759427334178),(1679,15705227350),(1680,122408351372412926619615298),(1681,123315045737123898500644930),(1682,1058470171944280203),(1683,103366643630227),(1685,1058442681200550027),(1686,1058470169058599051),(1691,16980345011),(1692,1013430877135978650),(1693,1121530462734835865),(1694,11409866894),(1695,3209985700644520198170),(1696,986391134543888539),(1698,1013430325634900122),(1699,74961665804228828026634297),(1700,846816881224440323224990384150),(1701,129205167055002),(1702,12986944725439192760335),(1703,123708011569305),(1704,11437274089915626496022),(1706,3579060206902842753046),(1707,136903157735569),(1708,1288108114348269600),(1709,12987052816778924843040),(1710,12765709912188457246749),(1711,1135026965348057115),(1712,128653061644312),(1713,15704719384),(1714,1139547609889439897),(1716,1544782504635138062),(1721,206716307021912),(1722,981902378725490711),(1723,29319661151888348744646694),(1724,8634076146022420242579),(1725,119857237680263),(1726,20771215915288153484462613428554760226),(1727,119859250946183),(1730,6789122481387425939592),(1731,9335043381186522202265),(1732,16980467805),(1734,103916398821404),(1735,1116992768381034553),(1736,111829881506892948957519927),(1737,9298212975316300472413),(1739,105563586043937),(1740,309521584070549423609117614102),(1741,1053948423999258730),(1742,139102919393468),(1743,85771571437601),(1745,9150593986187843231944),(1746,106115422748825),(1747,4611951758295341178902),(1748,1288082823701569558),(1749,123155772473377),(1750,105563317608481),(1751,123155772538913),(1752,124258102993071),(1753,1116976276981882958),(1754,1117012566838542363),(1755,9150422813660022513722),(1756,106394622395774242019573792),(1758,9298275989428407902297),(1759,122601586999374),(1760,9150589446846235230297),(1761,86445058993886516537311264),(1762,9298275991627162722397),(1763,1134992874514653262),(1764,113643639274792352479641625),(1766,123158187851809),(1767,36574249186331140179812377),(1769,34759975017706603835293718),(1770,8265145765399077544083),(1772,981886983817371675),(1774,10552519497145680920598),(1775,9297861653862831333457),(1777,5608458783280471924752),(1778,9150548933144977547322),(1779,8043618171438351753274),(1781,1134992876326101017),(1785,8634040080387332194393),(1790,1581216),(1791,9298167937122211668057),(1792,1053944579668443311),(1793,238046415077390),(1794,207260089499662),(1795,3579082731498452025373),(1796,1116971880478416921),(1799,284755528844466903997535723542),(1801,36574286205931623916429337),(1803,1053947873035296801),(1804,7084391982655930638369),(1805,9335169515515353694236),(1806,9298023790046486437952),(1807,309521584070576447957741568032),(1808,2535600816706162261670368614023197),(1811,127558315458631),(1812,986391134678147211),(1813,11585393033590585540658),(1815,684613669787197518),(1816,309521584070553915114385768480),(1818,972865490711134344),(1819,34758831188952601950634006),(1820,1116998272919207993),(1821,123158255566881),(1822,702640712008826895),(1823,85771571175457),(1825,1134986279256711183),(1826,3394610782212584636438),(1827,1581233),(1828,1053965470992777249),(1829,981890278393331745),(1830,15975443353523980730400),(1833,34759827313132582266470429),(1834,1400667868462891030),(1836,609134810942670958924837101590),(1839,15705260122),(1840,12765664862997775466522),(1841,111834013960417611940257874),(1842,16913350780),(1843,1008926176184057889),(1845,15705309280),(1848,136904366039254),(1850,1499303),(1851,1450129),(1853,16980385997),(1855,15571108023),(1856,129205166981262),(1859,1139539913442304161),(1860,136904366014664),(1862,3357676757270472687630),(1863,65892212823396703455674390),(1864,66499000725603519577538694),(1865,792349332072929274772731658272),(1866,96722736381154319414001696),(1868,1116998272918601785),(1869,819718359335002163),(1870,1288077326546059289),(1873,708148856186404542788254531601),(1874,12349530262),(1876,1540278906820018231),(1878,292764215570276366),(1881,15237447501882203758617),(1883,3210102802481504583694),(1884,123158188458017),(1888,86447494099214436525146126),(1890,1860034480363323414),(1891,9187586561774139834552),(1892,12953460881),(1893,5821665632541562634455208732065824),(1894,9150638961153368858711),(1896,105563586428961),(1897,1540340479806816278),(1898,1950106471165780018),(1900,36574286124867380379582496),(1901,4543794599350173905209930653237384),(1902,1013430877136027860),(1903,299616551934913580619228512281),(1904,8302034753247350628509),(1912,128653330079772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452349 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe2a781950a61 0x14fc305828b0d0d 0x20c432e85c71076 0x5840d34071859a) (w 0xc4c69342018126 0x8d618986ba844b 0xcaa158c2290a71 0x2aa2162c1a5118e)) (q (w 0xab4159832d04fa 0x140c35282b70dee 0x9240438251034e 0x7fc06a821f11fa) (w 0xc54362427d8c4e 0xb7e5c786348567 0x16321a1c61106a5 0x1c245f98a990b2e))) (q (q (w 0xd163128acb06ca 0x6921a6c41506a5 0x6e43e7437f94d2 0x6dc3d443c590be) (w 0x2b7a1e3c3c70f8e 0xf2605984ed09d6 0x6dc457898b0f79 0x26220dbcdeb0376)) (q (w 0x2eba17ac2f5044a 0xc4c03644178ec6 0xadc1fe864280db 0x16542d28e9304a2) (w 0xf429b865d0c2a 0x1cd435286f70122 0x1ecc3f6884d02aa 0x1a721fec5331102)))) (q (q (q (w 0x4644c884d50a7e 0x19426988370ce2 0x1bdc3f6884d02aa 0x14cc73585370d4a) (w 0xadc16b8e928843 0x9742d2445d8a66 0xf422e842104a2 0x1cd435286f70122)) (q (w 0x22043f6884d02aa 0x36ac3d983fd0a66 0x2ebc1cb43fd8a66 0x13a46e284218a66) (w 0x1eec0aa8ae70e7e 0x14dc03288550fea 0x255c3ef445d87fa 0x2c544ab882a88cf))) (q (q (w 0x244509810508ce 0xbf42894467807a 0x554256c0d5020a 0x1e9c3cf87a51b52) (w 0x1d2c357861d08ce 0x14cc01e8dab0a92 0x19422e83fd0916 0x12b43d244678a6e)) (q (w 0x5541e78ab112ce 0x12b663d83e70f4e 0x19422e848b08ce 0x14cc01e8dab0a6e) (w 0x2246ad445d87fa 0x23dc33a8935162a 0x20c4166885b06b6 0x41408c81170222))))) (q (q (q (q (w 0x220c29b80650cba 0x2cfc3f388471002 0xbe417240898166 0x17cc20986590bbe) (w 0x1c4c1ae8bb30002 0xd2c35b87570e46 0x356c27484fb0e1a 0x258c3a0845f186a)) (q (w 0x1aa435286e911ae 0x2240d289670d4e 0x14cc6d583e907d6 0x1f9c42384c31106) (w 0x222424587ad167e 0x14dc03283fd08ba 0xd6c47b40898166 0x46441882cd10b6))) (q (q (w 0x15245578935020a 0x2cfc444848b0112 0x19432e845d108e 0xff42998dab0a6e) (w 0x99419f885a8113 0x4144188645059a 0x1abc33b8da915ba 0x120c5dc8dc68223)) (q (w 0x17f21adc5490a8e 0xdbc2f98acd1d36 0x71c3bd83050c9a 0x121429e8bb90e1a) (w 0x2004441862b0906 0x2cc3d683eb07d2 0x2ee431c8b90860b 0x2d0c2a2888b09d2)))) (q (q (q (w 0x1f9c1ad83dd060a 0x2cfc088874b0f32 0x14dc03288470fce 0x2241fe85331b56) (w 0x390c2808e3c8223 0x152424188f2860b 0x12b42a4435b9bbe 0x14dc0328d650906)) (q (w 0xff4299803d1b56 0x36ac1ad81110112 0xd6e1fe80890a66 0x71c60285b91655) (w 0x31ec1f387a71aca 0x15142a3848307ba 0x14cc6d5879906b6 0x71e088808907fa))) (q (q (w 0x2b7408286450821 0x5546d48b1504ca 0x1e9c3d087b506de 0x2cc63d83e718da) (w 0x57c38c854886b7 0x1fbc3f087db034e 0xc14760850109fa 0x14dc032835b0a8e)) (q (w 0x2241fe85331b56 0x2cc0e386af0222 0x15242418d64838f 0x2241fe85331b56) (w 0x25cc31c4305838e 0xf746b284b91722 0x71e04481c7060a 0x19143d48265067d)))))) (q (q (q (q (q (w 0x2b740828411059a 0x1e7c0aa8da9162a 0xb5447a43058f4e 0x2c54082882b06b7) (w 0xf40488a131782 0x1abc33b83050222 0xff404481c70e96 0x14dc03285331b56)) (q (w 0x4141ad87de88bb 0x11740488a131782 0x1d2c3578677060a 0xff40448111038e) (w 0x36ac29b8065007a 0x2c5468040898a66 0x112a088c0911426 0x3a8a0e3c251056e))) (q (q (w 0x194088cdc30222 0x14cc0448dab0a6e 0xd6e2468548860b 0x3a4a1fec6150079) (w 0xd6c1fe85a5038e 0x60a0e3c0650122 0x294129825501da 0x1a9c34f82fd11f2)) (q (w 0x29605986a50dee 0x55405283fd10c1 0xf8440388a7109a 0x1bdc0e383e707ca) (w 0x1f62076c6a50e82 0x120c2808af70c1e 0x1f441f385490a8e 0x1a943a0865d01da)))) (q (q (q (w 0x14dc6d58089060a 0x339442d40ed8a66 0xfa41f5888b014a 0x211c59f835b1686) (w 0x317c3e588831002 0x14dc03280ed1102 0x1d0404485331b56 0x1efa076c3050d4a)) (q (w 0x3b43f68c7b06b6 0x19418286a50e82 0x2242998dab0a6e 0x21841638e9281db) (w 0x99c4768a308307 0x20dc3aa82c104ca 0x1bdc1ff8183059a 0x55435288e31c0a))) (q (q (w 0x1fb467988ad0122 0x19741ad8881109a 0x22408580ed18ba 0x14dc03285331b56) (w 0x71e1e789668307 0x220442687ed02aa 0xd72182c0650216 0xb3441888e90042)) (q (w 0x25f442d86730e16 0x13ec05286a912ce 0x211c59f8dc31112 0xfa41f588831002) (w 0xc141f38db918f6 0x36ac032810b0306 0x14cc04480ed18ba 0x3882052c0b30a6e))))) (q (q (q (q (w 0x1abc08841838a02 0x2246d580650e96 0x1f2a088c5370a66 0x44405287d110a6) (w 0x36ac29b80ed18ba 0x192052c0890a66 0x5540858aaf038e 0x166c3ce87a70f3e)) (q (w 0x22405287b30f5a 0x14dc03285331b56 0x3b66ab803c814b 0x2392088c1df0b41) (w 0x158a0e3cc2313e2 0x53c6a5430583ae 0xe7a1f2cadd07c3 0x1d7a1cfc6251466))) (q (q (w 0xeb402c823d0cda 0x62432780cd002e 0x1e440d28b410996 0x1be435289430d3e) (w 0x5e05984f70dee 0xaec08481b912b1 0xab415b82c4819b 0x180c20e8352847b)) (q (w 0x18f21fec51709c2 0x252419f444b8522 0x35a4230445d9b52 0x1382233c3cf07a6) (w 0x11841ff83cf0682 0x19744d6434188be 0x2cc01c8076891b 0xec44638bc08073)))) (q (q (q (w 0x12b63b789dc80ef 0x892260c5351315 0xca41e4422582ce 0x235c3a086330a8a) (w 0x2abc35486a506d6 0x135608c8add1562 0x151419483710791 0x235c3a086330c6a)) (q (w 0x69455786a90d4a 0x14f6059874c8793 0x19b2001c0b30005 0x2cc33745418166) (w 0x153e0598b328a87 0x1c321a5c0b30695 0x2cc4be45558166 0x1686059870e8b37))) (q (q (w 0x19822d5c0b30d6d 0x2cc33245b38166 0x17ae0598c0a8ba3 0x2e2a2fec0b31961) (w 0x2cc69046038166 0x182e0598d228c0b 0xa0a1b7c0b306dd 0x2cc4e842838166)) (q (w 0x59605981648c1f 0x10fa067c0b3019d 0x2cc4b7443f8166 0x188605988da8c23) (w 0xcc226ec0b309b9 0x2cc0fe43318166 0x4ae059812a83fb 0xdda311c0b31af9))))))) (q (q (q (q (q (q (w 0x2cc28343778166 0x44e05981128a0f 0xa8a059c0b30ccd 0xb84032463984ca) (w 0x190e0be8dd88c7b 0x1942322c5370f5d 0x11c5aa465187de 0x8560df82148caf)) (q (w 0x1852330c6191015 0xb3466e46158c32 0x6d60da8e068ccb 0x4b2295c5350a55) (w 0x33f463f412d8376 0xbbe22b82ee8ccf 0x189e31382031679 0x19ae48587731da1))) (q (q (w 0x19b608c89bd15b9 0x21944288c871175 0x20b2337c8bd1076 0x1c0436e832b0546) (w 0x1182338c4630e5e 0x2dc0d4872707a2 0xf7408588c316ae 0x47c08d827487a3)) (q (w 0x7fc02b88f51992 0x14dc32e82d5134e 0x18744204057807a 0x4140d4411b9132) (w 0xf402b88f5010e 0x1d2c357811b05aa 0x22bc29b888b0a92 0x1f6447984830a66)))) (q (q (q (w 0xf3430a886b025a 0x22bc44585371132 0x44443540578a66 0x6ec0e087bd0fb2) (w 0x14cc4578057037e 0x7fc2274057807a 0x21ac0e0835b0e96 0xb1c1e8810b059a)) (q (w 0x230c44588990fb2 0xf36166886b0382 0x2c3de825f00d1 0x41408f81231426) (w 0x97c636854887a3 0x2c35280690e82 0x222c08f812307a2 0x1856166886b0382))) (q (q (w 0x1a1e4b8828511e9 0xf41e681ff0c2a 0x14dc02b88bf115e 0xf4c5e043cd8a66) (w 0x46408d854908b6 0x222c42081c11132 0x14cc02b88bf115e 0x152230ac537079a)) (q (w 0x70c636411b8236 0x222c2378bad0236 0x35642ba46b7915e 0x27943c481f90d5e) (w 0x31b42ed85910c6a 0x6ec160811b07ba 0x21ac12e86b70fb2 0x22bc44588990c2a))))) (q (q (q (q (w 0x14dc02b88bf1186 0x15e1e688410a66 0x46e3ec846f10d5 0x22bc0dd81c1175a) (w 0x15e02b803c879b 0x166a30ac2c10165 0x17dc13486b78b66 0x5a45d646bb8546)) (q (w 0x2e6423d800b094a 0x15c0db87d900ce 0x19e1ab83ef0c6e 0x137c00580450781) (w 0x6fc28b81690f7a 0x238425288af175a 0x19c31b864514a6 0x1f641f781ad06ae))) (q (q (w 0x3612033c229036e 0x1ef4435804505ae 0x22bc5d681bf0382 0x129451d4357835a) (w 0xd841a983570783 0x19441f781ad0016 0xd5e11481b70fb2 0x25c0798319033d)) (q (w 0x7043de886b0102 0x12944578bad037e 0x1094529847b06a6 0x19441f781ad06ae) (w 0x19c11481b70fb2 0x6dc1e087d880cf 0x67e1e681ad0a6a 0xfc2114c46f1759)))) (q (q (q (w 0x8a429a80530c4a 0xf32114c19f035a 0x64445743578a6a 0x8a443584a70382) (w 0xd5c0db87d911c2 0x10b423c4191833e 0x14741c3837b0d06 0x3b84029850f181a)) (q (w 0x6fc3fb886b115e 0x6443de81b1037a 0xd5c0db87d911c2 0x14e0d68067033e) (w 0x328a033c2b71d49 0x87401e419183fe 0x6c615e8b92833f 0x6de2d086c303f5))) (q (q (w 0xb6c320848d0685 0x2f2a114c6191722 0x7460508c6d03a2 0x33121a1c0351cc9) (w 0x1974016802b1832 0x1ef47218b808057 0xf409185750fb2 0x230c1a18627080e)) (q (w 0x19429980471116 0xb6101802b0a6a 0x94447f83c713d5 0x15d4127824d0432) (w 0x14166803d01aa 0xb401581630406 0x340462b88e2805b 0x23fc04881bd080e)))))) (q (q (q (q (q (w 0x15d44f387a7006a 0xac0328533000a 0x211c16688430406 0xb601e8535005a) (w 0x2443138105124d 0x9340ba87b104a2 0x21fc17f803d0aea 0xb4452884b10be)) (q (w 0x14cc02382cd0406 0xa2c3cd402d8056 0x48e01682d51a76 0xa2e01e865d17f5) (w 0x90442588871d1d 0x9941448c6b00c6 0x1e6c4f784830a96 0xb444ae87311572))) (q (q (w 0x93c4f38219006a 0xb345e28565007a 0x11c32e8007000a 0x14d403285331afe) (w 0x414091802d0056 0x1614580310066 0xcc53f854d1789 0x197401e88b90406)) (q (w 0xcba015c203000a 0xa42b181ad1192 0x1cc40a7842f09ae 0x30cc128895d176a) (w 0x9fc06a80250cba 0x121c15b852f020a 0x1429a85330406 0xf4166802b068e)))) (q (q (q (w 0xa604d8574800b 0xae171805b05c9 0x4aa016c3690659 0x4e40618461002a) (w 0x1b6c34b86750e5a 0x592018c1091612 0x15409c80c3001e 0x3c276843e8067)) (q (w 0x4d42a2854906e6 0x1b6c34b89350272 0x2f9c1518aad00aa 0x2ca02dc1090376) (w 0x15142a4800f02c2 0x24d409c81a5122a 0x4240dd86970cea 0x13b42ef8944801f))) (q (q (w 0x16cc1a5826f02c2 0x3c4344868d0d9e 0xde400980c50882 0x26e0dd8139026a) (w 0x13b41b886bb019d 0x15142a481610032 0x1a943a581a5122a 0xa9404d86930d32)) (q (w 0x1e1c36d89db0c6a 0x6ec084805b001e 0x29c020405b892e 0xb043e5404186e6) (w 0x14cc2af409b9112 0x30e0d68a36814f 0x33b2062ce3b1d71 0x33e6cf853b08de))))) (q (q (q (q (w 0x14fc6c8840717a9 0x33c48541238aca 0xf642b040cf8a76 0x14fc2b281190246) (w 0x97c695800a8247 0x97c0ae803d019e 0x210a067c0cf007a 0x2145d7412b8382)) (q (w 0x80e0e0886a810b 0x922120c48b0539 0x180a137c5b70b0a 0x2a7452286490722) (w 0x1b9c39c89350f1e 0x9bc10c82e90dde 0x99c16d86070bea 0x106423e8651028e))) (q (q (w 0x10c40d68121093e 0x39246cb8dad01fe 0x13bc29d890b04be 0x90420f85ca8517) (w 0x5040918e890c0e 0x1ac0b180bb0516 0x1b14101830305fe 0x171c724803d04be)) (q (w 0xe8c725853b1216 0x25a409583510012 0x3fc1a781ad05f2 0x2a035cd971b5a) (w 0x6b405c82f700fe 0x242c6178d971b5a 0x327c13742418a76 0x48420c847d0aee)))) (q (q (q (w 0x23bc317426f893e 0x122c547428b854e 0x884142862885ab 0xb964a881ff09a6) (w 0xc0e0e385791319 0x2ab21a1c0f50bd9 0xeec2a643618212 0x11b45b7858d0b0e)) (q (w 0x14dc158865d16e6 0xda601e85950a6a 0x178c48089a10eed 0x13ca1b9c5650b52) (w 0xba414a86eb1a8e 0x72c07d821908aa 0xd4c23881f90016 0x161c2c48d2d0a52))) (q (q (w 0x19742ea8373176e 0xda445688af0bea 0x2134133889b02c6 0x13a45d789b9128e) (w 0x14dc17288370562 0x3ee29a8e6b007a 0x21c05681a30fa1 0x34b41268291013a)) (q (w 0x15dc2bf836508aa 0xb9441b847508e2 0x27a455641a38a6a 0x11f4082812109ce) (w 0xac413383690832 0x27ca0e5c5350a6e 0xac4294815d06e6 0x34b21b2c5350a6e)))))))) (q (q (q (q (q (q (q (w 0xd9400580690af2 0xd4c08181a30396 0x22bc2fa80fb0b2e 0x226c0b18369115a) (w 0x26e44a3884d04ce 0x20dc15884e9175e 0x39ac01e853705ca 0x86423940fb8a6a)) (q (w 0x16fc3d9851b0e6a 0xb041b04103960a 0x3ec47087d10347 0x21340b182670206) (w 0x13a45d789b9128e 0x226c1b488ad0562 0xf429b82e5106e 0x3ee29a8e6b1102))) (q (q (w 0x1fb417f846f10c1 0x72e13383330c02 0x9ac1498d0d0159 0x2b4c401891313e6) (w 0x16f420b8c1b0d8a 0x1f4447081cb115e 0x58c13381030346 0x14dc44d88810562)) (q (w 0x2b629a82e5106e 0x22bc3f6882510c1 0x324c1598947061a 0x20dc07d80ad109a) (w 0xda445682b105ca 0x14d429b8e6b007a 0x140c13e8978815b 0x218410f8711029e)))) (q (q (q (w 0x25e433c87d081f7 0x58c28182b7058e 0x1ecc04880fb109a 0x94412e825f10c2) (w 0x220444d803d015a 0x14d429b8e6b115a 0x23ac60a40ad86d2 0x14dc0828127034a)) (q (w 0x1d2a07dc0ad06d2 0x3ec60a8d5f1c9a 0x1cc46248687024e 0x197406a81ff12ba) (w 0xb8405683690a6e 0x2ac021854881f7 0x5e43428935121e 0x1bdc37e86ff0cf6))) (q (q (w 0x99c537832f0506 0xf9c04882bd1d5a 0x228c42f87b1106a 0x58c2fc815f100a) (w 0x27f4174404385c2 0x11342088267121e 0x5e437381a7010e 0xaf442040ab8d4a)) (q (w 0x13a440d8baf0207 0xcbc6c785dd15ce 0x49e05586f71736 0x216c42f881d0e3d) (w 0xac407d8043024e 0x2b41b485350a6e 0x7fc38286868087 0x27dc2e38d8e81f7))))) (q (q (q (q (w 0x3ec05586f7065e 0x397c5fc852902c6 0x97412f80430a9a 0xda429a85370562) (w 0x1bdc197404384a2 0x216c74c80ab024f 0x68e13381a28157 0x3802021c0430079)) (q (w 0x10c01e82e105ca 0xa8c1e986908397 0x1f3c6e082c117ce 0x9ae41a88a308ca) (w 0x125424984fd0b35 0x25645ed89c50506 0x3246af85f505fe 0x9ac237885f057a))) (q (q (w 0x2014451883504ce 0x17e40af8e5f113a 0xace170816319be 0xd8650789170761) (w 0xbe417f86c51149 0xdbc452436586c2 0x1de4237831b0fd6 0x99c135836510be)) (q (w 0x227440288a3106a 0x46c3fb426b9cbe 0x11bc3e9411b975e 0x13a408d8bf90fe2) (w 0xd965db8c768237 0x14dc158854d1cca 0xa0c1bb43738a6a 0x19d449a82011566)))) (q (q (q (w 0xde6277880f116e 0x1bbc4878cf505d1 0x1b141bc43878db6 0x2ab417c8373070e) (w 0x68c08d82bd06c2 0x13bc27485c704ce 0xacc135871f09e2 0xda4021803d0396)) (q (w 0x2b429b85350562 0x21045d7883a8237 0x46c40d838086e7 0x1c7c27484ef06e6) (w 0x72c15985c704d6 0xda40568043007a 0x46e29b85350562 0x7e410c82b513fd))) (q (q (w 0x69c043824d0496 0x3a6442d83870cea 0x9ae41882671112 0xad620284950d6d) (w 0x15142a383a900b2 0x69c5808ab506e7 0x13c433a8739126a 0xadc0fc82a0870f)) (q (w 0xbe410c83370492 0x1b6c3778a0f05d2 0x11bc3f3424984ce 0x4540878249070e) (w 0x68c3e5826b09ce 0x220c40088891062 0x72c159811b1b7e 0xac422b8043007a)))))) (q (q (q (q (q (w 0x2b41b485350a6e 0x1f9c4a582f28087 0xdcc264411b9b1a 0x9dc08d84f10996) (w 0x153410e85290016 0x4540878a010496 0x24d40d381a5010e 0x14dc15886750e72)) (q (w 0x220c6df80ad0a6a 0x211c1b488891002 0x7aa0e5c4570086 0x19641574249811e) (w 0x3a6414884831256 0x2fb43b6814513b2 0x926444875d0492 0x176c072857f08f9))) (q (q (w 0xbe424183dd05e6 0x1d040c485450a8e 0x132c39d89430d46 0x28426e804f00b2) (w 0x4143e580f50492 0xac40d381a5169a 0xa6c40083690a6a 0x2b46df84f102fa)) (q (w 0x211c29b8277017e 0xad2027c4570086 0x15142a383a90732 0x265c3a084cb0992) (w 0xac402786a70d4a 0x200444185350a6e 0x36fc27883691112 0x13e05f80ad08ae)))) (q (q (q (w 0xadc74c8d0d0685 0x295c1c984831b66 0x8744c4804f022a 0x211c6df80ad06d2) (w 0x7e414d84570086 0x1661d88bf8809f 0xfb205fc2f9061a 0x15141d484950b56)) (q (w 0x10144cb87410996 0x1e3405086a70d4a 0x21c04e81a71592 0x2d6c10e804f049a) (w 0x71c4428bb7017e 0x220c29a82b10a52 0x10c42383691112 0x36fc27881cb0dfe))) (q (q (w 0x13e29b80ad08ae 0xbe418683b110b5 0xac4027854d1926 0xda444485350a6e) (w 0x72c37f8043108e 0x262413b811a809f 0x324c5ad854d0a52 0x10c423804f1b1a)) (q (w 0x13e29b85350562 0xbcc29482771311 0x251c189854d16b6 0x36fc0a781570fce) (w 0x14dc29a82b108ae 0x8741388628817f 0x20c40c4c95103fe 0x10c42380bf009e))))) (q (q (q (q (w 0xf8438f404f807a 0x209445240bf807a 0x2fc41a87eb10be 0x251c18683151372) (w 0xf46498a0101c6 0x310c0da87f0817f 0x72e2e38313062a 0x53c4a582110e3d)) (q (w 0x2d6c4c4827705e6 0x153472f85290396 0x2b41b48189017e 0x14d4158804f007a) (w 0x3b7c3e240bf8a6e 0x6a20c4c8551b6e 0x151c2cd83d30506 0x92633a8935144e))) (q (q (w 0x1e1c1978b8f0c61 0xc1c150c2490dfe 0x215c24a8493138a 0x210c5f080c916d2) (w 0x213c3fe818908de 0x1c7c0b0882b10aa 0x357c18f8c488193 0x1c7c06485f30bea)) (q (w 0x215a064c8551096 0x62627484ef175e 0x62438f80c9013d 0x2fc4258c0705ca) (w 0x14dc158804f007a 0x10c05683690a6a 0x1c045f0832e809f 0x151c082874b0d0e)))) (q (q (q (w 0x1e9c0c483e7042a 0xf412e825f1086 0x9444258847180e 0x72c29482f4817f) (w 0x1c4410f854d1de2 0xf40da85350562 0x10c05f871f029e 0x13c29b8369015a)) (q (w 0x261c11f86288193 0x24fc445831505e2 0xac41388b390236 0x13c05f82510a6a) (w 0x222429b80ad0086 0xf4166885b06d2 0xc5444541b58192 0x167438342af8de2))) (q (q (w 0x252c1448eda8567 0xad63888c0905e2 0x7ac0c9865b104d 0x3d40a285910b9a) (w 0x2624686858904ee 0x197415a823f043a 0x222429a85370562 0x14a45db804b04ba)) (q (w 0xbe4157404b84be 0x1554159854d0096 0x120c24a849307d2 0x24d42a285471b72) (w 0x1bec37f879111ae 0x3a6442d832f0df2 0xac412f825d0f5a 0x13c05f82510a6a))))))) (q (q (q (q (q (q (w 0x220c29b80ad0086 0x6d41b480c91112 0x53c573404b807a 0x97c10f87b10e22) (w 0x12c72f887f007a 0x2b4021804f017e 0x140a025c53706d2 0x2440a7827d144a)) (q (w 0x87c3d8885f0e22 0x228c01e825f04ba 0x3261288e5f10fe 0x53c13e81030a05) (w 0x2ebc3888a051c86 0x13a410f881b18de 0x364a07ac03d09de 0x3d42a681cb06ca))) (q (q (w 0x14d4158825f04ba 0x32402584e904a2 0x13c0568043017e 0xf42e3853706d2) (w 0x1534294811a81eb 0x196c01e85bd1a6e 0x3d467087e7062e 0x12c27480c909e2)) (q (w 0x2b4021804f017e 0x14d429b82b106d2 0x12e47f8d8e8087 0x13e18f852518ed) (w 0x2152056c65d1679 0x2fe0a78163176a 0x32642f81631085 0x233c04a85d10239)))) (q (q (q (w 0x38da07ac2011212 0xbe442682b702c6 0x3b2419d8895067a 0x33b416680bb0212) (w 0x6b475c8daf0fa2 0x238414681468207 0x2c58280f30242 0x6b47358d2b02ba)) (q (w 0x30c4858907007a 0x226c02182b10206 0x219a08dc5350a6e 0x9bc3038b0f0bea) (w 0xd4c1d183570452 0x2c21e8b050d8a 0x1b9c695815d0f1e 0x242c01e8a0f1cd6))) (q (q (w 0x10c15881030186 0x14d429b889b02c6 0x1b1473541038236 0x46c08182ff115e) (w 0x14d402180c310c2 0xf46498e6a8207 0x241c081884d0626 0x40e29a80430186)) (q (w 0x14d401e82e51cd5 0x40e29a8103106e 0xf4081825f1091 0xbca081c0430a6a) (w 0x6b46d282771c32 0x46e0818043000e 0xdc040823f0169 0x38d4604846d11c2))))) (q (q (q (q (w 0x3f409280450286 0x369461789070016 0xf402181ad1092 0x241a01bc11b0a6a) (w 0x6b401b89ed1b4a 0xde29a803d0086 0x46e12d846f1b3d 0x38d208ec1ad0676)) (q (w 0x242a090c125008a 0x14d401e811d04be 0x51a092c0430206 0x14c040840111c2) (w 0x6b427484ef01ae 0x242c29b8e4b006e 0x474686890701fa 0x14d40218103007a))) (q (q (w 0xa44585835280a7 0x3944708147187e 0x35c03181990102 0x242c01b81ad0a6e) (w 0x474686890701fa 0x14d40218103007a 0x1ac3b5835280c7 0x149430383570c02)) (q (w 0x51c61f800b05b6 0x242c6e681ad0242 0x58c48380fd024a 0x2ec1338d0d1c96) (w 0x4ac29b82b111fe 0xdc29a803d023a 0x10c081806300a6 0xde09280631256)))) (q (q (q (w 0xf0c02480ff06a5 0x90405a81951696 0x2403f80991906 0x241c4858125006e) (w 0x40c02181ad023a 0x30a004c535007a 0x180201bc03d0236 0x181c277826702c6)) (q (w 0x1ab41ab812b0176 0xa5418f831312b6 0x241c72582f9050e 0xac40818009006e) (w 0xa3429a80430a6e 0x6b46fe40098012 0x10c00480c4806f 0xa1421740098a6a))) (q (q (w 0x1ad437a40438522 0x197a029c0090c4a 0xf2031c6250012 0x4ac426406b8222) (w 0x26610188ae80ff 0x157404b83831819 0x1f8204bc0091456 0x6f43db40b58366)) (q (w 0x33e0678bf88187 0x21a206bc2090dc1 0x6f42ee40ff925e 0x25e04b8c728207) (w 0xcd208dc3191c2d 0x385c08d81ad04c2 0x1f4a08dce1705ae 0x1eda08dc11b0376)))))) (q (q (q (q (q (w 0x46e42e811b037e 0x189430c8ecd1125 0x48615f8630823b 0xf2092c0090c35) (w 0x1504363412b8502 0x2b740a7814a8287 0x22f4194874b0d5e 0x295c3f8811b031a)) (q (w 0x18c4498119113e 0x2eca0a2c2cd1076 0xc8432c88bb0be6 0x13b42aa831d0eae) (w 0x151421a84e91b26 0x258c3a0836b08be 0x1a945578ab111ae 0x214448181630d52))) (q (q (w 0x22c452b87f1028a 0x18c44981190236 0x51644f82cd1076 0x120c24586171175) (w 0x5160318893028a 0x55c45d820b0fe1 0x364c39582a90916 0x20ec08c811b031a)) (q (w 0x227c0a28407059a 0x1fc20a5c0631126 0x364c27882b71576 0x99c0b18e451a7e) (w 0x514203814b10a2 0x224c08c811b113e 0x516166883b00c6 0x1ba450782f919c5)))) (q (q (q (w 0x2b7469f86a7056e 0x99c03188930236 0x52e166883b10a2 0x5543f881d51b0d) (w 0x52e428814b029e 0xa9c6ad830101ad 0x1ba43398741141e 0x394c35386a90d4a)) (q (w 0x14643f881551b52 0x22c4404814b09d2 0x46409883230236 0x99c0a280631126) (w 0x35e166883b10a2 0x33da035c06b0f6d 0x2c8c2a4836b0036 0x2d4402a811912be))) (q (q (w 0x1b6c49a872d1a7e 0xb2a0a5c2671612 0x1fc20c9c2a70412 0x20241b7819588de) (w 0x20ec42882671162 0x35e06b88bd059a 0x1884230836b0a91 0x356a0d9c4fd0c16)) (q (w 0x5bc45d829f09d2 0x46c0ea820b061e 0x51406b80631126 0x4640c98d3e836b) (w 0x6fe56e86a90ce6 0x1d419c81df0f6d 0x3bc0c3818505f2 0x1b940df82690a86))))) (q (q (q (q (w 0x4c419188090d1e 0x20ec56e86a70d3e 0x1d645d82dd059a 0x6161f48a7d0f6d) (w 0xbc411381711311 0x3bc0c382f905e6 0x6fc006800104ca 0x1884371868d00ea)) (q (w 0xb740c285550696 0x122445d8759090a 0x1fc45a1890d0a02 0x1a9434f8741036a) (w 0x46c4588add0d4e 0x224c08c81310646 0x22f40a282cd1076 0x603180d7031a))) (q (q (w 0x36132830d05e5 0x1d608c81931611 0x1d2035c08d00d5 0x1ac5e086a90ce6) (w 0x82c3f885fd001a 0x46c404848b1176 0x4c4166883b0646 0x53c03180d71126)) (q (w 0x150a006c6e50002 0x118402a840b0036 0x1abc3938bc11646 0x4642a2874b0e82) (w 0x20ec08d8809001a 0x40318893059a 0x22ec2fa8ed8801b 0x224c08d82b705ba)))) (q (q (q (w 0x18c06b818d117a 0x61e30e8884811b 0x20ec08d848b1ab6 0x64e0318893059a) (w 0x20ec08d81870a89 0x61e0318893059a 0xbe40c583b90c9d 0x1d413282f301de)) (q (w 0x1ac2d986890dbe 0x1a8c36e87911782 0x151c3a587430d5e 0x61c2428621030a) (w 0x82c3f8815302a2 0x3404681931176 0xc8c08d88b11012 0x224c09882cd1076))) (q (q (w 0x18c06b818d117a 0xa7a006c001029e 0x14043f881d5061e 0x40a7800d09d2) (w 0x18c06b818d117a 0x3628081948003 0x3445e80010e79 0x854442400d89d2)) (q (w 0x22ec01e81110f6e 0xf641ae406b8916 0x104c1a485d10e26 0x202402a80030e46) (w 0x42308bc10036 0x1d2c3578add01a2 0x1c9c22f81450986 0x3408d85450e82))))))))) (q (q (q (q (q (q (q (q (w 0x224c166883b0232 0x464006806b00c6 0xb3441d80631126 0x14ec30d8c628003) (w 0x43e984971176 0xf7449a835a8007 0x1b7431c86d8801b 0x151476c874b0be6)) (q (w 0x53c0d1885080ab 0x1b74668885080d7 0x17cc39788bd1436 0xb0453587170a46) (w 0x20ec00087d3021a 0x14043f84075859a 0x6340b788bd0622 0xffc270814f00d6))) (q (q (w 0xb0408d853b00ea 0x15344988893021a 0xc54988bb095e 0xb3441d80010fa6) (w 0x3b64296874080d7 0x12bc03584e90a8a 0x22ec16080030236 0x24c4449810d1526)) (q (w 0xb3441d80010fa6 0xf3c1e985588007 0x2214035c61d06b6 0xc29b889318c6) (w 0xb3441d811b0a76 0x2902001c0010fa6 0xa043a588510d5e 0x46c29d8d9b0652)))) (q (q (q (w 0x43e98003113e 0x135203ac2cd1076 0x16c36d8cd102c6 0x1d41608a55001e) (w 0x227c08d88b11012 0x1f4c449810d0006 0x18c166883b0002 0x125c09288ba8007)) (q (w 0xc0008c630fa6 0xec2000c03d0a76 0x17cc380865905f2 0xe2a488e70e96) (w 0x17cc2fa8b771179 0x1c541f58604801f 0x8cc10381f70616 0x1c0436e89f7054a))) (q (q (w 0x29cc31988e70f12 0x22c44048851001e 0x46c31584e90536 0x3e3f8800110ca) (w 0x27dc31a83dd1509 0x24d437b877f0a92 0xa6c66886db02f2 0x1d6000811b0c56)) (q (w 0x1bdc3bf8a8713ed 0x23631580010236 0xa94352811b1981 0x34614d808d02f2) (w 0x8342aa87570b25 0x1bec46b863506e2 0x5e415280d1065e 0x22f400183dd011a))))) (q (q (q (q (w 0x3c0e484fb09fe 0x13a414d88b100ea 0x3e00088650236 0x21444ff820d0b25) (w 0x22f42aa87571756 0x17cc2fa8371075e 0x18cc31a85f70a92 0x1bfc0bc88d7126a)) (q (w 0x13a445886f70df6 0x2ca404640758236 0x46c36d8179126a 0x19a435e8810811b) (w 0x99c068c9ff040e 0xa6c04688b11012 0x52408487d2811b 0xf744da85db071a))) (q (q (w 0xc2008c77052e 0x46c04688511756 0x944082800110ca 0x138c29b842a8007) (w 0xf2c1df80f909ca 0xf7446c85c506a2 0x19bc2fa816f11ce 0xc45e8d93135e)) (q (w 0x8cc17c800f09d2 0x1d44fb88650762 0x408d862b0536 0xc40b78b6a8007) (w 0x25640e488470fce 0x6ec26188010576 0x21f408585331102 0x12c4bd400f8012)))) (q (q (q (w 0x211c3808d8d13da 0x13a432488f10f32 0x222c1b68a830ac6 0x174c2dc8251008e) (w 0x97412f8ac510b6 0x1f9c0eb80250bb6 0x15346208af28097 0x1d602380090cba)) (q (w 0x12c3e5810b1499 0x176c12e885b16ca 0x21fc203888b004a 0x2224004887d0a66) (w 0x1d401e804703e6 0x28b42258ec68097 0x197403a836d0096 0x23613382a68097))) (q (q (w 0xfd426d89cb0c81 0x14e206bc65d0116 0x120c5b940ef8012 0x4460048c5d01f3) (w 0x296c45180bf0a3d 0x2fe00480650922 0x101c45583d503d1 0x1aa4451888912c6)) (q (w 0x14cc05f84910216 0x44400480651bca 0x32dc468823c817f 0xf428981ff020a) (w 0x1f643e3816305fe 0xb3400280bf0f9e 0x379429980470cba 0x19b205fc1110012)))))) (q (q (q (q (q (w 0x101c0b188ab07aa 0x1f0208dc8a31112 0x1f3c3ec890319ce 0x32b4681811b0922) (w 0x14cc6f28065017e 0x2fe0048111008e 0xf403cc21f00f1 0x9c40048d1f024b)) (q (w 0x9c409283808263 0xf403c8df2824b 0x49424887cb0b8e 0x1e600482710262) (w 0x352c07185c31295 0x101c68787f5007a 0x124445188c30702 0x1162071c00900be))) (q (q (w 0x37cc0e383e50aca 0x101c2fa85c7007a 0x1f5c3e787d90f96 0x1e4656805f01c6) (w 0x4442998047017e 0x8ac1bf40798012 0x38e2ca85ae817f 0x398203cc0790906)) (q (w 0x4ec3fa4125932e 0x38c2488e09035e 0x6b42b180090282 0x444241802500f2) (w 0x303421e83c681c7 0x249405d87bf059a 0x4ee20384e90f46 0x1c44060826d078d)))) (q (q (q (w 0x4ec6f2821f16c2 0xf43e98b730fae 0x1f3c3ec87cb0b8e 0x6b40a0856301c6) (w 0x14cc241800900f2 0x1e60888047004a 0x347a060c0350701 0x1b2406040e3806a)) (q (w 0x14cc07184830922 0xd43e9413b8012 0x14cc09d87cb0b8e 0x228a03cc0790222) (w 0xf8401e411197ae 0x194c430413b94b6 0x347c03d803c828b 0x18420a8c00900ca))) (q (q (w 0x57c38086af0d32 0x6161ad8aaf0e96 0x61e434812d1111 0xf42a683551b61) (w 0x236439385bd08c2 0x2920c5c2c7016e 0x1964288851907e6 0x17cc380845105f2)) (q (w 0xf741ad88e70e96 0x211a0c9c2c70316 0x15c5ed82ff025a 0x2ec20c9c2c70326) (w 0x114417c865909a2 0x239c3a585f30e02 0xb1c0c583dd06b6 0x62e16681870326))))) (q (q (q (q (w 0x54020867d0d19 0x117c23080c701e2 0x13e419781350272 0x239c38086990e4e) (w 0x7243c4877f16d2 0x62c02b8dc90bea 0x561668187058e 0x5408286870079)) (q (w 0x5603c815101de 0x118431a85911c4d 0x7fc227872f0f12 0x22b408582c7007a) (w 0x1e40a880d5002a 0x5e41ee80b6802b 0x2da020ccd1030a 0x32415540c78e4e))) (q (q (w 0x1ff402d40f190be 0x13140b1856f119a 0x1cac70782ab1142 0xebc0a5405b880e) (w 0x1b6c49a82ef06b6 0x227441a884b19a2 0x222202dc05b100a 0x1d220a5c83f00d6)) (q (w 0x1f7c415815514ea 0xf44c88319061a 0xadc1608e391062 0x5402f814b1a06) (w 0x211a0a8c0790012 0x220c40088310082 0x340c02f8079025a 0x1ac42340418012)))) (q (q (q (w 0xf9c332418b9056 0x1bcc0c188e70fbe 0x20ec12e86b300ae 0x20c441685c7007a) (w 0xd6c05985448327 0x57c34b89350036 0x220c40086db14de 0x2fdc66882670346)) (q (w 0x1040c5819300d6 0x17c077814b1a06 0x54403c8009002a 0x236400686fe8083) (w 0x1b2a006c5bd0eca 0x39641aa837b018e 0x342a683151b3a 0xbe4007400d8cba))) (q (q (w 0x20c4006805717b6 0x3bc0a58d03025a 0x1e4004801500be 0x20ea006c04102a2) (w 0x20b42e3803d127a 0x99401840c79062 0x634175817d13f2 0x31c035880110b6)) (q (w 0x1e402082e1001a 0x130c004801500be 0x29ba006c15101de 0xc65fb826707b2) (w 0x1bdc6e48e950251 0xf9435486a511ae 0xb0401e8031109a 0x22b441b8e6b1102))))))) (q (q (q (q (q (q (w 0x5402f8d03001a 0x36062800900f2 0xb1c14740158562 0x31e32e80ea8083) (w 0x197429f8aeb0955 0x24032822304fe 0x4a60c3889681d7 0x3ae00480eb1a3d)) (q (w 0x104c21a84371db1 0x118400d85430e4a 0x1c9c0af815b16f6 0x2d5c05b8a5b0352) (w 0x2004423818507ba 0x42c09680411106 0x35409482c701d6 0x1e400480150986))) (q (q (w 0xf2020c2cd001a 0x10473580c7818e 0x1061668eb9001a 0x105a075c53f0f01) (w 0xffc75941298a7e 0x1562a280550e82 0x546274839b0421 0xa942a280130c29)) (q (w 0x1a6436e87410272 0x2d3c397872702be 0x3aa009c6cb1562 0x231c1f240eb8cba) (w 0x1a744c841399d2a 0x20b401e853f00e2 0x17c5fa8831025a 0xd5407540718012)))) (q (q (q (w 0x5fc2a2417d8582 0x1a643a081350066 0x4c39787270d5e 0xb043658ab10ab2) (w 0x6c67b87168027 0x2b745e0872702be 0xdac1d78b57120a 0xce160818507ba)) (q (w 0x1cf411c857918fd 0x62c0198bf904ba 0xf432e83550f02 0x4c0be805509d2) (w 0x1ac26188831002 0x340c038814b0582 0x24020805f002a 0x2eaa019c079001a))) (q (q (w 0x5bc11a41358812 0x13a401981351b8e 0x1c403582c100aa 0x17c00680790296) (w 0x10400480151a06 0x106c21e83528067 0x156404885cb0f66 0x3ac01e8355064e)) (q (w 0x22041608e6b0a7e 0x340c01988ad106e 0x17c0068079002a 0x3606280090082) (w 0x2402f813100c9 0x233c09d8854802b 0x1e14397810b0d5e 0x35471c40339146))))) (q (q (q (q (w 0x210465287de8083 0x10202ac107106a 0x37244524041858e 0x1c6397878917ae) (w 0xbfc062cd991095 0x3ae078832b132a 0x3ac01e8e9501a9 0x10403887010d5e)) (q (w 0x14cc00a8033008e 0xb340048079001a 0x2401980550216 0x3400a80470a66) (w 0x34299803500f2 0x4341f280ea81e3 0x3144ca40eb8582 0x31412e898c818b))) (q (q (w 0x334447481f901d6 0x1c438086af0dba 0x24019803d0582 0x3c408680470a66) (w 0xd403c800d002a 0x3fa019c00d0a66 0x21aa038c1ad1bfa 0x1046cc40c58372)) (q (w 0x26fc7318db081d7 0x3c63bf8355007a 0x4140998dc911f6 0xf1420380c501d6) (w 0x5040238079059a 0x1c400685330012 0xf1407580c481ff 0x1c40a080470a66)))) (q (q (q (w 0x3400480ff1a06 0xd40d6803d16c2 0xce00685330066 0x3992038c0091a3d) (w 0x42c1c08e5f01d6 0x39941608d98818b 0xb3468180551cbe 0x14cc0048381018a)) (q (w 0x340198071008e 0x3429980c080ab 0x25b460340c180aa 0x397c7328bf900da) (w 0x7142998047000a 0x301c0a7891e818b 0x2dc4b68e9d02f2 0x397c7328bf916ae))) (q (q (w 0x9402080c5020e 0x1c406080470a66 0x3402a81c500f2 0x6e45fc40418066) (w 0x1c408580330082 0x2afc12640418066 0x279430681f90d5e 0xf412e82390b22)) (q (w 0x3040238bf50582 0x340c03c803300e2 0x340048041059a 0x2ff2006c041006e) (w 0x18cc13282b71996 0xf43b7877f0cc6 0x2f5c2fa87290e4e 0x1f3c3eb8035080e)))))) (q (q (q (q (q (w 0x23ec07886328067 0x101c2fa8ea5056e 0x243e687d700f2 0x340c01a800d0fb2) (w 0x11c3ec8033020a 0x1f3403c87cf01de 0xce00687c70012 0x7fc04385750f39)) (q (w 0x116c01e81a91426 0x1f4400487cd00f2 0x6a2020c00d0766 0x15622d861d1a9a) (w 0x19cc4b181b108bd 0x1043e1407191ae 0x243e6807900aa 0x14cc1d987d10f96))) (q (q (w 0x10600687c70066 0x2468181051d49 0x2de02085bd1006 0xf43e287011d29) (w 0x2f6c31982ff0f12 0x1f5c03c85f500ce 0x15c063800d0766 0x1040828d03016e)) (q (w 0x1f1c00480330a66 0xc6c3b44033801a 0x86a020c033007a 0xf44cb8b611682) (w 0xd42038bd70e52 0x1f3403c8d030a72 0x1f6401982cd0012 0x19e00680410f9e)))) (q (q (q (w 0x1efc5b081d90f39 0x152448683e7007a 0xb343e187d70c3a 0x1f6429987d11c76) (w 0x3400487cd0082 0x1f2c019806700f2 0x1f2c0068d61001a 0x39d45e6400d801a)) (q (w 0x10606f8cca8067 0x31e431f841b0b01 0x12741fa856b05a2 0x14cc00680090cba) (w 0x2de083834680cf 0x136c25e89cb0711 0xfd406b808b0886 0x14cc00680090cba))) (q (q (w 0xf402086868183 0x34077800505a2 0x26dc3fc40418012 0x296c0b08610818b) (w 0x1c0435786990576 0x20ac42187fd109e 0x42c5eb8dd30e5e 0x19d437b8610818f)) (q (w 0x1b6c0bc815f0d2e 0xaec1338cd1155a 0x227442f88351096 0x31e08580c7100a) (w 0x113a06bc3ff11c5 0x354400f40df943a 0x10c217864104ca 0x19cc4b1845f07fe))))) (q (q (q (q (w 0x341fa80790cba 0x39944c08e5e81d7 0xd45408bf9180e 0x341fa80ef008e) (w 0x19402080c70216 0x2a02020c0790012 0x31e10f8c6f1812 0x31c078c59500e9)) (q (w 0xf400680ef0082 0x66c2bd808a818f 0x154c51683cb0da2 0x2cac5a985cf0b2a) (w 0x9432e80350d92 0x3bc1a3808b808e 0x1060068041018e 0x216a063c1910019))) (q (q (w 0x2304426400f801e 0x15c007806b10c2 0x1b4451780c5003e 0x3403c865d0b2a) (w 0x19408580410a66 0x1534738400f8012 0x31c2ca800f145e 0xf4004800d0cba)) (q (w 0x16542638820801f 0x3c006803d0012 0x370c1cd8056801f 0x1bec35484cf15c2) (w 0x3ac09682bb0086 0x301c7358bf50c7e 0x44033859517f2 0x14cc006865d07ea)))) (q (q (q (w 0x194085800f0082 0x3c02080c10012 0xf1a008ceb9001f 0x34008802501da) (w 0x198401e400f801e 0x3c008c00d05b2 0x10620d842e801f 0x240828b9d1a05)) (q (w 0x31c3e14043801a 0x16540218055007a 0x1f343e3800d00f2 0x1f4400787cb0012) (w 0x46008800f0b3e 0x171c3e981db0019 0x3600780110f96 0x23f40b8817318a9))) (q (q (w 0x1c42007c2171a96 0x4610f81a5029e 0x10e0fd85410d81 0x1532033c32500dd) (w 0x28645e688ff00e6 0x3401e81ff0a72 0x1e9a035c65d0012 0x1a422d825f1426)) (q (w 0x211c34388ff020a 0x35400480651912 0x1be006803d03fe 0x3e1cb848b001d) (w 0x3413882cf1991 0xbfc493406f80de 0x9441278057010e 0x41403482211892)))))))) (q (q (q (q (w 0x1a1c47f873112ba 0x153432e81ff001a 0x2432e8a19179a 0x2132034c1ff001a) (w 0x1a40378e6b00f6 0x2429c803d01aa 0x53c4d18ccc80df 0x1ce418821f1a96)) (q (w 0x16cc0fb82fb13ad 0x33ac0d481170a82 0x57c3a587010d5e 0xf9c39f854902b6) (w 0x1fec41c84110f4a 0x134407440799062 0x404148828508aa 0x15a03dc41d001a))) (q (q (w 0x2c43ef8ad30306 0x1ec0a3814903a6 0x2c141a9800b0202 0x97c21e815d1a56) (w 0x2402f800d00f2 0x20ac0738105003e 0x2fd4416883100e6 0xf441f883712ea)) (q (w 0x24037805f0a72 0x211c02a884280e7 0x1f9a03dc1191912 0x53c0c08cd905ea) (w 0x356c2a6825105f2 0x3a54197832b034a 0x1c437d86a90e8a 0x46402a88891d32)))) (w 0x58c00900be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128655813328993),(1,4746383463504526401794694638403639),(2,123710024900743),(4,1827031),(6,1826968),(7,614085967411963209212628770903),(8,10552596058890377101334),(9,1349331213576586159108473548230447996395003926),(10,1826902),(11,53337808894540999463727531619107684367),(15,14564114486),(18,15101321425),(20,96218408689799),(21,1414163272303001611),(22,284745856294081232413839851546),(24,19109437506878732317551123123868475414),(25,1108009767509876870),(26,129207717544050),(27,1581089),(28,24846642980788760655433109750088442959771933483022),(29,693282995252667918627511648273),(30,174),(31,343042014917211998935973173808766475468940),(32,9076897082984996683890),(33,1475915184975137292294),(35,16980386015),(37,1044958823574298702),(39,16980181149),(40,75264192524140601371189414),(41,119861197004935),(42,240186967199484584106117038102),(43,138553432170620),(44,96722699510154482982248480),(45,167636614816232281719457502895606133460501026836783126),(46,1112517212877742250),(47,14362787926),(49,215),(50,14362820694),(51,6368961373795884011951493940174897),(52,552187452962200027691091451936),(53,8265145748354633965683),(54,842273746169413746),(55,9150593989484296953888),(56,1042382087327481035551121268758),(57,74961665961860308448755744),(58,1053969871254839411),(59,36573216069578322816008206),(60,30242857870700571154309146187187798048),(61,41210611658979982150302935326646525984),(63,1008911882129981473),(66,1139539913374588961),(68,8228234247457905778832),(69,75263934310266411645378674),(70,11437499272096353927190),(71,106115422871705),(75,74357239923035793500930205),(76,1135030264285593633),(77,1116976275706552375),(79,119859250954267),(82,1004423125910388880),(83,1013430877135962272),(85,337592013149301664140543810773188457267226),(86,122607828779158),(88,2765595968394355906756771255693468136305516576),(89,25577393817150391245278141298661327990851740188678),(90,837755296960430113),(91,8302039241451532861494),(93,12214255649),(94,34563741446456073095415040207144231026),(95,18136064230721258248159254),(97,1053921484755968033),(100,981890284365807643),(101,86749098369333628722675744),(102,4612203968122623287321),(103,864771399314047009),(104,51509917561375751596319710005967552546),(105,916177787583101432530488442964),(106,1499200),(107,7784922363703542857742),(108,12953477295),(109,105563317452833),(111,1072149772228812642387820281878),(113,1013429777288020054),(115,29319698144468333020577814),(119,15034212570),(120,1121524965177024627),(122,47521746761534239977301491585189609490),(123,16980377633),(124,2039897),(125,1017936123614584966),(129,74960485185565614680776737),(131,123707273224246),(136,846825948315337126360306606102),(137,19109802600157536951424299379869368346),(141,5030577359834760422360209640652822),(142,1112517757935296601),(144,8296436495377361965758123587502114),(145,71032767134044328299028535),(146,15385102521464531795994),(147,1855518784363036704),(148,139103993282674),(149,8634085138928023609435),(155,129207314866290),(156,581888342202947987820316647456),(158,4462667441652123926058495919726737),(159,581898014015761143379503005719),(160,14362001441),(161,32038157726939636452900870),(162,614089292142457112030073479232),(168,9335106463464256446557),(172,38884340917427581238689006064270499872),(174,96768768483463),(178,222846737750257574251306500102),(182,8080462120541505069195),(186,981890281547448353),(187,981886985562406939),(188,3383607),(189,1013416029835419671),(193,309521584070576445756839034909),(196,8670807437506735988794),(199,105563586183201),(200,16711606447),(203,66498004295140828362399777),(207,12550758539),(209,36574249060222102464053273),(217,67797768039999964398932169738355474454),(219,30226244885683269355757574),(225,12953264273),(227,1058470171877269679),(230,1013412182954844214),(231,139103321694322),(232,623959260079304414858322509841),(240,1368199),(243,135805324107918),(248,203417369329699),(249,1135043453391888462),(251,1819509227992186914),(253,161630893957126),(254,64470093344386203849759068954793607185),(256,1288079526508888075),(258,8302039241451868405824),(264,1053962170041901149),(266,436899746691596305),(267,1116995523670302840),(269,8301904116418267545624),(274,12550643859),(282,102814874550386),(289,114852565094406981989965883),(291,792729752825061391),(292,4783645974150342695150915339024680305775869962),(299,3689637072059050033186),(300,8301953677454981931153),(305,62478746290120709115673485226734583862),(309,41209962542639666673559263128309727258),(313,136902956408977),(314,12282388594),(316,134154512982130),(317,710635617851608818881090895904),(319,102816619585650),(321,1751930493898776586),(325,299616552193149965110375399446),(332,86444911419900391755874318),(334,37783175050993312446734415),(336,6076945632623013962800026318120222603281936536335783666384906),(340,3394610782210772647958),(341,36574249204354882725953561),(348,1058448728514502791),(353,136904298659993),(354,2398346976348357214230),(356,1013409982253522998),(358,1581239),(361,123709957578905),(362,10588976087196347531296),(367,930967482795600556192342310946),(375,71284395073505132211378290059744043040),(379,62870636662092568835793031),(385,8671019173215984812207),(386,8302025743848535466137),(403,129207784661197),(408,117578587760863920963895313),(409,37783396492986988307603485),(415,1414166021082071069),(416,58492968948332319092419315865548873750),(418,67103352950437845417410695),(419,1013432524591038578),(421,1805998431794724936),(422,986406530055766216),(432,299616248522722925113529073690),(433,1044959371854135431),(443,14315123814493904920648),(444,71284962740797043295105438308400103447),(446,129207180533874),(448,16644915320),(450,139103993143472),(453,139103993290866),(457,2066283055127843782678),(458,4766915968734585979564082393727114),(459,1117021365481447511),(461,139102986150002),(463,999917328266477718),(467,129207583072370),(469,1013430876128878737),(472,11806461178467179749408),(477,1121525513590268071),(478,1058467422225785007),(483,105563317993505),(484,20106885878558996534003890481518559254),(488,47525012469669813685323423987828121632),(498,86446866914429972905386016),(505,14228791441),(506,16712114290),(507,1004408280489803840),(510,4766915968432169989640401739473011),(516,16980549746),(519,7505328435577908255056601729613842),(520,100065222246415),(523,139103993348314),(528,76473708680109533118013527),(531,120410684416114),(537,139103321989273),(542,13490315409),(548,127558181658824),(550,136349106503695),(551,130872677081342682534772758),(553,71334297747797115429912608),(558,3578961116714380795926),(563,26599578129825671523074070),(564,126035128903319903525101618),(565,15839338641),(567,12953297049),(571,8191336272207493537907),(588,8117553796212875288733),(589,123709823836320),(592,139103322202272),(593,1134992873239355453),(595,1135012669683630113),(598,126034796857414182844719159),(599,1818738),(601,6973589919925296857224),(602,139103321661585),(605,8265118743802991411376),(607,136904298406002),(608,123709487816849),(617,101167352119471),(620,869298093920854161),(622,23575307942155871548686342),(627,477898052143236709364678213654),(641,2398328957551801221134),(643,517249969361716922252418954640481151582236),(645,1013430325567782945),(650,16980336845),(651,121510733349021),(653,1062978716488294570),(657,37783396492984790827851801),(658,139103053611165),(659,5111781294601472406989464989786182),(660,124259243778183),(661,1013431426622922867),(670,14942407690241203429452),(671,15772442738),(672,1823976541990764550),(673,1841990940500246534),(678,15705333875),(679,123623216985037856403734538),(680,2023538),(682,1824012830304206920),(683,127558449897617),(691,23757406307),(692,14899667058),(698,96218408689806),(713,197919140020264),(716,8302034751047320739985),(717,1747451636638908488),(720,1837523629186318408),(721,123705259122711),(722,554655172902083275096796045326),(728,1116978477548396571),(730,554663031953063579293235757111),(733,1639370194860736556),(736,9335110967619747274927),(740,26106216526),(741,15772303474),(744,1769933346462318598),(748,864793393506025505),(754,13651113095329869389874),(756,579412155650027063224675123222),(757,1842004685469474822),(759,67405510492249023264899187),(760,579423041886100378984556101747),(764,119859250315291),(765,4503237210804313755287719671758870),(767,11812348039),(769,4021867635813772754988),(770,14942425704640249831496),(771,1117015865776078881),(772,66499000473371151367823474),(773,15053106169082507141192),(775,1751932692922064902),(777,105563585888289),(782,13023797680640209903648),(783,9297807598024261525520),(785,2535548817784198423395765091368994),(797,104878779481598909382877239),(798,14362001467),(801,119859249913883),(803,849264650346164774728439889952),(810,26297162198471876909645838),(811,139103322177696),(817,13651153631026661179442),(818,106113408614416),(819,1053944579198673031),(820,1747451633954258978),(821,122058676764705),(822,3210102802481504583706),(823,6490995069910369124448569723273248),(824,31905163512812197951481212663652155414),(825,3449143),(826,3514655),(827,3547451),(832,12987647367796375552032),(834,3481873),(835,12282355862),(837,36574286156377732552253472),(842,3449113),(843,3514649),(845,9076816015440911655046),(846,124259780763762),(848,614076294640027436117242904608),(850,3383583),(855,3547423),(856,1769969632091111458),(857,139103993077936),(860,1108009763550158962),(870,8302034746647529128081),(873,579423041849184339849221587059),(874,9298276029017134923869),(878,3547447),(883,3383611),(884,3416379),(888,14020088512500852293692),(890,1761394),(896,3547457),(899,27112849486),(900,999917878961684615),(904,12550750362),(906,3689569515315591921680),(909,3383631),(910,3481935),(911,3579082731498452025370),(912,3187027),(915,3383639),(918,3514711),(921,842273745968218226),(923,1135035759427559515),(924,3514715),(927,436897547668373521),(931,777502511240898437642916806682),(941,103366643810474),(946,96723400680084068257685536),(950,55616491349509745386061958),(952,3449203),(956,106115489980569),(958,1666451723256750181),(960,609134810942670958924904456214),(961,3088737),(965,26599578129825671523074074),(968,3416445),(969,96768433021074),(992,916113412467674390415538610231),(1002,15101255794),(1006,138554170278089),(1012,1135035759427330109),(1033,1794263),(1037,9150643526327190954077),(1039,916151799441142539984130727986),(1041,11812552846),(1042,309521584070553915114050027549),(1044,1135009921911193679),(1049,97024930938033243708383254),(1054,9150593986729276547159),(1083,128657894408225),(1091,1135012671697158205),(1094,299610809352780439751368302624),(1104,36573843362474465589395478),(1113,102815814008966),(1125,623987673119747942697870295062),(1129,139104060137642),(1130,7626810007714493832351594782195768),(1131,3449209),(1134,135255098335346),(1135,1013431975707672733),(1136,119311441690777),(1137,3247018815222586720270),(1139,36574286124865180886564896),(1144,37782916774043986778521632),(1151,1004403333962866826),(1153,10551947485560669921312),(1155,123158188490785),(1156,1288079525166710798),(1157,123158188392481),(1158,106390084357094681826557981),(1159,11437526296992653131814),(1160,11806479192865622130736),(1164,37782510824073876493189162),(1165,8154325639884241059904),(1166,6288161063098433647891450694131762),(1169,139103120662715),(1170,37783396492986989851140125),(1171,2398346971950310670350),(1174,309521584070576447957808676896),(1176,1818839),(1177,8117414157133615939737),(1178,3514721),(1180,1445708812874547232),(1184,4503237210805494513561964932472890),(1190,12802603403636021887036),(1191,139103322218696),(1193,29319845722916825407553568),(1194,36574286156372784414244886),(1196,309519768837001462063827255318),(1198,135252615291046),(1199,284752808613717738307371589654),(1201,3449175),(1203,3247018808625516986390),(1204,66196068168295132548989075),(1205,1292580925569687590),(1206,37782289463144991978422294),(1209,139103053766856),(1210,9150593984536427307062),(1212,9150593972441799458873),(1215,846779546028261515),(1227,3416411),(1230,12765664863547799822362),(1235,100617059385486),(1240,2398328957551801188366),(1241,1008926173768187931),(1244,1135030266030686301),(1245,287236849089221411937397956634),(1247,3383667),(1248,3039553),(1249,8634076146023963771018),(1250,37783211921949166198521888),(1251,64684246315537051739750414),(1255,981886983751221391),(1258,114852565094406981922807837),(1264,9150639008432972570679),(1272,129207784136843),(1273,1062972671053398160),(1279,11437499272096421175334),(1285,1441187618846343197),(1286,16980476124),(1287,11585073225236054728730),(1288,15839396041),(1289,1288072926284922897),(1296,123709890977992),(1304,13872496542762007986201),(1306,9866182799),(1307,12953452704),(1308,15101231313),(1309,1013431976446238880),(1311,123709756276889),(1314,12987052816778924777545),(1320,1139544861244612796),(1324,1878064273109434418),(1327,135252212392083),(1328,1013431975909130400),(1329,37781330205426611501801486),(1330,2028466290842674116885172300431366),(1334,8634076146574324023500),(1335,2066283061724913516558),(1336,11806479192865420607517),(1337,36574286084320138514333728),(1342,106115221364881),(1343,1058448728514551943),(1344,16712106168),(1345,123709622419609),(1349,9150404801458388541468),(1353,2040030),(1366,2066283061724913549334),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,12987052816778052313120),(1371,37782289463144991978422286),(1374,4611951758295341178894),(1378,105562780581921),(1386,2398342468350481932302),(1390,1288077325875019802),(1392,11806479192865622130720),(1396,129207783481387),(1410,129206375022737),(1411,792729753094414482),(1412,1396163716999209010),(1417,8191340768109532520602),(1418,1288061931168702478),(1420,1013431976244936864),(1423,15772115115),(1425,1540279456911474743),(1430,127557309046929),(1431,1135035764528775371),(1434,123617277192009961460531234),(1437,16980475997),(1439,102265051004955),(1441,12987070831177165439005),(1448,3209985700644520198158),(1460,36574286124867380446691360),(1465,2040024),(1468,9076622340865188372615),(1471,1108013066850345174),(1473,138554170474672),(1476,1818807),(1479,472917546581196834),(1480,136903761952921),(1485,11806479192865622065184),(1491,8191340768108727459987),(1495,16980467932),(1499,15168364745),(1504,1288077325875019790),(1508,139103993274572),(1510,1108009767509737606),(1512,12987052816778589241376),(1517,309521584070535900715876286496),(1520,9150449853955188408377),(1530,15704965174),(1532,15705047104),(1539,15704997946),(1540,12550873258),(1542,123709890822301),(1544,981890282352754721),(1547,127558450053296),(1553,8670987648018593210506),(1555,1112517766391840934),(1562,871585959133831136440144814112),(1565,8670969634721742692491),(1568,138554170417353),(1574,11812520078),(1575,986406529988247702),(1577,130307900383444),(1579,9150422813659485626426),(1580,9150404799260976144438),(1581,1117015863091470423),(1582,1117015867252736089),(1590,1134986279256858705),(1597,702640713217220636),(1598,1044946726463865003),(1599,1053944579198673062),(1603,96718677800160054364004384),(1604,9150593984536695742522),(1607,1116998271174115361),(1611,1013430877135913114),(1613,85221816000646),(1619,9150566931049000927325),(1637,101167352135855),(1639,1013416031379914905),(1640,11437499272096421175318),(1641,139100771729562),(1642,1004423126850265222),(1643,11812552870),(1644,1017936123144822919),(1649,12953551032),(1659,2028471242300489109506482273075206),(1660,117657945169943),(1665,117659959230487),(1670,118207768879242),(1673,197919140159528),(1674,129207314784426),(1678,4021867640759427334178),(1682,1058470171944280203),(1691,16980345011),(1692,1013430877135978650),(1694,11409866894),(1695,3209985700644520198170),(1696,986391134543888539),(1698,1013430325634900122),(1700,846816881224440323224990384150),(1701,129205167055002),(1703,123708011569305),(1706,3579060206902842753046),(1707,136903157735569),(1709,12987052816778924843040),(1710,12765709912188457246749),(1713,15704719384),(1721,206716307021912),(1722,981902378725490711),(1723,29319661151888348744646694),(1724,8634076146022420242579),(1725,119857237680263),(1732,16980467805),(1742,139102919393468),(1745,9150593986187843231944),(1747,4611951758295341178902),(1754,1117012566838542363),(1756,106394622395774242019573792),(1758,9298275989428407902297),(1766,123158187851809),(1767,36574249186331140179812377),(1769,34759975017706603835293718),(1770,8265145765399077544083),(1774,10552519497145680920598),(1777,5608458783280471924752),(1779,8043618171438351753274),(1790,1581216),(1791,9298167937122211668057),(1793,238046415077390),(1801,36574286205931623916429337),(1803,1053947873035296801),(1805,9335169515515353694236),(1806,9298023790046486437952),(1807,309521584070576447957741568032),(1812,986391134678147211),(1813,11585393033590585540658),(1815,684613669787197518),(1816,309521584070553915114385768480),(1818,972865490711134344),(1820,1116998272919207993),(1823,85771571175457),(1825,1134986279256711183),(1827,1581233),(1828,1053965470992777249),(1834,1400667868462891030),(1839,15705260122),(1840,12765664862997775466522),(1842,16913350780),(1843,1008926176184057889),(1845,15705309280),(1851,1450129),(1853,16980385997),(1855,15571108023),(1856,129205166981262),(1859,1139539913442304161),(1860,136904366014664),(1862,3357676757270472687630),(1864,66499000725603519577538694),(1868,1116998272918601785),(1876,1540278906820018231),(1883,3210102802481504583694),(1884,123158188458017),(1890,1860034480363323414),(1893,5821665632541562634455208732065824),(1896,105563586428961),(1897,1540340479806816278),(1898,1950106471165780018),(1902,1013430877136027860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452349 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f444b183cf08c1 0x2fe4008861d0d52 0x3c058886910b6 0x1cc08c8539007a) (w 0x2c6004806f00be 0x10840338b9b00ad 0x1a9427486e90dee 0x2f0453782150d4e)) (q (w 0x99c08c844d0f76 0x3062458889116a 0x3f40058e9112d1 0x74c1a980c58a2e) (w 0x10f40ae8b0502da 0x11743fa80c104be 0xe5c245859d10d2 0x14e4006803d0906))) (q (q (w 0x2c403d82670232 0x1cc004806f00be 0x2f4405184dc8183 0x6c0ad815f065e) (w 0x257c55686fb0e8a 0x222474c89c700e2 0x17c08c80551002 0x119c5e840a384ce)) (q (w 0x21a442d80c78c3a 0x2c403d80c10146 0x1bc02f80730232 0x32c00840b18012) (w 0x5e437b87648023 0x21344ac8cd100ae 0x21844bc8e6b0022 0x1cc08c80b1115a)))) (q (q (q (w 0x14e401e806f00be 0x3e407340118012 0x20ac42388430232 0x1262037c00900be) (w 0x2d0c22f87e707fe 0x1a9402b89630e82 0x17041de839d0d52 0x1534744407387ca)) (q (w 0x1545c880730163 0x2dcc24184b9003e 0x1ce004805f001a 0x3452060c01f16e5) (w 0x1cc5fc8b91043e 0x1bc060811916e6 0x34004819100be 0xf403480d480df))) (q (q (w 0x1ea2034c0090a72 0x15241ee83e71aae 0x30408c80550c3a 0x24037863d01f2) (w 0x28340fe805680ab 0x16fc2e482510f5a 0x2401e84bb04e6 0x167425884b91106)) (q (w 0x145c07c800d1722 0x99c22e87e70972 0x14e45b9863d0232 0x12e4058800d0012) (w 0x15442d883116e6 0x3401e806f00d2 0x15600880090a72 0x2f0417f826704f5))))) (q (q (q (q (w 0x2444268057106e 0x87c50682db00a2 0x9442c687b30432 0xeec1398d150b7e) (w 0x12c45c884490976 0x39ac2ca8b730972 0x15444788611102 0x3401e865d0022)) (q (w 0xaa2008c0090a72 0x1c4088405182ae 0x258c6a4805592c6 0x14e40b7871080d3) (w 0x87c00889070012 0x16b428d406f807a 0x164414540738b4e 0x1cc5e68b7f03f2))) (q (q (w 0x21406280990bea 0xd4c0b4841d09ca 0x57458285170016 0x122c12f843d02da) (w 0x6b4006803d0cba 0x240a081190a72 0x241c03580bb04ce 0x44037807f1216)) (q (w 0x1e0424180c480df 0x5a420e84e500e6 0xd9c28b800b06a6 0x10f40b6815d160a) (w 0x464037897904be 0x197429c806b0176 0x5040d6800d007a 0x181c48589070012)))) (q (q (q (w 0x1ae00888770022 0xf45b982731721 0x1ac008890b001a 0x1ae08c808c8023) (w 0x211c644829d10ad 0x374a037c0651096 0x197401940738232 0xce2a680050012)) (q (w 0x2294420890310ad 0x1f7a042c84107ca 0x23608388351aba 0x97c21e8b0504b1) (w 0x12dc5b940b1801a 0x316058803c8183 0x15941328a590d4d 0x1a1c07d82ad07a2))) (q (q (w 0x197400281ff059e 0x11c445803d001a 0x20a438840cb8022 0xf5473088cb029e) (w 0x1aa44cb896308c6 0x210404281190d4e 0x11c445803d0196 0x5420380110a66)) (q (w 0x21c7018776810b 0x88413289a70bce 0x23fc2b28105055a 0x7fc5e680ad059e) (w 0x1400680090cba 0x54203803d0022 0x329c08c8050815b 0x3aa2028c83f0fea)))))) (q (q (q (q (q (w 0x1ce414c808d07b2 0x1ddc3ba86af0e5a 0x101c02885f50bc2 0xf540a78124811b) (w 0x284c75b8d4b0d4e 0x101c3dd844d10aa 0x118a065c119007a 0x1abc3968bc107b2)) (q (w 0x1784073c7770eea 0x46409180cb0bea 0x159404680b1020e 0x5420380110a66) (w 0x32e01e80ad010a 0x379c29e80730fbd 0x2672074c4f509ee 0x159c3a780e9129a))) (q (q (w 0x23404f88870ada 0x2152028c40700a2 0x39a046c1190236 0x95459a40e78232) (w 0x1e9c04880771362 0x210c5f087510162 0x7c42f087c10ace 0x2342fa80e70efa)) (q (w 0x71c02881070232 0x14cc02380090196 0x167400a84070022 0x30401e80ad010a) (w 0xc12042c011001a 0x314c24184a30a3a 0x222422988a10d42 0x165408c8e9903e6)))) (q (q (q (w 0x216c02588310b22 0x11c012800d010a 0x2b400a84070022 0x1974002869a8097) (w 0x7e42f740858012 0x114c4aa8c070b9a 0x2fd408c82bd12b2 0x1d42fa8591010a)) (q (w 0x39945fc8381007a 0x24025854d01e2 0x540088047004a 0xd8408387de8097) (w 0x2e6a056c2ff124a 0x17d442585e31382 0x228c4bf826504a2 0x332c269895d0aca))) (q (q (w 0x7fc042819111fe 0x217c006865d059e 0x14cc01e8047114a 0x4e442540858022) (w 0xb0c45140cb92b2 0x35d406582b7057a 0x229401e8085106a 0x24025885f1cbe)) (q (w 0x440238533001a 0x2c43de404b802a 0x129c43581bd007a 0x148401f4085808e) (w 0x65c4e780610a3a 0xa2412f89a71c7e 0x332c269822112fe 0xb3c52f88ff12ba))))) (q (q (q (q (w 0x11c299800d0cba 0x4402580d503fe 0xce0088033007a 0xfe05a80b10f4d) (w 0x9429983030bb5 0x1ddc1328ed480c3 0x187c18985e105e2 0x97c71f81030f76)) (q (w 0x48c01f821f00c2 0x101c01980bb0aca 0x3402380c1002a 0x18602581bd0022) (w 0x221c05a85f51375 0x26ea05acc8f013e 0x58c17f87bb0c3e 0x2d40de803f0162))) (q (q (w 0x2ec042800d0182 0x11c00a804b0066 0x1840e380110a66 0x6aa01fc0110a66) (w 0x1c44231814f07b2 0x1dd410f86af0e5a 0x48c2f088430eee 0xcc05d81190aca)) (q (w 0x18600a84070096 0x44c31d8ae91cc1 0x1840e388430192 0xfc3ff88690bea) (w 0x167401980bb002a 0x3402580c1010a 0x184a01fc0110a66 0x4401f8ac50162)))) (q (q (q (w 0x3b4c2c7403f8096 0x25543bf81f90e4e 0x17d415e85910c62 0x39945fc838100ea) (w 0xf401f854d01e2 0x46400880470cba 0x101c02580330176 0x31472f4015802a)) (q (w 0x12c00a8c1102ea 0x32008c0110a66 0x11bc00640158386 0xfe6a7800c8067) (w 0xcc00681c30111 0x44006808f0022 0xf4008803f01de 0x5405280ee8023))) (q (q (w 0xb3c13a82ac802b 0x44006865d03fe 0xb6c1fa8a808097 0x2152030c011001a) (w 0x37a03ac82b0b6a 0x8467b40858dba 0x2c8c152854906d6 0x57c0bc893508c2)) (q (w 0x1bdc37f864709fa 0xbfc643888d058a 0x7ac3b640a5857a 0x2d600882348163) (w 0x109c005825f19b1 0x4429f85cb1a4a 0x102060c0ef007a 0x25cc20483f31a6e))))))) (q (q (q (q (q (q (w 0x4432e8b830bb6 0x31615e87808083 0xe5c1c08bf50232 0x199c66a80410af2) (w 0x19421e825f18fe 0xf402583f70012 0x224060865d0022 0x10603080ef001a)) (q (w 0x133c0ce83270105 0x30434e8d2509b6 0xf4008853f0b96 0x20e00680fd01de) (w 0x22600885190735 0x20ac4ba8079107d 0x6ca03cc065105a 0x642f5872f0e96))) (q (q (w 0x2144a9857303da 0x29cc4d88d77058a 0x301c15e811905fe 0xe5c5fc838117ea) (w 0x15c0048065007a 0xe0202bc0ef1216 0x4641cb8bf9018a 0x24032865d00f2)) (q (w 0x15e4485803d0096 0x94463f8b830afe 0x22401e804b00ae 0x2a02bc0ef0082) (w 0x97c28b86670c12 0x15c0e9816d087a 0xf402080fd01de 0x1040418011001a)))) (q (q (q (w 0x20c735405780c2 0x1eea020c0570082 0x20c202bc85514c6 0x292041c119027e) (w 0x375439940898916 0x38a45bc800b023e 0x44004865d04fe 0x296077800d007a)) (q (w 0xfdc05ac16f0169 0x30602080ef0022 0x9e2062c011074d 0x117c31983ff0be6) (w 0x214064c72f0f12 0x2fd41c08119057a 0xf4008800f0182 0x294004805f01de))) (q (q (w 0x284a007c041018a 0x39aa052c3e705aa 0x18402080c5001e 0x3c05a818e801f) (w 0x3e020801101de 0x3a020c96b1781 0xf4019808f002a 0x25b2007c00f001a)) (q (w 0x2fe41c08e65057a 0x2dc08c8c071cbe 0x2403280470096 0x440078533006a) (w 0x3400884bf007a 0xfc01e4015801e 0x5600a8033801e 0x44007800500d9))))) (q (q (q (q (w 0x21424180c8800b 0xf460682bd0ac6 0xd43ee808b0702 0x75c1028047004a) (w 0x1405b8119001a 0x38c0198015068e 0x24008800f0a66 0x91435c8b06800b)) (q (w 0x31fc09e80b90af2 0xeac12f80810bb6 0x303406180098ac6 0x197401a87dd17f2) (w 0x6b40238025001a 0x14cc0088347000a 0x5601e85c7001e 0x1f7460680090079))) (q (q (w 0x94006865d006a 0x4400281ad008e 0x54562800f0a66 0x440078347000a) (w 0x566b988b48013 0xfe12f83130179 0x9400680350186 0x14cc0088005035a)) (q (w 0x11e01e85c7001e 0x94006803f0079 0x3c0088005035a 0x241028047158a) (w 0x440078347000a 0x262b480058066 0x3604385750899 0x283a007c0051711)))) (q (q (q (w 0x21a441f88c305fe 0x9616985a28023 0x192019c005095d 0x1f3a01fc9030faa) (w 0x217c60881b905a6 0x1b5438f4047800a 0x124c124404b915a 0x24d42a28a450402)) (q (w 0x1bdc37f81890d4a 0x21443fe884f0eca 0x124c15040618b8e 0x2da41838161092a) (w 0x17d427789c50e3e 0x20ac5f0806110ae 0x213c3fe884310aa 0x206c38f4061909a))) (q (q (w 0x1c7a036c8ad0702 0x12a423b40819b12 0x1f4403287ed009e 0xd840d1812305fa) (w 0x58c20b8081106e 0x24c7464085800a 0xddc23d828307fe 0x120c24a811d14ca)) (q (w 0x414087811500ca 0x13ac5568d3f0006 0x2fd438f8267057a 0x21473588091162) (w 0xe00281630b8e 0xc430808117f1 0x3c030816300da 0x1b6c068832e8007)))))) (q (q (q (q (q (w 0x2ab417d83790dfe 0x210413382bd06c2 0x1c7c277880f116e 0xbfc1b0406d82c6) (w 0x1b445788370103 0x13bc38f406d82c6 0x22e430886b010b 0x58c001804b00da)) (q (w 0x134a001c00f00c2 0x1952030c25f059e 0x46431d84cd07ae 0x101c0b180610176) (w 0x19ac75c807f0c0e 0xf400180630282 0x1a945094003800a 0x195a036c6f70f4e))) (q (q (w 0x39ec5e48baf1d0e 0x18cc3a98d12811f 0x95446b86b10c62 0x284c4d886a904a6) (w 0x19426087a70122 0xb4c3e285a31c26 0x2d600287fd109e 0x2d43f08de71049)) (q (w 0x2f8404788570bea 0x210c42a88511056 0x2d600780030b8e 0x1f4a05bc08f0701) (w 0x27840d1815905a6 0x171c05b808f17ea 0xf5c26540b7800a 0x1ce41698909194e)))) (q (q (q (w 0x33437787d70cea 0x21a441f88c30022 0x3d205cc00502c6 0x275420687990d5e) (w 0x21043ef8051015a 0xb1c15e81070ff6 0x2ada028c1630b8e 0x1fec42087df002e)) (q (w 0x58c44383610656 0x99c0128aac815b 0x171c02880ad020e 0x9600280b902c6) (w 0xccc3e382d30fc5 0x94416886b0346 0x2d40b180b70172 0x960028003001e))) (q (q (w 0x6b433583fb0d99 0x1401e8003004a 0x213403d80648007 0x2441586f5004b) (w 0x54438f40518006 0x58c00181291cd6 0x214420407b80a2 0x1bd46ff4085906e)) (q (w 0x2b645b88af0792 0x46405ac6f500c9 0x2dc4b680ac816f 0x21404582bd02c6) (w 0x1440b1807b0096 0xfa025c0030012 0xfe50586f70d4a 0x301c01f81cf0fe1))))) (q (q (q (q (w 0x5c16987f0807f 0xbfc4b68ab70b46 0x58c01f8e650cde 0x301c4048bf513c2) (w 0x24025803517f2 0x5e00280030b8e 0x385c45483fb14c1 0xfe00281ad0252)) (q (w 0x172c21480e11c69 0x12e1a7837d0092 0x51c02280e1025d 0x3f446e8da3029a) (w 0x392429f804b0b96 0x18c0d685511d72 0x2c641a94045831e 0xd446f83fb1882))) (q (q (w 0x97c004803f008a 0x5c0d6866b031e 0x1401e85c70006 0x1fac1cf804e8007) (w 0xcfc0828d7503f2 0x5e43738cd113fe 0xaf413387650dee 0x141a00bc005106a)) (q (w 0x1e4432185eb0c16 0x4541b083750872 0x1a2c53989c50df2 0x17d4643895905fe) (w 0x20d415e8017114a 0x212c44e8805001e 0x11c73340179146 0x2dc04480b4807f)))) (q (q (q (w 0x226c4528009106a 0xfc00b80350252 0x212c42f8e5f1146 0xe0018805113a) (w 0x22244188c871115 0x197a004c85b108e 0x97c0554017800a 0x17e401e826b04a2)) (q (w 0x12bc0078003108e 0xb4c3094035800a 0xd400280db1b9a 0x18b425640038006) (w 0x1cc4818d3f0d4e 0xf7c27e8546806b 0x2acc2f5860a807f 0x151c3d087b5034a))) (q (q (w 0x25404886a5126a 0x249c37b86ff07a6 0x34a022c2ff1736 0x347432640478ace) (w 0x12e35387910c96 0x1d9437f89350d01 0xf6c1c7894080a3 0x1c6c49a83550a8e)) (q (w 0x1bdc37f870908fe 0x18944d8832f020a 0x1e0c3184073800a 0x12543118b8f0a8e) (w 0x18143ab407b91ce 0x1a2c4e280898b26 0x1cc129825500f6 0x239c0128483092a)))))))) (q (q (q (q (q (q (q (w 0x213c00188570bea 0x2f8441588550ffa 0x213442383e70122 0x21343d383e700a2) (w 0x3c42388551056 0x2b5470d8bae80a3 0x1d92039c7bb089a 0x14643ef8c7b1272)) (q (w 0xbe417e865b09d2 0x2844027407b8b7a 0x151a045c3dd18f6 0x22e58a808b1676) (w 0xaf41b081a10545 0x1502055c41104ce 0x2ac04540ad822a 0x1bfc3528179126a))) (q (q (w 0x16f403d832d0dee 0x14645d7407380e6 0x22043d980910b4a 0x944028800f00e6) (w 0xc28a85bd13e6 0x19fc117807c80e7 0xa0c17180a9007e 0x57c3738685126a)) (q (w 0x249c37b86fd0dfe 0x2b5417f8b9b00ae 0x1134461826707ce 0x1ee406883f0f76) (w 0x168405483b70a8d 0x124c2f58685126a 0x45437e86ff092a 0x140c4d8832f03a2)))) (q (q (q (w 0x22dc3de8c6d057a 0x11a03ec841101e 0x7d4391854f0e9e 0x180c1a585a10aaa) (w 0x2acc0af84f90ae2 0x69c378864b007e 0x1a944df8791126a 0x2e6c37b86f90dfe)) (q (w 0x1f603e82ff0bea 0x390c04081a10089 0x11603d807d0822 0xac03dc15b0159) (w 0x256417f87070dce 0x222c37b82670102 0x222400488311d32 0xc26180451002))) (q (q (w 0x19d41418330808b 0x94c03386ef0cd2 0x4540a1407d84aa 0x1f44ac89190117) (w 0x94c02b815f02b6 0x1eec22688c304ce 0x15e45a880d107e 0x1f623d84230015)) (q (w 0x57c39f84830e12 0x18940fb8541009a 0x194082810f022a 0x94c12a8b5114de) (w 0x22dc3de8267057a 0x2a60028841101e 0x108c28b8c3b0015 0x11fc384847b06be))))) (q (q (q (q (w 0x1e4055c0050c4a 0x284c58a81050fbe 0x1e9412982550096 0x167400187fb003e) (w 0x17d402882ff001e 0x8ac30281f680f3 0x15bc109837503de 0x1a2c48c8bdb138a)) (q (w 0x17d403c8267057a 0x15c00180a905fe 0x3c0288073008a 0x6844ac40798b3a) (w 0x104472182bd0102 0x1cc022805700f2 0x1e62ce800f00a2 0x2564383815f00f5))) (q (q (w 0x20c474c888b0102 0x11402b80791002 0x1cc028800f0b3a 0xdd43c88506808b) (w 0x1a2c02bc6f90872 0x321c55e8bdb138a 0x24417f85f504ce 0x1ecc457883712f2)) (q (w 0x11445388ad1102 0xc261805100e6 0x25cc5d74045801e 0x11a028c5bd08d6) (w 0x15542cd874f0e42 0x18cc01f8ab30926 0x115c4df88d7126a 0x9437b86fb0dfe)))) (q (q (q (w 0x213c00184c3065e 0x21542fa884d108e 0x2c1f982f680e7 0x1346278423082a) (w 0x221c18481d302ca 0x53c42b87fd0986 0x12541098088809b 0x17d45ed89c50d16)) (q (w 0x1ee305854680f3 0x69c04983d30a86 0x42455987c5009a 0x1d14082810f022a) (w 0x18c446b89550d52 0xf438a8213040e 0x9443fe884f0142 0x9403c8857060e))) (q (q (w 0x14442b85f500e6 0x21544158be1109a 0xc2ce884f108e 0xf6a012c045001e) (w 0x181404a83e306b2 0x179c2b3874f0a82 0x138427183ff071e 0x136002859d09d2)) (q (w 0x10ec11883e30c05 0x254c32688f10a8e 0x24d4171803f009a 0x1b9c38d89bf0f22) (w 0x1bfc0a7815f02b6 0x2e6c01686f70df2 0xb617f82670b3a 0x1e3c11b804d0c9d)))))) (q (q (q (q (q (w 0x1b9c38a871d0ee2 0x83c03386ed0dd6 0x53c17f82670b3a 0x22a026c15b02be) (w 0x13448c89590456 0x99c2ce815f02b6 0x159c207402d805a 0x151c3a8872509f2)) (q (w 0x2541e9810f0a86 0x69c0d28add0126 0x1bac33a89350ee2 0x130c01680110dde) (w 0x230c40688b50b3a 0x46444883f04ce 0x122c3a78723008d 0x13e413186050696))) (q (q (w 0x24d4378803f1566 0x1bfc4df879111ae 0x20e437b86f90df6 0x17ac03d402d8bea) (w 0x356a023c09507a6 0x2ac032897504c6 0x1f7c02381a9020a 0x235c1738ab302aa)) (q (w 0x1e543578677126a 0x8ac32587990f2e 0x2b841078715046e 0xbfc2fa802d1736) (w 0x20e43fd801f1082 0x2c4a016c59d0986 0x11e0028c3b072a 0x53c28182470e8d)))) (q (q (q (w 0x1fdc1cf8517008e 0xcfc0fc810500ca 0x1b9c4878cd11612 0x99c19786f702f2) (w 0x24ca026c005057a 0x74c1e9854709d2 0xd7c28b804680cf 0x19c537810508fe)) (q (w 0x23542418dbd0c4a 0x24d43bf8ab305be 0x81c4ff86db02f2 0xbe417d87150426) (w 0x203c15e82670142 0x5543fb814f116e 0x15040fb4047800a 0xb8c00e82070456))) (q (q (w 0x5e4373890f19a2 0x56c02383b10dee 0x203c15e826702be 0x24c0a1401d916e) (w 0x19d437481a70e8e 0x81c4ff86db0dae 0xbec08781150e2a 0x13400e8361155a)) (q (w 0x2842ce880f116e 0xaf4133803d04be 0x15bc2a1860a803b 0x56c0f78115092a) (w 0x2f6c34589c502be 0x17d4040891912b2 0xaf400e804785fe 0x144008802d04ce))))) (q (q (q (q (w 0x3c02280a1004a 0x13f467b401d8006 0x57c08a8663092a 0x25644df8bdb138a) (w 0x1bdc13382ff0102 0x20c474c81f31116 0x7444188010012 0x9402880a10022)) (q (w 0x26001800f008a 0x1a2c4e2815500ad 0x17d40408c8717b6 0x22bc41b897905fe) (w 0x14400488a7115a 0x130c0078045004a 0x172a004c0330006 0x46307811701ae))) (q (q (w 0x1c200ec11912b1 0x1e2c55740258232 0x122c08c85fb029e 0x354416806300ca) (w 0x216c43088690006 0x1f2016c0050012 0x18944708d0d068a 0x4640634045800a)) (q (w 0x51402280650916 0xe741d080d5105a 0x21844348003005a 0x2ac2016c00910b6) (w 0xf3c1e9859b0022 0x356c5e8803f09f2 0x20b40418d550c3a 0x21ac032848b01aa)))) (q (q (q (w 0xc016838b026e 0x21a442188630ffe 0x26004885b10c2 0x2af2008c8130005) (w 0x10f43fa88c3089a 0xb6510850f0a1a 0x21043fb815506c1 0x1be43c886f110ae)) (q (w 0x221c60b8251065a 0x1424287850d0b2e 0x1fd201fc4e91442 0x3346d387d705a6) (w 0xf40168baf1186 0x215441f811904ce 0x3b12016c00500ca 0x1bdc247850519ee))) (q (q (w 0x27140a9809507b2 0x1dc1d882c517b6 0x1ff442788870fc2 0x11642b85f50232) (w 0xffc56e814f1a71 0x1f1401285230d52 0x215c02282d318ae 0x1440364045800a)) (q (w 0x2f8408c80450eca 0xfc03288471056 0x240078813005a 0x743fb40458006) (w 0x12a00ec7df1516 0x69c56a825304aa 0x17d41fd84110f4a 0x1fec00f88410ab6))))))) (q (q (q (q (q (q (w 0x221c00e815506c2 0xf64293401d800a 0x99c4ac8b511116 0xb4c1648e3919f2) (w 0xfc0228baf003a 0x16744098065005a 0x1400780030012 0x369c3f1401d8066)) (q (w 0x130c287891b005b 0x1244018403f8a76 0x46443487c71c72 0xb44354031905a) (w 0x99c01f8baf05a6 0xc40028843105a 0x20b400880650232 0x210c004800301aa))) (q (q (w 0x26019801d10b6 0x13a407b82430131 0x3ae4030803c8023 0x14f200ec0091216) (w 0x18cc11581f7076a 0x84c37882e30c96 0x235417f85f51222 0x1dfc0088baf0132)) (q (w 0x5e437487910dee 0x25e41338b090dae 0x1fc0a0801d0176 0x229c40380630c0e) (w 0x1425780090382 0x19ac1fd80a68023 0x143c00ec005035a 0xb600180090a16)))) (q (q (q (w 0x24d41a040118022 0x19243c787970e4e 0x5a412f85d70b72 0x2ec08c80cf102a) (w 0x17d42cb83f901aa 0x13a428b851910d6 0x504430848b1216 0xc6002885b00c6)) (q (w 0x66407080490965 0x5a407984e107fa 0x3ae403181ad019e 0x176401888611216) (w 0xc004801110d2 0x260168033000a 0x2fd473583970145 0x38c2016c0650023))) (q (q (w 0x2fd41c08e65057a 0xb45db8973110e 0x13a4004854d180e 0x39fa016c00f0006) (w 0x301a018c54d0b2e 0x2edc01880650022 0xb428b80090a9a 0x4600488770006)) (q (w 0x1428a834d14d9 0x28a016c54d176e 0x3992018c0650916 0xaf4018802d008e) (w 0x301c0078bf504ce 0x2400183811cd6 0x2fe400488770022 0x4600284af0012))))) (q (q (q (q (w 0x74018cc411441 0xc2868030803b 0x19c2018c0090022 0x1dc08c8b3f07b2) (w 0x2fd413382bd06c2 0x294417c8381180e 0x17c403283ff088e 0xc28a802d14da)) (q (w 0xc4008800f0012 0x11a43f8403f800a 0xd842fa86f902aa 0x2fd473282670762) (w 0xfc4438381180e 0xcaa01fc00f0012 0x111c2f840459066 0x14540168a5114da))) (q (q (w 0x2564732402d800a 0x11417c802d180e 0xb241698e390b46 0x240088003007e) (w 0x12bc0028031001e 0xb60048bf9000a 0xb40d684a10039 0xe00180090022)) (q (w 0xb4a004ca830291 0x145494011800a 0x25c2228530803b 0x5ec23d855d1476) (w 0x10a016c005020a 0x2882018c20903da 0x140f2855d0b32 0x10e4988064807f)))) (q (q (q (w 0x33440ad8031054d 0x11bc3ef403184ce 0xb340d48b151a06 0x841d781b6808b) (w 0x15242a2840306d6 0x11e471801508c2 0x164415385df0c5d 0xf7463f85db03f2)) (q (w 0x235c339874117a2 0x2f0447186a90d4a 0x1522024c48b0232 0x1a5c49a8db90166) (w 0xbe436d801b09b2 0x26c2f482a70026 0x11bc10c81f90f96 0x200459f824b049a))) (q (q (w 0x1242e380871106 0x99c1c080010916 0x46412e84e702be 0x301c1668bf5007a) (w 0xcf4667821a8003 0x2cfa009c2b70582 0x53c4af83d91a8a 0xcec0f1821a8093)) (q (w 0x124171849105f2 0x1b5c12586e90432 0x4c5a88cd1010e 0x139c0aa80011cd6) (w 0x99c08c803d04ba 0xb341c08c0717ea 0x55439f40018986 0xb5c53e87df0f4a)))))) (q (q (q (q (q (w 0x1f7a024c2cd08de 0x1acc33288410306 0x9740248d03014a 0xb34418883f12ea) (w 0x82402340498a76 0x19cc4b1874100d6 0x29bc35486a511ae 0x11e13381191782)) (q (w 0x6400d8e55054d 0x15f463e85fa8033 0x139c126824b029e 0x1408c825d0cbe) (w 0x6e01e8047010e 0x97423785b109cd 0x46400d8c5b0916 0x194000803d0092))) (q (q (w 0x119c2a440018a76 0x20ac644861d0232 0xb3429d8001108e 0x78c51f400180ca) (w 0x95c18080be8037 0xec20583cf0072 0x31640aa88e312ce 0x1a1400d8d030f86)) (q (w 0x11435486ab0d2a 0x73420887a50fbe 0x1fec41f8837007e 0xc8c00f88311072) (w 0x1ac201cc065059a 0x57c01582e9045a 0x8240fd86bf0ba2 0x1ac23081ed0042)))) (q (q (q (w 0x235c3398963002a 0x1a9c354840b0dd2 0x4645e088e314de 0x143c59f401584ce) (w 0x11841ff83d909c2 0xc436d872d1646 0x99c00c814f02be 0x222a00cc0050232)) (q (w 0x1ba4219846f1c56 0x2ab435383d90136 0x46400c8add12ce 0x29f200cc01504ce) (w 0x257c3d987d1056e 0x22b41ec80911b9e 0x46400a80191102 0x316c23787ec802b))) (q (q (w 0x8671788888033 0x4c19e81dd0fe9 0x2446f14013856e 0x840098b51089a) (w 0x55400c803f0036 0x54241825d09ce 0xe408c8267007a 0x235c518401380ca)) (q (w 0x238c53786a90bbe 0x5616081191782 0x9343d3857d0aad 0x1f1400a80870122) (w 0x197c12e801b18ae 0x211c415884d007a 0xb34000801310aa 0xcc498800500ca))))) (q (q (q (q (w 0x77424d4001800a 0xb0402d40138a56 0x58c245846f0f9e 0x9742738db5013e) (w 0x5608c853b059a 0x5dc38f8d890109 0xb345fa8831106a 0x5402140198a76)) (q (w 0x1401e80010032 0xe142928bae802b 0x24c429d806f00ea 0xf412e8015180e) (w 0xcc0028001059a 0x99c01a808c802b 0x12942d1401982c6 0x64021401b805a))) (q (q (w 0x416688371136 0x195a00cc005002a 0x24943e1884103c6 0xb243ef84070556) (w 0x20d40bb8043059a 0x4166801f107e 0x28da010c0050032 0x974273809f03ba)) (q (w 0x640008119007a 0x6600280430042 0x11bc04f8de70551 0x4642038e130f8a) (w 0x17d4166882b1096 0x1d842c881208043 0x16e411d85bb0baa 0x132c324864d075a)))) (q (q (q (w 0x1aa44cb879111ae 0x27c6f38ddd0d4e 0x194312801b0026 0x23c42b85f50042) (w 0x301c2e3803d04ba 0x212c423882b109a 0x6442787fd10aa 0xcc00a8001059a)) (q (w 0x601b80051526 0x156a009c0050901 0x144e14015800a 0x6e0028ba68033) (w 0x35e2010c0050da5 0x14530402b800a 0x160028922805b 0xf2018c23f0079))) (q (q (w 0x308c01e403580ba 0xe606c803c806f 0xf201dc5290079 0x29fc01e403f8ef2) (w 0x11615c803c8087 0xf2023c2170079 0xa401e4049889e 0x36006803c8053)) (q (w 0xb61fd8e770059 0xa01ec0111da1 0x1c44000c01d0002 0x12e13b80008007) (w 0x2026c30d0001 0xc4c0004051862a 0x16e58f800080af 0x202ec1730001))))))))) (q (q (q (q (q (q (w 0x5bc000406182e2 0x19e0b5800080cb 0x2035c1670001 0xbcc000406d85e2) (w 0x1c60cf800080df 0x2039c2ed0001 0xdc00040758eb6 0x1e67408000806f)) (q (w 0x203dcc090001 0x334c000401b8036 0x1fe6a0800080fb 0x2015c02b0001) (w 0x4ac000408191a6 0x10e02180008107 0x2022c0450001 0x22cc0004047808e))) (q (q (w 0x160028000810b 0x140a000c2250001 0x6c0104089857a 0x14540388051074a) (w 0xde4f880368037 0x1f7c42083090659 0x1042045c82d020e 0x1e2046c1a715ba)) (q (w 0xf1a011c023004e 0x9e0d6802d007a 0x5a016c91d106d 0x23e66b803d8b06) (w 0xe6026803900dd 0x1f8c43087411219 0x2f0403b86a510d6 0x15f46268087008e)))) (q (q (q (w 0x1de17c80171706 0x21ac4308e1d1c3d 0x20dc280892c8123 0x20fc42087df12ea) (w 0x21401d80208127 0x8602d854d00e2 0x3439780490121 0x38e462e88e31646)) (q (w 0x1dc0188e770162 0xa3417c80930232 0x17c02d829300ae 0x1c0402c800c8063) (w 0x4642be872f11c6 0x120c00f8b2f1646 0x5c5108edd192e 0x17c0188c411472))) (q (q (w 0x1c015841d0846 0x6402883ff0042 0x16c01c82f900e2 0x399439b86f0800f) (w 0xec437c87911cbe 0x2fd41c0800d97f2 0x1bc17c800700ae 0x1e02d807d0072)) (q (w 0x26ca00cc59706c5 0x12469f874b1ab6 0xe0408c8bf9057a 0x644a7804f17ea) (w 0x12c274808503c2 0x18c02f801b1a6e 0x99401c805b0a9a 0x179472f401b800e))))) (q (q (q (q (w 0x46415e80490eee 0x39942fa8bf917ea 0xe040f082650072 0x84042803b00be) (w 0x6c003854d0096 0x4042400780b6 0x241c4858e770bfe 0x1c0d68dfd004e)) (q (w 0xaf402040018006 0x600080328007 0x18c43c486af0349 0x16440238e650bea) (w 0x2e0c62682b71a06 0x53c7238ce3007e 0x64039803b1b3a 0x4030808503c2))) (q (q (w 0x2e3a003c05b0a9a 0xcbc24786310fb6 0xec42fa830714e2 0x235c37b82bd004a) (w 0x2fd41c08bf91cca 0x6e04686a90d4a 0xa402f8d9d000e 0x2140f0803b0032)) (q (w 0x1cc0a7806500c2 0x1e02d854d0002 0x1a44cb899d1079 0x2b7408c86a70d52) (w 0x2140f08018803f 0x7a00cc06b009e 0x17c5fa8e6b0422 0x162c04e81e6803f)))) (q (q (q (w 0xd5427484b5002a 0xaa46b1848303f2 0x1aa402a83930cda 0x46415e84070556) (w 0x2fd41c08e5f15ba 0x17c00b8071003e 0x35ec0a7800517f2 0x16c2a680630032)) (q (w 0x397a00ac0070002 0x37f40ee8e650106 0x26e417787868033 0x2740f28c5d11aa) (w 0x313400c8d7b17ea 0x2e0c15b85910afa 0x391c6718017007e 0x403980711bfa))) (q (q (w 0x54031805f0702 0x15200cc05b000e 0x2b7408c86a9072e 0xaac6b1401f97ea) (w 0x4602f80111cbe 0x2fd4006c7e90019 0x645fc801f0022 0x54031805f0702)) (q (w 0x16c000814f000e 0x39dc2ff8084800f 0x9c483890b00d6 0x400381ad1bfa) (w 0xf403c40078066 0x37407280128023 0x562de80808027 0x17d40048e391d95)))))) (q (q (q (q (w 0xa4c196886b0122 0x6635286f705f2 0x22c0048e391a7d 0x1b41328289005a) (w 0x1bdc3a08c350032 0x23435486a50ce6 0x11c031805f00f6 0x78402180231a7a)) (q (w 0x391c73b80150016 0x17468a807f04a2 0x40a7806500c2 0x23c01b4009800e) (w 0x6600080070012 0x6473b8c9b0021 0x460008009006e 0x207c3bb86af0119))) (q (q (w 0x17c02b806d04ca 0x35ec69e804700a6 0x54008804503c2 0x53c00480370aca) (w 0x1d2004c0070002 0x20400d401180a2 0x17c0178c270b9a 0x78401d8d3d002e)) (q (w 0x1fc7238e770016 0x53c032806100ba 0x242a680070002 0x1a9415e8126802b) (w 0x2fe40468bf50702 0x18c1288e7700be 0x40a780050022 0x2cb2002c009000e)))) (q (q (q (w 0x2fe2008cdfd015e 0x4c2bf8011001a 0x1ac4118cd70c4a 0x31743c040138f26) (w 0xadc01a857f1a06 0x338c00881df03ca 0x11c66b8dfd009a 0xc5fc40119046)) (q (w 0x2fd4009805f0022 0x7e40438047146a 0x466b88230f26 0x54004854d000e) (w 0x341c04003800a 0x2fd2006cbf517f2 0x2fe404380470112 0x19c00581e11a7a))) (q (q (w 0x944723800d00d6 0x2400a80050006 0xe0038001029e 0x1e4a002c0271215) (w 0x144838e7700d6 0xc0d68dfd004e 0x3c01980070002 0x3a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h55 h59 h61 h79 h90 h95 h97 h103 h115 h119 h120 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452349 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3993 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z962 115),Z2065,Z2992⟩,⟨⟨Z288,(R Z4105 u103 103),Z288,Z288⟩,Z1280,Z2222,Z3380⟩,⟨(R u90 Z501 90),Z1508,Z2345,Z3619⟩,⟨Z681,(R u98 Z1829 98),(R u115 Z2634 115),Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4026 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,Z2102,(R u127 Z3056 127)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R Z1363 u31 31) u59 59),Z2254,Z3456⟩,⟨Z542,(R Z1550 u86 86),Z2370,Z3697⟩,⟨(R u15 Z735 15),Z1898,(R u55 Z2703 55),Z3898⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4049,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1158,(R u34 Z2137 34),(R Z3120 u128 128)⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1404,Z2275,Z3505⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),Z2453,Z3758⟩,⟨(R u15 Z787 15),(R u98 Z1938 98),Z2787,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u120 Z1228 120),(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨(R u65 Z447 65),Z1447,(R Z2325 u125 125),Z3582⟩,⟨(R u15 Z633 15),Z1781,(R Z2486 u128 128),Z3817⟩,⟨Z821,Z2015,(R (R Z2933 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4007,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z2077,(R u90 Z2998 90)⟩,⟨⟨(R u15 Z302 15),(R Z4112 u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u90 (R u82 Z1322 82) 90),Z2228,Z3412⟩,⟨(R u15 Z518 15),Z1516,Z2356,Z3635⟩,⟨Z695,(R u98 Z1839 98),(R (R u115 Z2642 115) u119 119),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4033 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1074 u81 81) u86 86),(R Z2112 u97 97),(R u127 Z3063 127)⟩,⟨⟨Z377,Z4136,Z377,Z377⟩,Z1375,Z2258,Z3463⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),Z2376,Z3718⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1906 34),Z2733,Z3903⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z417 1),Z1414,(R (R Z2299 u47 47) u61 61),Z3525⟩,⟨Z615,(R u34 Z1720 34),(R (R Z2460 u47 47) u64 64),Z3763⟩,⟨Z793,(R u98 Z1948 98),(R (R u55 (R (R Z2829 u23 23) u51 51) 55) u56 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4077,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1251,Z2199,Z3323⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),Z2329,Z3591⟩,⟨Z651,Z1799,(R u115 Z2525 115),Z3824⟩,⟨(R Z825 u79 79),Z2026,Z2946,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4017 u23 23),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z982 18),Z2088,(R u90 Z3007 90)⟩,⟨⟨(R u15 Z309 15),Z4116,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u90 (R u82 Z1329 82) 90),Z2233,Z3424⟩,⟨(R u15 Z525 15),Z1530,Z2361,Z3642⟩,⟨Z706,Z1854,Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4038 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2117,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z397,Z4143,Z397,Z397⟩,Z1391,Z2265,Z3488⟩,⟨Z565,Z1644,Z2380,Z3730⟩,⟨(R u15 Z779 15),(R u34 Z1917 34),(R (R Z2748 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4060,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1182,(R u98 Z2161 98),Z3220⟩,⟨(R u1 Z424 1),(R u90 Z1424 90),Z2306,Z3559⟩,⟨(R u15 Z619 15),(R u98 Z1739 98),Z2466,Z3774⟩,⟨Z797,Z1965,(R u120 Z2904 120),Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 Z1262 90),Z2207,Z3328⟩,⟨(R (R Z484 u2 2) u26 26),(R (R Z1495 u95 95) u125 125),Z2333,Z3596⟩,⟨Z663,(R u34 Z1811 34),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R u18 (R u1 Z838 1) 18),Z2052,(R Z2964 u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4022 u23 23) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,Z2094,(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨Z329,Z4123,Z329,Z329⟩,(R u90 Z1337 90),Z2247,Z3439⟩,⟨(R u15 Z531 15),(R u90 Z1538 90),Z2365,Z3670⟩,⟨Z720,Z1872,(R u115 Z2681 115),Z3879⟩⟩,⟨⟨⟨Z146,Z4042,Z146,Z146⟩,(R u18 Z1093 18),(R u34 Z2128 34),Z3111⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,Z1399,Z2269,Z3495⟩,⟨Z590,(R (R Z1655 u95 95) u128 128),(R (R Z2430 u79 79) u103 103),Z3739⟩,⟨(R u15 Z783 15),(R u34 Z1924 34),Z2753,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4065,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1205 u23 23) u56 56),Z2179,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R u90 Z1433 90),Z2313,Z3575⟩,⟨Z628,Z1753,Z2479,Z3800⟩,⟨Z817,(R u55 Z1977 55),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3939⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,(R u90 Z1268 90),Z2218,Z3341⟩,⟨(R u90 Z491 90),Z1500,Z2341,Z3615⟩,⟨(R Z668 u79 79),(R u34 Z1815 34),(R u115 Z2624 115),Z3847⟩,⟨Z917,(R u120 Z2056 120),Z2971,(R Z3981 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z963 115),Z2067,Z2994⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z4106 u103 103),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1287 u81 81),Z2223,Z3385⟩,⟨(R u90 Z504 90),Z1509,Z2348,Z3620⟩,⟨Z692,(R u98 Z1836 98),(R u115 Z2635 115),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4029 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,Z2103,(R u127 Z3057 127)⟩,⟨⟨Z363,Z4131,Z363,Z363⟩,(R (R Z1364 u31 31) u59 59),Z2255,Z3458⟩,⟨Z546,Z1606,Z2371,Z3703⟩,⟨(R (R u15 Z745 15) u31 31),(R (R Z1900 u97 97) u103 103),(R u55 Z2704 55),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4050,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1161,(R u98 Z2145 98),(R Z3122 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1411,Z2276,Z3506⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R (R Z2456 u47 47) u64 64),Z3759⟩,⟨Z790,(R u98 Z1942 98),(R u120 Z2793 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4071,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1229 u84 84) u86 86),(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R Z2326 u125 125),Z3586⟩,⟨(R u15 Z634 15),(R u115 Z1782 115),(R Z2487 u128 128),Z3818⟩,⟨Z822,Z2016,(R (R Z2934 u59 59) u61 61),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4011,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z973 18),Z2080,(R u90 Z3001 90)⟩,⟨⟨Z304,(R Z4113 u103 103),Z304,Z304⟩,(R u90 (R u82 Z1323 82) 90),Z2229,Z3415⟩,⟨(R u15 Z519 15),(R Z1525 u26 26),Z2357,Z3637⟩,⟨Z697,(R u98 Z1840 98),(R (R u115 Z2643 115) u119 119),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4034,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),(R Z2114 u97 97),Z3071⟩,⟨⟨Z378,Z4138,Z378,Z378⟩,Z1381,Z2259,Z3464⟩,⟨Z558,(R (R Z1629 u31 31) u64 64),Z2377,Z3719⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1910 34),Z2736,Z3904⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4055,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z420 1),(R Z1420 u26 26),(R (R Z2300 u47 47) u61 61),Z3546⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z2462,Z3764⟩,⟨Z794,(R u98 Z1950 98),(R u120 Z2897 120),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1256 u26 26),Z2200,Z3324⟩,⟨Z459,Z1479,Z2330,Z3593⟩,⟨Z652,(R u34 Z1800 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨(R Z827 u79 79),Z2029,(R Z2959 u125 125),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4018 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),Z2089,(R u90 Z3010 90)⟩,⟨⟨(R u15 Z315 15),Z4119,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u90 (R u82 Z1331 82) 90),Z2235,Z3432⟩,⟨Z528,(R u90 Z1532 90),Z2362,Z3644⟩,⟨Z713,Z1860,(R (R Z2670 u51 51) u56 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z399,Z4147,Z399,Z399⟩,(R Z1392 u95 95),Z2266,Z3489⟩,⟨Z571,Z1649,(R u127 Z2411 127),Z3733⟩,⟨(R u15 Z780 15),(R u34 Z1918 34),(R Z2749 u119 119),Z3909⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4062,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1196,(R u98 Z2163 98),Z3223⟩,⟨(R u1 Z426 1),Z1426,Z2307,Z3560⟩,⟨(R u15 Z620 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2468,Z3794⟩,⟨Z814,(R u55 Z1968 55),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3935⟩⟩,⟨⟨⟨Z244,Z4085,Z244,Z244⟩,(R u90 Z1264 90),Z2209,Z3333⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),Z2335,Z3602⟩,⟨Z664,(R u34 Z1812 34),(R u34 (R u18 Z2561 18) 34),Z3839⟩,⟨(R u18 (R u1 Z840 1) 18),(R u120 Z2053 120),Z2965,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4023 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1046 u23 23),Z2096,(R u127 Z3050 127)⟩,⟨⟨Z332,Z4124,Z332,Z332⟩,Z1341,Z2250,Z3445⟩,⟨Z532,(R u90 Z1539 90),Z2367,Z3680⟩,⟨Z721,Z1875,(R u120 Z2690 120),Z3881⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,(R u18 Z1094 18),(R u34 Z2131 34),Z3113⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,Z1400,Z2270,Z3496⟩,⟨Z599,(R (R Z1656 u95 95) u128 128),Z2435,Z3741⟩,⟨(R u15 Z784 15),(R u98 Z1932 98),(R Z2776 u56 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4067 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1216,Z2185,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u90 Z1436 90),Z2315,Z3578⟩,⟨(R u15 Z630 15),Z1764,(R Z2482 u128 128),Z3810⟩,⟨Z818,(R Z1980 u47 47),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3941⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4101,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u90 Z1271 90),Z2219,Z3351⟩,⟨(R u90 Z495 90),Z1502,Z2342,Z3616⟩,⟨(R Z670 u79 79),(R u98 Z1826 98),(R u115 Z2628 115),Z3848⟩,⟨(R (R Z940 u23 23) u51 51),(R u120 Z2057 120),Z2977,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3997,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z964 u81 81) u84 84),Z2070,(R u90 Z2995 90)⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z4109 u103 103),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u90 (R u82 Z1316 82) 90),Z2224,Z3395⟩,⟨Z512,Z1510,Z2349,Z3632⟩,⟨Z693,(R u98 Z1837 98),(R u115 Z2636 115),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4031 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1070 u81 81) u86 86),Z2106,(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,(R (R Z1366 u31 31) u59 59),Z2256,Z3460⟩,⟨Z547,Z1617,Z2374,Z3706⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1901 u97 97) u103 103),(R u55 Z2716 55),Z3901⟩⟩,⟨⟨⟨Z172,Z4051,Z172,Z172⟩,Z1167,(R u98 Z2148 98),Z3177⟩,⟨(R u1 Z414 1),Z1412,Z2285,Z3521⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R (R Z2458 u47 47) u64 64),Z3760⟩,⟨Z791,(R u98 Z1943 98),(R (R Z2804 u86 86) u114 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,Z2197,Z3319⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R Z2327 u125 125),Z3587⟩,⟨Z643,(R u115 Z1792 115),Z2488,Z3820⟩,⟨Z823,Z2018,(R (R Z2935 u59 59) u61 61),Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R u18 Z974 18),Z2083,Z3003⟩,⟨⟨(R u15 Z305 15),Z4114,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u90 (R u82 Z1325 82) 90),Z2230,Z3417⟩,⟨Z522,(R u90 Z1527 90),Z2358,Z3639⟩,⟨Z701,(R u98 Z1841 98),(R (R u115 Z2645 115) u119 119),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4035,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R Z2115 u97 97),Z3087⟩,⟨⟨Z384,Z4139,Z384,Z384⟩,(R Z1389 u95 95),Z2261,Z3465⟩,⟨(R Z560 u79 79),(R (R Z1630 u31 31) u64 64),Z2378,Z3722⟩,⟨Z777,(R u34 Z1911 34),Z2745,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z421 1),(R u90 Z1421 90),(R (R Z2302 u47 47) u61 61),Z3547⟩,⟨Z617,(R u98 Z1735 98),Z2463,Z3765⟩,⟨Z795,(R u55 Z1961 55),(R u120 Z2898 120),Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4079 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1259 u26 26),Z2201,Z3325⟩,⟨Z472,Z1481,Z2331,Z3594⟩,⟨Z653,(R u34 Z1803 34),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2034 u56 56),(R Z2960 u125 125),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4019 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z984 18),Z2091,(R Z3012 u114 114)⟩,⟨⟨(R u15 Z318 15),Z4121,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u90 (R u82 Z1332 82) 90),Z2240,Z3434⟩,⟨(R u15 Z529 15),(R u90 Z1533 90),Z2363,Z3651⟩,⟨Z718,Z1866,(R u120 (R u115 Z2678 115) 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1088 18),(R u34 Z2122 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,(R Z1393 u95 95),Z2267,Z3491⟩,⟨Z588,(R Z1653 u95 95),(R u127 Z2414 127),Z3735⟩,⟨(R u15 Z781 15),(R u34 Z1922 34),(R (R Z2750 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4063,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1199,Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z434 65),Z1430,Z2309,Z3572⟩,⟨(R u15 Z621 15),Z1746,Z2470,Z3795⟩,⟨Z815,(R u55 Z1970 55),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3937⟩⟩,⟨⟨⟨Z249,Z4093,Z249,Z249⟩,(R u90 Z1265 90),Z2214,Z3337⟩,⟨(R u90 Z488 90),(R (R Z1497 u95 95) u125 125),Z2337,Z3613⟩,⟨(R Z666 u79 79),(R u34 Z1813 34),(R u115 Z2622 115),Z3840⟩,⟨(R u18 Z886 18),(R u120 Z2054 120),Z2966,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4024 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2097,(R u127 Z3051 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4125,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1344,Z2252,Z3451⟩,⟨Z536,Z1542,Z2368,Z3684⟩,⟨Z722,Z1886,Z2700,Z3895⟩⟩,⟨⟨⟨Z159,Z4047,Z159,Z159⟩,(R u18 Z1095 18),(R u34 Z2132 34),(R Z3118 u128 128)⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,Z1401,Z2271,Z3498⟩,⟨Z606,(R (R Z1657 u95 95) u128 128),Z2446,Z3745⟩,⟨(R u15 Z785 15),(R u98 Z1936 98),(R u120 Z2781 120),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4068,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u120 Z1217 120),(R (R Z2191 u47 47) u59 59),(R u127 Z3258 127)⟩,⟨(R u65 Z443 65),Z1439,Z2317,Z3579⟩,⟨(R u15 Z631 15),(R Z1769 u51 51),(R Z2484 u128 128),Z3813⟩,⟨Z819,Z2011,Z2912,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4103 u103 103),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1273,Z2220,Z3355⟩,⟨(R u90 Z497 90),Z1503,Z2343,Z3617⟩,⟨Z671,(R u98 Z1827 98),(R u115 Z2629 115),Z3854⟩,⟨Z960,(R Z2059 u103 103),(R Z2989 u26 26),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z2076,Z2997⟩,⟨⟨Z300,(R Z4111 u103 103),Z300,Z300⟩,(R u90 (R u82 Z1319 82) 90),Z2226,Z3399⟩,⟨(R u15 Z513 15),Z1515,Z2351,Z3633⟩,⟨Z694,(R u98 Z1838 98),(R (R u115 Z2641 115) u119 119),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4032 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1072 u81 81) u86 86),Z2109,(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,(R (R Z1367 u31 31) u59 59),Z2257,Z3462⟩,⟨Z548,Z1618,Z2375,Z3716⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1905,Z2732,Z3902⟩⟩,⟨⟨⟨Z176,(R Z4053 u103 103),Z176,Z176⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3196⟩,⟨(R u1 Z415 1),Z1413,(R (R Z2297 u47 47) u61 61),Z3524⟩,⟨Z614,(R u34 Z1719 34),(R (R Z2459 u47 47) u64 64),Z3762⟩,⟨Z792,(R u98 Z1944 98),(R u63 (R u55 Z2820 55) 63),Z3925⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1248,Z2198,Z3321⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R Z2328 u125 125),Z3589⟩,⟨Z650,(R (R Z1794 u97 97) u103 103),(R Z2511 u51 51),Z3823⟩,⟨(R Z824 u79 79),Z2020,(R (R Z2938 u59 59) u61 61),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4015,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z981 18),Z2086,(R u90 Z3004 90)⟩,⟨⟨Z307,Z4115,Z307,Z307⟩,(R u90 (R u82 Z1328 82) 90),Z2231,Z3420⟩,⟨(R u15 Z524 15),Z1529,Z2359,Z3641⟩,⟨Z704,Z1852,(R (R u115 Z2646 115) u119 119),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1082 18),(R Z2116 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z388,Z4140,Z388,Z388⟩,(R Z1390 u95 95),Z2262,Z3467⟩,⟨(R Z564 u79 79),(R (R Z1631 u31 31) u64 64),Z2379,Z3724⟩,⟨(R u15 Z778 15),(R u34 Z1916 34),(R (R Z2747 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z423 1),(R u90 Z1423 90),Z2303,Z3553⟩,⟨Z618,(R u98 Z1736 98),Z2465,Z3773⟩,⟨Z796,(R u55 Z1964 55),(R u120 Z2901 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4081,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1260 u26 26),Z2204,Z3327⟩,⟨(R (R Z483 u2 2) u26 26),Z1490,Z2332,Z3595⟩,⟨Z654,(R u34 Z1810 34),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R u18 (R u1 Z836 1) 18),(R u120 Z2051 120),(R Z2961 u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4020 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z2093,(R u127 Z3045 127)⟩,⟨⟨(R Z323 u23 23),Z4122,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u90 (R u82 Z1334 82) 90),Z2242,Z3437⟩,⟨(R u15 Z530 15),Z1536,Z2364,Z3661⟩,⟨Z719,Z1867,(R u120 (R u115 Z2679 115) 120),Z3878⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u18 Z1089 18),(R u34 Z2125 34),Z3105⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,Z1394,Z2268,Z3493⟩,⟨Z589,(R (R Z1654 u95 95) u128 128),(R u127 Z2420 127),Z3737⟩,⟨(R u15 Z782 15),(R u34 Z1923 34),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4064,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1204 u23 23) u56 56),Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u90 Z1432 90),Z2311,Z3574⟩,⟨(R u15 Z622 15),Z1751,Z2476,Z3799⟩,⟨Z816,(R u55 Z1974 55),(R u120 (R Z2908 u119 119) 120),Z3938⟩⟩,⟨⟨⟨Z261,Z4097,Z261,Z261⟩,(R u90 Z1267 90),Z2217,Z3339⟩,⟨Z489,(R (R Z1499 u95 95) u125 125),Z2339,Z3614⟩,⟨(R Z667 u79 79),(R u34 Z1814 34),(R u115 Z2623 115),Z3841⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2055,Z2968,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2100,(R u127 (R u115 Z3055 115) 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4128,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1362 u31 31),Z2253,Z3452⟩,⟨Z541,(R u90 Z1545 90),Z2369,Z3690⟩,⟨Z723,Z1888,(R u55 Z2701 55),Z3896⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,Z1156,(R u34 Z2135 34),(R Z3119 u128 128)⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,Z1403,Z2273,Z3500⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),Z2450,Z3756⟩,⟨(R u15 Z786 15),(R u98 Z1937 98),(R u120 Z2782 120),Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4069,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u120 Z1218 120),(R (R Z2193 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u65 Z446 65),(R Z1445 u84 84),(R Z2323 u125 125),Z3581⟩,⟨(R u15 Z632 15),(R u115 Z1780 115),(R Z2485 u128 128),Z3816⟩,⟨Z820,Z2013,Z2922,Z3944⟩⟩,⟨⟨⟨Z275,(R Z4104 u103 103),Z275,Z275⟩,Z1274,Z2221,Z3372⟩,⟨Z498,Z1504,Z2344,Z3618⟩,⟨Z678,(R u98 Z1828 98),(R u115 Z2630 115),Z3858⟩,⟨(R u115 Z961 115),Z2064,(R Z2990 u26 26),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
