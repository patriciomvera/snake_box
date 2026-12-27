import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2076587 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15435874371) (lf 90119) (lf 90119)) (lf 62126769446929) (lf 14832836821) (lf 3260675)) (node (lf 1171591) (lf 66524816023593) (lf 1859683) (lf 3342661)) (node (lf 7969714099905612644488) (lf 96718788228420168508112928) (lf 68727060930667) (lf 3539315)) (node (lf 88521223381137) (lf 7315497035) (lf 68727329415253) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 827478) (lf 4765048839) (lf 4765048839)) (lf 63225610002451) (lf 8120901719) (lf 3522841)) (node (lf 5570453523) (lf 33539064422427) (lf 61029942616103) (lf 3473751)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 7584211051) (lf 3416479)) (node (lf 12282290311) (lf 61028331806791) (lf 138555110105300) (lf 639011))) (node (node (node (lf 109961364447366) (lf 16107044965) (lf 109961364447366) (lf 109961364447366)) (lf 3825639445) (lf 51133398278171) (lf 3326251)) (node (lf 117108525703317) (lf 35738222026781) (lf 62129454243913) (lf 3473761)) (node (lf 121506572230797) (lf 1646665) (lf 111225898279995991999184976) (lf 102264245534736)) (node (lf 1400971) (lf 7583965261) (lf 2072701) (lf 128655075131446))) (node (node (node (lf 7453250302387237781643) (lf 136355683172466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 101167352135846) (lf 8389369885) (lf 3277117)) (node (lf 12282159239) (lf 139101174472861) (lf 136355549880520) (lf 3391851)) (node (lf 18143888220177) (lf 15638143177) (lf 1666395641519816786) (lf 102264782405656)) (node (lf 1941693) (lf 63228026183699) (lf 909375) (lf 138550948364346)))) (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1974449) (lf 16443416725) (lf 3449251)) (node (lf 82209907429036952849072136) (lf 94300641405253634983526424) (lf 106994141370980030466244642) (lf 3162443)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 13429734148749317144652) (lf 3342709)) (node (lf 319523) (lf 7315628109) (lf 68727329169461) (lf 10469720092))) (node (node (node (lf 11208351879) (lf 16241279062) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 5973385241) (lf 3490077)) (node (lf 14161191059) (lf 11584834534455803985946) (lf 13208337187768711561254) (lf 3293529)) (node (lf 837755303000948874) (lf 14228750536) (lf 7449960527) (lf 3539325)) (node (lf 126456052375686) (lf 12322920481182758551622) (lf 66527500640313) (lf 15704342563))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 1499191) (lf 1558296054712582170) (lf 3326259)) (node (lf 47830433718291) (lf 68723839311925) (lf 66528037642313) (lf 3162467)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 132507057856721) (lf 9664380944)) (node (lf 12550758539) (lf 132505178579089) (lf 14020102025498824769596) (lf 138550679928886))) (node (node (lf 10537246859) (lf 1515577) (lf 139103053652125) (lf 3375425)) (node (lf 48932092846101) (lf 4362592311) (lf 59930565173323) (lf 3244397)) (node (lf 2214830097) (lf 50033081294923) (lf 134706483716275) (lf 10201251864)) (node (lf 11879669903) (lf 14228807826) (lf 1056893) (lf 12885639232)))) (node (node (node (node (lf 9799024774) (lf 827470) (lf 9799024774) (lf 9799024774)) (lf 12953460881) (lf 47834326425623) (lf 3383707)) (node (lf 7674638256168252850316) (lf 136902151184537) (lf 16242262243) (lf 3408207)) (node (lf 50029725442059) (lf 614467) (lf 132507057873101) (lf 3424633)) (node (lf 335907) (lf 14832738507) (lf 112434676557187076642734132) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 15435874394) (lf 13356032135) (lf 13356032135)) (lf 102266796662930) (lf 103972048106303450790821912) (lf 3260709)) (node (lf 14161240211) (lf 103916399583387) (lf 128108608413863) (lf 3473755)) (node (lf 33537051025429) (lf 56630687899719) (lf 62129856946257) (lf 3441023)) (node (lf 3825606697) (lf 1712209) (lf 13872528070709319761976) (lf 102266795671606))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 11437260579666835947558) (lf 6241869901) (lf 3506487)) (node (lf 47832446984211) (lf 12953559227) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 10805764239) (lf 99135754527527676485877768) (lf 132506990739632) (lf 128652524994576)) (node (lf 1450155) (lf 1728595) (lf 139104664395965) (lf 12482953274))) (node (node (lf 43431850270727) (lf 35737953558553) (lf 6241787937) (lf 3506497)) (node (lf 84628054252200188107194376) (lf 35738356162593) (lf 13355938164705535279146) (lf 3441009)) (node (lf 4362346521) (lf 58829979639883) (lf 134156727894194) (lf 128653061865496)) (node (lf 11812552870) (lf 5704933397) (lf 8658034753) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 16241279054) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 1540278906820018198) (lf 3178773)) (node (lf 1812127763) (lf 136352328261784) (lf 958565) (lf 3162451)) (node (lf 10404224881745549475850) (lf 630851) (lf 139104396091597) (lf 3187075)) (node (lf 56628540153895) (lf 15906611405) (lf 139104933028053) (lf 12214255651))) (node (node (node (lf 40133852274697) (lf 16643981402) (lf 40133852274697) (lf 40133852274697)) (lf 3825639475) (lf 119311240331416) (lf 3211559)) (node (lf 29139004497941) (lf 103366643761306) (lf 127558852591782) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 56630687883271) (lf 62129722695761) (lf 83572547584016)) (node (lf 1400875) (lf 62127843434569) (lf 136905574121688) (lf 12214517814))) (node (node (node (lf 13624270987) (lf 138554169589866) (lf 13624270987) (lf 13624270987)) (lf 101717107957927) (lf 8389369941) (lf 3391803)) (node (lf 10268893319) (lf 16980091067) (lf 136904835915977) (lf 3211625)) (node (lf 1269903) (lf 13490512009) (lf 1990771) (lf 138548129792016)) (node (lf 1548465) (lf 50033483997203) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 9731956871) (lf 35737953542169) (lf 1585337443753328672) (lf 3195205)) (node (lf 119307280507017) (lf 96718788228421268288241712) (lf 129758144512170) (lf 3359091)) (node (lf 12953329821) (lf 13691871370) (lf 2007157) (lf 138548666662936)) (node (lf 1450033) (lf 14564368595) (lf 3162371) (lf 639043))))) (node (node (node (node (node (lf 286727) (lf 15704342595) (lf 286727) (lf 286727)) (lf 1369129474381381648) (lf 16443449557) (lf 3293443)) (node (lf 26939175854093) (lf 66524816023577) (lf 63229100089443) (lf 3162439)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 62129722712141) (lf 3178869)) (node (lf 106113677893785) (lf 5167996941) (lf 68727329415221) (lf 10469531676))) (node (node (node (lf 9597689991) (lf 15435874390) (lf 9597689991) (lf 9597689991)) (lf 92484965266054652776169490) (lf 5973401625) (lf 3244315)) (node (lf 10134659219) (lf 32439015923739) (lf 61029808365639) (lf 3490135)) (node (lf 102814874558603) (lf 1679561) (lf 7584211047) (lf 3441021)) (node (lf 15503646887) (lf 61028197556295) (lf 2039929) (lf 704547))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 7852204085) (lf 51133398212635) (lf 3211569)) (node (lf 116558702747794) (lf 68723839311931) (lf 62129454243881) (lf 3490145)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 111225898279995991999184944) (lf 105562780467216)) (node (lf 1925291) (lf 7583965257) (lf 68727329235005) (lf 131953610063926))) (node (node (node (lf 42333143965709) (lf 138554706460786) (lf 42333143965709) (lf 42333143965709)) (lf 101167352135830) (lf 68725718556701) (lf 3326269)) (node (lf 1253401) (lf 16980091037) (lf 1925227) (lf 3457387)) (node (lf 35736342732825) (lf 14564270217) (lf 1666395641519816754) (lf 105563317338136)) (node (lf 1941645) (lf 102158438002440724053245970) (lf 210015311740990) (lf 12885450816)))) (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (lf 12953460881) (lf 48934106587207) (lf 3482023)) (node (lf 114908697059465) (lf 106115288719513) (lf 133606435250403) (lf 3342667)) (node (lf 1269787) (lf 106115489988768) (lf 13429788191944845590604) (lf 3252619)) (node (lf 352291) (lf 7315496973) (lf 112434676557187077582389332) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 16643981398) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 8120901705) (lf 3522845)) (node (lf 12013723795) (lf 11584834533905444192282) (lf 13208364209916567142438) (lf 3359067)) (node (lf 1286173) (lf 1630279) (lf 7449927759) (lf 3359103)) (node (lf 3288670247) (lf 12322920481182758551566) (lf 13872528070710125199448) (lf 16107044899))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 31339772796967) (lf 1558295504352788506) (lf 3359031)) (node (lf 30238247673863) (lf 68723839311901) (lf 66528037642281) (lf 3309923)) (node (lf 10805797015) (lf 5436416009) (lf 132507057856689) (lf 9664413712)) (node (lf 15772115115) (lf 132505178546321) (lf 14020102025498287898684) (lf 105565599039546))) (node (node (lf 10537279629) (lf 35737953558581) (lf 121510263619740) (lf 3408193)) (node (lf 84628054144109948558278664) (lf 4228341815) (lf 61030076801099) (lf 3342701)) (node (lf 4362346525) (lf 58829174317131) (lf 134706483585203) (lf 10201284632)) (node (lf 11879637135) (lf 5973385299) (lf 8658067521) (lf 12885729344)))) (node (node (node (node (lf 1105927) (lf 15435874382) (lf 1105927) (lf 1105927)) (lf 16174817457) (lf 1540279456911474758) (lf 3162383)) (node (lf 7674638256168252850312) (lf 105565532897432) (lf 827491) (lf 3440975)) (node (lf 50031738724379) (lf 680003) (lf 16175177963) (lf 3449251)) (node (lf 1315106070263562274) (lf 15906480331) (lf 139104933028083) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 15704342618) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 133053390700723) (lf 136903762026649) (lf 3309861)) (node (lf 14161436819) (lf 102816351084699) (lf 127008828350631) (lf 3490139)) (node (lf 85837127537679366701088780) (lf 56630687948871) (lf 62129856913489) (lf 3473791)) (node (lf 7046832169) (lf 5436465229) (lf 136905641238745) (lf 105565330604086))) (node (node (node (lf 11476770955) (lf 131957099724906) (lf 11476770955) (lf 11476770955)) (lf 11437260579666835947542) (lf 8389369947) (lf 3522871)) (node (lf 47832446984199) (lf 106115557187741) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 1319063) (lf 14027399367) (lf 132506990543024) (lf 131951059927056)) (node (lf 1548459) (lf 50033618231379) (lf 139104597410012) (lf 12482986042))) (node (node (lf 1215980696489771014) (lf 66524816023607) (lf 5973352481) (lf 3522881)) (node (lf 84122774184073) (lf 35738222010417) (lf 13355938164155175485482) (lf 3457393)) (node (lf 4362346513) (lf 50033081278475) (lf 134156727763122) (lf 131951596797976)) (node (lf 11812552846) (lf 7852466261) (lf 1056881) (lf 133053792796736)))) (node (node (node (node (lf 4764852231) (lf 16643981390) (lf 4764852231) (lf 4764852231)) (lf 63225878454323) (lf 1777753) (lf 3277077)) (node (lf 5570224147) (lf 1531963) (lf 1892455) (lf 3359063)) (node (lf 10537361555) (lf 696387) (lf 16980517101) (lf 3219847)) (node (lf 56628540137479) (lf 14832738445) (lf 138555110105330) (lf 12482723875))) (node (node (node (lf 84122371432583) (lf 16912449626) (lf 84122371432583) (lf 84122371432583)) (lf 4094074931) (lf 136354006204568) (lf 3326247)) (node (lf 46731190542357) (lf 102816283967642) (lf 127008761233574) (lf 3375457)) (node (lf 121506840682651) (lf 98531217785703672605851654) (lf 62129722695729) (lf 85771570872336)) (node (lf 1342104577679573002) (lf 7583965263) (lf 136905574121656) (lf 12214550582))) (node (node (node (lf 11476885643) (lf 133057014022256) (lf 11476885643) (lf 11476885643)) (lf 101717107957911) (lf 6241820701) (lf 3440955)) (node (lf 12282175639) (lf 139100906021021) (lf 136905372803273) (lf 3309929)) (node (lf 1237135) (lf 14564335817) (lf 64329148555347) (lf 85772107743256)) (node (lf 1450125) (lf 63228026216531) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 9731956871) (lf 66524816023605) (lf 1585337443753263136) (lf 3227973)) (node (lf 101715631349909) (lf 96718788228421268288241696) (lf 129758144315562) (lf 3391859)) (node (lf 10805780625) (lf 1679437) (lf 68727597867123) (lf 10469269532)) (node (lf 35737416572945) (lf 14832804051) (lf 3187075) (lf 704579))))) (node (node (node (node (node (lf 548871) (lf 16107044931) (lf 548871) (lf 548871)) (lf 1581233) (lf 14564368533) (lf 3326211)) (node (lf 44532435656719) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 7969822186296669536392) (lf 106115288670369) (lf 68726792478797) (lf 3277173)) (node (lf 106113677893777) (lf 6241787981) (lf 68727597867093) (lf 10469621788))) (node (node (node (lf 11208302727) (lf 15704342614) (lf 11208302727) (lf 11208302727)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3326235)) (node (lf 10403094675) (lf 11584834534455804051498) (lf 13208364209916567371846) (lf 3539287)) (node (lf 12550627475) (lf 1745097) (lf 7584211023) (lf 3473789)) (node (lf 15503515783) (lf 43435743043599) (lf 66528306077753) (lf 737315))) (node (node (node (lf 2885787659) (lf 16643981413) (lf 2885787659) (lf 2885787659)) (lf 7852236853) (lf 1558296054712647754) (lf 3162419)) (node (lf 1237015) (lf 68723570860061) (lf 66527500755017) (lf 3514795)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 111225898279995991998988336) (lf 9664225296)) (node (lf 12550758539) (lf 5436416017) (lf 14020102025498824900700) (lf 133053121708086))) (node (node (node (lf 86321394720907) (lf 138555109113976) (lf 86321394720907) (lf 86321394720907)) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3277119)) (node (lf 31338296188951) (lf 1135012671898730652) (lf 61030211084363) (lf 3506539)) (node (lf 2214830105) (lf 15638012041) (lf 1666395641519685682) (lf 10201096216)) (node (lf 1062952877965000844) (lf 102158438020455122562727954) (lf 8658067577) (lf 12885540928)))) (node (node (node (node (lf 1204359) (lf 704590) (lf 1204359) (lf 1204359)) (lf 16174817457) (lf 48934106587159) (lf 3514795)) (node (lf 6493974569610265067656) (lf 136902151184567) (lf 15705358563) (lf 3391821)) (node (lf 32437539397651) (lf 106115221553312) (lf 13429788193594314358860) (lf 3375481)) (node (lf 417827) (lf 100344827939109294114947084) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 16912449622) (lf 11208417415) (lf 11208417415)) (lf 133602945163411) (lf 5973286937) (lf 3178789)) (node (lf 14161207443) (lf 103916399648939) (lf 13208364209366475784230) (lf 3391835)) (node (lf 33537319477275) (lf 47834058006599) (lf 1974385) (lf 3383707)) (node (lf 3825541159) (lf 12322920481182758518798) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 31339772796951) (lf 1810525) (lf 3408183)) (node (lf 47830433718279) (lf 68723570810909) (lf 62129453998121) (lf 3342691)) (node (lf 10805797007) (lf 7047159881) (lf 132506789224625) (lf 9664503824)) (node (lf 15771984011) (lf 131955422757064) (lf 139104664527069) (lf 12482797626))) (node (node (lf 1171471) (lf 31339772813337) (lf 6241853521) (lf 3440961)) (node (lf 84628054252200188107210772) (lf 1432179870104240182) (lf 13355938164705535475786) (lf 3285391)) (node (lf 35736342700049) (lf 43435877294091) (lf 133605898215603) (lf 10201374744)) (node (lf 11476983951) (lf 6241820755) (lf 8658034801) (lf 126456722931776)))) (node (node (node (node (lf 2617319431) (lf 15704342606) (lf 2617319431) (lf 2617319431)) (lf 16174686353) (lf 1540279456911474710) (lf 3211535)) (node (lf 1204243) (lf 136352328261814) (lf 860261) (lf 3457359)) (node (lf 50031738707987) (lf 811075) (lf 16980484331) (lf 3506553)) (node (lf 1368103) (lf 14832771277) (lf 136905641320661) (lf 136349911810076))) (node (node (node (lf 13745036271623) (lf 16107044954) (lf 13745036271623) (lf 13745036271623)) (lf 133053122240658) (lf 136903761928345) (lf 3326245)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 127558852821190) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 62129856913457) (lf 3506559)) (node (lf 7046897705) (lf 62127843434573) (lf 136905641238713) (lf 12214362166))) (node (node (node (lf 10403045515) (lf 133056611369066) (lf 10403045515) (lf 10403045515)) (lf 11437260579666835849238) (lf 6241869853) (lf 3211577)) (node (lf 10268893331) (lf 139101174472891) (lf 136905372803303) (lf 3457383)) (node (lf 1319055) (lf 14564270279) (lf 132506722107568) (lf 133050571571216)) (node (lf 1400973) (lf 63227757764691) (lf 139104597409980) (lf 12483076154))) (node (node (lf 9731956875) (lf 31339772715033) (lf 1585337443753328720) (lf 3547567)) (node (lf 101715631349911) (lf 35738222010401) (lf 130307900334251) (lf 3482023)) (node (lf 10805813401) (lf 99740291179273090748661770) (lf 1099011914909499570) (lf 133051108442136)) (node (lf 11812520078) (lf 5973385237) (lf 8657969217) (lf 136352327729216)))) (node (node (node (node (lf 2617434119) (lf 16912449614) (lf 2617434119) (lf 2617434119)) (lf 32439284424723) (lf 5973401685) (lf 3293461)) (node (lf 3422773267) (lf 33539064487979) (lf 57731273482311) (lf 3408215)) (node (lf 10537361547) (lf 630857) (lf 16175177933) (lf 3375485)) (node (lf 10846928731713944436742) (lf 44535523139655) (lf 136355885498580) (lf 12885426211))) (node (node (node (lf 110511187435657) (lf 15435874405) (lf 110511187435657) (lf 110511187435657)) (lf 7852171315) (lf 136354006106264) (lf 3162411)) (node (lf 10182981059645284720658) (lf 1548349) (lf 1908841) (lf 3408225)) (node (lf 121506572230805) (lf 98531217821732469624815622) (lf 62129722499121) (lf 9663963152)) (node (lf 1342130965958639626) (lf 5436465169) (lf 136905573990584) (lf 12214640694))) (node (node (node (lf 13624369291) (lf 136355548954736) (lf 13624369291) (lf 13624369291)) (lf 101717107859607) (lf 8389369933) (lf 3506491)) (node (lf 100615582834823) (lf 12953559197) (lf 131957033582792) (lf 3342697)) (node (lf 87971266216078) (lf 15638077641) (lf 64329148424243) (lf 10200834072)) (node (lf 1941681) (lf 50033618214931) (lf 1056879) (lf 133053390143546))) (node (node (lf 1187983) (lf 66524279119897) (lf 1585337443484827680) (lf 3260741)) (node (lf 101715631349897) (lf 96718788228421268288176160) (lf 129207784521898) (lf 3424627)) (node (lf 12953329817) (lf 5436448843) (lf 66528306159701) (lf 100066027552796)) (node (lf 62126769446953) (lf 16443416787) (lf 3195139) (lf 737347))))) (node (node (node (node (node (lf 548875) (lf 16241279043) (lf 548875) (lf 548875)) (lf 1450129) (lf 16443482325) (lf 3350935)) (node (lf 26939175837705) (lf 94298575369917379513745432) (lf 106994141352965631956762658) (lf 3424585)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 68727060930637) (lf 3309941)) (node (lf 864779649611399312) (lf 5436448781) (lf 68727597867061) (lf 10469687324))) (node (node (node (lf 10134610055) (lf 16107044950) (lf 10134610055) (lf 10134610055)) (lf 92487031319405306755432466) (lf 8120901717) (lf 3375389)) (node (lf 12013707411) (lf 11584834534455804051482) (lf 13208364209916567371814) (lf 3211609)) (node (lf 12550627467) (lf 1745101) (lf 7449960551) (lf 3506557)) (node (lf 127005875298439) (lf 61028197556239) (lf 66528305946681) (lf 15435874339))) (node (node (node (lf 5033271307) (lf 16912449637) (lf 5033271307) (lf 5033271307)) (lf 7852171285) (lf 1558296054712647706) (lf 3277107)) (node (lf 30238247673875) (lf 35738221977629) (lf 57731273269289) (lf 3539297)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 111225898279995991730552880) (lf 9664315408)) (node (lf 15772115115) (lf 7583965201) (lf 14020102025498824900668) (lf 136351656640566))) (node (node (lf 112709673787531) (lf 100617260679318) (lf 139103053717661) (lf 3350935)) (node (lf 48932092846103) (lf 4362592315) (lf 61030211084331) (lf 3539307)) (node (lf 35736342732817) (lf 1663051) (lf 1666395090623021106) (lf 10201186328)) (node (lf 11879669927) (lf 16242082003) (lf 8658067569) (lf 12885606464)))) (node (node (node (node (lf 1204363) (lf 737358) (lf 1204363) (lf 1204363)) (lf 16174686353) (lf 48934106488855) (lf 3547567)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 16242229475) (lf 3359055)) (node (lf 50029725442067) (lf 581699) (lf 139104396091627) (lf 3408249)) (node (lf 811043) (lf 14027432139) (lf 112434676543674628493180980) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 827482) (lf 13355901063) (lf 13355901063)) (lf 133603213598867) (lf 8120901657) (lf 3195173)) (node (lf 12013756563) (lf 103916399648923) (lf 128108608643239) (lf 3440987)) (node (lf 51129505521691) (lf 56630151028807) (lf 62129856946281) (lf 3408255)) (node (lf 7046766631) (lf 12322920480632667160590) (lf 13872528070710125068344) (lf 16912449571))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 34638307581975) (lf 6241869909) (lf 3424567)) (node (lf 47832447000599) (lf 11658900734477227950108) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 1319067) (lf 7047028745) (lf 132506990739664) (lf 126453501706256)) (node (lf 129205167022219) (lf 114912656949392) (lf 139104664527037) (lf 12482887738))) (node (node (lf 43431850270731) (lf 35737953558569) (lf 6241853473) (lf 3473729)) (node (lf 84628054252200188107210760) (lf 1581121) (lf 13355938164705535475754) (lf 3375473)) (node (lf 2214797329) (lf 58829979623499) (lf 134156727894226) (lf 126454038577176)) (node (lf 96768433111182) (lf 7852433491) (lf 1056889) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 16107044942) (lf 1543626759) (lf 1543626759)) (lf 132504104607889) (lf 1540279456911376406) (lf 3522833)) (node (lf 5570207763) (lf 136351858475160) (lf 893029) (lf 3490127)) (node (lf 50031738707979) (lf 598083) (lf 15906726093) (lf 3539321)) (node (lf 30239321546759) (lf 15906513101) (lf 139104664576213) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 16241279066) (lf 22541666230281) (lf 22541666230281)) (lf 133053390676114) (lf 136354006204616) (lf 3162407)) (node (lf 15944596496403) (lf 103366643826842) (lf 127558852821158) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 62129856716849) (lf 3539327)) (node (lf 7046766601) (lf 5436465225) (lf 136905641107641) (lf 12214452278))) (node (node (node (lf 11476787339) (lf 136355146301546) (lf 11476787339) (lf 11476787339)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3359035)) (node (lf 100615582834835) (lf 12685107357) (lf 132506789404873) (lf 3506535)) (node (lf 1269911) (lf 15638012103) (lf 1085497268139327664) (lf 136349106503696)) (node (lf 1941675) (lf 63228026200147) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 9731956875) (lf 66524279136281) (lf 1585317652275527712) (lf 3178821)) (node (lf 119307817394327) (lf 35738221944865) (lf 129758144512202) (lf 3506545)) (node (lf 10805813393) (lf 15705145547) (lf 133605831098546) (lf 136349643374616)) (node (lf 11409866894) (lf 7852499029) (lf 1056833) (lf 138551351017536)))) (node (node (node (node (lf 4764917767) (lf 737366) (lf 4764917767) (lf 4764917767)) (lf 63225878470707) (lf 5973401673) (lf 3424537)) (node (lf 5570256915) (lf 33539064487963) (lf 61029942616135) (lf 3424599)) (node (lf 12550643867) (lf 827469) (lf 16980484301) (lf 3391869)) (node (lf 10847144904496058220550) (lf 61028331806795) (lf 138554908754132) (lf 548899))) (node (node (node (lf 109960827576454) (lf 15704342629) (lf 109960827576454) (lf 109960827576454)) (lf 4094107701) (lf 51133398278219) (lf 3309867)) (node (lf 86321931657363) (lf 35738222026805) (lf 66528037642343) (lf 3440993)) (node (lf 103914386186381) (lf 13423403142) (lf 62129454063665) (lf 100065222246416)) (node (lf 1532075) (lf 62127843434513) (lf 136904768684216) (lf 126456051843126))) (node (node (node (lf 13624500363) (lf 138554572243056) (lf 13624500363) (lf 13624500363)) (lf 100617327796375) (lf 6241755165) (lf 3522875)) (node (lf 12282159251) (lf 16980123837) (lf 136355080093896) (lf 3359083)) (node (lf 1318945) (lf 14027399305) (lf 63228563054643) (lf 100065759117336)) (node (lf 1548429) (lf 63227757748243) (lf 1056831) (lf 136351925076026))) (node (node (lf 1171595) (lf 35737953443865) (lf 12987084339227268874272) (lf 3293509)) (node (lf 6789122479188201341064) (lf 96718788228421268019740704) (lf 1941613) (lf 3506547)) (node (lf 12953329809) (lf 6241755211) (lf 66528306159669) (lf 102265050841116)) (node (lf 62125695639569) (lf 14295916693) (lf 3227907) (lf 827459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2433c4970a15 0x206c434c3bb0a4a 0x1494409486b90ba 0xc54252486d8a46) (w 0x63c253486f861e 0xd6c19448718312 0x21d639686ce90e7 0x19ca43bc72d0cd1)) (q (w 0x1c4c38846738c1e 0x16b443dc66d10f3 0x1c4438986f090fb 0x122c25a46f18a8e) (w 0x220638986be90ff 0x221623e88838e22 0x12fc2d548878b5e 0x184439585e29113))) (q (q (w 0x2236396870c9117 0x1caa447c72d0d75 0x178c35d88918e5a 0x195a44ac47d1127) (w 0xf1c3a746578e5a 0x1ae431948979096 0xc8444cc1930cfe 0x1b5630586d49137)) (q (w 0x2244386489d895a 0x148c44fc5e31123 0x223432548a19112 0x1cac39686ee911b) (w 0x229644185ae9147 0x142c33d870b0dd1 0x72c0fb450b8642 0x1bc63788888914f)))) (q (q (q (w 0x22a606e81a104c9 0x22ae41a84550f21 0x1cda456c7350bc5 0x1e42457c5e30c1e) (w 0x5bc23e48b18582 0xba43d848b3878e 0x149c42548b585ce 0x5d43c348b78a42)) (q (w 0x10bc40f876908aa 0x57c23e847b0842 0x11f42d485469173 0x19a435d86ef05fe) (w 0x22f611780109177 0x942322c7190c89 0xb0c17c48bf84e6 0x230e01280409183))) (q (q (w 0x140441a82090aa1 0x16427d48c589fe 0x1752464c1f3118f 0x153a465c1d303ae) (w 0x13542a848cd8a1e 0x23460d184b6919f 0x1f82469c5930ae5 0x1f2a46ac7f705a6)) (q (w 0x235646a82e105b6 0x235e38f87210d79 0x4246cc2db056d 0x184438e48db80fe) (w 0x237e17382fc91bb 0x19c4470c6c50d85 0x1a52472c47b11c7 0x1b1434b48e78dea))))) (q (q (q (q (w 0x23a6304864e8d2f 0x23ae38f87210cd5 0x1aec476c72d0d55 0x23c6306865c91df) (w 0x1aca32cc7210cb1 0x23b438e48f191e2 0x23d635e847a91e7 0x18c247bc8e505f9)) (q (w 0x2f40c9861b0dda 0xc240ec830c8c37 0x1cc639885e291f3 0xc2a457c8af0ca5) (w 0x23ee16f85d903ba 0x192a47ec1a303e1 0x21ec2d748ff8e5a 0x240e47f86689203))) (q (q (w 0x1a7a306c60d0ca1 0x1cb434d49058e26 0x1a4a484c70d120f 0x7040f9490b920a) (w 0x243e102830a921b 0x9cc415491185be 0x99a489c7e70f72 0x10843e349158346)) (q (w 0x241c35d49178f72 0x246e390871e9233 0x64c32a871b0c5d 0x247e16887b0923b) (w 0xc2a490c6770641 0x8143f0892385be 0x249e29287e4924b 0x181c31a49298fe2)))) (q (q (q (w 0x90444c46078326 0x1540fb46358642 0x2bc12c80111133 0x24ae0df82b9056a) (w 0x16f2496c69b082d 0xb5415b492f8b26 0x24ce47182fc9263 0x49c49ac1250021)) (q (w 0x1f9417487b6926f 0x24ee0e584fa9273 0x193249ec20d060d 0x164c2b8493f8cb2) (w 0x250e24584f89283 0x1aec4a2c72d0d1d 0x1ab24a4c3ad128f 0x252e34e86ad8e42))) (q (q (w 0x135442f494d888e 0x164c2dc494f90a2 0x209c26a882292a3 0x17dc2f787f492a7) (w 0x12ac36a86a092ab 0x84c1854957882e 0x1a4a4adc2df12b3 0x68c0fb495d8e26)) (q (w 0x21341ed883092bf 0xb0c160879692c3 0xbf443b872a92c7 0x7240fb48778bc6) (w 0x259e25f84aa92cb 0xae2144c91d0511 0x208a44cc1c91132 0x137a48ec80d0a56)))))) (q (q (q (q (q (w 0x25a62a9855106ba 0x25ae293852310a5 0x217239ac6c50e69 0x98a4b6c5f30bde) (w 0xd842aa496f8452 0x182c379497186b6 0x17427d849092e7 0x74c0f084fa92eb)) (q (w 0x1b7e39686de92ef 0x1be237ec7130df9 0x25ee33489798e5a 0xbea4bec4ff0aa1) (w 0x19324bfc5c911d6 0xad24c0c6fb0e42 0x237437c49838432 0x2616441847e91bb))) (q (q (w 0x1c442e486090e45 0x1c3e48d870e8e23 0x17e2391c66905f5 0x2431689878e32) (w 0x15f42d749898326 0x263621785ae9317 0x1c324c7c7210df5 0x1c84368499192f2)) (q (w 0x159c25686d18df6 0x264e20280c28df7 0x3fc0818363007d 0x17ec2fc800886c7) (w 0x17ee2bd85648bf3 0x24fe152893f04ad 0x223612a888d0b61 0x7dc4cac1d103e9)))) (q (q (q (w 0x9c41398776932f 0x266e0bc83089333 0x1722307c60f0cbd 0x9dc4c6465f8af6) (w 0x26162178985131b 0x13f24cec4610b89 0xf3a4cfc05b00ba 0x26862a8855306ba)) (q (w 0x268e02b805909f9 0x11fc4d2c8830b61 0x269e28784f888ff 0x174a305c60b0cdd) (w 0x72c0f949a98af2 0x182e30586f29357 0x1bce2bc82bd0bad 0x94a4d6c50f0ba5))) (q (q (w 0x15e42eb49039206 0x26c637a86e2935f 0x26ce0eb81dd03e5 0x26d60e981d903e5) (w 0x1b824dbc21f054d 0x5f43b446e18e42 0x26e6124891304ee 0xa924ddc4ff0bb1)) (q (w 0x193c12849bd8c1e 0x13fc2a746098c12 0x26fe20385d88c9f 0x19dc34cc7190d31) (w 0xf1c25f847e9383 0x270e2bc85ae88ff 0x1a224e2c4bd0949 0x15ec40e46898e32))))) (q (q (q (q (w 0x272628085ca938f 0x15124e5c2770fe9 0x1c4c36949cd8a02 0x27461628780939f) (w 0x153a4e9c4010651 0x1be42b049d589be 0x13ec3f746f98c22 0x27661fd832893af)) (q (w 0x16ba4edc59f0b71 0x13742dc49dd884a 0x27860e681f693bf 0x172a4f1c9b109e1) (w 0x19da308c6110e3a 0x261e1908009130e 0x2ec05b8039006a 0x27960b080ed01de))) (q (q (w 0x15c24f3c2970611 0x8ac13349e98902 0x27b625e85ba93d7 0x174a4f7c22b0575) (w 0x44c3c349f18806 0x17dc3fb49f3903e 0xd5419f49f58bd2 0x24ce499847893ef)) (q (w 0x1bda4fcc3c708f9 0x101c2b749fb8d8a 0x27fe115857693fb 0x22462f188910b5d) (w 0x224c23c4a018af6 0x2816356872e9407 0x114c503c5e3088a 0xdcc4c34a098bd2)))) (q (q (q (w 0xb2c17d4a0b86d2 0x240417d4a0d8bd6 0x184435549018be2 0xf6c3dc4611888a) (w 0x251c23a46ab8f76 0x14941dd83ab141f 0x148428084ec9423 0x285626a85549427)) (q (w 0x285e20b891908f9 0x28661ee83d3130d 0x7e450dc4bd0aa9 0x287614182ff0b62) (w 0x111437186f50d61 0x42371c37109e6 0x28860d28a1f8382 0x25c42a8851d0651))) (q (q (w 0x10bc44285b09447 0x1122512c4bf110b 0x23bc23c4a2788a6 0x199c3454a29888e) (w 0x1a2e00483750c0a 0x94a4fdc9fb0d85 0x5ec0ae48af915e 0xea203ac0751457)) (q (w 0x1a8a516c47d128e 0x178a306c2530c1a 0x1a5437a87338e66 0x11e237ac3af0d2b) (w 0x150234fc69f1102 0xedc23e48818776 0x1b2c24484a4945f 0x178c39a86a29463))))))) (q (q (q (q (q (q (w 0xccc29584170e6b 0x28d639785e29467 0x24b251bc4611405 0x114c501492d8e5a) (w 0x1c7c390872e9473 0x1cbe2e2871f8bc6 0x105a340c6810641 0x1b5c34d84ad049e)) (q (w 0x1b0c35d86c50e5a 0x192e447864a849f 0xbec51dc8eb0b95 0x11ea51ec2c302e2) (w 0x235c2e24a3f8762 0x5c450b4a4188ea 0x223c23a4a43819e 0x1b14351472b8e56))) (q (q (w 0x291630787368d47 0x194a523c5e30556 0x9dc45746538cea 0x5c45014a49819e) (w 0x293614785bc9497 0x11d2527c2c5054d 0xc2a528c54113f6 0x1c9c2e54a5382f2)) (q (w 0x11ea52ac6c30d8a 0x228c2f14a5791de 0x1b2438c86769147 0x1ae438346778642) (w 0x2966190858f0cfe 0x105252dc4bf0949 0xc8252ec6bf120a 0xc419f467b8cf6)))) (q (q (q (w 0x298625a8a5f896e 0x174a531c4d50b71 0xd9c27d4a658b26 0x130435c8a3094cf) (w 0x5c0048a190c06 0x104c20b837307ba 0x1a3c34d8869075a 0x1aec362872d0dae)) (q (w 0xeec19984750d86 0x1a6e2bc85c88d1f 0x105c361c91908e9 0x19fe33f83208e5b) (w 0x16aa518c5a10add 0xf242a94a699106 0x12b40d784d294d7 0x1cac2f141af894a))) (q (q (w 0xeac4a3847a8e57 0x27064e0832094db 0x1aca4a4c94908f9 0x29142f146b38d8a) (w 0x13dc02f8378948b 0x29141534a6f89f2 0x1b4e4ae86d2948b 0x11ea367c88f0d9d)) (q (w 0x224e226888f9126 0x111a4aec2bd060d 0xada502c5e3140a 0x1542538c11f05a6) (w 0xccc1d44a73897a 0x29de199886894eb 0xeb253cc4d50a9d 0x29c0614a7b8656))))) (q (q (q (q (w 0x6f60c581bc94fb 0x133a444c5ed1111 0x12642c744cf892a 0xcf6187833c8b1f) (w 0x13421bac31106e9 0x125426944d1892a 0x164624c859089a7 0x162a2c6c4990b19)) (q (w 0x634113458b8932 0x8960c68224844f 0x672111c18d0445 0x125c286419d8312) (w 0x142624b85088a1b 0xf8a1f2c31307c9 0x62c0dd43e38626 0x67e0c4819e8377))) (q (q (w 0x121a19dc30f0675 0x63c2424487831e 0x12260c78488890b 0x263248fc28b123d) (w 0x1fc4f0498d8bde 0x22ce2f988b293c3 0x22fa460c2e71181 0x26e441548bf85d2)) (q (w 0x27e62f989f89373 0x1a2a508c5f31421 0x17bc4c2468b8622 0x282e1888a0a930b) (w 0x2862499c5f71265 0x17cc5284a198626 0x28962f78a2494a3 0x28f2521c4231485)))) (q (q (q (w 0x17c445d4a3d85ce 0x11fe2f9847e9177 0x22301c6030011 0x17f400446058c0a) (w 0x17fe2ff80088bfb 0x64a004c6010011 0x18bc0c946018c5a 0x18be31881928c5b)) (q (w 0xbb20c9c6330325 0x19e419042ed8cca 0xc8633e83208c63 0xe321a8c68706a1) (w 0x1cdc2f1438d8d1a 0xe36390838c8bc7 0xd4230fc7130c3d 0x1b1431443518e26))) (q (q (w 0x185e33a86168c53 0x18aa310c6750c41 0x1c64364462b8cea 0x199638c86828c67) (w 0x18da309c7190c25 0x1c6431e46378e32 0x17f638d85fc8c7b 0x18c2316c71b0c59)) (q (w 0x1c2c2ff46318e36 0x19d6385867a8bff 0x18ba004c6ed0011 0x1bb4190462f8dda) (w 0x187635c861c8643 0x180a33cc6b90d51 0x1ae433f46038d72 0x189633386248cf7)))))) (q (q (q (q (q (w 0x190231dc6670c75 0x199c32446418cce 0x198e33386628c93 0x121a302c6670c09) (w 0xc542424487862a 0x122618a8488890b 0x1212243c493090d 0x124c24444858926)) (q (w 0x199e2f588c08913 0x25d233ec5ef1171 0x17a451c467f80b6 0x1a1e05983e88d07) (w 0x1a36293837114e9 0x293a354c6ad0d21 0xb0417d46b98226 0x1b263568a348d8b))) (q (q (w 0x154a376c371140d 0xd1c44d470b8732 0x1c6644586688e27 0xeba38dc8a30a89) (w 0xfec4fe47219216 0x15c41fe85768e6f 0x23064a5844a9173 0xada4bac1e10bad)) (q (w 0x23cc22449fd823e 0xb1422b81130b96 0x28e62ca8a62940f 0x293e19a832d130d) (w 0x38453ac0df0021 0x2a0616e830a94ff 0x1b3251dca3b05f9 0x6cc3034a838c0a)))) (q (q (q (w 0x2a1e38c82fe950b 0x16c2544c66911bd 0x12f4545c2ff10f6 0x2a362a9854f03f2) (w 0x864547c3d10ae5 0x2a4e00681289523 0x27a254ac10b0895 0x37c13149e98432)) (q (w 0x2a661468a97845a 0x155427f81f91475 0x257251dc4d50a9e 0x140438d495d84d2) (w 0x2a6e48d85c88e37 0x2a762b086fd0d25 0x14ac03883370759 0x2a7e1f08a0a866f))) (q (q (w 0x222a550c6a90889 0x49411a4aa38a4a 0x1842552c2b9056a 0xbea308c50106e2) (w 0x2a6c51a4aa78e32 0x1ae42ae84469537 0x33c20a4aa98b92 0x2ab601480109557)) (q (w 0x282a388c7110b5d 0x1b6a557c335065a 0x1bcc2d74ab18cf6 0x241c339870d05f6) (w 0x1b642674ab38d4a 0x2a0c24244cf8c5a 0x13b44d886a09507 0xdc419984830826))))) (q (q (q (q (w 0x141c44d4ab587b6 0xc340fc8546956f 0x1c342d882690b4a 0x2ae638685ab0dde) (w 0x84c55dc2d10615 0x2afe2808540957b 0x16644bac9750ba5 0x2b0e26a8a609583)) (q (w 0x16f2562c5130aa1 0x17241348ac78af2 0x2b2e16188769593 0x2aa622b81131551) (w 0x182e17f860b0a8d 0x13da566c59d0ba5 0x14342764acf8722 0x24ce0b589328a1b))) (q (q (w 0x1bb21f1c9c107c5 0xe7423a46ed8a52 0x1ab44708413088a 0x1cc451a88ad120a) (w 0x104c1d084749383 0x1abc35689050d7a 0x11d448c841295a3 0x2b44222839f0746)) (q (w 0x238423a49c19382 0x14941dd872a95a3 0x2b561ed89c095a7 0x2b5e23384690651) (w 0x10da56cc3711459 0x10044f84adb864e 0xbea56ec43713e3 0x14042e24adf82e2)))) (q (q (q (w 0x2b8e0d5819295c3 0xc2a327c4bd0c9d 0xd742a84ae5842e 0x85c2aa4ae78aa6) (w 0x28c62458a3095d3 0xcd420b8017075d 0x16c4121858e95d7 0xdfc1d44aed8b56)) (q (w 0x674256437f870a 0x13400b860495df 0xf92578c3ad0752 0x26e20984170136) (w 0x11921f2c1850615 0x266a232c6750d6e 0xe2428546b785c2 0x1b721c4c4bf0a82))) (q (q (w 0x235c23c450b8c0e 0x11e2579c5c91337 0x2b8257ac2fb11c6 0x13d425a4ae18af6) (w 0x2be61b383aa95ef 0xd5e25d8357096d 0x11e257dc2d50571 0xb044994a5d94ba)) (q (w 0x27164e288cc9267 0xaea57ec6370339 0xd844664aff846a 0x48c15c4b0186b6) (w 0x2c0e19984128247 0xae2582c5a70b91 0x135c2474b07838e 0x2c2628788cd14de)))))))) (q (q (q (q (q (q (q (w 0x30a585c22b04c1 0x28e08381090146 0x1bce44886f305f5 0x1342586c6070e11) (w 0x15e42dd4b0f8366 0x246c17d85c904d2 0x11ec36386bd0ce6 0x28ee26a8a3b0762)) (q (w 0x1494588c3bb111d 0x2c5614683069627 0x11841628a5508f5 0x2c6628c85d2962f) (w 0x69c58dc23704cd 0x106c2de4b1d81c2 0xbec5018b1f84d2 0x2c8e26d83289643))) (q (q (w 0x2c9622c841d08e9 0x2c9e25a835514c1 0x10d621a84330651 0x21ca594c2910619) (w 0x276a439c401072a 0x1762595c32509b6 0xbea596c51512ee 0xb0c46f4b2f8586)) (q (w 0x2cce1f686809663 0x145459ac2d90bb1 0x180431e81ba966f 0x1cc437e85609673) (w 0x2cf625e84b49677 0x176259fc22904cd 0x2d0e28a8b4185c6 0x112254fc3d7153d)))) (q (q (q (w 0x5725a2c47911de 0x282a5a3c0c50216 0xf6c5814b4981a2 0x1cd629587351697) (w 0x2d3611581c70569 0x2d3e1dd850114a1 0x11ea5a8c2c31475 0x8ac15b4b5393f6)) (q (w 0x2afe1dd8abe96ab 0x23233bc6770911 0x146c2ea4b5780d6 0x15bc343857096b3) (w 0x2d76168830696b7 0xcea554c2c51551 0x18143458685063a 0x111c00f80510132))) (q (q (w 0xc7620a8413088a 0x277a19dc2bd0d35 0x1642342c3250b32 0x1a2e2b08567047a) (w 0x144c5afc2150aa5 0x2aae2118aaa96c3 0xca25b1c2910b79 0x5a423d4ac19582)) (q (w 0x27ec2a24b65878e 0x16ac29785c496cf 0xf6c18e452f8af6 0x143c5808adc863b) (w 0x1be624086f895bb 0x222c48d88790a5d 0x11d435d86bd0d7e 0x16c429a82fe8a5f))))) (q (q (q (q (w 0x220e44184788a6b 0x181a5b4c32508d5 0x1c3c2d54b6b83fa 0x14bc29885330b8a) (w 0x1574129452f8af6 0x19ec383858c8a63 0x274e1c889d296db 0x2db2586cb0d0b19)) (q (w 0x15ba5b6c24507e6 0x2db42e24b6f8b2a 0x2742fc4b6d8b96 0x2c044f8832896e3) (w 0xc8c56d49f18a1e 0x2c060be830c95b7 0xb0c2e584e70549 0x154c0f0830a96e7))) (q (q (w 0x98a5bbc21316eb 0x8bc15d4b7981b6 0x27661c889d896f7 0xc7244fc89f0b61) (w 0x11e435d890711da 0x88e3238222863b 0xcee15b833b0ae5 0x11f2323c67b0e0d)) (q (w 0x11f25bec54113f6 0x1245b84b7f8842 0x2e0638685aa96e3 0x3aa534ca6908f9) (w 0x14fc17f4b83806a 0x21e4334847d0b62 0x22b4398888b11c2 0x2e164fd85468a7f)))) (q (q (q (w 0x10525c3c3c713f2 0xf6c2094b8987b6 0x24062bd89009717 0x89a5c6c8f10551) (w 0x2a8434642278c8a 0x183c154464586e2 0x174c2d9854e971f 0x7742ea4b918a32)) (q (w 0x118452a84789727 0x2e5e201859e972b 0x2d9e1e38b6713f1 0x98413280df046d) (w 0x11840b48af29733 0x1bc625f86f09737 0x1c462ef857b0e21 0x2e762c38585156d))) (q (q (w 0x177c26582850b61 0x2e8625e85be973f 0x425d1c113088d 0x1df25d2c02d015a) (w 0x114c22a87c905b6 0x1f0429487b6974f 0x2eae0e482b89753 0xfd412080970c35)) (q (w 0x4d422381b101d2 0x18ac47682fb11be 0xb0436386bb0ce6 0xe1c1fa863481d3) (w 0x186e09b81350362 0x1f1a31ac11b0021 0x5a43be4bad8506 0x2ec60e582ba975f)))))) (q (q (q (q (q (w 0x7ca5d9c7190ccd 0x132c55b4bb58372 0x14844e64bb78992 0x18d608e8634939b) (w 0x2bd25dcc1cf0575 0x1f0a57ac42f0506 0x2eee1dd873f041e 0x2ef613d82c905f5)) (q (w 0xb2417d82430b91 0x24ce22a8932977f 0x2f0615f827905f5 0x2a2644582c11511) (w 0x23345e1c4530f91 0x14a43e085250f86 0x106c56a836106b6 0x21fc3e285e10bba))) (q (q (w 0x1f041aa852b0f7e 0x1cfa56ac3610a52 0x2b543dd4bc5877a 0x28a256ac7b70f72) (w 0x27043dc4bc788aa 0x177422986ab0f6e 0x120459e49c18bc2 0x1f1420d89c0967b)) (q (w 0x2b3c4d649c18f76 0x2b7426a85b3091e 0x1f24466850f13e2 0x1eda2d9cba91382) (w 0xfe42b749c18a56 0x27043df4acf8806 0x154c0f389429383 0x12ec56783290a22)))) (q (q (q (w 0x2b542d989c10916 0x14943db45b39752 0x7d22d9c5b30f86 0x79c2a849c180f6) (w 0x135421b4add8972 0xe5c1c784fb15ba 0x1efc2d98ad5064e 0x2b7629287c30a56)) (q (w 0x1544257807d03e9 0x83c29587bf09ee 0x2bda5e4c5250f86 0x14ac3df8bc90a92) (w 0x1eea57bc5250f86 0x1f142bd8a4108a6 0x13ec27e84ff0916 0x1efc1d885dd15ee))) (q (q (w 0x1f40f94a418a56 0x135425a855109ea 0x1f241078a410f8e 0x21cc20d89ad079e) (w 0x1f0c29587bf0b66 0x2b7419484030a4a 0x120425a4a4195aa 0x2f2610781f295ef)) (q (w 0xde40e68059079e 0x14943e18add1482 0x16ce3db85b315aa 0x7d2520c48b159d) (w 0x7ca56ec4af0a9a 0x16cc5d44bcb8412 0x26ce4d985508b67 0x7345e6c1a903ed))))) (q (q (q (q (w 0x17742298474979f 0x2e2c1ed894c97a3 0xaf42ec87c8929b 0x1b1c33982fd1662) (w 0x1ecc3d8817308fa 0x7e4106893b0e7e 0xec4439838f0792 0x106c2888a790aa2)) (q (w 0x1efc26a85e10bba 0x1f0429287c30a56 0x7d25e9c7b70a52 0x2f5e1e78bd5841e) (w 0x2f5c53c84f503ed 0xcfc530802b0062 0x16cc56a84d517a6 0x14ac3df85290f82))) (q (q (w 0xc63db85250f86 0x72c5e9c11f0571 0xaf416587b10efa 0x1b1c33982fd1662) (w 0x1cfc1de817308fa 0x7e4106820f0f66 0x23343e4855517af 0x1f042f085dd0836)) (q (w 0x1edc29287c30a52 0x7d42598a60919b 0x23341e7820f00fa 0x14ac3df85b315aa) (w 0x12ce3db85250f86 0x12c40fa802b13ed 0x26b43e484b317ae 0x106c19484010806)))) (q (q (q (w 0x16cc56a85e10bba 0x14ac3df85290f82 0x2b6c3db85250f86 0x23bc22240318062) (w 0x2d2a259c4790963 0x2d2a2d9c3330e42 0x104a390c3db1182 0xde2460c44b1296)) (q (w 0xe4e27e84f90726 0x10ee21d83250879 0x1afa21ec64715d9 0xe40b7847d06a2) (w 0x23361088a808c8f 0x51a56ac22f056d 0xc32090c2db0242 0x270c2b84bd782fe))) (q (q (w 0x2bc15a4bd990f2 0x7642a94bdb8572 0x1edc03e8bc497bb 0x252e4a58444978b) (w 0x2f7e3e183bf0e7d 0x7da5b1c57916c5 0x13fc2774be1832a 0x12b4368856097c7)) (q (w 0x12f40ca888c8da3 0x7ca446c4b50976 0x8244b44be583ae 0x2fa61c783ce97cf) (w 0x425f5c25f0575 0x8c42bb4bed8156 0x2fc60e48afe97df 0x61a5f9c1a304c9))))))) (q (q (q (q (q (q (w 0x5c43b54bf5841a 0x2fe61b084b897ef 0x175c2ea839908d5 0x2ff610f856497f7) (w 0x2ffe1b384ff09f5 0x942600c98f0ac9 0x124c4c44c03843e 0x17442cf4c05862a)) (q (w 0xa401584ba8ba3 0x30262a987da980f 0x2fb2605c98f0acd 0x3036132826101c2) (w 0x286a387c70f0b8d 0x3640084a1b8762 0x1762608c0d5181f 0x120c419451f8a3e))) (q (q (w 0x43c05b81349827 0x305e2418562982b 0x175260cc59316b5 0x151a60dc51505b2) (w 0xeec5be4c1d877e 0x1a0c3f44b7d8be6 0x30865678b5a983f 0x11e25bec52516f9)) (q (w 0x144c27c4c2388c2 0x4460381f2984b 0x78427e82b900ba 0x30944ef84f903ba) (w 0x15c40598231038e 0x2d6a4efc56f1842 0x15024efc9df064a 0xeec1d54c218bce)))) (q (q (q (w 0x22062f98880984f 0xb0c4dec9bd0bc5 0x115452b84489853 0x180c31f4a578bbe) (w 0x2a5415b4c2b8376 0x2a564ff822b07a2 0x30b63e982eb0f75 0x3022354c6a90755)) (q (w 0x7ca604c3b1077e 0x28a2617c1c900fe 0x1545564c318842 0x28a202ac1f303e2) (w 0x5f41854c3387b6 0x250c3e04c3585a2 0x44c52b87c506e2 0x30b40b481a90e22))) (q (q (w 0x1edc39f81f1122e 0x340f9807d178a 0x236a61bc4610f8e 0x30ee4da8c398102) (w 0x7840e982bd186e 0xb743be89230f92 0x30d40be830b123e 0x247e134828b0522)) (q (w 0x26d40f8807f1559 0xdc43ec492383a6 0x1f744a289430756 0x108423d87110d76) (w 0x30b40b48c090352 0x1f3c3a081f10fa2 0x340f9806d00fa 0x7843bf84611246))))) (q (q (q (q (w 0x17842ef82dd03a6 0x1f7c0be830b057a 0x5f448f82eb124a 0xa441458269186a) (w 0x49c15c4711840a 0x248e0e08054923f 0xae4492cbdb00a9 0x24aa604c1bf155b)) (q (w 0x1c3c2d64c3583b2 0x15261bc5df0e1f 0x3741334c3d8412 0x12fc61b4c3f8342) (w 0x30de4b487f10a02 0x31062b888b90b41 0x7c2621c0810021 0x311e0ec8c4583a6))) (q (q (w 0xaf43f6857b186d 0x1fcc0f081d90fea 0x9a462382591882 0x1c44271848d0b82) (w 0x311e1568570986f 0x30de3888c370529 0x7c2624c0811369 0x312e0ec8c490352)) (q (w 0x30de61b828f03a6 0x204626cbdb0021 0x1f2c0df81f700fe 0x402627c7b305d6) (w 0xef452b4c518836 0x30dc6274c5386e2 0x75c4b44c4f8e22 0x1fc410481f118ab)))) (q (q (q (w 0x25e438685ad097e 0x1fcc2bd84830ac6 0x9a42ef8219045a 0x313c14787f50fda) (w 0x313c06d82670e22 0x7d40e08c42989f 0x265a62bc20903e2 0xef433e4c599872)) (q (w 0x5740bd87430fca 0x317621087e698b7 0x3102627cc4f18b1 0x1fcc2d185c104b2) (w 0x1c4414a87110af6 0x168c62784e3091a 0x168c388829498bf 0x1fcc4848b4a98c3))) (q (q (w 0x1f9c3f287e90b5e 0x9a42ef8c5d1882 0x1b42484c5a30e22 0x1b462f0833307b6) (w 0x1d0c631c11318a5 0x57c0ba817b0f02 0x220e44185ae98cb 0x317c63082591211)) (q (w 0x123438887ed0b82 0x314a484cc4f09c6 0x1d0c3f28c5f82d2 0x47c10387e90f02) (w 0x6fc15c80550216 0x6a4175800d0f96 0x24243fa828f0f66 0x24263888c37189e)))))) (q (q (q (q (q (w 0x29b261bc1270021 0x1d0c0b48c4f877a 0xb5c036807d0f02 0x6fc49b82b9136a) (w 0x1ecc0d282eb0f96 0x1c442f085df051e 0xaec0e982b698c3 0x1c440d1829498cf)) (q (w 0x114c1b88c6118d3 0x242438887e50fd2 0xbac49b87ca98d7 0x31b60d187b3034a) (w 0x177c1de837114d9 0x314c3f44a6d8bc2 0x22f419d4c6f8216 0x7dc3f980330392))) (q (q (w 0xea41e883db0656 0x31941b887cb088a 0x178463787e70fd2 0x246c35d88ed128a) (w 0x1f941de847b0d7a 0x11840af817b0e86 0xce2ef81750f02 0x12ec133822d0921)) (q (w 0xcee17587b31872 0x3d407e81550065 0xcfa019cc6b0e22 0x12ec01580f586ae) (w 0x11d207ec4910057 0x1e0435d80bf18a2 0x29b41d58169128a 0xef43f4845306e2)))) (q (q (q (w 0x177c61c807d0e86 0x1f9403680330bc2 0xd6425c40338e22 0x8c03e803f06ca) (w 0xce63589090066 0x265c01980d51871 0x3174452403398d6 0x1c52452c5df18b6)) (q (w 0x16bc1de845315a2 0x9a42ef8c5d0fd2 0x1c4403e87430fca 0xeac55783ac9213) (w 0x11d435d894515a3 0x1f9c3f483bd08a6 0x1fac2f085df18ba 0x1b448485850f3a))) (q (q (w 0x1d0c61c80950fca 0x1f9a484c71100fa 0x6a2628c7ed0666 0x7c41b3846118c2) (w 0xb5c0ec89770f02 0xbac0e187cb17b6 0x24243fa828f0f66 0x1fbc0408c390fca)) (q (w 0x1f2a484c7110066 0xbac0e189b50572 0x3186388828f0f66 0x31a4635c48b096d) (w 0x104c1ee8a0a98d3 0xcdc19984c50752 0x1fcc25e8c690fda 0x31742bd85850b62))))) (q (q (q (q (w 0x21e463087f5114a 0x1aec35f8945120e 0x1d0c1de845708f6 0x1f9c3f287e90f02) (w 0x5740af817502f6 0x9a42f085df1212 0xcc3f7879d0fd6 0x70c0fb44c58e22)) (q (w 0x1fa42308448914b 0x1b5c08d86b30f02 0xd9c02e84a70022 0x13e427d84bf0902) (w 0x68410481dd0fe2 0x42c01987ef0bc2 0x131463687ed032a 0x1fd414a81e70e22))) (q (q (w 0xccc3f249098e22 0x12b4637c7e718d3 0x115c22486b10daa 0x12041b387e90f02) (w 0x1f2c27c84fb023e 0xa3c3d982eb03ba 0x65408585e11212 0x7cc2628c6d0fda)) (q (w 0xcc3f788a50386 0x131626281590e22 0x24dc484cc610529 0x1ecc61c82eb0f96) (w 0x131406d80d901aa 0xce38880330fde 0x3640d48c6d1211 0x1316452871101b6)))) (q (q (q (w 0x8d2484c7111211 0x77415a85d50b26 0x2424092829505b2 0x1fdc3d982eb0f96) (w 0x70c0f987110066 0x24260588572846b 0x16b402e85790022 0x21d4470870d18b6)) (q (w 0x120424784a70dae 0x1fc427c84fb097e 0x1fd43f6820903ba 0xa3c0d082590346) (w 0x70c0f984c5046a 0x17842ef88a5032a 0x26a211ac71104d2 0x31741bc85af0722))) (q (q (w 0xefc1d5869310f2 0xd9c3f285e10bbe 0x229647e8be6898b 0x13ec26287f10412) (w 0xa3c3fa81c30a2a 0x1b401987f704d2 0x8d403e874300fe 0xb645ed44c58e22)) (q (w 0x1ecc17587cb0396 0x1fdc11a8c39098a 0x2a5211ac7110066 0xdc4386848d11da) (w 0x1f943f485af18da 0x27ac1158c5d056e 0x17542bc84070b3a 0x1fbc13485df0bb2))))))))) (q (q (q (q (q (q (q (q (w 0xa3c3fa80db046a 0x1c4401987f705b2 0x26a619584ba898b 0x2ad41b888c10fda) (w 0x31743f387e507b6 0x11545a94a958bc2 0x1fcc2488a94956b 0x42c11582590fd2)) (q (w 0x13fc0eb82b9056a 0xcc3fb82d9098a 0xa3c3fa82350fde 0x3d419d44c58e22) (w 0x1fa41b885b30fda 0x1fcc2488c5d0fce 0x1fd43f785e1045a 0x1f94036800d051e))) (q (q (w 0x8d406d8c59132e 0x99c38884c50f96 0x2f643494a9581b6 0x177c2d983af0fe6) (w 0x15dc3f94bd98bc2 0x42c460872107a2 0xdc45ec806d02ba 0x1f9c3f287e918ca)) (q (w 0x1fb42468c5d18de 0x1f2c54a82590346 0x8d43f78269098a 0x1c4414787f501b6) (w 0x177c1ed8c30898b 0x1b453689388e43 0x2f6616c8aa4952b 0x1f2c01987f7037e)))) (q (q (q (w 0x1c4426287b305d6 0x316e22a8a949863 0xadc46a878102d2 0x1f449b88bd0e86) (w 0xbac3e5808100fe 0x2e4c0f94c618f66 0xa540df82d90b26 0x1fbc3f48c3118c2)) (q (w 0x1ecc17587cb046a 0x1c4401987f7098a 0x8d64df859c8067 0xeb41d5898b155d) (w 0x1aec35f894510f2 0x1d040b983bd08fa 0x10844cb806d00fa 0x1f743e887cf0fa6))) (q (q (w 0x8b43ea879b0fbe 0x9a42f085df0452 0x254147803305ce 0x115453644c584ce) (w 0x1f442108b02937f 0xf4433e86bb120e 0x2abe28d8be68cfb 0x70c618c51509f1)) (q (w 0x1f7c1de867c98c3 0x1d0405a82e70fae 0x1f3c0ae817b01f6 0x252207dc03305ce) (w 0x108419983bd02e6 0xb9c2f085df0fa2 0x1b403e87410cfb 0x1f7c3eb87cf01f6))))) (q (q (q (q (w 0x131412c81a318ce 0x3ee147803305ce 0x108422a847f0fb5 0x1f443e9877f0412) (w 0x1d040af817503e6 0x1fc0e0807502ba 0x1316040899688ff 0x1f5a632c0110342)) (q (w 0x1fc0e0847f12be 0xae223fc7df18ca 0x30e4638c1bf136a 0xb9c134847f18e7) (w 0x3ee07d828f0066 0x1aec49d894515f1 0x5cc54a847b0f82 0x1f45e281e10e7e))) (q (q (w 0x6fc63882b900da 0x1edc38885e10bbe 0xb9c17487b10f76 0x6fc15c447f8066) (w 0x1eec23f8ba70e23 0xb9c17480fb0f62 0x236c63840fb8066 0x36c06c80d50f62)) (q (w 0xcc17482e701f6 0x295c53387c081f7 0x1f0c39f83bf18a6 0x15461e81dd040e) (w 0x5ac3db81250216 0x1ec43dd811f0efa 0xcc17480fb05ce 0xba417387b1037e)))) (q (q (q (w 0x8d42cd447f8066 0xef41e38816846b 0x114c22a87968b37 0x30f60d081f695f3) (w 0x314c3e94c7588fe 0x1f643e787410efe 0x31e6085812718ef 0x44085812518ed)) (q (w 0x2d4c2a34c7798f2 0x12fc1e3817308aa 0x1f5c3a0877f0fa6 0x49408d87df0fb6) (w 0x2d4e17385e10bbe 0x151c3bf8ab50fa5 0x12fc1e38173023a 0x1f6c3eb87410022))) (q (q (w 0xb9c2f085df0fbe 0x68c5a98c3716a6 0x7dc0fc8209040e 0x3ec0198c7503e6) (w 0x3ec0ac847f051e 0x68404081f4956b 0x2d4e55a847f03a2 0x1f7443c89c30ae9)) (q (w 0x11e4390848d0d7e 0x108422a816b0346 0x42c13485df132e 0xa3c0e187d10fbe) (w 0x1dfc05880af08fe 0x2d4c00887d30236 0xb9c07d8ab500b6 0x7b413347218066)))))) (q (q (q (q (q (w 0x36c00880af0e42 0x2ad407d847f00b6 0x1c8655a81bf16a6 0x2f1a4e1c371140d) (w 0x10bc3b54ab58bbe 0xef44a44b539072 0x1eca61bc5e10bbe 0x31d645a87cb05d6)) (q (w 0x1f043db8a6d0e7d 0x1f64536874098f3 0x31ee63c82eb0f9e 0x154263ec4550efd) (w 0x2040d44c7f8a1e 0x320e0f98c8183e2 0xea2642c0cb13c9 0xdc41d54c8786e2))) (q (q (w 0x99c15981f69913 0x1fbc17487c09917 0xef42308984991b 0x1fdc2298a6c991f) (w 0xba43dd4c918fd2 0x178455083ae9927 0x1e24230883a9543 0xef43ab4c9595f2)) (q (w 0x271c40c4c979036 0x1d642bd8754938f 0x326e12784789933 0x2e2264ec5930ba9) (w 0x177c52e469f8d3e 0x41c4c980fe94bb 0xc2c15881ee9327 0x81410487f0993f)))) (q (q (q (w 0xdcc1b48a189943 0x32960df81f29947 0x40a653c1bf03ed 0x1c8414b4ca995b6) (w 0x1d8c01989929957 0x7cc0fb8025040a 0x2040068157037e 0x8143b1403385d2)) (q (w 0x57401680d903ea 0xce04082e90066 0xdc46298bbb14ad 0x7dc01289929777) (w 0x2eec64681cb1327 0x574085847f001a 0x1ecc0b587bb0f6e 0x2eee04080d90efa))) (q (q (w 0x31245dd81bf1249 0x36423f815d11f2 0xce04080330ebe 0x1cfc0b38c5b0f75) (w 0x3ec47c87b300fa 0x7240084167926e 0x24dc0ae80d503e6 0xaec0538362924b)) (q (w 0x35464681cb1777 0x249403e88db02ce 0x3ee49b80fb11f2 0x7a446d81d917b5) (w 0x24dc3af80fb18e2 0x31c207dc0330efa 0x236e0088167824e 0x249609280d502b9))))) (q (q (q (q (w 0x7a45dd48db91b6 0x86454f85669777 0x120419683350fe6 0xeac1d68b7b0576) (w 0x25144bc81cb0726 0x11ec53686bb191a 0x1d0c0b483bd08aa 0x1fac3f387e90fca)) (q (w 0x2eec18687810f3a 0x1f461c812501aa 0x11fc46d806d00fe 0x29b246dc5e10bbe) (w 0x5a44df4a9f82d2 0x1d8c1028aba937f 0xcc07d82e911b6 0x3ee0928c708067))) (q (q (w 0xba43b182d3121d 0x30da169c0330ebe 0x2fc1b148db8666 0xcc169847f01aa) (w 0x11fe61c807d0102 0x24940ae8167181d 0xcc169847f023e 0xb4e1ed894a8067)) (q (w 0xae223fc11f18e5 0x31c40f4c30b03d2 0x2eee0e583929577 0x314e3f682e90f7d) (w 0x316e3be82e90f01 0x122c0ca84ad18a5 0x72c27e81f70902 0xdc45058c8d065a)))) (q (q (q (w 0x23b443a844906ce 0xf741e986bb0f8a 0x115451484790d56 0x17842ef87b70846) (w 0x1ecc0b187bd0f32 0x24dc3dc87bb0026 0x2d12656c10b0066 0x594211845506e2)) (q (w 0x42c01985df0fca 0x32b417487e90fce 0x108c22a8c9a995f 0xe4c637848102ca) (w 0x72c45381a518a6 0x1fa40088caf191a 0x316c65682e90fce 0xcc2f085df1872))) (q (q (w 0x11fe639812708fe 0xc2a629c20500a9 0x79e62982b103ce 0x5640f38205193d) (w 0xac604081f683cf 0x31ca629c579151d 0x1fa20f3c47f03ce 0x1f2223fc7bb05d2)) (q (w 0x1d0a639c7f705d2 0x79a64dc73f05d2 0x2e9c63c40fb81f6 0x5bc64882e90f76) (w 0x324a5d3cc8d1936 0x31e60b78c91152a 0xadc15d81cb174d 0x1b40f381250066))))))) (q (q (q (q (q (q (w 0x170407d807d1272 0x24e40368c78974f 0x2e9c46c8c7298f3 0x316a46cc1e7024a) (w 0x323423f8a9f08aa 0x79c09282bb0396 0x1f464d893900da 0x236646c8c5b01f6)) (q (w 0xd9c2e584ff1275 0x246c15c83ab057a 0x1aec35e81cb128a 0x114c63c847b191a) (w 0x1b42f085df18e6 0x5bc49c83bd08fe 0xae249cc07d1936 0x2e9e0e58a9f85b2))) (q (q (w 0x113422a812118b5 0x24e45d38c8d152a 0x2364053847f02de 0x79c09280331936) (w 0x7a2019c0fb00fa 0xcc0f382d1024a 0x242456a403381f6 0x301c0d281f481f7)) (q (w 0xd742a483cc8243 0xb40fa41e7872e 0x15265f681e9804e 0x11aa46cc26504c2) (w 0x24262038ad7072a 0x123c49cc1c31849 0xd8426e4a95845a 0x31e62dd85bd17db)))) (q (q (q (w 0x7c2649c327079d 0x11ea64fc1d703ba 0x15a42474cad8776 0x32c601e8100995f) (w 0x32ce209890b0751 0x24262ea89090bb1 0xeaa65ac4af03e1 0x32de1b888ad0d2e)) (q (w 0x25da65cc06d03e5 0x143c2ea4cbb86ce 0x32fe1b88448997b 0x21fa660c3cb0651) (w 0xca2661c36106aa 0x1762662c51109ae 0xdc44d4cc7889a 0x135414b4cc98072))) (q (q (w 0x2192665c551061a 0x176a666c5e90bde 0x2a1a2edcad705c6 0x333e0b885f704e2) (w 0x2276241889d0e65 0x1ee2668c7210205 0xbac3af82eb0846 0x33560f5830c99a7)) (q (w 0x1dda66bc28d11f1 0x1da266cc4210846 0x33644158cdb885e 0x335e6698cd719bb) (w 0x337e3b184230fcd 0x1a3266bc2e719ae 0x2a7624183db153a 0x3372670c2e719bd))))) (q (q (q (q (w 0xdc442c4ce3851a 0x1d9c211880c99cb 0x33a6211877099cf 0xc1a3bac4230ee9) (w 0xc1a675c205136a 0x33aa676c20505be 0x335c6698ce302aa 0x15c0f84cd399c2)) (q (w 0x7be03681ee80af 0x16fc62ecc5d0fe9 0x9940d0803f06ca 0x317266bc0db0836) (w 0x41453e84090b7a 0x106c0bd817519ae 0x248a62ec0db04c6 0x335c0088075040e))) (q (q (w 0x31746688107014e 0x36c13282630342 0x3176390841b18ea 0x335e390817d11f1) (w 0x334c173829b18ba 0x23260e688c898bb 0x25ba02bc05703e9 0x49c5d5496f81be)) (q (w 0x33861998a1699a7 0x338e20d85bf19b9 0x572675c14f18e1 0x1f9a675cceb126e) (w 0x1512677c7b905d2 0x1bbc678c44d1376 0xeec4458ad319e7 0xb040b588f699eb)))) (q (q (q (w 0x33de193843891ef 0x336a2e8c4070ba1 0x17ac5984cdb8842 0x27362f389cc9663) (w 0x197a440c5251101 0x179c4e4465f8bca 0x33e60e18bca9393 0x2f025dec5e51779)) (q (w 0x14946134bc185ce 0x30160c78c04984f 0x3072656c5f31959 0x17dc56f4c1d8a4a) (w 0x28f62f48a3c95bf 0xf8a127c5e1049d 0x3458e43e38626 0x2afe2f98abe963b))) (q (q (w 0x30aa499c2e71265 0x5a46314c2b8316 0x22862f688a098c7 0x2b4a500c5e51401) (w 0x17ac4bf4ad38be6 0x2ade24b8ab692ff 0x2d9a57ac5ef15e9 0x14ac2d94b678be6)) (q (w 0x2ede24a8bb68b67 0x2e6a5dfc5eb177d 0x125c5ce4b9b8bd2 0xf161e28646892f) (w 0x30a2323c2e71595 0x149c44e4acb85ce 0x2e760b08c8e913b 0x333a534c5ef14d1)))))) (q (q (q (q (q (w 0xb9c5b94c2985d2 0x292e2fb8a4a96e7 0x2a3255cc5ed1571 0x17c45594a8d8be2) (w 0x28762f88a1c9567 0x2d421c4c5230711 0x31740744b5185ce 0x1a3e291868e81d3)) (q (w 0x3ea592c5e91649 0x17dc52140fb845e 0x2b862f68ae09487 0x2fc255fc529157d) (w 0x14a43714bf1801e 0x2c5e2f48b168dc7 0x2c225a7c529169d 0x5c457a4b098646))) (q (q (w 0xf1621683c495eb 0x2b2a323c5eb0c8d 0x17745b94acb8bd6 0x14be2ee852e96e7) (w 0x2d421c4c5ed0711 0x17dc51d4b518bee 0x3a608980e89477 0x1a3a647c5f319e9)) (q (w 0x68458d468f8be6 0x177c0af847c999f 0xb845e14cf598ba 0x1df4105830b0f76) (w 0x2f0e0b781650e7e 0x82c39f82dd175d 0x1d7c390830d0612 0x33d423a847d1786)))) (q (q (q (w 0x31d462e85df0d76 0x31d25d7c2eb0536 0xc2a5e1c29b040a 0x31d45e18cfb936a) (w 0xf6c55a4bc38536 0x1f143dd811319fb 0x2c5c28087c11286 0x1df466587c90f86)) (q (w 0xb740f082df03a6 0x1ee40b783330f7e 0xc3418587210ebe 0x1cfc1d68c7518ba) (w 0x25142f0806d00fa 0x2f0c14d87b7175e 0xa6c63a820505d6 0x1c419a83ac9787))) (q (q (w 0x131c5774ccb8bc2 0x328c22444c78f7e 0x11540898a2915df 0x1e6462e85df0f76) (w 0x1df40af88ed0f7a 0x5fc39f8ccb02f2 0xbac14d8c751786 0x297a67fcbaf128a)) (q (w 0x1224263887f0916 0x318c5c587c10f8a 0x5e43be8875120e 0x1afc1a884bd0682) (w 0x2bc4366803919ea 0x1bc2fe86390bc2 0x5fc39f8ccb186e 0x1e643da8baf128a))))) (q (q (q (q (w 0x33fc1968a170192 0x1d7c0af85df18ba 0xa6c63a8bc302fa 0xe614d8c2d05d6) (w 0x4cc22d845f1135 0x1ee2086c10d016e 0x30ca01cc2eb0072 0x4ce62e85df0226)) (q (w 0x1eda1a0c483094d 0x2a4a01cc2eb0072 0x8345ef43518016 0xeec01c44c78416) (w 0x297e5f285528c73 0x31d426386390f86 0xe41d882eb0536 0xe45e282eb0f6e))) (q (q (w 0xec45ba403985d6 0x18e62ef8b94898f 0x1d62010c0210339 0x1e12549c81d077a) (w 0x18e25bac73b077a 0x5545f24b95858a 0x131c1d88553175f 0x2e5662e8b94898f)) (q (w 0x2f925e1c1d703e1 0xef43a14bc580fa 0x154c3f28bc517bf 0x131e26382e70762) (w 0x7cc0d081cd0021 0x7d25e2cc3903ea 0x7c2619c06d032a 0x1b342444cf58386)))) (q (q (q (w 0x21d45788b4b095a 0x1cb435d8945120e 0x33fe2f085df08ea 0x26b463f85b512d1) (w 0x113422987f70a1e 0x31bc3f287e919fe 0x1f8c3ce84c718ba 0x68c3f6819509c6)) (q (w 0x26b617387e70072 0x98a1c7c38f06f1 0x33d40d189ad152a 0x26b601c80df012a) (w 0x1a322d9c3710b65 0x129c36b87e50d2e 0x1fb43f785e1097a 0x1fbc24185510fd2))) (q (q (w 0x2a563f681f5032a 0xa642a885b50ae1 0x31fe54b822d0e42 0x75c63f8a950fe5) (w 0x7d40f981a3091a 0x26b401c84c705ce 0x31fe5e18550952b 0x12b42528195097a)) (q (w 0x273c4d687ef0906 0x1b42f083ad0d26 0x2a543f28333098e 0x8b42bb4d0185ce) (w 0xf4468087f31a07 0xeb434989050826 0x17843f6848d0666 0x26b4263803918ba)))))))) (q (q (q (q (q (q (q (w 0xb9c54a87e500da 0x8b424883569a03 0x68c19d8267067e 0x341738a951a02) (w 0x1f9c4d6803901be 0x2b643f4433b85ce 0x17842ef815d02be 0x1fa24d6c2e718ba)) (q (w 0x105c35088e70d1a 0x317419989ad018a 0x1fb45e287ef098e 0x4402d87e70346) (w 0xe40f981f50342 0x1f94173833b1872 0x33dc1e7433b85ce 0x1e346318830898f))) (q (q (w 0x25a254ac8490e9e 0x7cc0eb89b5162a 0xcec01c81f50346 0x44c22a8aee95b3) (w 0xa340aa830c95df 0x154457381a309be 0xe40e981e103e2 0x214226fc33b15b2)) (q (w 0xc2a5e2c81d0666 0xcec26f8cf782aa 0x544132433b95b2 0x7840e988a482a3) (w 0x22960d1896889bf 0x19da54cca991875 0x1724280850707da 0x13043fb85df0b8e)))) (q (q (q (w 0x273c20984ab095a 0x1a44349891b120a 0x1fb43f38333075a 0x1d0c0ca81a3077e) (w 0x1b403e81f10fca 0x1fc43f589b503a6 0x15e42c98a990fc6 0xe41738c5d0bc2)) (q (w 0xfb615e85590676 0x1f40b28c370e85 0xb8c4da878100da 0x31742dd87210ec6) (w 0xdc4347467785ce 0x11542248a510702 0xeec62e85e10226 0x2944171878094a3))) (q (q (w 0x15646378677097a 0x1fc43f1879d07da 0x1f943f387eb0676 0x311233bc2e70fd2) (w 0x10fc23a4a518346 0x241435d88690826 0x1ac435788ed11ce 0x1fa41dd8c6f0cee)) (q (w 0x31742ef87e70fca 0x29443f6833b0fe2 0x1a3a33bc2e70072 0x1a342e583818702) (w 0x1af44a2891b10d2 0x177c22984750d76 0x31743f483330776 0x1fac3f1879d0ab2))))) (q (q (q (q (w 0x1fdc3f387e505ce 0x1fc452887ed0cee 0xaf401c833b05ce 0x1a3e0d18c788cef) (w 0xc34347815103e9 0xcec1f68677051a 0x68450f41518072 0x2a5c61c81f503e6)) (q (w 0xf1c4d687e487db 0x46c0bb874318de 0x14041738b950f02 0xb9c3f687f702be) (w 0x26b605885768cef 0x1234008867702ba 0x7cc0e181c10fde 0x6840d185930fe2))) (q (q (w 0x2c541f6825d04b2 0xe4173833b02a2 0x251435d88b28cef 0x1d0c19983bf075a) (w 0x19dc036807d0fca 0x31742f081a30fda 0x1f9c39087630fe2 0xcec0a88b1507da)) (q (w 0x99a33bc2e70072 0x30e4528c0df045a 0x15d256cc1f51533 0x104c25683d10902) (w 0xeb43498905139e 0x1f943a18333077e 0x31742f0806d00fa 0x12342b84b9585ce)))) (q (q (q (w 0x19dc5ca81f30386 0x1fc41f687e704b2 0x68c3f681950676 0xe40a88b1515b2) (w 0x8b450f415185ce 0x24145a587e88cef 0x1f9c19983ad0d26 0x99c0d187ed143f)) (q (w 0x37c0368c5d0bc2 0x1d0c1df80391872 0x2b6617387e500fa 0x70c4658c910fdd) (w 0x2e64390876302de 0x1d0c3f2806d03e2 0xe414d815100fa 0x9643474b9585ce))) (q (q (w 0x1fcc56c8039172a 0xcec17387f102a2 0x31742f08a1e95b3 0x2a743f74a1f85ce) (w 0x287e50f87ec953b 0x1d0c1df806d0346 0x1fcc01c87e500fa 0x287a5cac2e70fe2)) (q (w 0x16d40e18491096e 0xefc03681f11732 0xe43f2807d0e86 0xcec3f881510fe6) (w 0x2e5456c82e70536 0x1fba50fc1510676 0xf6c65983710386 0x1f9c3f287e90776)))))) (q (q (q (q (q (w 0x7cc0d187ed18de 0x1fc43f98a1f03ea 0xe41738c5d0bc2 0x7ca0a8c1510676) (w 0x54401c8b1503a6 0x544146830d02aa 0x115409941518072 0x287e2cd87528267)) (q (w 0x4256cc68f04c9 0x7d40f981a100b6 0x1e0258ac0af1872 0x289408d8b9582ca) (w 0xeec3f687630022 0x684134872100b6 0x98c0f987e518da 0x2c543fa815904ce))) (q (q (w 0xe40a8833b0fe2 0x248c0084b1585ce 0xe458a80e101be 0x31a42f08956962b) (w 0x6540d187ed097e 0x37c3f38c3903ea 0x1fd401c8c5d018a 0x54419d82e70fe2)) (q (w 0x11f436784aa92af 0x1fb41dd84bf0666 0x1f9c0af81950346 0x17842ef815d03ea) (w 0x1fc43fa803918ba 0x255c3f281510676 0xeb2367c2e7162a 0x1b4e19984ab0da6)))) (q (q (q (w 0x6540d187ed097e 0x255e01c82e70bc2 0x236458ac7210531 0x1fd401c87e712ae) (w 0xefc03f806d02a2 0x1f94367807d0e86 0x1b3e19d82e70fe2 0x138625b835709c1)) (q (w 0x1b3a4abc05711b1 0x7c40fa81d319ee 0x20ac46d8756986f 0x177c67048db9036) (w 0x1b3a622c3bb1877 0x16c0ae4c69861a 0x44636c07f03e6 0xb7c16e8af89923))) (q (q (w 0xb743cb4af9903e 0x203c0b2845305be 0x11f457c83330ece 0x21d447084ab08ea) (w 0x12fc2d88ab90e2a 0x1c5618585e10bbe 0x325454a8cbb1421 0xb7c16e806d00fa)) (q (w 0x1b3c62e8813136a 0x2a5601c8c370346 0x1f43ca816511b5 0x1ddc4da82dd00da) (w 0x54462e8a950e2a 0x31a43908269032a 0x1c56367830b186e 0x1e443a98c6319fd))))) (q (q (q (q (w 0xb7c16e807d192a 0x209c41a8333136a 0x1eac40288171096 0x65462e830b0e2a) (w 0x31a412e8c91012a 0x30dc01c81a10346 0xc2a38ac33b0d9e 0x2a5603e809103be)) (q (w 0xec440b83bd0ea6 0xf1c54a87469573 0x1c541d88ab90776 0x1d1a38ac33b0d9e) (w 0x1b3c0bf83bb078e 0x5fc19d8a1f0e2a 0x33fa50fc7150d9e 0x318c22a88270666))) (q (q (w 0x20143d5819518ba 0x2a5601c81a31096 0x2ad454a83dd104d 0x317440b88350226) (w 0xcec3c8875302be 0x1b3c0bf8179186e 0x259a19dca1f0e2a 0x104c4b089678bc2)) (q (w 0x11f435d8875120e 0x4cc4184a958bbe 0x4cc4074ab9909a 0x2a5455c83331032) (w 0x2d2c41c4a9598ba 0x2a54427881b10c2 0xcec23e86bb120e 0x30dc0ca80390346)))) (q (q (q (w 0x57c2ef8c5d02a2 0x15da54aca1f0e2a 0x104c25683d10902 0x1784427881b0666) (w 0x2bbc55a4af998ba 0x1d3c66588310226 0x12fc26487a71026 0x9a457c85b1092a)) (q (w 0x5fc54a8a97045a 0x21d44768907128a 0x11f435f88790d76 0xe40d186cf0676) (w 0x31740a88c37032a 0x287c38a815f0bbe 0xeac1b68866952b 0x20a403786eb0906))) (q (q (w 0x125c54b8c050c0e 0x129c2a0826904fa 0x259c512832f066e 0x1d245cf8889097e) (w 0x1da4411880d1056 0x2a543d187fb1042 0x251443a897310f2 0x11f435d86c10d7e)) (q (w 0x31742f085df012a 0x30dc0d1819502a2 0x5fc0be815f0072 0xcec50f87150d9e) (w 0x1a041c5810c86db 0x20a4021857d0c06 0xcbc19b84990022 0x19541018287101a))))))) (q (q (q (q (q (q (w 0x64c303862d0c86 0x15042d881b10486 0x259c43788710a8e 0x251443a897310f2) (w 0x1b0435f84990c56 0x11f453486c70d76 0xb9c62e85e10bbe 0xe40d0819505d6)) (q (w 0x68c4114203897e 0x20aa143c039186e 0x30dc0a882870406 0xcec50f871502be) (w 0x4cc41c420386da 0x32420a42eb90c2 0x64c2ad80430c06 0x90c3b388190022))) (q (q (w 0xccc19c84990362 0x151c2d8886f10e2 0x12fc4b38889094e 0x21d448385e10bbe) (w 0x21e436089730d76 0x177c23e8ab90d7e 0x68c0d0819518ba 0x54410182eb0072)) (q (w 0x287c61b817d02be 0xdb438a86cf0676 0xbae39b8b5a8407 0x13fc24b881d0ba6) (w 0xccc2bc84810362 0x151c2a085b10662 0x22244378871094e 0x17842ef84bf12ce)))) (q (q (q (w 0x11545778ba28673 0xe2e3d3883d1062 0xe2c264832d0789 0x1dbc409874f1996) (w 0x21d44b988790672 0x1b0435f894511da 0x31742ef847d0d76 0xcec50f815f032a)) (q (w 0x1c540be817f0406 0xe461b81a30d9e 0x2c5c67688648673 0x12b4244825909d2) (w 0x241c43a86cb15f2 0x28b406486bb0c06 0xccc61d847d002e 0x1ddc40d88db0086))) (q (q (w 0x1eb4404884f0022 0x31742f085df0672 0x68c0d0819502a2 0x5f40af8039186e) (w 0x287c38a86cf02fe 0x5e101855906da 0x122404184e90755 0x181c60286cd021a)) (q (w 0x259c2538547065e 0x251443a8973066e 0x1b04142827d0c56 0x2df451286c70d76) (w 0x1da4406874908fa 0x10c3d187fb1042 0x65462e85e10bbe 0x12fc2ac8a1f02fa))))) (q (q (q (q (w 0x1b3c0bf82031056 0x54461b871502be 0x4419d8017050e 0xe461b81a106da) (w 0x259c1998786802f 0x1e1423e86bb10ea 0xcec00b87950f1a 0x31742ef8179143e)) (q (w 0x68c0ca86cf02a2 0x1c540af8039186e 0x3c40438138802f 0x21e03880888107) (w 0x16ea086c50b09a1 0x684008415189aa 0x2d1213ecc0d0407 0x9740fb428588aa))) (q (q (w 0xcbe17387e4850f 0xeec197820b0e8d 0x1bc219bc017078e 0x7e462e85e10bbe) (w 0x1fb219cc337002e 0x6844cb433b840a 0xe41c5c01106db 0x238445943c59872)) (q (w 0x1c843b18c5d0dee 0xb9c00b82070e86 0x1fa42bc8a9c892f 0x123c2ea84f90fca) (w 0x1f9c19b8c9d0fe6 0x257c19d81dd03b2 0xe400b81d11872 0x57c51644e985ce)))) (q (q (q (w 0x1743f2815d0666 0x27343f784fb06ce 0x17842ef84e90fee 0x77419b81f918ba) (w 0x30e44af833b078a 0x1f9c00b803903a2 0x30e4143849705ce 0xa1e00b803903a2)) (q (w 0x1e0207ac0f50975 0x1fa40a1816f0266 0x2bc05387f302aa 0x1f9c4cb8267045a) (w 0x76c0ec87210ec6 0x37c17382070e86 0x4ce01c8017050e 0x28b41b3837113ad))) (q (q (w 0x31bc3f287e902de 0xb9c62e85e10bbe 0x4cc0d1833b066e 0x74410381dd0e86) (w 0x1c8410287f50ec6 0x4ce00b803905ce 0x3143fb859315b1 0x1bbc3f98417139a)) (q (w 0x1a4c4a283db120a 0x1784199868d1966 0x7e401c82e718ba 0xdc419b852d002e) (w 0x2e2c1c08544850f 0x2514483897314ee 0x177c23a86bb0d82 0x5c0fc8c5d0bc2)))))) (q (q (q (q (w 0x1fac3f1879d066e 0x1fda19dc33305ce 0x115422987811686 0xa1c3f7833b089a) (w 0x1fa419782e70fce 0x19dc248428785ce 0x257c01c81a301ea 0x3034070807f13c2)) (q (w 0x1fb40d18bf304c2 0x1fd401c82e7050e 0x5c102813305ce 0xa1e10280168267) (w 0x259a197c3710895 0x151c377887518de 0x9943f68195097e 0xb9c2f085df17e6))) (q (q (w 0xcdc00b81f90072 0xa1c58a8133050e 0xa62143c1330b46 0xa1c06d81330b46) (w 0x1244270433b8072 0xcec130852d0cee 0x30e409985a303ee 0x37c070801113c2)) (q (w 0x1bba19dc039050e 0x1f942a38333125a 0x177c19d87ed097e 0x5c0fc8c5d0bc2) (w 0x1f9c09980c5066e 0x1fca19dc2e7050e 0xf442ad84810aea 0x241c43a8415094e)))) (q (w 0x12fc2bc85470dde 0x68c12f87ed0672 0x177c3f3833b032a 0x7e41738c5d0bc2) (w 0x3140998337002e 0x1cc039050e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(11,11811676219),(16,1324097326733918247),(21,127008760971407),(24,119309226336310),(25,102816552321087),(28,105560700084283),(42,96768433021074),(43,11812520075),(58,693638465322098827),(65,3167086949730206889318536343312767618132377617),(67,673463562802440916150167601159),(77,846853145309220565352855535686),(81,65289816507427531120648328),(116,480499971768766437902993168416275446366237),(122,127008760971398),(125,1099011912359174291),(126,1089999768187617423),(134,297137347494842340577020018722),(144,127008761053319),(145,846779545692643467),(168,1121530463808970936),(179,12550520971),(201,1819509228529057826),(206,1324087979945549830),(207,1324114368224616454),(215,59822521210098784988871188381136650310),(221,163831125205002),(222,163834346430474),(243,15906709713),(244,11812397191),(247,96768433111055),(257,100616522317962),(273,14757656497436332810258),(274,11289920813158069854226),(275,14352080331592878678034),(282,1117027414004564156),(295,874016801191291753827765051447),(318,101167351873674),(322,38688983931447000015544346),(324,297135834677153679077911314456),(344,11409866887),(361,12654984399105542512714),(373,134156727894237),(374,1801475039548620854),(398,1427404240209083490489660446052616339114442784),(400,14794739153262386675778),(407,12765628834200420999194),(414,12027736550504451858438),(416,108203104102101054196080678),(424,102265051635847),(427,127008761258150),(433,55616491349509745386061958),(438,12282085511),(442,12175328513094859710474),(447,12322920488329584156742),(452,4103505916690493054526937070523963172245274690),(453,100615112999050),(454,126034501605920164077453324),(455,14027415690),(457,129207784259722),(497,282280555275775397087943393298),(498,869298093987963025),(502,133603012305072),(538,136903761952921),(541,16644776088),(542,4192714342501109059612010883309064809450373186),(562,2515266406971510306941989988876316),(575,105565330817087),(578,194620672491619),(579,194621209362531),(580,194621209395299),(600,1589821252104241226),(601,38689020838453646253965344),(610,1360007),(611,977396031527518352),(615,277330306866276256178634031138),(616,13282196222757367775272),(617,13282196226605859799080),(623,1117025211424104624),(624,1117024664487215270),(644,1639371844329750604),(646,7383693401798483623816631249633354),(655,139102986543292),(663,309521584070648515997475733566),(664,767558189680284468151704805398),(666,511837851565370890597002415801707560108064),(671,2596448044913133960453769537191968),(676,98418103083146),(709,13724936103172250681428),(710,13724918087124272185396),(711,13724936101522781667380),(712,13724936103172250435636),(717,16106790929),(729,284758551601751309691831050254),(744,134706416558269),(749,1139544861982654621),(753,237503102435390),(764,14351864145614343323654),(765,13651153631026661179442),(766,14499438098204019736582),(767,14647012050793696149510),(768,1747451634491129890),(769,14942159955973048975366),(770,15089733908562725388294),(771,1842027226665910306),(772,15532437764030356406310),(773,21269940117222110271084279698156814368),(774,12654745688531666354198),(775,3547451),(776,2596457948433337581060219975884860),(777,3186959),(779,3547409),(781,212523165492200682788326650029407069528578917757329434),(782,3318037),(783,3449113),(784,3547417),(786,3350811),(788,3514653),(789,3547421),(791,1805998429646946338),(792,14499591248083033849922),(793,3187043),(794,10537361542),(795,3186983),(796,37782916756028488824389661),(797,3350823),(798,3186987),(800,3350827),(802,264950301641537240492568870991),(803,4612181450124486377504),(804,3350835),(805,2892087),(807,132505110683753),(809,3547447),(811,3383611),(812,3416379),(815,14020088512500852293692),(817,3350845),(818,3187015),(819,11806479192865622130736),(825,3547457),(826,14647165200672710262850),(827,1094475326778859654),(828,3318105),(829,14942313105852063088706),(830,460550268420589904088094875662),(831,1090000867430719627),(832,15052993570294320398402),(833,4612181464420083810336),(834,9335174029561080512725),(835,14228807859),(836,3187019),(837,921139219441970303187357958226),(838,100949254004974105169363023),(839,9187577558970179969191),(842,184176788488254),(843,3514703),(844,3187027),(845,14020628948305098539068),(847,316947410068982056475947171862),(849,3514711),(852,12802535827099206893582),(853,100063276326966),(854,3416411),(857,3514715),(859,139101174431901),(860,94905288935628472513347613),(865,1544805047106994256),(866,792320313167227029267520159773),(868,190773858254910),(872,2353044271366085233431656417189926),(873,272378244514514777173865578510),(874,3481959),(879,3383659),(880,3416427),(881,32342381650910976496230442),(886,38689574245281106435366974),(889,435603470956614993225089354420968269217824),(890,38689684867189406882578446),(892,1860111448459337810),(893,284759458296147542561427701798),(894,3449203),(901,1085489020191482032),(903,316950433453554850310979551288),(904,12617998490),(905,2028461339082590766840669842767906),(908,176480207093822),(909,316950433158379922982496092208),(911,209465555927102),(912,12416393279),(913,124524082079557739306483744),(917,4722861929412097081406),(918,38689020824942297481789462),(919,38690238436164598141517886),(920,230906032668734),(921,233105055924286),(922,316947410474810426097557692478),(954,1089954680358510679),(1076,1504264403250921542),(1077,12323542065895017365574),(1078,15435964527),(1081,14832836817),(1082,3383655),(1083,38689684804132414358421536),(1084,3449209),(1085,3088705),(1086,11843386222602074521656),(1087,1094503917638443206),(1088,1657386792527921231),(1089,38690090862202111517982752),(1090,38690090808152316772089881),(1091,38690090862199911957856288),(1093,227057741971518),(1094,38386042693122816755359914631568482326),(1095,4722861929411560063008),(1096,38690090862212007122681912),(1097,8154037401810433982496),(1098,4722861927212536807456),(1099,1080990364070625361),(1100,103366643728523),(1101,247613398103517356856889901090),(1102,38689869460746876463071270),(1103,38690090835187110823575608),(1104,4464634545523806371902),(1105,202868486160446),(1106,9150670557824788332711),(1107,129205166981262),(1108,101167351931015),(1109,131951865233501),(1110,235304079179838),(1111,38689684790618316605898774),(1112,8855139778499468304443),(1113,1585329197147168785),(1114,102266795728959),(1115,131956831281259),(1116,133605831123122),(1117,8356652372350208324825991883391008),(1118,1094477525801844870),(1119,11437526296992653131814),(1120,27506309415048039130251290),(1121,109962371203209),(1122,1044903840342433882),(1123,1062978716085379211),(1124,129758144102539),(1125,16980541611),(1126,106113610784913),(1127,1121528814205984944),(1128,127558852821175),(1129,1139547611231568050),(1130,851266649557827642),(1131,3121505),(1132,828762948562632842),(1134,3121523),(1135,96718788228420168709439520),(1136,3514721),(1137,2892097),(1138,1445725855304777760),(1139,3481935),(1140,3449143),(1141,3121473),(1142,3383643),(1143,2892123),(1144,2842939),(1145,3121499),(1146,1873567819904974880),(1147,316940458302680306703321661469),(1148,12953518240),(1149,139102986444960),(1150,127005875372202),(1151,3383607),(1152,2535600816705830098665558319235104),(1153,11843088949288446083094),(1154,3449175),(1155,3383639),(1156,1139540462124204220),(1157,2810191),(1158,11812323467),(1159,12953551008),(1160,16980123808),(1161,1116998272918667321),(1162,127005875388566),(1163,136351656386614),(1164,2892119),(1165,3416445),(1166,15435948118),(1167,103366643761291),(1168,14315123807345938333762),(1169,96767426314379),(1170,842261101517365390),(1171,105560700477504),(1172,131954281144384),(1173,846779546699489414),(1175,1139547611231617208),(1176,1139516821147631770),(1177,3357703773920434716701),(1178,102814740201606),(1179,12550627462),(1180,16175161570),(1181,129758144315579),(1182,132504104698040),(1183,153522700935644899692954042390),(1184,1139547611231699122),(1185,1094504467595583658),(1186,3383631),(1187,2892111),(1188,316945898764084041054958125070),(1189,1544785255830536266),(1190,34760011924706101771681818),(1191,9298280537558256320614),(1192,1139547611231748312),(1193,1121524407836917846),(1194,16644571265),(1195,101167352119462),(1196,132504104698016),(1197,139104395731104),(1198,106114683740217),(1199,127005875323022),(1200,1089997560506671187),(1201,1134992872366907451),(1202,102815478431883),(1204,1117025214578606256),(1205,131957099716711),(1206,16644964481),(1207,102816686727315),(1208,132505715417264),(1209,3481969),(1210,16980541660),(1211,15772238013),(1212,3383667),(1213,3039553),(1214,132506721845357),(1215,309520072064607570598071566368),(1216,3039543),(1217,103366643761203),(1218,36574286102342783025283097),(1219,2028448957264014187361744988487686),(1220,247607957051741242705001398278),(1221,113643749955256794804297784),(1222,1693419988129865753),(1223,3416435),(1224,3088755),(1225,3732384315048053245169140466040967),(1226,11476975758),(1227,1360014),(1228,1116976274834137143),(1229,1715941832947073056),(1230,14020102025498824900637),(1231,129207784136843),(1232,1085497266260017296),(1233,129207784038539),(1234,13023977843318680387640),(1235,1139543212648317098),(1236,127008760971335),(1237,129205167063182),(1238,1094498966211616915),(1239,139102986403957),(1240,3481963),(1241,132506721845390),(1242,1548430),(1243,94904919870141509616984090),(1244,1116981224045748279),(1245,139102986403949),(1246,38689684790620515897589802),(1247,32342123337931752686624782),(1248,96768164503687),(1249,316950432973898962650358308893),(1250,7261729108613627952497468728164422),(1251,1135040155125456974),(1252,14020088508102268911676),(1253,9150449786876590481433),(1254,13577366650333239574576),(1255,3449191),(1256,7084252354570109820987),(1257,121510599155912),(1258,9150670557827942711496),(1260,121510196502728),(1261,9298280542513307254996),(1262,113643749955257344492765209),(1263,9187577560622870315190),(1264,15771943051),(1265,15680227917992938782762),(1266,3122240455364105195389349438561857214248787978),(1267,9150454358654328242328),(1268,134156726853683),(1269,1094477526070509718),(1270,136905573728361),(1271,1094477526070542490),(1272,1139543212648243404),(1273,85767678812187),(1274,16913006721),(1275,14564253830),(1276,1585329197147226129),(1277,3023201),(1278,103366643826845),(1279,1094498968359362743),(1280,37783396492997435614281784),(1281,4722861929412096933920),(1282,38689684925745548692537370),(1283,38690238400125353480118301),(1284,4612181464419681255486),(1285,2028466290842674116885172300431366),(1286,96718677547956825762299933),(1287,1508776250088030288),(1288,4169378540207890579470),(1289,13356005721448725102666),(1290,1121528813870252208),(1291,38688873246482259215908886),(1292,2028466291749516060052333485178886),(1293,132502963167313),(1294,62480206769714182103696266515259326489),(1296,127005069992082),(1297,1085495068109471920),(1298,36574175471417936736157721),(1299,1558314196654440474),(1300,38689020838453646253621274),(1301,693638465322098830),(1302,316945898764084041055226871840),(1303,12987084337027641581600),(1304,76171477315286115515269330),(1305,38689426653311919024750614),(1306,228707009413182),(1307,38690238409130902661890077),(1308,9187573055923462799573),(1309,5050916748228279671985533182509088),(1310,37782916774043986778587161),(1311,1585381976390205472),(1312,1094503917571219669),(1313,3210093795282921119769),(1314,38689684790620515897589786),(1315,38689684790619965537730586),(1316,316949224121776236378945110041),(1317,4058698075764693647385),(1318,1121530462130856089),(1319,16617114724944771795730637837180223498),(1320,133602945056915),(1321,106115489988765),(1322,13023977845517972111420),(1323,27506014208585616442236954),(1324,2515308503280075497729613917339700),(1325,108203325476542386793103430),(1326,27808540869951695685419030),(1327,132505111232654),(1328,127558852821192),(1329,1121530463808970968),(1330,1139547611231781084),(1331,129758144053323),(1333,1085497266327126161),(1334,264946977058585755721895387150),(1335,129758144512204),(1336,106115422896285),(1337,132506990280809),(1338,100615448510598),(1339,12322934004626561294410),(1340,1121528814205984976),(1341,12323321318042336092174),(1342,116560246309013),(1343,12282159242),(1344,106114684551325),(1345,262474119589653374185372729350),(1346,15089909585234358575138),(1347,38689684804132414089986080),(1348,316945897915452737874433409053),(1349,2596448042192239105997169574150176),(1350,4888645085047202400040100240490528),(1351,134156727500883),(1352,134156726722611),(1353,138548129792081),(1355,133603012305043),(1356,133602945056911),(1357,38690238436164597067530300),(1359,139100771664026),(1360,227808473316528056540720521230),(1361,1860057022432141374),(1362,1089974476467519658),(1363,38689684804132414358487072),(1364,63145348290971402350547984298977746973),(1365,1540278906819895321),(1366,103366643810474),(1367,139104865886438),(1368,13318999627365622546498),(1369,6957492958207785945055953966006304),(1370,27506309392519592814026778),(1371,2535581007851665260734022372622370),(1373,869298094726185114),(1374,132504104689824),(1375,13577366650333239771215),(1376,1139547609688015048),(1377,1121528813870399688),(1378,132506923630768),(1379,136903694680181),(1380,940909693458729988909940834361),(1381,4612181450124486393898),(1382,9335169527061367455956),(1383,133605831155925),(1384,454635521119782121529873874434648889769998),(1385,508957341333971006),(1386,1094478076094660755),(1387,139103053611165),(1388,9187577558970179969174),(1389,16644776141),(1390,8892380109250009637006),(1391,11806208975238779568153),(1392,114852565094406983399596124),(1393,14905419600110645731362),(1394,1085473625686147217),(1395,132506990485680),(1396,1085495067505336465),(1397,846851936235817990384456908807),(1398,7627107077052457967525339046019156),(1400,67963555881682433734205539306254295058),(1401,38690238436154701194428448),(1402,4464526432741718720537),(1403,127558852591715),(1405,1139516821147566234),(1406,1751929944545746950),(1407,8929066404872709161106),(1408,106115221553305),(1409,12618036865563303231567),(1410,940873120095347681622732800057),(1411,129205234262170),(1412,9335142504913780211913),(1413,1094477526137757862),(1414,297140974715023048830643142690),(1415,13282196222757367775281),(1416,38689795687275333797003296),(1417,4722875440210375065632),(1418,136352328261695),(1420,1139544862318362829),(1421,8929061901822569136274),(1422,1089998115900416135),(1423,136905572950073),(1424,53174170755541373038279150681255804960),(1425,1121528814004502732),(1426,1585335794150318160),(1427,127558852821209),(1428,1121502421899804825),(1429,9298280542513911234761),(1430,139103993299146),(1431,792320315380849830561017430048),(1432,11806479192865622065184),(1433,123314123368387317909225538),(1434,139104060407995),(1435,139103993299131),(1436,30225285546889102483537930),(1437,38689906390267671071047742),(1438,127006881423459),(1439,842273746773524627),(1440,139104060407965),(1441,139103993299101),(1443,87970459901975),(1444,136128068501605072126751667837006543773702),(1445,103367400792108542938767439),(1446,1094503914685292727),(1447,37783101309060160976257103),(1448,616566985867709920896671506464),(1449,136349643128921),(1450,1094478076094898330),(1451,6493974576207536177288),(1452,139104597450940),(1453,134156727894228),(1454,106115422945456),(1455,132506990542993),(1456,132506923434129),(1457,1121515067424317557),(1458,12987084350772408983569),(1459,34156213174246631775928337),(1460,121509726724252),(1461,123616834470152191827386402),(1462,4237315833064303522959802078134545244209348674),(1463,1121529913046376658),(1464,117570471157442691406618630),(1465,7708093113515333501989859394805810),(1466,85771571306524),(1467,132505111371936),(1468,101167352135833),(1469,1094477525197996179),(1470,4169450606598625550368),(1471,12987084355170120368160),(1472,15200693644017212915800),(1473,693273019548548698589418889223),(1474,106692426456441132325404720),(1475,316946806270213582607442247697),(1476,12618090910408166268950),(1477,12618090910408166268998),(1478,12802319643320634392602),(1479,15975159623998677270554),(1480,76473745654662473696542925),(1481,139104597016753),(1482,864776894657339417),(1483,138554908754137),(1484,1089973376754573478),(1485,4612208484366701273105),(1486,309521584107388850967010287633),(1488,136903694680169),(1489,12765561280206010277917),(1490,116009685147786),(1491,139103993028762),(1492,128655075172406),(1493,103366643630219),(1494,9150404751430072582169),(1495,15906242721),(1496,129205167079578),(1497,316950433047496771816586149936),(1498,11812323371),(1499,2535600816102142132265419658395682),(1500,1058448728715903115),(1501,129207784398986),(1502,96718677800160054565314592),(1503,940931148534558564588705980448),(1504,96718788228419618550841369),(1505,15906242726),(1506,1135033558256771143),(1507,38688983931451398062055450),(1508,132502560841870),(1509,16174629006),(1510,1035927981263011974),(1511,8671005642622873198726),(1512,12987070838873948618832),(1513,103366643761309),(1514,132502292406414),(1515,106115221553297),(1516,1139543759182545066),(1517,103366643761299),(1518,132506990543037),(1519,864770298728800320),(1520,11409670183),(1521,13356510122957723156522),(1522,15906242702),(1523,136355617013990),(1524,114912589840528),(1525,6899906535768877908119),(1526,131957033582809),(1527,8966135548799832473746),(1528,1089973926375932043),(1529,127005942538390),(1530,8892127869183204720784),(1531,83568924041249),(1532,1040450824424702118),(1533,1139544860371943580),(1534,13651113095329265180727),(1535,129204025663563),(1536,1878064824006098994),(1537,93695994050526330485137446),(1539,127008760782983),(1540,12617998512),(1541,1878064273109434418),(1542,101167352037514),(1543,84122774159498),(1544,10268893322),(1545,1053905541636317274),(1546,703177750965524787600633831443),(1547,13651113095330943262770),(1548,1139547611231699156),(1549,139104597401787),(1550,111225898279992691517685777),(1551,58033051522964969591652384),(1552,111225787599531549741875280),(1553,12987084357369210339357),(1554,132506923581610),(1555,1504264403250921486),(1556,495431696830038041),(1557,2435231450148756340742),(1558,102266795933759),(1559,12550799499),(1560,139103993348266),(1561,11811479567),(1562,842274847426224262),(1564,1196175),(1565,255042247670913658701652164630),(1566,100616723611783),(1567,100617260572807),(1568,1135043461848514738),(1569,9799065738),(1570,279805581965369832403850493974),(1571,9003105606937211265195),(1572,1548423),(1573,126456522260650),(1574,846779545692487814),(1575,316945898911653487293677838350),(1576,1035933472713662528),(1577,133602609111123),(1578,1117025214175510699),(1579,16174596242),(1580,1360018),(1581,864791194482761756),(1583,32342123337931752686698513),(1584,16980467938),(1586,12282118282),(1587,12550815898),(1589,1094503917638443174),(1590,96767761891467),(1591,105560029061184),(1592,12550619278),(1593,1135012671428460607),(1594,105565600006207),(1595,579403092211662194058413424672),(1596,1121530463741853880),(1597,4746544415960542909805972800405518),(1598,837755298839748666),(1599,132506721845414),(1600,1035927981665894543),(1601,126456052449450),(1602,25577393810342749760629556947743772732714110763015),(1603,100949364703452945466384454),(1604,100949364703452945466384398),(1605,6899906533569049313422),(1606,1053947878135644223),(1607,626454483561383911671351197744),(1609,117112015749264),(1610,16912711773),(1611,136349106503761),(1612,9298248963432396005392),(1613,864791193677455376),(1614,1139547611231781052),(1615,1941670),(1616,11879186496),(1617,2028466291749516073564784185065478),(1618,12550799502),(1619,12550717582),(1620,74960964809927532383223956),(1621,136351858475071),(1622,1585329197416046624),(1623,134705611301043),(1624,65289410570967669760229521),(1625,272373408220917990300324544582),(1626,1049465722005487786),(1627,316945899465109856002182201358),(1628,11812552719),(1630,1139544862318485692),(1631,12765628834750780792858),(1632,1085484072456257681),(1633,1094503917571219657),(1634,8892398125847945208020),(1635,139104060145757),(1636,2028448957263792763382466160500745),(1638,16913465473),(1639,8929061901821495361671),(1640,7969714099905612644415),(1641,12617998475),(1642,869295894360752271),(1643,12953264191),(1644,136349643120727),(1645,10201538649),(1646,16644243545),(1647,105563317542976),(1649,127555698098265),(1650,9298212923638247186507),(1651,10201276494),(1652,1053925882802675799),(1653,102814404690054),(1654,16980123832),(1655,105565330784319),(1656,7464553188627929515769365560688688),(1657,8356979211188603014423044617273392),(1658,15772024998),(1659,106115489988751),(1660,16175161486),(1661,106114684551310),(1662,284753715345052500817749450778),(1665,1094498968359329939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076587,get4 s2076587 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076587 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce414857b1059 0xa1e42683331031 0xe600b82050071 0x328219bc37109e5) (w 0x5e01c801705ce 0x15d201cc5df0509 0x72c55642858af2 0xce61b2804085cf)) (q (w 0xcee2ef83bd1109 0x17621c0c4f50aa1 0xf6c2b043c58a36 0x146c11a8b58892f) (w 0x13d60eb82b489d3 0x1382285c1cb09f1 0x8145ae45758346 0x1e5422b88388c5b))) (q (q (w 0x195631786608c87 0xae2330c5df16c9 0x8ac15a46cf85ae 0x2c2c01682628de3) (w 0x2dac34047158456 0x8d611a85d48e6f 0xad21f0c3e10bf1 0x219e2e38219057a)) (q (w 0x16fa437c3c7110d 0x167a1adc35d06b6 0x76402b435d8456 0x22160ee84f890e3) (w 0x197a443c1a304c1 0x1c7c32f488991ba 0x314c2e448db8bca 0x1c74496c44711bb)))) (q (q (q (w 0x259e456888b0d66 0x235e23c88d70cbd 0x275e2dd8b970b7d 0x1d8250fc21f04a5) (w 0x1d9a534c0170066 0x6fc5ed4a958a4a 0x2ae616f893c953b 0x1f42577c5930b75)) (q (w 0x1f743eb87d30b66 0x2ac426945b38fb2 0x2be616a82b49563 0x2c2e00881a900ad) (w 0x2c5e0ca81b903e1 0x108c5c4891908ed 0x16d45ac4b45819e 0xb7c1098ab90aa2))) (q (q (w 0x16d42a84b5d8a36 0x2e7e2f7888e96cb 0x30162f7842f1405 0x30de0b481650e71) (w 0x300a629c5ef1129 0x14a46434c03802e 0x1f0464487b698bb 0x5c2f3873298c7)) (q (w 0x321e0bf830a98d3 0x27a2522c0171489 0x16b445f84a70af2 0x27a643c88e9139e) (w 0x95a648c1c71861 0x13c0de4ca1843a 0x32ee00b82a5054e 0x2ff2665c4ff1285))))) (q (q (q (q (w 0x11042e44bfd87b6 0x263c48d82a70aca 0x11062f085dd0cb2 0x8942c686490e11) (w 0x22c01f4225847a 0xdc4424408b86be 0x19261d683ab0666 0x8c25d9c5eb1765)) (q (w 0x9cc5434ce1801e 0x3406105830a99ff 0xad4682c25903e1 0x342611585729a0f) (w 0x30bc685c96f04f9 0x343603e8bc8985f 0x343e199852b0759 0x209a5c6cb8d0891))) (q (q (w 0x327a688c8250a42 0x116433d4d138346 0xb2616486069a2b 0x19ea68bc11d0021) (w 0x2ab268cc4270856 0x2dac3844d1b83c2 0x16b421382450b1e 0x346268ec2fb0b62)) (q (w 0x25cc2a08c530a06 0x11643404d198e66 0x10ac5174d1f88ba 0x345622e8d14945f) (w 0x32ea690c5591731 0x129a65dc657043e 0x8625f8a5b0042 0x180452dc637033d)))) (q (q (q (w 0xbec60182bf003a 0x178c45786730ca6 0x70c4a14d23843e 0x349e0e681f29a4b) (w 0x11ea694c9b109dd 0x148438d4d2b88a6 0x1c745828a028e37 0x181c68f8b059116)) (q (w 0x1aec5de82fb145e 0x2c143914bbd9116 0x19a45de47239116 0x1c845bc4b059116) (w 0x2ef60f68cea96f3 0x178a696c1d7119d 0x7e43334b8f971e 0x1ca41a986730aaa))) (q (q (w 0xca466285c710fe 0x14442b888b90af2 0x17ac4a1848b09fe 0x12f44be47298586) (w 0x180c31f8cba90ff 0x7b40ae463f809e 0x209c4bf872902be 0x2b4292845301ea)) (q (w 0xfa4058880d001a 0x22e42bb881f0af2 0x5c48e848b0ae2 0x2c9c2df40ad8586) (w 0x14ac292848b12a6 0x9a4489880d123a 0x18fa056c7e7015a 0xa9c1528099003a)))))) (q (q (q (q (q (w 0x23fc32b8a1f1806 0x87c00b82fb0cd2 0x114c51d88268c7f 0x244c406881f0a4a) (w 0x5c3d187fb0c7e 0x1f9c16185eb0f72 0x196c4748c028e53 0x6e40fa82a5032a)) (q (w 0x1d24686807d041e 0x20342928173104e 0x20a410f82c3002e 0x10d428888ce92fb) (w 0x254c3a485bf041e 0x20342928173104e 0x9a448982710ed2 0x247424d872912fa))) (q (q (w 0x1ee441280ad1052 0x14a440640ad8fce 0x3072056c0ad0e53 0x23245d2497d8402) (w 0x1f424681f502ba 0x13fc3a485710ae6 0x57c0b9810b0af2 0xbec4b385c90b96)) (q (w 0x19a438e81f908a6 0x5c4458bb3103e 0x2b43f382c30bd6 0xe742524cbb8fa2) (w 0x106c25e8a0908ea 0x16f42dd848107a2 0x17242bc85710ae6 0x1aec38e86d508a6)))) (q (q (q (w 0x207c4458733101a 0x208c65d82691226 0x1f9c16185eb002e 0x2a9a65dc7d1015a) (w 0x46c0ae4cc58bd6 0x22e41f44d2f81aa 0x1c7446e48b98aee 0x2376229888b1412)) (q (w 0x22e4245882506e2 0x1d243c3807d1a5e 0x5cc0b587691a63 0x5c662815f02e2) (w 0x207c40682c30bd6 0x28ec5888826998b 0x114c16185eb002e 0x5cc0b58d309623))) (q (q (w 0x9c43b48b1102be 0x207c4068cc51226 0x17ac3dc80171976 0x1f4405687e70586) (w 0x33161de888e9977 0x7e40f94d3188c2 0x34ce56586470372 0x114c44783bd0e91)) (q (w 0x34cc406881f00fa 0x87c3f385eb002e 0x34d63e887b91052 0x5740fb80d90351) (w 0x5cc3b4874900fa 0x2b2c08581b902e2 0x87c16185eb148a 0x34d40af87d10f72))))) (q (q (q (q (w 0x95a69ac8290fce 0x5740fb80c5032a 0x5cc3a4807d1a6f 0x236c4158b1102be) (w 0x194c08581b908a6 0x2914565880d103e 0x20a410f8d350bc6 0x1ee400b80ad1976)) (q (w 0x1f443f382c30bd6 0x18fe294863e815b 0x209c588c5251019 0x114c48e8a3b1977) (w 0x28ee1618017103e 0x24b648d86ad1259 0x7c20c1c1831501 0x8140c14d35832a))) (q (q (w 0x6e40ca893e9a73 0x24fe00b81f303ea 0x9a412881d31a69 0x1da269dc30b061a) (w 0x209269ec7871a72 0x34fe40689430a52 0x314a6a0c461111d 0x21ba6a1c82b19ba)) (q (w 0xf1c695486f99ba 0x8140564d2b8bce 0x78469f89689a8b 0x5f4594830b03a6) (w 0x254a69fcb11104e 0x20942a882970a4e 0x74c0e181d7127a 0x5540f98d47904e)))) (q (q (q (w 0x320a6a4cd3f1622 0xa5c6a5c1e1119e 0xc346a3c8271a8e 0x2c4469f8d490616) (w 0x39c6014d4d815a 0x196c47088e908f2 0x6e40ca82a50cba 0x5540f981f5127e)) (q (w 0x1e1c3b48461058a 0x177400b817902fa 0x110440f40e7843e 0x34ec415864d0266) (w 0x87c2e080171652 0xc2c15e87d11052 0x20342928d468883 0xc2c18684411a8f))) (q (q (w 0x1f446a6882901ce 0x39e6a280ad0f72 0x23d2220ccc51019 0x27cc406892d077a) (w 0xb1423085e9103e 0x5e447ac7490f0e 0xef46a14cc582fe 0x26d403e88f49a87)) (q (w 0x1f44662830b1502 0x110247ac0ad1a8a 0x1d243c385e908c2 0x1f4400b817f02f2) (w 0x196435c881e8883 0x2a0469d87870c9a 0x1f44414821f002e 0x351407388f50882))))))) (q (q (q (q (q (q (w 0x1d22073c7b9015a 0x33ec3c3807d02d2 0x2a020c1c15f0306 0x1f43a448f582be) (w 0x23d43c38161136a 0x351418581830ed2 0x2b605680e702be 0x172c0dc8ccb1049)) (q (w 0x195c48d82a516e6 0x244c17d86690cd6 0x17ac00b8a3b123a 0x207c22987e70586) (w 0x34bc11840e78432 0x1e1c3b4874900fa 0x1f9c0b5817102e6 0x1f4405680e702be))) (q (q (w 0x10c2073c0ad0466 0xeac2e4834707e6 0x1b41b884530d06 0x6f4699880d103e) (w 0x18040c9863d0cf2 0xbec139826f04d6 0x13c48d86730d2e 0x28d42f18acb115a)) (q (w 0x5c3d18821148a 0x38c16185eb0432 0x2b7a0c1c7e70f72 0x60c3b482710e32) (w 0xb0c2f587b9002e 0x39c3e880ad0fce 0x194c0dc8d368307 0x29142f18acb0216)))) (q (q (q (w 0x1f416185eb002e 0x1ee43e881730e92 0x39c3f380ad0432 0xf92073c18302be) (w 0xb7448741838416 0x39c1f9c17907cb 0x27cc2f48a448cf3 0x2b410c82051a7e)) (q (w 0x1f443c382c501ce 0x243c6a3830c8e33 0x2c44413820d1a92 0x110407348f581ce) (w 0x110633c871911ea 0x20343a485e91a61 0x8140e981f300fa 0x1c6447a8441121e))) (q (q (w 0x1e1c07387d1002e 0x110605682330cf2 0x1d240b781691a79 0x2ac057815d00fa) (w 0x39c220815f0462 0x239417f40ad815a 0x17645738ad681cf 0x145469244418a36)) (q (w 0x148429188251046 0x20b233cc441104e 0x13fc663471985c6 0x25cc470854508f6) (w 0x222a472c66f0ce2 0xd7c2aa48f5802e 0x164c5474a3b86ca 0x2a3e22a8ba29503))))) (q (q (q (q (w 0x18022c8c3ef0b21 0x2d0c6884b738c6e 0xb8c2eb4cc58412 0x110617184409997) (w 0x3446412850f119d 0x34c628787291049 0x1212699c45108f5 0x14842918b6b0d9a)) (q (w 0x2c5c1524d37904e 0x19e617186789a77 0x17642928d31104d 0x34fe0ee85d89a7b) (w 0x1c66056882d0e32 0x178a6a2c5931995 0x20b46a3c0170cf2 0x1ee410f8829015a))) (q (q (w 0x1c6638c8d498fa2 0x19cc17d8d451225 0x20b400b87191a9b 0x87c41487e7015a) (w 0x178a38cc7d10f72 0x237c3398cc5998a 0x353e416801703f2 0x19e400b8d4d0bc5)) (q (w 0x20b43e887e71a9e 0x18fc4064d4d815a 0x51a31fc7a30ff6 0x1fc00882e3017e) (w 0x42c0dc81f30102 0x5d400b82a7054a 0x110469b85629aa3 0x19a417e8ccb0af2)))) (q (q (q (w 0x354432d86570dfa 0x1e8c410863f04d6 0x1c646a7882d002e 0x20a43e880ad0fce) (w 0xeba665c7b91a9a 0x6541b88257003e 0x7cc0f8880d00da 0x180431e85f9037a)) (q (w 0xa94137826b0372 0x1a5c08b811505f6 0x291433986530c1e 0x353c66585e3115a) (w 0x1e8c41087fb103e 0x2b43dc87d1002e 0x20b238cc7190fce 0xbec33980ad198a))) (q (q (w 0x1ee438c876904e2 0x33163e880170fce 0x2b44168d470fa1 0x20a431f85e29997) (w 0xbec3398cc51996 0x5c38c876904e2 0x18fe3f387b90fa2 0x1d2238cc1710ed1)) (q (w 0x332e0b98cc5840e 0x95269bc0c502b9 0x183c48982a9168e 0x5c6a48d450ca6) (w 0x7d40ca81f30372 0x5cc3a4807d02be 0x1f9c2fb863f1996 0x1f443dc80ad105a)))))) (q (q (q (q (q (w 0x5c0f981b9137a 0x19e40b9874900fa 0x1f9c2fb863f1996 0x19e6056882d0fa2) (w 0x28d400881a51239 0xa940ae8659023a 0x7d449f81b9018a 0x1c6400b8d2f03e6)) (q (w 0x332c33c8829043e 0x57c0b9874900fa 0x17dc3dc87d10c7e 0xecc699463f8fce) (w 0x6cc30386810cf3 0x21e421584270b5a 0x1cc467f889111c2 0x35144158913115a))) (q (q (w 0x5c3d188210ff6 0x1f9c15f85f70f72 0x34f42bc881f0fa2 0x203431f82bd0bae) (w 0x348a38cc0ad105a 0x15140d9849d05e6 0xeec440843f0752 0x158c2b28827195a)) (q (w 0x1a5c47089730a36 0x28d44568733131e 0x34f438c8829043e 0x175c2ec857909fe) (w 0x1e8c410881f101a 0x2b441687b9002e 0x1f4431f82bd0bee 0x2f942ec449d8fce)))) (q (q (q (w 0x332c056882d0e33 0x12740b9874900fa 0x12763f3863f057a 0xf8a31fc017136d) (w 0xd1c10e83e386d2 0xa9c224847b07d6 0x11544998a8f0c7e 0x2384406881f13e6)) (q (w 0x19a4338865711da 0x1ee400b882111be 0x1f4424e87870582 0x1f9c2fb81f90fce) (w 0x12743c387e702d6 0x195c69d8c02927f 0x26de10f801711fe 0xf8a4dec5930bad))) (q (q (w 0x11e4517821d07d6 0x23841538a8f0892 0x19c432b88ed136e 0x20ac48982fb0cd2) (w 0xb043dc80171042 0x1f9c0b585f708aa 0xf8e0f08a64843b 0x291448e85291a21)) (q (w 0x8741f18829043e 0xb04056882d0f72 0x27cc406893f0f0e 0x17dc3e8881f093a) (w 0x5c58949b78fce 0x34c45224b138bee 0x26f42ec8829043e 0x2c4c413821d136e))))) (q (q (q (q (w 0x27cc22a85f702d6 0xb0449f880d103e 0x1ee43e8849d0f0e 0x12763f380ad105a) (w 0x17dc0b983bd01cd 0x24fe0fc8cc501cf 0x22fc22482a309e1 0x1ccc47486b31362)) (q (w 0x14a41b88731115a 0x143c5e18825032a 0x1f4400b8ae709fe 0x50469b8254917f) (w 0xf40fa808d032a 0x5d40b9874900fa 0x1cc466e8b9f11d2 0x209c2928ad30776))) (q (q (w 0x5c56b893f117e 0x20ac2fb87d1089a 0x83c0738748917f 0x2c4c413821d03f2) (w 0x22fc3c389f302d6 0x20b43dc80171226 0x127422687e7015a 0x39e3e8881f101a)) (q (w 0x81c3a48173111d 0x82441385250776 0x87600b85f7089a 0x25c457385cd0b71) (w 0xf45ab48bf89b6 0x5c43a4876900fa 0xeec447815f02e6 0x2b5c45f88270a4a)))) (q (q (q (w 0x22fe2fb844d002e 0x2a3c41482191501 0x195c476863f054e 0xe1c389493f802e) (w 0x11e4137826b07ea 0xbec09a813708f6 0x24fc33486270d76 0x1e1c4f982c102d6)) (q (w 0x17dc073821d117e 0x1274226880d103e 0x1e8c41087fb0fce 0x20b43dc87d1002e) (w 0x28fc2a940e7815a 0x1b1c307863e843b 0x20b416f80e6870f 0x21bc41343f5815a))) (q (q (w 0x26e42bc851b0e92 0x1764643815f02fa 0x17bc1fa830b0bae 0x39c102882b0f72) (w 0x32f21fac0ad105a 0x261441388250af2 0x1da41de85250a52 0x57c0be87491a86)) (q (w 0x203416f830b190e 0x113441587b9002e 0x20b407383f5040a 0x223a1fac7d1015a) (w 0x189e00b849d88aa 0x1c62389cb5d1975 0x81416f830b02aa 0x21be056882d01ce)))))))) (q (q (q (q (q (q (q (w 0x57c3a483c7111d 0xb7c102830b190e 0x2d7441380170be6 0xfd4437844d0e26) (w 0x1f44056882d01ce 0x16fc2018a22815b 0x208c413895302a2 0x178c3398b2081cf)) (q (w 0x12b41a284d287eb 0xe6419444d3894e 0x11d2389c55312e2 0x1b40ae486f8856) (w 0x24fe24484ac917f 0x16462b185910acd 0x175a4c2c0b30461 0x143c2a945978b2e))) (q (q (w 0x1c4e2008712936f 0x2474413848b1271 0x80c0fa49b99622 0x13fc03e8d2f1192) (w 0x5ac2e587490f0e 0x7e438e815f02e6 0x26e45d9888b0e46 0x5c57a87690bee)) (q (w 0x1c8e05687d10586 0x8b45658c391769 0x2ecc46e81f90432 0x1c8c412852906e2) (w 0x1f4416185f7002e 0x207c229880d015a 0x1e400847239056 0x20b246ec15d00ea)))) (q (q (q (w 0x5c448047238e46 0x2406415876919ba 0x1e1c58d807d1a5d 0x5cc0b581a30e92) (w 0x236c4bf891d02be 0x2b406d881f08a6 0x1f4400b82c31052 0x1c8c41481331202)) (q (w 0x1f4441682c3002e 0x122c07a47239056 0x2c140b987489203 0x7cc406891d040e) (w 0x9f45f9807f0382 0x5c3d188210ff6 0x20ac3e882c30bee 0x2b454b80ad01b6))) (q (q (w 0x1da41408269105a 0x26e641587230506 0x24724f9c453103d 0x27cc46d80db17e6) (w 0x1f441618017015a 0xa0c3b489b91052 0x20b4415872304d2 0x13fc5af87488e47)) (q (w 0x172c41383b1077a 0x19ac48d8cad08f6 0x10c246dc67111c2 0x13ea218c6310d4e) (w 0x2c8a318c1d103ba 0x14762a985550a3a 0x14741e4c3c91981 0x238427f821c8d4f))))) (q (q (q (q (w 0x1da41048671147a 0x5c134828f05f6 0x20b416185f7015a 0x243210ec7230fa2) (w 0x9f44dcc07f0412 0x207c229821d152e 0x1a9a511c82d015a 0x41c07f8215080a)) (q (w 0x237408e80110076 0x1d2414780db152e 0x5c40b987870ed2 0x1c8c511815f02d6) (w 0x236c4064a23815a 0x9a40fc83ec91b7 0x5c46d82fb1662 0x114c3e882c30bee))) (q (q (w 0xfb641680ad103e 0x31e251ec11d04f9 0x195c0d3871d0d36 0x42c08e82a70022) (w 0x98c13288dd0432 0xa3c06d89f3152e 0x5cc3c387690e92 0xfb40af816b02e2)) (q (w 0xb0c2fb80171446 0x2b439187d1105a 0x17dc34d83f487db 0xd1468a86da87eb) (w 0x149c44e84a709a6 0x2fa427d469b8906 0x144c686855315ce 0x87246ec2090386)))) (q (q (q (w 0x1a6a10ec82d13e6 0x273c17d83f50362 0x222c39886690e3a 0x39c0ca85270c8e) (w 0x2094104821d12ae 0x20843fd852d11ba 0x20b416185f7002e 0x2b439185a30fa2)) (q (w 0x242073c3ed1052 0x5dc10ec20700d6 0x1d243c383b100fa 0x23846958aa908f6) (w 0x19c432b88ed1236 0x9a417d86690cd6 0x1f4416185f7002e 0x20b422983ed1052))) (q (q (w 0x17dc46d88de87db 0x207c22987d10586 0x148c38f43f5905a 0x68c2bc88230b92) (w 0xfd40fc89570d1e 0x5c40f845307da 0x1f4441682c30bee 0x39c41380ad0e46)) (q (w 0xfb625e88d081cf 0x2fcc13080570a91 0x39c3f343f58346 0x34bc51e815c81cf) (w 0xa3c2a4c0db00fa 0x5cc3c387690e92 0x39c0af816b02e2 0x39e3f380ad0e46)))))) (q (q (q (q (q (w 0x2422323c4830acd 0x137c347c55315ce 0x39c10480ad0a36 0x115440f44df904e) (w 0xbec33888e108f6 0xec42ed87870582 0x15442a98ae70b6a 0x5c13482090a36)) (q (w 0x209a34dc5f70fa2 0x8b41f447238412 0x15c4497856f159e 0x146c53948d18b26) (w 0x1cc40ca89cf094e 0x23444148b990906 0x149c24687d1002e 0x209405683f51046))) (q (q (w 0x137c34d88dd0e46 0x39c3f385f7104e 0x19a4551880c89bf 0x9a40fc82ff0d37) (w 0x23462fb87d1002e 0x19a43868d1d05fd 0x10ac1c448db8bee 0x222c629844f0dde)) (q (w 0x20843fd8823173e 0x222c45d43899056 0x7d403e87490402 0x14941dd83890346) (w 0x1f4400b880d103e 0x138c05685c10bee 0x2a1a468c82b11a2 0x1f4400b88df83f2)))) (q (q (q (w 0x424f9c2690bee 0x15a41338c3f01ae 0x124414c81d30baa 0x15c0f88bc309c2) (w 0x8206bc0ad0346 0x120c0fe82bf16e6 0x236c4e782ff05f6 0x12fc44587310cd2)) (q (w 0x5c3d188211046 0x20ac2fb80ad0492 0x35a010c5210fa2 0x2094290802113e6) (w 0x17043f3826911a2 0x35e26f852d01ce 0x203440f83bb0711 0x1f4427185f7002e))) (q (q (w 0x23461dd880c8713 0x17dc00b888b1176 0x2c441c483f503f2 0x170441580ad0fa2) (w 0x64c4688d188713 0x12fc3d188210ff6 0x5c290827b0502 0x208c01085f70fa2)) (q (w 0x2e4a010c82b0b82 0x7e400b8877057a 0x9842ba84910ad2 0x14b42fb87d107ea) (w 0x2b40d188250a42 0x35c1c488250042 0x8626f80e70fce 0x7641c888c906f1))))) (q (q (q (q (w 0x70c27d8c9d14ca 0xeec47240d78a2a 0x76440682ff0a4a 0x123c0d181f103f2) (w 0x14540e184f901ae 0x17dc3e8801704d2 0x33c44474389815a 0x21dc37782bd11a2)) (q (w 0x17dc3e880171116 0x2bba45dc1f91622 0x7ca468c92f17da 0x7b461848db8386) (w 0x236646d89a311b2 0x22ec46c88d1091d 0x22ee1c480ad0a5a 0x22ec0d180d71731))) (q (q (w 0x341206bc0ad0712 0xe262c989411196 0x13fc29e88930bb1 0x1c242c8829d09de) (w 0xbec5e08b6b057a 0x19a4370898f05fe 0x20a4241888b146a 0x17043d188210712)) (q (w 0x237c14787690b46 0x17dc2908269015a 0x208c24687d1002e 0xfb42a34389904a) (w 0x19bc1e3849112e6 0x76417f8749193a 0x5c0fc820703ba 0x148405685f70fa2)))) (q (q (q (w 0x327407e43ed904a 0x7d40f88bc303a6 0x9a41c481a307da 0xf0459940fd815a) (w 0x106c30388951406 0x158c59d85bf0436 0x15e425e84c10986 0x2e640ca8c79094e)) (q (w 0x14b43d188210ff6 0x28d44c78829015a 0x5c4118731139e 0x234441484830fa2) (w 0x86e290852d1046 0x106c25e8b870e91 0x7e44978aef040e 0x12ec017833e8713))) (q (q (w 0xfd41c4849106ae 0x3f410d81a317e6 0x8406b88250a42 0x1f9c2fb80ad09be) (w 0xf2c2aa402181ce 0x81c0fa40d789ae 0x57408e80110342 0x39e06d807d1a5e)) (q (w 0x3f651a86e109e5 0x1e1c3b480e70e91 0x57c0b5817102e6 0x863f380ad0042) (w 0x25ac42440e7919a 0xe26501821b916e 0xfb642a85291031 0x1df226fcc1f0fed))))))) (q (q (q (q (q (q (w 0x114c41c44ef84e6 0xf6c2b2453d90ca 0x48e0e481228cdf 0x11ec21083bd1035) (w 0x75c15c489388f2 0xc3c1898418916f 0x23660fc8c329177 0xbfa46dc6830f75)) (q (w 0xb3a0fdc26f03f6 0x114c2e446558caa 0x145e28b84fa91bf 0x2162472c2cb0f09) (w 0x14ac29488510916 0x15ac2b689de92d7 0x7840ec88ce8ad7 0x107c1db8a168adb))) (q (q (w 0x10843ab49df865a 0x205a449c89308f2 0x2dfa4f9c5290a42 0x2dfa511c79516ea) (w 0x288c23088651526 0x13543e148939126 0xd9401f4a238f7e 0x1d1c1dd8752947b)) (q (w 0x108c3b14a3f8b36 0x2a061de880e94cb 0x2aa623c847d08a6 0x16ec20083610871) (w 0x114c54d4b058b7a 0x2c4610381f29537 0x2eb43af4b13837e 0x272c3b14b219332)))) (q (q (q (w 0xb6427a49999332 0x272e1d889b689eb 0x22021e2c2d90789 0x30a4fdccad13f6) (w 0x32b2591c0a50812 0x1d2a599c3bb170a 0x29f25afc75908a6 0x116c3404a7d8812)) (q (w 0x9a42df4b7388be 0x2e1610c8a4496ff 0x16ae24c84950b55 0x13ec4db8ae717d1) (w 0x13542df4b878a1e 0x2ece10a89b6975b 0x223c356837d0891 0x421bec451146a))) (q (q (w 0x1ac0a447158e2a 0x2f0e1648d1e976b 0x147a5dac2e31769 0x327228fc2e308d2) (w 0x171a5f4c51505c6 0xd742de4bed8486 0x307e1bc84fa86bb 0x1852618c21f1489)) (q (w 0x188c08c46158bfa 0x188e04f85ff8bfe 0x31e60b581730e75 0x4265dc4810959) (w 0x21ba0d3c48d034e 0x1444535486f876e 0x9cc21085b094d7 0xccc2564cbd8bee))))) (q (q (q (q (w 0x36403c815c9983 0x13be2778794998b 0x332e3db82731035 0x40a03ac11d00e9) (w 0x18c2060c4330182 0x5ac3c24d0586ce 0x87c1ed85669a23 0x17dc0b58a889a33)) (q (w 0x1e943fe889a9513 0x201444d4d1d905e 0x792691c7ab1082 0x7842a84d3180d6) (w 0x216422988329a67 0x34ee0ef81449a6f 0x26162b789850ae1 0x3e421a80670119))) (q (q (w 0x3e605f814280cf 0x1bee19984830df5 0x13e269ec1951975 0x23543c04d4383c2) (w 0x26a60ca89a89a8b 0x13a26a3c4550f01 0x2d7442b4d4985be 0x217a6a6c85910a6)) (q (w 0x34026a7c5f30bd2 0x2c142eb4d5185a2 0x1dcc0b887f09aa7 0x355e199884a9aab) (w 0x35663b3842f1035 0x1ce26adc42f0fbd 0x35641de8757085e 0x321a6aec47908f6)))) (q (q (q (w 0x5bc3a44d5f8422 0x5bc39d4d618ed2 0x357a61bcc370eb6 0x10bc4324d6385be) (w 0x356c3b04d658ef2 0x11e42298a929ab7 0x114c6b24d6788fa 0x108c4164d699aba)) (q (w 0x35a46b34d6b8ef2 0x35a6211876e9acf 0x1d9c6b6c1650f09 0x1dcc0b287909adf) (w 0x8441098a3e9ae3 0x35ce0c28ae48423 0x22526bac02713d5 0x6140734d778776))) (q (q (w 0x20ec5a98aa881cf 0x2aa66ae8d6716be 0x1a020c2c1851199 0x23361e083c30852) (w 0x1f4a5a9c4bf113d 0xeec3b34c7d98fa 0x27361e389cc9abb 0x209a6bcc5010e5d)) (q (w 0x20926bdc7730846 0x108c3e84d7d99d2 0x108c3c34d7f8ec2 0x34cc1854d818eb6) (w 0xd7c0204d838426 0x2562020c08d0122 0x8c045435f85ba 0x39e07380208117)))))) (q (q (q (q (q (w 0xaa2153c017054d 0x5c15542a9802e 0xa9600b82a48557 0x1ae2176c01705d9) (w 0x17d44be46b9802e 0x25f60ba8d2e92b3 0x2672697cb5d1a91 0xba40fd499d8bd2)) (q (w 0x21be2f7886e83f7 0x2ce2086c4950219 0x5bc19d4b398316 0x2e3600b8b8c8677) (w 0x291a599c5251665 0x17842974a47802e 0x23de2fb88f68a5f 0x33fa387c5e50e1d))) (q (q (w 0x5ec2a44cff85d2 0x2a6e2f48a9a8a93 0x31da5c7c017171d 0x16ac21e4c77802e) (w 0x323e2928c8e887b 0x287a6a4c48b0add 0x17bc5174a1f802e 0x237e2f488de945f)) (q (w 0x23da599c5f31665 0x17c467f48f7802e 0x1c6e2f3871a99ff 0x1bea353c2150d4d) (w 0x3dc03346fb8a56 0x3de1de83aa80cf 0x324a09cc0b90271 0x44c5e34c93864a)))) (q (q (q (w 0x1d040b78760978f 0x361e30782a69b0b 0x1e5a6c4c2d11abd 0x115c3bf4d8b8226) (w 0xccc4184d8d8fa6 0x364620b8b891b1f 0x20c245dc8bb0ff5 0x426c9c78d0226)) (q (w 0x10843e84d958452 0x212c29588169b2f 0x24111486d90da 0x216429388508447) (w 0x366e295881c9b33 0x2d4a51dca3b007d 0x10844164b538a46 0x1f6429387d69b3b))) (q (q (w 0x20c429388329b3f 0x368e22988309b43 0x23b41538a911745 0x8141834a918cae) (w 0xc326d3c2dd1b4b 0x14a44094da98516 0x366e6cd88509b57 0x36b642e8421104d)) (q (w 0x20e26cbcd970fbd 0x23bc65f4daf88aa 0x36c60898455195a 0x7c26d9c1950681) (w 0x349a6dac259037e 0x754020407780ee 0x5bc3a14d2783e6 0x1f2c0b887609b6f))))) (q (q (q (q (w 0x114c4cd88de9b73 0x36ee1dd8c5c9337 0x2a7a6dec4550d3d 0x365415b4dbf838a) (w 0x370e6db87629b83 0xaea6e2c4551959 0x14d26e3c1cb0452 0x1b1c35f867310f2)) (q (w 0x14dc2998a8a8a6b 0x1fa2299c53508fa 0x14cc29f45359a8e 0x1fa419787e48a67) (w 0x251c687432f8fde 0xfac11c87368a6f 0x280c1be8a450786 0x44c3138a8f05f6))) (q (q (w 0x19a416084551512 0x5c45686b31116 0x14fe5f682fa87d7 0x6360c6818f0acd) (w 0x1fba39bc1b917c5 0x191a4a3c7ed0a4e 0xa1c20b464787b6 0xa0c4ee42879712)) (q (w 0x2a2e2898be69513 0x1bce44586690de5 0x1f3a5d5cbab1b81 0x1f925f1c7d70a56) (w 0x36ac4244bed98a2 0x149c29588149a8f 0x2a043a54d479a8e 0x26b605789ac9503)))) (q (q (q (w 0x36ae0b981710e71 0x1fbc3f28483066d 0x1d0a6e0c7f30fd2 0x372663c878102d2) (w 0x24326e5c1c90575 0x4642490d840a 0x58c0b6873a8003 0x321616589c882db)) (q (w 0x3b24c4c19b1311 0x2e46644dcd8172 0x1f0a664c0ed01de 0x373e3db873f12b2) (w 0x20944138c851059 0xa5c1864dd18f0e 0x37560e98c829ba7 0x375e3b081630efd))) (q (q (w 0x20ea4ccc9990f65 0x376642c881d197e 0xdda6c5cd8b1075 0x149442943778722) (w 0x179c4e14ddb93e6 0x1fbc3f287f70a02 0x270e3f887810fd2 0x37763f281730e8d)) (q (w 0x377e3a581730fd1 0x2cba6f0c1730ea1 0x1b2465f4b2f802e 0x44c1628b8c8d93) (w 0xa844e44b8d86e2 0x1acc38e84f1197e 0x31a4456888b1362 0xdc428085e7002e))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc3f442a18a4a 0x1fbc0b8877097ef 0x378e13b888c98d3 0x2e1600b8b8512cd) (w 0x37963f285290fdd 0x379e4198529101d 0x1fb2385c3950e15 0x20c26f4c7e50a56)) (q (w 0x1c2a6f5c80f0a56 0x20526f6c3910c62 0x2e126f7c9f31bb6 0x2cf25c2c2c50226) (w 0x31742768abf0656 0x1c944a286df12e6 0x272428083bb0e3a 0x23cc65f472586e2))) (q (q (w 0xeec41a48f39392 0x83c06b4abf901e 0x2cf62878ae681af 0x1b1a5b4c32316d1) (w 0x5ac3c44d879b0e 0x17dc3f84df18fd2 0x36ac6e14df38be6 0x344668887e49b87)) (q (w 0x1fc46fac16b0f21 0x37de5018d1115a6 0x2a42458c8b10fe1 0x239440e4a918226) (w 0x124038862291cb 0x23b41d58445197e 0xef423d86bb128a 0x2702311c3710a52)))) (q (q (q (w 0xeec42949c1834a 0x37e61d783ad06e2 0xbec0fc82bd1559 0xe641c8893a9bf7) (w 0x27a613989e88733 0x30226fdcdfb05fd 0x11126fec2d5041a 0x1bc2354c3710d52)) (q (w 0x206a6ffcb5500b6 0x14a442b49c7938e 0x14a442c4e019036 0x9c0fb4e03903a) (w 0x9e114825f0022 0xaea438c8711131 0x7cc0ac8c2f1b6a 0x216c5ae88629133))) (q (q (w 0x1f826dac5f30bd2 0x2e8a702cdd91b16 0x19244124e0791e2 0xb54552464986e2) (w 0x382e0ca84d29c13 0x382641681bf1c11 0x1a02086c10d0a8d 0xfd2706c429085a)) (q (w 0xbec707c26903f2 0x70c2484e1185fa 0x81c4e081f101ea 0x23de22a88f69c27) (w 0x347c30382c90a7d 0x2f7628d8bdc8a7f 0x347e53c81dd1429 0x40270ac513119d))))) (q (q (q (q (w 0x10843954e1792e2 0x504047472b8bde 0x5c01987dc8283 0x2ede5db85ca9c33) (w 0x248a5dcc1271771 0x29c11b4923801e 0x25261dd89489c37 0x36d62f78db510c1)) (q (w 0xbfc17d81ab0591 0xe6433f83788357 0x2cdc6488ba71276 0x13c0dd42c98a2a) (w 0x178400b832f1b82 0x1ab435089b107b6 0x1fa43f98b4b0d3a 0x152401941bb8fca))) (q (q (w 0x1d8c3c0872102f6 0x32cc322842308aa 0xccc00b87cb0bc2 0x6ea197c7e506e2) (w 0x5dc15b80330456 0x1e04085863d05b6 0x115446089210fee 0x1fac236844f08a6)) (q (w 0xccc00b87cb0fc6 0xedc1d9837109c6 0x30bc01941bb865e 0x1d8c390817b041e) (w 0x1abc48284130846 0xeec3f881bb088a 0xdc419980170f96 0xcbe5ef81bb865e)))) (q (q (q (w 0x1b840dc89bd1b81 0x108434882b90fea 0x32cc34682db023e 0x11541de87f70f02) (w 0x5c3e585e108a6 0x113419984e306e2 0x15240dd87428a93 0x6ec19786448377)) (q (w 0xcbe22984448377 0x24dc0ac81a1114d 0x18f61de847a8a93 0x1aec2ef87e502be) (w 0x1fcc1ed844711da 0x19163f4810b0fce 0x5ec3b1842319f9 0x57c3f986450e86))) (q (q (w 0x19163f487e70216 0x1fbc06785490f65 0xe4651837113be 0x1fac3f484231452) (w 0x1f2c2ef815f0f3a 0x1526009810b002e 0x15262a4817b0ec5 0x365233fcb890fd1)) (q (w 0x1a7613282630342 0xf6c0dd8bbb0fdd 0x6ee3f280170f96 0x5c3e581530065) (w 0x1d0c10787f09183 0xb340d98b389277 0x24dc0ad8c7097bf 0x5c3e58c2f81c2)))))) (q (q (q (q (q (w 0x246420b48c19182 0x17842ef8c4e9923 0x343c4858b4a989f 0x6ec0058cea9217) (w 0x5c3e587ed091e 0x33f62ac87e91182 0xca6e0c1a519d5 0x33f43228dc11916)) (q (w 0x47c3c085591182 0x5c3e581251872 0x1f2c08f878108aa 0x6ea322c7e9002e) (w 0x1fb42478cfd00fe 0x2f6a0ddc5590fd2 0x1aa43c0845311aa 0x2eec0f687ef137e))) (q (q (w 0x5c3e585e101ea 0x20461c806d0fd2 0x1f43a183bd00fe 0x55401946a98fca) (w 0x1aa42488dc711ab 0x156400b87cb1872 0x19140dd87e907b6 0x5c3e5864518e2)) (q (w 0x27ac0d08cea8377 0x2eec43a8cba8c8b 0x317c23d87ef0d76 0x11542a48743077a) (w 0x177c085811f0f02 0x1fa400b87cb0bc2 0x3144638800b02be 0x6546e08ceb0fda)))) (q (q (q (w 0x1f2c46086450066 0x31c43e546a9802e 0x15243a14c51802e 0x47c3c0845518be) (w 0xcc3f48c510216 0x229c3f788c10c8a 0x1f2c0dd87f30d52 0x121c19b4549802e)) (q (w 0x251436f86cb0d1a 0x1c402486bb0c06 0x188c536847b18be 0xef42f085df002e) (w 0x114c22a8d448c8b 0x24dc62846a9802e 0x152600b87cb0a92 0xcc0af86a90c89))) (q (q (w 0x6e40f687ef13d6 0x8bc5bd8ad51762 0x30e43a18095024a 0x1f8c3ce854900fa) (w 0x1fa446080170f96 0x98a0ddc1bb0fe6 0x6ec3f24549962a 0x19162bd89dc8377)) (q (w 0x28120ddc1bb0fcd 0x26a420c46a987b6 0x2306474890504ae 0x2b9a4d4c2090aa5) (w 0x37cc4d489090412 0x32045e54a6d93ea 0x15b40ec81d30492 0x314653689551be6))))) (q (q (q (q (w 0xca4640cd0d1925 0x2b9c0e985d3072a 0x27d45368df303b2 0x1a5c68787e69977) (w 0x1fbc24184a70dae 0x1f945c381951972 0x16d41e487f31732 0x1ecc65d85990b26)) (q (w 0x15443f684bd18a2 0x74c0ec82d90ada 0x29b41d88df30bba 0x29b45ee895513ea) (w 0x17762fb89f51be6 0x37ca36bc06d1795 0x17764fa85dd0a36 0x40a4aac3db0895))) (q (q (w 0x135459349f594fa 0xe461c8837894db 0x1eca4d9c2091365 0x2662628c763019e) (w 0x3c1bc49999642 0x2d0628d8b409977 0x33f628d8209119d 0x111a6a2c1271b7d)) (q (w 0xf6c20c4dbf87b6 0x387628789089be7 0x19c44708ce708f1 0x11343e7801705f6) (w 0x2d642e982bd05b2 0x176c3b3878502c6 0x16f426d8269051e 0x351a70fc51b0b72)))) (q (q (q (w 0x5b43624e219272 0x82435384410f0a 0x5b600b888b0cd2 0xb64711c2091811) (w 0x38840b687cf1c4b 0x387c2cc8593091e 0x389e0e985d882db 0x37b628d89a71bda)) (q (w 0x136c28d89091351 0x1f940b682690b7e 0x255a714c5dd19fa 0x5c39889cf1c16) (w 0x38a40ec82d90f9e 0xca46f688150906 0x16fc30384db0dba 0x5b4134827f04f2))) (q (q (w 0x1e84408852d0b46 0x388440c85991026 0x1f9470f8593091e 0x2e620b6ccfd0bba) (w 0x1cc44e784a7032a 0x206424187cf002e 0x158c37e873084f3 0x2054712827884ff)) (q (w 0x12f426d83291bda 0x5b43b3828f0b7e 0x123c2cc88131c42 0x33f43f28e1f0b26) (w 0x1044406416d8bba 0x12f413484a5115e 0x1cc44e785b90b7a 0x87c2b185670af2))))))) (q (q (q (q (q (q (w 0xba439886fd1026 0x33f40b687e50f6e 0xb642eb42798bba 0x20341ed880e894f) (w 0xba42ee85791676 0x20643f2816d0f6e 0x37ec39b85d49733 0x2b5c68882fb057a)) (q (w 0x16e42de84db04d2 0x9e43e78b99094e 0x19a451a86e11032 0x1f943db82e91116) (w 0x8c213cc5dd02da 0x15c40598b5905b2 0x2ce0b685930ade 0x2cc40c848304f1))) (q (q (w 0x33f440984e3091a 0x17c1c88e268167 0x17e28789a709ee 0x344213cc0b3102a) (w 0x136c15e82fb0bb6 0x25442c98c9d04d2 0x143c13c848f125e 0x222c33480b3102a)) (q (w 0x5b43db87e505d2 0x312a059c5dd19fa 0x123c2c98c9d1196 0x2cc6a3850f02da) (w 0x33f40598e2119fa 0x9e60e58dfa8167 0x136e53083530969 0xe422b8c8a30a8d)))) (q (q (q (w 0x18c459b8ba700ba 0x228e66587e48e6f 0x21b259bc4571709 0x2c425c2cdef0916) (w 0x8140fa4b118386 0x2e9e35184189733 0x28d2324c6490755 0x332e1ed8c019802)) (q (w 0x13ca6a1c1c31a85 0x2ab2279c18b031e 0x37b60e5820d05a2 0x382e17785dd04f1) (w 0x2b122a6c54d1969 0x72c10481f1095e 0x846d480ac958b 0x36a60b587e6996b))) (q (q (w 0x5943b4820b1969 0x35440af80e70f0e 0x32d66d480e782be 0x31c24f1c9e30e65) (w 0x1e1c6d4c11f00fa 0x39e0738021196a 0x35843f38d390f0d 0x39c3a4817302d2)) (q (w 0x32d6229847881cf 0x303e4be8c0f02b9 0x60408f807d0246 0x3272091c0ad05ae) (w 0x13fc280882d05b2 0xb441028aac9ac3 0xa4c2df4e1f837e 0x38ae2b68e229c53))))) (q (q (q (q (w 0x171c13584631619 0x1c740fe8a0d1ba2 0x178c44588770ce6 0x358416c8787105a) (w 0x39c3d1882105ae 0xaf42d1852d0ab2 0x1f9c2ee88250a42 0x122c6a144639c3e)) (q (w 0x387c6778463161b 0x1c6a231c0ad0f72 0x3274412882d078e 0x7743a489430e37) (w 0x15467781f9040e 0x1c4454e8e1f037e 0x2e6202ac0ad08c6 0xcc0a981551b82))) (q (q (w 0x2b2231c0ad19de 0x29ec25c4d439c3e 0x19cc0df8dfa94f7 0x17b40738d618bc6) (w 0x244c41285211056 0x2b42318d430fce 0x774173405580aa 0x72c4a1846383c2)) (q (w 0x182a02ac0ad00aa 0x20ac48984bf078e 0x33bc2ee852301ce 0x182e3f382010fce) (w 0x19b41038d3513d1 0x182c25f8dfb0e92 0x1ee4073882b1226 0x6fc02a88230a46)))) (q (q (q (w 0x387c3f38cef0bba 0x13e438d460b815a 0x76410381dd0e92 0x33bc3058c8303f2) (w 0x15405681bf1c3e 0x222c35d8d2a8c17 0x32bc40f8c1b105a 0x177467782b50e92)) (q (w 0x39c70f81d9040e 0x12340e588230a46 0x320c02a860b015a 0x2b4305848d0396) (w 0x10d4497460b80aa 0x2336466847a8e37 0x203440f84531959 0xf1c23d49e981ce))) (q (q (w 0x32be1dd847c9837 0x20a2695c0e70836 0x17745514d358c16 0x14844454aa399de) (w 0x2a8c4064e2d904a 0x13e425785be9547 0x7640f081f11906 0x9a405681cb154a)) (q (w 0x2e842a14e2f9226 0x16f42bc85c705e6 0x38bc41285210a02 0x1f9c48982690bba) (w 0x20b4551871d0dde 0x2032179cd350ab2 0x177417985439a56 0x2cd2179caa30d76)))))) (q (q (q (q (q (w 0x10c41a6888109fe 0x117c40683bb08fa 0x2084056844d08b6 0x1bbc13980e70ff6) (w 0x9c455186bb05e6 0x10c62ee87e70f72 0x39c2188cad1019 0x10c63c38aa30d76)) (q (w 0x1d24100865505f9 0x1704218812b0246 0x1da4551866905e6 0x2084138826f04d6) (w 0xa6c3dc80e70f46 0x1f9c67785dd015a 0x9440e589828863 0x182222dc8ff1c5a))) (q (q (w 0x195429087310476 0xbfc13c81fd104a 0xb6c22d866905f6 0x39c3d188210256) (w 0x112222fc5c10536 0xf5c33d498388aa 0xdf423d84470786 0x207c51a86ad08aa)) (q (w 0x94410c82b70216 0x64c290873111d2 0xaf416381fd104a 0x1aec17d82ff04f2) (w 0x1fec3d188210cd2 0x10c422f878701ce 0x177467787e71a6a 0x116a15bc0ad0f72)))) (q (q (q (w 0x2b43dc82b705b2 0xade2188cef0bba 0x9e6073869b04f1 0x9e471686bb13d1) (w 0x1f9c21882b7105a 0x9e605685dd19de 0x207a15bca710159 0xdf6073880d1b8a)) (q (w 0x94410c82b70f0e 0x1cc447482790f72 0x209429088ad11c2 0x10c6134862c856f) (w 0xade13c80ad056e 0x6fc2dc8b271905 0x2b8425e85791056 0x25cc48d8541133a))) (q (q (w 0x118460d86c10d7a 0x17cc29080e70a02 0x209470480ad078e 0x1d240bc87870922) (w 0x1564019820502fe 0x9e42f982b7015a 0x53c58342b79a6a 0x37040fb445b921e)) (q (w 0xadc168845a88bf 0x374213cc279015a 0xade3c3882d08c2 0x1da43a4812305b2) (w 0xbec17e82710402 0x1ee407380ad057a 0x19a427187e70a5a 0x350c2ee8cef0e3a))))) (q (q (q (q (w 0x2b40df8aa488b7 0x1a1407d83e88d37 0x1542c9848d0ade 0x177429685430d36) (w 0x15605684e31a86 0x19ec5b983c1173d 0x10ac16381930c0e 0x14cc17d81fd084e)) (q (w 0x2084415891319fe 0x1ee407387fb0f46 0x350c3f38cef0bba 0xb1e4668a4a81f7) (w 0xf0e1e1842d08f9 0x19a4290805501f5 0x57202ac45b0d76 0x47c0bb80fb80fa))) (q (q (w 0x195411d88af018a 0x9c461482fb03fa 0x1543c381230ed2 0x1ee407387a31042) (w 0x33bc2ee80ad0536 0x19a42908d430fce 0x33c460d40558b82 0x1543a48201078e)) (q (w 0x350c3f385dd01ce 0x116c37786bb0a42 0x109e10089cc80ab 0x7f416383c30a7d) (w 0x1da41388c290356 0x140421387490246 0x208402a882d056e 0x1ee407387fb0f46)))) (q (q (q (w 0x33bc2ee82790a5a 0x14842718d430fce 0x1c7437786bb0cd2 0x33bc2ee85211116) (w 0x350c17940559a86 0x39c4068525150e 0x350c3f38cef0bba 0x2b40e581f103f2)) (q (w 0x1544128279032a 0x2b402a88250592 0x1ca467f40558c16 0x6ae0e589a68247) (w 0x2b402a8dfd104d 0x9e60d984ce83fb 0x39c40685291ac1 0x15441381ab104a))) (q (q (w 0x1f9c67785ef015a 0x6ae2d181fd1226 0x2b40fec1bf1905 0xade02a88270412) (w 0x2b40d5882b1c56 0x298a0d5c055104e 0xb1e41584d5164e 0x20ac2db8b2b1585)) (q (w 0xb245938bac8593 0x20ac26a81ab058e 0x942163c055104e 0x19ac47f891b10ce) (w 0x1f9c48982ff0cd2 0x6540fc820d19de 0x1ee407384b70aaa 0x2b40e584f909fe)))))))) (q (q (q (q (q (q (q (w 0x1c3a164c055104e 0x2ab415e82d11226 0x209c05684bd0a96 0xbce27f85a300aa) (w 0x13e417984db0591 0x17942d180ad0396 0xbce68d85508593 0x7e410681230fcd)) (q (w 0x15441387b901ce 0x16b443d8dfa8247 0x12f467787e71226 0x48c55682f305a2) (w 0x15441380ad01ce 0x209441685e50b46 0x2832091c82d0592 0x39c3f3891310fa))) (q (q (w 0x7d2164c5e50b46 0x6fc09143c39b82 0x6ac05682c70266 0x4ce12584d28247) (w 0x123a091c123056d 0x2b40918491158a 0x278a091c055104e 0x209a0d5c52906e2)) (q (w 0x92e05680551c4a 0x222a163c2d10159 0x311a213c6690e52 0x7e40a88c83091a) (w 0xbec17e82691226 0x48c07384e3084e 0x209c125882d0bd2 0x1f9c05682bd00aa)))) (q (q (q (w 0x72c62542c7858e 0x2c3405682c7104a 0x48e16388250246 0x48c163c2d119dd) (w 0xb243c34123815a 0x254c41582d105ae 0x92c4168055015a 0x48e0918579097a)) (q (w 0xb1c091849b056d 0x53c3884123815a 0x15471188268497 0x1c8a091c123015a) (w 0x114c44742b780aa 0xb260df82f2858f 0xadc02a88270246 0x373c3d94055815a))) (q (q (w 0x48e38f85ca815b 0xade00b80330f61 0xbce20e841f0d01 0x2872213c6950d19) (w 0x1a02215c6690e1a 0xc2a1dac3b9076a 0x24645c443b983a2 0x350222dc42308fa)) (q (w 0x44c4c144cf8bd2 0x14fe2928d7689a7 0x22522a1ca0f0d19 0x48a2dbc0170a56) (w 0x15ec39741238586 0x195650c84128c17 0x180234dc48b0725 0x74c44c470f859a))))) (q (q (q (q (w 0x6845d5471f83b2 0x1c7e0d089370e3e 0x1c8e38f81d903e1 0x329a394ccd30392) (w 0x2cfc00887b98102 0x372a38fc7290e3e 0x37c0708011126e 0x1fc01348678e3e)) (q (w 0x1c7c433825f03ee 0x219e0e48a7e804f 0x2e2a013c0270e3e 0x9cc3e542d385a6) (w 0x5f414b471f8fbe 0x226628d896890fb 0x341a466c21f148d 0x18b410281bf05a2))) (q (q (w 0x244e06f8b3e8c5b 0x1d843ee80cf08b5 0x13b440149538fa6 0x32c24c1c311062a) (w 0x5e41dc41818302 0x267608f82db0572 0xe3a4e6c2db17a5 0xb6c4fe49e380b2)) (q (w 0x73e0e7891e93d3 0x2aaa48fc3bb1449 0x4ec0a04a0f920e 0x506613881c8277) (w 0xd72389c8730e25 0x275c26e832506c2 0x8240f843258456 0x9fe241827e86bb)))) (q (q (q (w 0x205440986471019 0x237a4ebc80f1032 0x1ce246fc2fd11d6 0x181417948eb8846) (w 0x28961998df2943b 0x1f9a538c0e11b29 0x7241ae467f8cfe 0x20dc60b88329547)) (q (w 0x2b1660b878e955b 0x2a8e538825f1545 0x96c6a280f50649 0x29c4551800b04be) (w 0x2ab212dc22b0922 0x3572192c56507b6 0x278412d456582e2 0xae212dca7104be))) (q (q (w 0x220a0e2c1c50e46 0x9a42bc87238bde 0x57c488488399da 0x33b41458cdd1106) (w 0xb7c2ea85d9089a 0x29c634f88349107 0x2eba551c15503e5 0x220c556c911040a)) (q (w 0x20e431387949107 0x206c29283bb14a6 0x18b43ef896d10ba 0x220c488815f040a) (w 0x1c2c235462785be 0x176420386270882 0x81416f8aad0baa 0x15e454888608c4f)))))) (q (q (q (q (q (w 0x2f1c5cd86bb07b6 0x5f44158cdd1ace 0x333441c84530eae 0x1f7c1f98795058a) (w 0x57c31388650c5a 0xfbc2ae82249107 0x114c5e38af30142 0x5fc44140a1858a)) (q (w 0x220e14588f8844b 0x2846c348f999ba 0x333412488f91846 0x1e540898865058a) (w 0x2f5a050c62d0fbe 0x1ddc3ab828b0416 0x894050816502d2 0x189c41c83f30f2a))) (q (q (w 0x8960af88828143 0x220e03e89b51a01 0xf940af8225186e 0x18b46cb422582be) (w 0x2ab61458b0091f3 0xc1c570c1551369 0x3102586c205061a 0x68c12c81c3091a)) (q (w 0x2c9e1028b9903e6 0x360c15e8bb70fb5 0x12f459381550616 0x16c43ee85850b0e) (w 0x2c34134864513ba 0x21e43e88aad0ec2 0x11e435e86bf1236 0x1f343cd845311f2)))) (q (q (q (w 0x2841128ccd0fc2 0x161631682050c4e 0x68c51f886d173d 0x26d40f888a500fa) (w 0xc2c64a81d303c2 0xe22322c20507ca 0x68c0eb81c3114a 0x55464a8b9903e6)) (q (w 0x2ab466d864502f2 0x81431380a1199a 0xe261128585002e 0xc2c0af8de71405) (w 0x7c466e81d30386 0x8141fa81a30516 0x20d466e8b528b0b 0x255c4b482690516))) (q (q (w 0x19164188205193e 0x12343058c41106d 0x229454584ff1b42 0x96466e8b53106a) (w 0x20ec10282690516 0x191458685851062 0x16163e980170b0a 0x1612322cc9108f1)) (q (w 0x18b431380a1199a 0x7c40e98cf68143 0x16160d18b99040a 0x22b23e8cd471159) (w 0x16143e88a8b10da 0x339a2c2c627199a 0x23e66bd87d18776 0x2aa2146c28d1619))))) (q (q (q (q (w 0x8946668c95030a 0x2c34145858511c2 0xa341c486270142 0x18b41c487d28143) (w 0x28614680a1002e 0x28e40a884330525 0x265a112c6a70b2a 0x68c145c0f5180e)) (q (w 0x100c4b88438851b 0x105a1c4c151175a 0x16162118433819e 0x52c313cdc1114d) (w 0x387c3e7414b829a 0x1edc17481bb002e 0x440d08c8a8c5b 0x18b400b87cf024a))) (q (q (w 0x255e00b87cf18e2 0x5c3e781ed0575 0x44092822904ce 0x5c3e789570102) (w 0x1fc67549578c5a 0x5c3e789570016 0x5c4b287ce92af 0x38406f801100fe)) (q (w 0x7245f5862d12ae 0x38406f8011024e 0x5c31687cf12ae 0x255e2c98b928c5b) (w 0x35d212dc25b04c9 0x74c4f740298052 0x9fc3f9496596aa 0x9fe2ee87ef0fda)))) (q (q (q (w 0x982545c42108f1 0x36d42ee425b84b6 0x2ab62c9856e84c3 0x3092059cb5d0165) (w 0x17ac5974b0d838e 0x2cbe2f48cb4964f 0x18b259ac5f3195d 0x26fc3164b5398be)) (q (w 0x2a86550862c937f 0x266a19dc33b0c59 0x115c5c6499b8bd2 0x2e36710886c96e7) (w 0x1b125cdcc4f0c59 0x118c28546c5802e 0x1b46368862c88c7 0x2bca5cfcc3b0c59))) (q (q (w 0x31143164af38bd2 0x18462f38610975f 0x25225dbcddb1bf1 0x125413c49498a4a) (w 0x48e00b812284f3 0x35e233ec67d0c59 0x17a451b45e78bce 0x235e2f288d6946f)) (q (w 0x109a2fac5f51c21 0x17dc46f44278a52 0x9fe0dd827e91bf 0x2fda299c5f70a65) (w 0x17746fb4bd381c6 0x6001800097d7 0x1bca001c16b07d5 0x58466443eb8be2))))))) (q (q (q (q (w 0x144c4638bca82c3 0x14a419b45f18386 0x1bce2f98948866f 0x48a305c5e50c15) (w 0x14842f341238bd6 0x14fe2f9853e8bcf 0x9fa0b3c07f02cd 0x81c693427f928e)) (q (w 0x600280008bd7 0xa392c4530e49 0x2acc20a40038bee 0x251e2108722918f) (w 0x17963ac85e50ead 0x19241d68d8f103d 0x25261028cfa8c93 0x20cc3ec8b370f1d))) (q (q (w 0x305e29f87909567 0x22546b584cf1b01 0x68454b80109837 0x7640e981f11372) (w 0x7c40d08a749847 0x29d60ec81d31372 0x29d4614c7290d39 0x1f5c6c98a4494eb)) (q (w 0x514172816d0da6 0xf3c07f870b0872 0x343401081551926 0x15b415e80a10bba) (w 0x7c40ca8ae703be 0x74c5e5808b00da 0x154c1d88551097a 0x2bc10c81e103b2)))) (q (w 0x98c53a8237014e 0x5b62b68d471846 0x29fa0efc9e309f5 0x154c0ef816d00fe) (w 0x7640e981e11796 0x2db 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,2292184662247784636626975202754589),(4,14794586003383372562438),(11,516155),(16,12886425686),(19,1532087),(20,1094477526070321287),(21,127008760971407),(24,119309226336310),(25,102816552321087),(28,27506309356490795795062810),(32,53198639705774138227523718),(42,1491030),(43,11812520075),(47,139104396075234),(51,616559730283776518244101374091),(58,707149264204210315),(59,129204428611723),(65,3167086949730206889318536343312767618132377617),(67,673463562802440916150167601159),(69,14026924169),(77,846853145309220565352855535686),(80,1581239),(81,65289816507427531120648328),(86,111230030706492458335535158),(89,1139547611097399374),(96,75263491412736369298186390),(107,132506654941329),(115,704545),(116,480499971768766437902993168416275446366237),(122,127008760971398),(123,12322920480632666726414),(124,56825417187140972429074572),(125,87971266216081),(126,38689684993303390856921130),(134,4103511361042210299972455345268488605010296866),(144,127008761053319),(145,4612181473766201106491),(153,490066093753129246628832766188531055222824),(156,703177749821795129833250037772),(157,66800826086393288456257672),(160,12323560016521382674446),(165,1058472918575751323),(168,1121530463808970936),(176,3122240455364267479428002563861150303760072721),(179,1532043),(182,1121528811051483319),(192,65289410557456870878118033),(193,106115489833105),(194,12953297041),(198,203417369329699),(201,1819509228529057826),(206,1324087979945549830),(207,1324114368224616454),(211,8634098644228005576842),(213,38689611206323248063561770),(215,59822521210098784988871188381136650310),(221,12885426239),(222,163834346430474),(226,102816619380875),(231,129205234262155),(243,15906709713),(244,11812397191),(247,96768433111055),(253,96718788228417418722279441),(254,126456388042928),(257,100616522317962),(264,12953460817),(269,131957100691567),(270,936836693960564878),(273,1338782651207984607975840436797446),(274,75264598474125005643235473),(275,14352080331592878678034),(282,1139547061408858300),(293,12617998497),(295,874016801191291753827765051447),(301,1121499123901980838),(304,16241401970),(316,33853797224871843798065186),(318,101167351873674),(319,73148646198845036336513074),(322,1094498968359288949),(323,103372086837060417840930838),(324,297135834677153679077911314456),(325,15503999142),(326,15503999159),(336,37783101309053563839307835),(338,1414163272303001642),(339,1414163272303001626),(340,1414163272302936090),(341,1414162721943142426),(344,11409866887),(347,100066296062006),(355,38690238409132553137537056),(356,132506721935536),(361,34760011924706101771714630),(371,129205234262192),(373,134156727894237),(374,219906621038646),(377,15052993573043837698114),(398,1427404240209083490489660446052616339114442784),(400,14794739153262386675778),(402,916148777716866795772098306098),(407,1558314196654506058),(411,13355924648408021327914),(412,128103306305670),(413,4464580474837332598801),(414,12027736550504451858438),(416,108203104102101054196080678),(424,102265051635847),(427,127008761258150),(429,136903225057464),(430,16174629030),(431,132504104468637),(433,55616491349509745386061958),(438,12282085511),(442,12175328513094859710474),(443,15705284811),(446,193521630494749),(447,12322920488329584156742),(448,8892389116999019921579),(451,13023919262985399754778),(452,9187564043223495475352),(453,100615112999050),(454,126034501605920164077453324),(455,14027415690),(456,14832722058),(457,129207784259722),(460,129207449002171),(474,123314603015258981840576578),(476,106115489947808),(481,1040434330072170638),(482,139104395952315),(484,132505379938449),(496,963152110539021030930667094022),(497,1139547611231649981),(498,12953321629),(501,5131994359915222907970864323952672),(502,133056611369071),(505,1581213),(506,127005942538416),(531,316944992623171196288982704190),(533,8356949506672030896337829201444889),(536,12953542713),(537,12617969311017995788313),(538,136903761952921),(541,16644776088),(542,511805950012342414503419243233543486767170),(544,139104395591837),(557,316947410032070549528281030678),(559,1040434329669517454),(561,15772434619),(562,2515266406971510306941989988876316),(575,105565330817087),(578,194620672491619),(579,194621209362531),(580,194621209395299),(587,13651113095330339184727),(590,38689684921235900408791069),(595,139104597278907),(600,1589821252104241226),(601,38689020838453646253965344),(610,1360007),(611,977396031527518352),(615,4612181458371024781341),(616,13282196222757367775272),(617,1558295503815794717),(621,127558852821201),(623,76169410680890284292161568),(624,1117024664487215270),(628,1139547061408899260),(631,9150404801458388541468),(633,1630363545428901923),(634,139104127246514),(644,1639371844329750604),(645,129758144512187),(646,7383693401798483623816631249633354),(651,129206375235754),(654,1121528812595183792),(655,16980222109),(663,37783396492999086425473112),(664,767558189680284468151704805398),(665,36574175403855696391241760),(666,105563586011200),(667,13023865234634687766542),(670,138555109081181),(671,508955141706596384),(673,2596413379569055351506290824839247),(676,9150449852305653284927),(678,8892380109250009637034),(690,684609271203635233),(693,9187573052623585460403),(694,136905372786877),(696,38689795687281930933878832),(698,1117024664487215287),(706,1540278906014588953),(709,13724936103172250681428),(710,13724918087124272185396),(711,13724936101522781667380),(712,921139219441970303187357696050),(715,1139544311153205436),(717,16106790929),(725,1693423836756484184),(729,599233709660911500678794788878),(731,38689426653308070734028832),(744,134706416558269),(749,1139544861982654621),(750,1572993),(753,237503102435390),(754,1135043455203942416),(755,4612208498113751253054),(757,720659512994939014),(760,16175161483),(762,792351447360743394244156686368),(764,14351864145614343323654),(765,13651153631026661179442),(766,14499438098204019736582),(767,163425615864559321056148537350),(768,1747451634491129890),(769,14942159955973048975366),(770,15089733908562725388294),(771,1842027226665910306),(772,15532437764030356406310),(773,37783396492997436956704830),(774,12654745688531666354198),(775,3547451),(776,309519165923766794971811274812),(777,3186959),(778,9998432544218889142278),(779,3547409),(781,212523165492200682788326650029407069528578917757329434),(782,3318037),(783,3449113),(784,3547417),(785,174242352154171129044871674471803426930705),(786,3350811),(787,1058472918575661198),(788,3514653),(789,3547421),(790,639039),(791,1805998429646946338),(792,15772238001),(793,3187043),(794,10537361542),(795,3186983),(796,37782916756028488824389661),(797,3350823),(798,12987084339226664501265),(799,11585073225236054728730),(800,3350827),(801,1116978477884440669),(802,38689020824942296810389526),(803,111829881547431942942285874),(804,100953940049936424962220046),(805,2892087),(807,132505110683753),(809,3547447),(810,465522895143708307142464802077541291606022),(811,3383611),(812,3416379),(815,14020088512500852293692),(816,12987016785231180177425),(817,3350845),(818,3187015),(819,11806479192865622130736),(823,13651113095329869389874),(825,3547457),(826,14647165200672710262850),(827,1094475326778859654),(828,12987084338676909056032),(829,14942313105852063088706),(830,56219515188052594310389774),(831,12618437700773613142038),(832,15052993570294320398402),(833,4612181464420083810336),(834,9335174029561080512725),(835,14228807859),(836,3187019),(837,921139219441970303187357958226),(838,100949254004974105169363023),(839,1139543212715114672),(842,184176788488254),(843,3514703),(844,3187027),(845,1094503917570834570),(846,842274297670189194),(847,316947410068982056475947171862),(849,3514711),(851,136905372631185),(852,316947410733069348378386087962),(853,100063276326966),(854,3416411),(857,3514715),(859,139101174431901),(860,11585118278274758623261),(865,1544805047106994256),(866,96718788228419618752167965),(868,316945899465114365649123524634),(871,102815746990234),(872,287236849531992826346637615142),(874,3481959),(875,16174628879),(879,3383659),(880,3416427),(881,32342381650910976496230442),(886,38689574245281106435366974),(888,1094478076094898346),(889,4169360520860974448654),(890,38689684867189406882578446),(892,1860111448459337810),(893,284758551601733291994249576486),(894,3449203),(903,117270416639030957860732957),(904,12617998490),(905,132505983983792),(906,8965959894120512241802),(908,1139531664621699214),(909,9335174031208602861721),(911,9150449853946866901047),(912,12416393279),(913,4464634533977927385120),(914,571966081251168259612454019132),(916,12550856843),(917,4464607512380096249918),(918,38689020824942297481789462),(919,38690238436164598141517886),(920,230906032668734),(921,233105055924286),(922,316947410474810426097557692478),(923,139103993028785),(954,1089954680358510679),(988,12550717575),(1000,83570467741777),(1075,102816619520151),(1076,1504264403250921542),(1077,12323542065895017365574),(1078,16108011631),(1079,1585333595462557769),(1080,12550717579),(1081,14832836817),(1082,3383655),(1083,38689684804132414358421536),(1084,3449209),(1085,3088705),(1086,1116998822876594337),(1087,132502963200105),(1088,1657386792527921231),(1089,12953321617),(1090,129207784317098),(1091,127005942538418),(1092,13688047119174080364604),(1093,227057741971518),(1094,38386042693122816755359914631568482326),(1095,4722861929411560063008),(1096,38690090862212007122681912),(1097,871585959133831136442225188896),(1098,4722861927212536807456),(1099,1080990364070625361),(1100,1139547061341700272),(1101,247613398103517356856889901090),(1102,38689869460746876463071270),(1103,38690090835187110823575608),(1104,4464634545523806371902),(1105,1116998272918601785),(1106,9150670557824788332711),(1107,129205166981262),(1108,101167351931015),(1109,131951865233501),(1110,235304079179838),(1111,38689684790618316605898774),(1112,8855301932278463569979),(1113,1585329197147168785),(1114,102266795728959),(1115,130304745889946),(1116,133605830836370),(1117,22951780374),(1118,1094477525801844870),(1119,87971266215951),(1120,8539466439743022005193428015923222),(1121,109962371203209),(1122,1044903840342433882),(1123,344402311548263275997368441055444105166870),(1124,129758144102539),(1125,16980541611),(1126,38689869474233485082574874),(1127,1121528814205984944),(1128,9335174031211019157688),(1129,1139547611231568050),(1130,102816552181823),(1131,37783396492987540009615392),(1132,3288653839),(1133,55010736973928396520603680),(1134,1974507),(1135,309520072027714082450652397600),(1136,3514721),(1137,2892097),(1138,1134992873239355453),(1139,3481935),(1140,3449143),(1141,684626314170916880),(1142,3383643),(1143,2892123),(1144,2842939),(1145,309519165923766794971609792538),(1146,227057741971515),(1147,3357667745123415752733),(1148,131951596609617),(1149,139102986444960),(1150,127005875372202),(1151,3383607),(1152,1094503917570801798),(1153,11843088949288446083094),(1154,3449175),(1155,3383639),(1156,1139540462124204220),(1157,284757342233196325944519417870),(1158,12953174155),(1159,12953551008),(1160,16980123808),(1161,102816619479187),(1162,127005875388566),(1163,136351656386614),(1164,2892119),(1165,3416445),(1166,15435948118),(1167,36574175471417386980343833),(1168,14315123807345938333762),(1169,11812429963),(1170,842261101517365390),(1171,105560700477504),(1172,131954281144384),(1173,846779546699489414),(1174,8458366497383761163934009743867930),(1175,1139547611231617208),(1176,1139516821147631770),(1177,3357703773920434716701),(1178,102814740201606),(1179,12550627462),(1180,16175161570),(1181,864788442750910480),(1182,132504104698040),(1183,886472062269721274555552022566),(1184,1139547611231699122),(1185,1094504467595583658),(1186,3383631),(1187,4464634533977860276256),(1188,12953321614),(1189,1544785255830536266),(1190,34760011924706101771681818),(1191,9298280537558256320614),(1192,1139547611231748312),(1193,4908803683722222307753427508584480),(1194,12765664862997775466522),(1195,1139547611231387825),(1196,13577312602188029632529),(1197,139104395731104),(1198,106114683740217),(1199,127005875323022),(1200,1089997560506671187),(1201,1134992872366907451),(1202,133603213631642),(1203,40378910957826702684406987016389492762),(1204,1117025214578606256),(1205,9298253512661957206095),(1206,16644964481),(1207,102816686727315),(1208,132505715417264),(1209,3481969),(1210,16980541660),(1211,15772238013),(1212,3383667),(1213,3039553),(1214,86321931640974),(1215,309520072064607570598071566368),(1216,3039543),(1217,1630431715351429187),(1218,1099011914909302966),(1219,2028448957264014187361744988487686),(1220,17115838850115866865010357157721423882),(1221,113643749955256794804297784),(1222,1693419988129865753),(1223,3416435),(1224,3088755),(1225,3732384315048053245169140466040967),(1226,11476975758),(1227,1360014),(1228,1116998272919207993),(1229,4612208486017848016928),(1230,139101174456477),(1231,129207784136843),(1232,1085497266260017296),(1233,129207784038539),(1234,13023977843318680387640),(1235,1139543212648317098),(1236,16175169744),(1237,129205167063182),(1238,133605830647955),(1239,139102986403957),(1240,3481963),(1241,16175136910),(1242,1548430),(1243,1139543212648169648),(1244,1974411),(1245,139102986403949),(1246,1139547611231649980),(1247,3948013093976497332238),(1248,127005405356167),(1249,76171182126824894981734459),(1250,7261729108613627952497468728164422),(1251,1135043461780512846),(1252,14020088508102268911676),(1253,1139543212647907409),(1254,139100771664029),(1255,3449191),(1256,7084252354570109820987),(1257,121510599155912),(1258,9150670557827942711496),(1259,13651680614313187983410),(1260,121510196502728),(1261,9298280542513307254996),(1262,113643749955257344492765209),(1263,4722758339472834953238),(1264,15771943051),(1266,3122240455364105195389349438561857214248787978),(1267,9150454358654328242328),(1268,139100771729565),(1269,1094477526070509718),(1270,136905573728361),(1271,1094477526070542490),(1272,1139543212648243404),(1273,16107036779),(1274,606655908033303576105819775126),(1275,14564253830),(1276,1585329197147226129),(1277,4169450606598893985824),(1278,103366643826845),(1279,1094498968359362743),(1280,37783396492997435614281784),(1281,4722861929412096933920),(1282,38689684925745548692537370),(1283,38690238400125353480118301),(1284,4612181464419681255486),(1285,2028466290842674116885172300431366),(1286,96718677547956825762299933),(1287,1860034480363200537),(1288,4169378540207890579470),(1289,13356005721448725102666),(1290,1121528813870252208),(1291,38688873246482259215908886),(1292,2028466291749516060052333485178886),(1293,132502963167313),(1294,2028461339989100619057313886584838),(1295,11437499272096421175318),(1296,127005069992082),(1297,9187527987483609186358),(1298,103367400792108542871592982),(1299,1558314196654440474),(1300,38689020838453646253621274),(1301,693638465322098830),(1302,316945898764084041055226871840),(1303,1585333594590093344),(1304,76171477315286115515269330),(1305,38689426653311919024750614),(1306,228707009413182),(1307,4612181462769071292445),(1308,9187573055923462799573),(1309,1085464276884332678),(1310,128102769434758),(1311,16107307089),(1312,1094503917571219669),(1313,3210093795282921119769),(1314,4722861911817964634138),(1315,4722861911267604774938),(1316,316949224121776236378945110041),(1317,4058698075764693647385),(1318,1121530462130856089),(1319,16617114724944771795730637837180223498),(1320,133602945056915),(1321,106115489988765),(1322,13023977845517972111420),(1323,27506014208585616442236954),(1324,2515308503280075497729613917339700),(1325,1751956332824813574),(1326,27808540869951695685419030),(1327,132505111232654),(1328,127558852821192),(1329,1121530463808970968),(1330,864774697312247872),(1331,129758144053323),(1332,819743103312715800),(1333,1085496716571312273),(1334,1121528813870399705),(1335,129758144512204),(1336,4868095252287207758070364265250838),(1337,132506990280809),(1339,12322934004626561294410),(1340,1121528814205984976),(1341,827014072463315092195213172750),(1342,134702188167317),(1343,12282159242),(1344,9664413777),(1345,262474119589653374185372729350),(1346,15089909585234358575138),(1347,38689684804132414089986080),(1348,113643749955257344492838937),(1349,12987084355170455969824),(1350,4888645085047202400040100240490528),(1351,1558295504352665629),(1352,1022612225890252600466699935773),(1353,138548129792081),(1354,83570467921944),(1355,133603012305043),(1356,133602945056911),(1357,4612208496463409823804),(1358,12617998483),(1359,139100771664026),(1360,27808651527893742229381134),(1361,11812552865),(1362,1089974476467519658),(1363,38689684804132414358487072),(1364,106394770402076797124476960),(1365,1540278906819895321),(1366,1139547611231699154),(1367,139104865886438),(1368,2434166482744992868098160277864488),(1369,601709588116033696746651369578),(1370,27506309392519592814026778),(1371,2535581007851665260734022372622370),(1372,139104395731128),(1373,869298094726185114),(1374,132504104689824),(1375,16106864721),(1376,1139547609688015048),(1377,1121528813870399688),(1378,916146356987535491015058538524),(1379,136903694680181),(1380,940909693458729988909940834361),(1381,4612181450124486393898),(1382,9335169527061367455956),(1383,133605831155925),(1384,454635521119782121529873874434648889769998),(1385,508957341333971006),(1386,1094478076094660755),(1387,139103053611165),(1388,9187577558970179969174),(1389,16644776141),(1390,8892380109250009637006),(1391,11806208975238779568153),(1392,1548449),(1393,14905419600110645731362),(1394,1085473625686147217),(1395,132506990485680),(1396,1085495067505336465),(1397,846851936235817990384456908807),(1398,7627107077052457967525339046019156),(1399,1139547611231748280),(1400,67963555881682433734205539306254295058),(1401,4612208486567603830816),(1402,4464526432741718720537),(1403,127558852591715),(1404,1139516821147631786),(1405,1139516821147566234),(1406,1751929944545746950),(1407,8929066404872709161106),(1408,106115221553305),(1409,12618036865563303231567),(1410,1121530462466408600),(1411,129205234262170),(1412,9335142504913780211913),(1413,1035927981665697926),(1414,132506923581627),(1415,13282196222757367775281),(1416,15771771022),(1417,12550545550),(1418,136352328261695),(1419,11811512359),(1420,1139544862318362829),(1421,8929061901822569136274),(1422,1089998115900416135),(1423,136905572950073),(1424,1116992773347090489),(1425,134700644655253),(1426,1585335794150318160),(1427,11806479192865622130720),(1428,1121502421899804825),(1429,9298280542513911234761),(1430,139103993299146),(1431,1585335794418778144),(1432,11806479192865622065184),(1433,4169432585602442068000),(1434,1585329197147611168),(1435,73446966471082024676843549),(1436,3689610052110486142986),(1437,38689906390267671071047742),(1438,1139543212648112304),(1439,842273746773524627),(1440,139104395952285),(1441,139103993299101),(1442,284754017687187878264692801561),(1443,87970459901975),(1444,136128068501605072126751667837006543773702),(1445,103367400792108542938767439),(1446,1094503914685292727),(1447,37783101309060160976257103),(1448,616566985867709920896671506464),(1449,3948013093976497405969),(1450,1094478076094898330),(1451,6493974576207536177288),(1452,139104597450940),(1453,134156727894228),(1454,139104932995265),(1455,138548129538064),(1456,132506923434129),(1457,1121515067424317557),(1458,9187582063123052830896),(1459,34156213174246631775928337),(1460,14832705692),(1461,123616834470152191827386402),(1462,4237315833064303522959802078134545244209348674),(1463,1121529913046376658),(1464,117570471157442691406618630),(1465,37782879876059936313393181),(1466,85771571306524),(1467,132505111371936),(1468,100617260572735),(1469,1094477525197996179),(1470,4169450606598625550368),(1471,136904768684089),(1472,15200693644017212915800),(1473,693273019548548698589418889223),(1474,133606770761839),(1475,9335137998011658223760),(1476,12618090910408166268950),(1477,12618090910408166268998),(1478,15436890223),(1479,4722861911817964568602),(1480,76473745654662473696542925),(1481,139104597016753),(1482,864776894657339417),(1483,138554908754137),(1484,12953370766),(1485,3394534210571746811918),(1486,309521584107388850967010287633),(1487,31133086873890826404233238),(1488,136903694680169),(1489,12765561280206010277917),(1490,116009685147786),(1491,1932092074401251350),(1492,128655075172406),(1493,846779546565034118),(1494,1121528813870317752),(1495,34155954829757058545614870),(1496,129205167079578),(1497,1139543212648169617),(1498,9335043381186522202257),(1499,100954161428869262558674958),(1500,129205167079563),(1501,129207784398986),(1502,842267149770866822),(1503,940931148534558564588705980448),(1504,96718788228419618550841369),(1505,2535548816574497813508442351271970),(1506,1135033558256771143),(1507,38688983931451399874019357),(1508,132502560841870),(1509,16174629006),(1510,1035927981263011974),(1511,8671005642622873198726),(1512,12987070838873948618832),(1513,105559156334617),(1514,132502292406414),(1515,106115221553297),(1516,1139543759182545066),(1517,103366643761299),(1518,139104395854013),(1519,2535561198090104987229576468078602),(1520,11409670183),(1521,126456320352314),(1522,15906242702),(1523,136355617013990),(1524,1139547611231772829),(1525,72542633429224076134252606),(1526,126456722677824),(1527,8966135548799832473746),(1528,1089973926375932043),(1529,127005942538390),(1530,8892127869183204720784),(1531,105563317551137),(1532,1040450824424702118),(1533,1139544860371943580),(1534,111829918476942290041921591),(1535,129204025663563),(1536,38689906390267669997142066),(1537,11437499272096421175334),(1538,4464607512378418135065),(1539,127008760782983),(1540,12617998512),(1541,1878064273109434418),(1542,101167352037514),(1543,5903665253401217843338),(1544,10268893322),(1545,1053905541636317274),(1546,703177750965524787600633831443),(1547,72541304957388949941387292),(1548,1139547611231699156),(1549,623968933515183348725488009248),(1550,111225898279992691517685777),(1551,1062978718367301770),(1552,111225787599531549741875280),(1554,132506923581610),(1555,1504264403250921486),(1556,102816686727318),(1557,2435231450148756340742),(1558,102266795933759),(1559,12550856855),(1560,38689869474234035106930714),(1561,11811479567),(1562,842274847426224262),(1563,85772108693537),(1564,1196175),(1566,100616723611783),(1567,100617260572807),(1568,1135043461848514738),(1569,9799065738),(1572,1548423),(1574,846779545692487814),(1576,7084369463005371957271),(1577,4464607510180603084832),(1578,1117025214175510699),(1579,16174596242),(1580,1360018),(1581,864791194482761756),(1582,12322906976431257542726),(1584,16980467938),(1585,827014675118191768261771051022),(1586,12282118282),(1587,12550815898),(1588,1053947876122378273),(1589,1094503917638443174),(1590,96767761891467),(1591,105560029061184),(1592,12550619278),(1593,1135012671428460607),(1594,105565600006207),(1595,70727916529743920173146144),(1596,85771571175457),(1597,4746544415960542909805972800405518),(1598,102265051127866),(1599,132506721845414),(1600,132505447047338),(1601,126456052449450),(1602,114852565058373786924490781),(1603,106115489988753),(1604,100949364703452945466384398),(1606,1053947878135644223),(1607,76471494575352151798169648),(1609,14295900304),(1610,16912711773),(1611,136349106503761),(1612,9298248963432396005392),(1613,864791193677455376),(1614,1139547611231781052),(1615,1941670),(1616,93694038682141518159069203),(1617,2028466291749516073564784185065478),(1618,12550799502),(1619,12550717582),(1620,74960964809927532383223956),(1621,136351858475071),(1622,1585329197416046624),(1625,272373408220917990300324544582),(1627,316945899465109856002182201358),(1628,11812552719),(1629,13691871379),(1630,13872496536164938293303),(1631,12765628834750780792858),(1632,108202919603130170765598758),(1633,1094503917571219657),(1634,720660613043462279),(1635,139104060145757),(1637,316947713149072757566067949618),(1638,16913465473),(1639,8929061901821495361671),(1640,7969714099905612644415),(1642,869295894360752271),(1643,12953264191),(1644,136349643120727),(1645,10201538649),(1646,16644243545),(1647,105563317542976),(1648,102266796662923),(1649,127555698098265),(1650,9298212923638247186507),(1651,10201276494),(1652,1053925882802675799),(1654,16980123832),(1657,8356979211188603014423044617273392),(1658,15772024998),(1660,16175161486),(1662,139104932995303),(1663,4464607497534541529120),(1664,106115489857681),(1665,1094498968359329939),(1666,15772033099),(1668,1099011913835569335),(1669,102816686727306),(1670,16174629009),(1671,12322888959833724805134),(1672,105563585888289),(1673,15906693303),(1674,14942425704639981224002),(1675,86322065850502),(1676,111829881506892948957519927),(1678,3320792277422692532264),(1679,136905372786896),(1680,837770698042949747),(1681,72539681625894416395173928),(1682,133606502392039),(1684,15680227917992938979370),(1686,1121528813869990059),(1687,139104463233217),(1688,8707709976289287053457),(1689,132506721951920),(1691,138554169442397),(1692,12953297049),(1693,8117418660733243310228),(1694,13208891165708055797830),(1695,139102986404017),(1699,15705358447),(1700,1099011915513651410),(1701,9187564020133617074346),(1702,8633945489401927565418),(1703,16913399937),(1704,106115422748817),(1705,9335174031757284933784),(1706,1080969473886650401),(1707,8855473044873370263623),(1708,136349643120718),(1709,1116994972370542650),(1711,12953550993),(1713,16980123793),(1714,1135043455740772441),(1716,1035911484024758359),(1717,138548666663001),(1718,85767141728281),(1719,85772108152865),(1720,1080949682677350433),(1721,1085473625686122641),(1725,131951596798041),(1726,128653061865561),(1727,102264782659642),(1728,85772108242972),(1729,132506721984672),(1730,837753103238774817),(1732,12953542801),(1733,1134992876326314011),(1734,837755300987248698),(1736,103371643597287042329468950),(1737,1035913683047768091),(1738,842273747645841542),(1739,136351924822074),(1740,1135035764393869423),(1741,138553901154415),(1742,138546787590233),(1743,1053968769125048378),(1744,128658296397914),(1745,126452226637917),(1746,12953551032),(1747,12953518237),(1748,12550643857),(1749,83572547919905),(1750,136355548889177),(1751,136347495669789),(1752,34156102417216048789192733),(1753,108205022586004367595077735),(1755,864770297587572761),(1756,864793393237540897),(1757,12322934006825852985414),(1758,316947410032075056976199131158),(1759,12765664863547799822362),(1760,1040434329468190862),(1761,105563317993505),(1763,1058448729051447443),(1764,105563586428961),(1765,102816283836555),(1766,693273020434118520415205924886),(1769,9150454355355390705816),(1770,126456522260656),(1771,6862891440529069260833),(1772,12766281934764289785882),(1773,131957099716687),(1774,105562780581921),(1775,105562780680225),(1776,1053921484755968033),(1777,38386042693122816755359914631501127702),(1778,128655746261056),(1779,15704383578),(1780,126456723005504),(1781,15435948122),(1782,132506923311291),(1783,16108044399),(1784,105563585986593),(1786,1080949679992610849),(1789,792338148697179841401197101088),(1791,1094478076094898315),(1792,136355146301551),(1793,138554169589871),(1794,104581381609623151082176604),(1795,11621863147636018077725),(1797,96722736381093846073147424),(1798,15052993573043099418649),(1799,127005874397233),(1801,133056410468497),(1802,1121528814138876080),(1803,596747853951963501626255376520),(1804,1089971176120139839),(1805,133053390676117),(1806,9335137998013873062076),(1807,1581243),(1808,132506588037231),(1809,16174776507),(1810,16980517051),(1811,139104060407979),(1812,9187523502581048852632),(1813,136905372786875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076587 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30044c7832512c1 0x1a6c6708c4083bf 0x15d40e1846318c2 0x2cba172c48b1272) (w 0xf442234325934a 0x268c44281f2879f 0x1de44c687c88873 0x34ec0a3457590ca)) (q (w 0x1d8414187de828f 0x1c2e13b88908da7 0x13d616c84f50bb1 0x320a4b0c1c30d35) (w 0x10e41c9498d8386 0x268e672883a8873 0x50640e885f0282 0x26f24d2c01b0bf1))) (q (q (w 0x1c7c3d843e387c6 0x1d8c48f87f08e3f 0x247e3f287ed0fea 0x278e40d853f10b9) (w 0x203c40e8d590d05 0x308e229881c94eb 0x7d21e7c10b079d 0x1f82011c0250046)) (q (w 0x258e4b1877f0596 0x213a611cc23101d 0x13f261dc81b0a56 0xaaa622c4f703ae) (w 0xf6c10f844b11e2 0x159c10c8914988f 0x312e2ac8481091e 0x152627cd57102d)))) (q (q (q (w 0x1dba010c0210142 0x2c0c20a87bf019e 0x1fc41dd87e498bf 0x32460bb87409917) (w 0x32be28a89771939 0x2c0a1b2c3650209 0x1802658cb351232 0xbf417d81b1177e)) (q (w 0xbf61a3861a8363 0x2d5a30dc1b9066d 0x54203dc07b0076 0x23c431f41518af2) (w 0x140461048f19746 0x32d6294878e9843 0x1e12664c0590721 0xb043f24cd3996a))) (q (q (w 0x10942154ce18f0a 0x28417089e68857 0x1dac13887e893cf 0x2bc053814499cb) (w 0x332c40c4145846e 0x1daa665c80d101e 0x207c3f488391512 0x22843c64a898bba)) (q (w 0x1e02450c7910f2a 0x9dc141877d0142 0x154c2a684f899d7 0xb045c744f98aa2) (w 0x5cc3ab454d8226 0x57c0ae807d171f 0x2dd422a8a8099df 0x2dd2678ca03112a))))) (q (q (q (q (w 0x30aa67bc17902fe 0x13c400d8111021e 0x23b436f8c5d197e 0x140465686bb128a) (w 0x14a43a28753147e 0x2caa67dc37108c2 0x108c3a44b2b8ab2 0x14a42f48a031a0f)) (q (w 0x322268dc73908c2 0x36c435d8cfb128a 0x14a43a98a3f195a 0x5f468d4cfb88c2) (w 0x18540394d1b82be 0x25141d58c5d0036 0x11ec088810f0d76 0x18561b8852914ae))) (q (q (w 0x7cc3aa8ad51871 0x42c0dc855b057a 0x13b427885c50b96 0x1b7c48d8445197e) (w 0x14a435d86bd11da 0x341c23c4ad586e2 0xec42a984ff15aa 0x8340be87390c2a)) (q (w 0x1d1468d80170e82 0x33ec23085e90e7a 0x6fc5e5461582be 0x1ce4390896f1872) (w 0x1d043a484790846 0x34243aa473d802e 0x17241e883db0af2 0x1af4476891b088a)))) (q (q (q (w 0x1cf467d4ad58d76 0x1d2456a812b18f2 0xb2c64d80170e82 0xdc422b85dd0e86) (w 0x42c15e8aba8e7b 0x2af43a947498c2a 0x185422b87491392 0x28d4359891b197e)) (q (w 0xcc22b8529115a 0x185605086150bd2 0x320c50384d50bc9 0xec42a9855509fe) (w 0x239c0f9806d1912 0x32fc3a986b1041a 0xb1408981b911e6 0x28430a874116e6))) (q (q (w 0x115c1b885290b82 0x14a408986c88bcb 0x179439e85dd08ae 0x824467848c8c2b) (w 0x65c304456f8ade 0xcdc59c8c2b04de 0x1d542ae855b0b06 0x1d4c27f85790ade)) (q (w 0x172c2e48111021e 0x246c1e88cbf190a 0x1cc437686ad0dc2 0x138c3a68745146a) (w 0x1cf42ee84570a52 0x18542f287430596 0x34465041978e7e 0x23fc29884148ab7)))))) (q (q (q (q (q (w 0xe5c50a4531920e 0x122c4d64397919e 0x165e23385968b07 0x1d8a304c5e90e5d) (w 0x1f5a30ac75b02d6 0x2252364c7d90906 0x1a5c1d7472f8842 0x1d2645e8bb08e7b)) (q (w 0x1c6e2c9871b1609 0xca23a6c57b17f9 0x1caa479ca411986 0x5bc44a4a0788a6) (w 0xfe40804abb877a 0x210c24b88208203 0xfe624c8493105e 0x382a24bc4210825))) (q (q (w 0x77c51a4ad58ce6 0x1056351841483bf 0x1fc259cc00d199d 0x4025b9c74313f2) (w 0x2c44b2410187fe 0xffe11589ff1172 0x17742f785e91a99 0x24f41068dd492cb)) (q (w 0x6840df835c93ff 0xaf46ff89629763 0x31e629487849857 0x1382650c51309f5) (w 0x128452d4cc3834a 0x37606e8b388943 0x1aec23a85390c15 0x170464a45399116)))) (q (q (q (w 0x1e5421087868c17 0x222c29c8b808f0f 0x17b430587870a5e 0x2c9a297c7950af6) (w 0xb74529453991c6 0x53c0aa8c708bdb 0x31d43c3c0330c17 0x1b4c0a887da94b7)) (q (w 0xc0464285c904d2 0x1b9c36f86730e3a 0x1dfc6c68dd7066e 0x257c0dc81c90fb2) (w 0x15c03f8c2b03f2 0x5c07080db0022 0x2944240862d0bbe 0x15e2e081a30922))) (q (q (w 0x258c62b87250fb5 0x294402b89eb0fb2 0x18b42f080170922 0x15e0d181bb0b82) (w 0x72c0408c3503e1 0x27843ee8c0d114e 0x5c0d180570916 0x15e52d828d14b6)) (q (w 0x19cc18081f919e9 0x375c1ed8c4b0e02 0x177c00b89630042 0x278453f872104d2) (w 0x5462e085590922 0x5444538b3f1885 0x68c4f08c0d14fe 0x15640dd828d0922))))) (q (q (q (q (w 0x54c22f415180ae 0x31d222fc1cb02aa 0xb4a369c15111aa 0x184402a8a23122e) (w 0x12ec25b832b0d56 0x115c24d86d31b82 0x15642488c5b0596 0x117c3e0837100ae)) (q (w 0x6ec1748c750066 0xcc0a9862d02a2 0x1f0202bc15118ea 0x326c22f84530c46) (w 0x1e643da815f02ee 0x177c00b8c750066 0x4ac0dd82e90c5a 0x1244146415180ae))) (q (q (w 0x278462188a685a7 0x30bc4f544579b8e 0x68c08f845705a6 0x1316262801088af) (w 0x1c43ed8bd50e81 0xcd41d483af076a 0x32fc08c85ff0c4a 0xf7437286970d66)) (q (w 0x6e4371833707a6 0x1314021807f12be 0xdc4528828d0902 0x18b42f087d905a6) (w 0x1f343ea879b0346 0xa32021c021002e 0x33420c43b58916 0x111c1b985ff066a)))) (q (q (q (w 0x1bfc35186b3088a 0x29fc0088c4b012a 0x1f741468b1d07b6 0x30343908761076a) (w 0x1f34010804313c2 0x5c0d184570f36 0x17fa021c12b0c5a 0x28a406480cd06e6)) (q (w 0xed61ed869f0966 0x114c0a8804300ad 0x47408d8c648087 0x1b340ca893e80af) (w 0x1f7443a860514a2 0xed435d8373019a 0x35fc23d8a2d0e5a 0x1d042298623077a))) (q (q (w 0x1d840ae815f02ee 0xe2c04a897d01be 0x17842ef80210666 0x1f343cd812b0c5a) (w 0x11ea0a8c057002e 0x114c1de81730a6e 0x841c5c62d0bbe 0x544036807d0e82)) (q (w 0x22d400b80430fae 0x21d469e41518376 0xd9c4f081cd09fa 0x11e451687d90d76) (w 0x1d046bf83bd0c46 0x4ac0af817702ea 0x8419987cd0f36 0x36e46bf8644876b))))))) (q (q (q (q (q (q (w 0xed40ae80c501b6 0x1fc010833308a6 0x1f5c45a805702a2 0x18b42f085df002e) (w 0x71202bc0430376 0x6843dc4151823e 0xed65de82ba838b 0x7140088229167e)) (q (w 0x15c08f815114fe 0x115e16b8b0682a3 0x326c2298623191a 0x1e643da815f02ee) (w 0x18b42ef80170066 0x47c09581bb05d2 0x12aa02bc15100ae 0x68449b415193da))) (q (q (w 0x9c3c344c584ce 0x14de1d8864e89fb 0x1c7434684ab0b96 0x1ac447688e70daa) (w 0x18b419985e10bbe 0xf6c68187dc8c23 0x84308844507a2 0x265c0ca81a10022)) (q (w 0x18b41b880170fae 0xa12308c4e3091a 0x246c3ee85c9045a 0x2a8434883d107b6) (w 0x440108333075e 0x26e4308806d0102 0x22d43eb85e10bbe 0x13f44b180171b1a)))) (q (q (q (w 0xdc40dd80570b82 0x10c271848d0c5a 0x1c9c4708cac850b 0xa143ed89c90c8b) (w 0x258c00b8d8d0c5a 0x6ec02b85c109fa 0x1914316428582be 0x16240c9464582be)) (q (w 0x162626084c30d02 0x12fc26182430511 0x80460e80e30602 0x18b42ef8741030e) (w 0x1f543cd81bb05d2 0x2c42144c15f002e 0x25cc144864f80fa 0x32b436386c10ce6))) (q (q (w 0x18b42ef86450b92 0x258c6c680430fae 0x57c0dd80570b82 0x5c27e82850fb2) (w 0x1f640aa8cf88513 0x13f414487db050a 0x18f43a04285802e 0x1842144c15f02f6)) (q (w 0xdc44dc83af00da 0x25142f088dd0fb2 0x375c23c86bb12c6 0xccc2ef80571b1a) (w 0x18b402187d70042 0x22d42e080171afe 0x13ea308c1bb09fa 0x29dc3ec83670386))))) (q (q (q (q (w 0x13fc30887db0a02 0x25144b1877f0c72 0x36346eb84790d76 0x1f5c01085df00ae) (w 0x5c6bf862d0086 0x18460dd84fd0b82 0x77427d816b18ed 0x704491805d040e)) (q (w 0x9f40d0807f02ba 0x5c3bf8a9704ca 0x18f645a80db0e42 0x106c6688e1b16f1) (w 0x1f7406d8021129a 0xe2c3a04645802e 0x42c0ae806d00fa 0x184406d863d0c8a))) (q (q (w 0x363414280210666 0x15c27e87d7116a 0x10c0dd862d002e 0x15e48c8b4a8087) (w 0x15e42e284ff1a49 0x1af41e8891b1a92 0x108c067847914ba 0x2582142c5df02ca)) (q (w 0xe2e2458bef001e 0x20406c835102b9 0x13f666a815c86a3 0x122c2c1899f0251) (w 0x2e9403f890c8253 0x3d41c5812909fa 0x1d84390817d06a2 0xe2e24580a1002e)))) (q (q (q (w 0xe2a27ec45f0065 0x5c27e87b1050a 0x4ac22980430142 0x108c0678a5c850b) (w 0x335c3b0438b82ca 0x1ec43ee83db0716 0x114c02180a1002e 0x184605084fc8b07)) (q (w 0x72c168814b0571 0x28414285830066 0x1b44d5414b8086 0xcd465182051736) (w 0x33c1c589df142e 0x1d3c3b783bd0846 0xcc0af817f02fa 0x52c3df87d7107a))) (q (q (w 0x28431685df002e 0x29ea142c4530086 0x1522c1c06d03d6 0xa1602180a1050a) (w 0xa143d3814b00a9 0x1e320a5c0430142 0x284019817909fa 0x1dfc1f98042850b)) (q (w 0x52c0218017050a 0x282c06984188297 0x1a4c20e841f120a 0xccc5508d0f1216) (w 0x282a142c3db0c5a 0x1ab435d8445164a 0x13f62298691128a 0x282c17980571649)))))) (q (q (q (q (q (w 0x178427e83a906d2 0x15e1ed862d0666 0x15c20f86c31695 0xa14038806f0c0a) (w 0x114c31685df077a 0x1f40d481f480af 0xa1600680a10416 0x1d846bf80cf0e59)) (q (w 0x1b3227ec5df002e 0x1aec244894515e2 0x177c23a824f0e5a 0x93e31683330bc2) (w 0x1d041de8cd709f9 0x1ec424d8453050a 0x28402a8333002e 0xa16316814b0086))) (q (q (w 0x365c31ec2051651 0x15c127464582fa 0x13f4322872d01a2 0x114c27185df077a) (w 0x1ec43e687d50f36 0x52c02a8333002e 0x15e02180a10c5a 0x30e402b8b110e81)) (q (w 0x26aa02bc017050a 0x5343a4424f840a 0x1fc0408bbb091e 0x126c02b8033049e) (w 0x15e02180a10296 0x65a0a5c1d31a95 0x321c2a1877f077a 0x13540a587d714a6)))) (q (q (q (w 0x177c25e8b4f0fb6 0x15402b87d90c5a 0x114c02180a1040a 0x93e00b87211afe) (w 0x5fc0eb86d718f5 0x2846c1855102be 0x2bdc5094285840a 0xcac35d87d70dbe)) (q (w 0xeec39684750a86 0x35fc12782850fb6 0x1543b080cf08a6 0x2843d885df0e42) (w 0x5c02b87d906e2 0x1982127c0430c5a 0xc1c0cb82bd14aa 0x8143bf8d8d17ae))) (q (q (w 0x28431685df1b4e 0x1f64280824f0086 0x24f20cbc01700ae 0x65c3ed820d1a66) (w 0xa161278043002e 0x13f605084d513fd 0xa1427e81970fb5 0x65e00b8043049e)) (q (w 0xaf43bf8d5b0c71 0xc1c0af817902fa 0x10c127c017061a 0x15c3ec8501032e) (w 0xa160218205002e 0x154413b84bd0675 0x5f43a084ff0ec2 0x8341868bd7049e))))) (q (q (q (q (w 0x2843d882850fb6 0x5c0cb87df0086 0x10c0508caa849f 0x261a0cbc24f032e) (w 0x3c403780c70176 0xdc266808901de 0x17fa037c4950002 0x6c025809f17be)) (q (w 0x260c27885450b96 0x322465f844509e6 0x1b7c4b9891b18ba 0x1b0435e894511da) (w 0x17842ef80170d76 0x28fc0bc8c9500ae 0x65c019817f0a5a 0x125402185c10142))) (q (q (w 0x12e280862d06e2 0x18b46be8089995a 0x32540be815f00ae 0x2840cb803302f2) (w 0x27ea05dc0430b82 0x5e464a815f0a02 0x2840cb80330c5a 0x35f4127c0430b82)) (q (w 0x65c019817d00ae 0x2ee05d80430142 0x1dc423d804b049d 0x5f40af80570bbe) (w 0x14b451f8179192a 0x2840cb803302fe 0x2e0a025c0430b82 0x18b2065c5f90196)))) (q (q (q (w 0x5e464a815f0112 0x170405081970066 0x4444d240898086 0x28b450884b3013e) (w 0x18b42f085df14ae 0x163403883e0813f 0x1a041a284c9176e 0x1c2424a852d07de)) (q (w 0x43c09880ca850b 0xda41b98285156a 0x6cc3008607013e 0x18e45b385c5059a) (w 0x28fc0af85e10bbe 0x12c05d862d0a5a 0x200c3d487c1092a 0x1aec4a286c70c42))) (q (q (w 0x1e3c33086bd1236 0x15c044817f0ea2 0x65c0198179192a 0x27e02185c10142) (w 0x134201ac035010d 0x3c42c48587069e 0x1c3c13680b91336 0x180c30286d90c02)) (q (w 0x21e24a85fd0bf2 0x3ac1ec834f156d 0x2dc0638447059a 0x2ec0af810f182a) (w 0x200c3d487c10096 0x23b4363862b0c42 0x1d443c786610d76 0x325402b808902fe)))))))) (q (q (q (q (q (q (q (w 0x2840cb803302f2 0x2de04f80430b82 0x18b41b9811114ad 0x2ec05b80868197) (w 0x188440187a90f82 0x27c29d80350a0e 0x325433086c70c2e 0x1e3c065804b0ea2)) (q (w 0x28fc02b81790112 0x1704316817f0a5a 0x2840cb803302be 0x9d403740358086) (w 0x27c283853b006a 0x198436386170c42 0x1ea4401878f0ea2 0x57c02b80890f82))) (q (q (w 0x14b451f8179192a 0x65c019862d02fe 0x2ec02185c10142 0x2e404140358096) (w 0x31c2fc86010e1e 0x18ac218800113ca 0x1b1c28381ff0c42 0x19845be80cb1666)) (q (w 0x200c41f878f0ea2 0xd412787c10f52 0x14b451f804b0176 0x5fc0af80570c5a) (w 0x65c0198179192a 0x602185c10142 0xd613482d11279 0x2794025c0cf00a9)))) (q (q (q (w 0x20fc3a88853006a 0xd6050803302fe 0x65c021820d1949 0x12c1368dcc80df) (w 0x17e403788410c02 0x32fc036801b021e 0x32c01a8c5d1912 0x325402b862d0bc2)) (q (w 0x188400085c102f2 0x1aec47689450d8e 0x65c019815f165e 0x1d42041c0430142) (w 0x5fc02b862d0bca 0x10c05081970066 0x318c036806e810f 0x1aec4a280830f86))) (q (q (w 0x402b85e1165e 0x57c3168087077a 0x10c05081970066 0x284211805480df) (w 0x180438781388107 0x2e6c087801b0bf2 0xda40318a57145a 0x32c2f0806f063e)) (q (w 0x177c23d86c70c56 0x21c1de808302be 0xcc0bc8c950c5a 0x170402181970142) (w 0x63c19b87a880df 0x317440140898316 0x224037809f861e 0x11ec35d89450dbe))))) (q (q (q (q (w 0x18b42ef8087077a 0x5e464a815f00ae 0x170405081970066 0x188c3c7406f8086) (w 0x2de3bd87830e76 0xbb4025827501dd 0x32fc00d810f0012 0x18b42f08c5d1912)) (q (w 0x1b465240098322 0x8341b48b9b0037 0x243e08853006a 0x32c01b819105de) (w 0x188400b817f016e 0x1aec47689450d8e 0x325431683bd08f6 0xcc0af85df02f2))) (q (q (w 0x1aec4a2809f0142 0x1bc1de847b0106 0x177c00b80b7010e 0x5fc0af80570c5a) (w 0x65c0198179192a 0x402185c10142 0x26fc106801a8013 0x1dc439c87730eb6)) (q (w 0x5fc0bc80570012 0x2840cb803302fa 0xc92004c0010086 0xb44125401b885e) (w 0x24f201bcabd006b 0x306a021c30d15c2 0x351c00485c10bd2 0xb1a02bc15f02f2)))) (q (q (q (w 0xa4402b406f8bd2 0x154c1d8814b0772 0x28426a8c8303ae 0x315464140438086) (w 0x3140858cee80af 0x21e08988388107 0x27e0b083f101d9 0x2eaa05bc1a50561)) (q (w 0x1fcc17487c5038a 0x218c00088368173 0x5c63387dc8003 0x5c0df87dc8177) (w 0x5c3ee8a9f018f 0x28455240018002 0x5c3ee82af0566 0x30e461e40eb8002))) (q (q (w 0xba409387c50022 0x2bc15980eb0fe6 0x3ae00080170fba 0x1f1400880e10989) (w 0x1fcc1748127024a 0x3ac00080170fba 0x218c0e58af881e3 0x20dc5a9800910aa)) (q (w 0x5e40bf87930eaa 0x3ac07880a11c32 0x5c3ee80010216 0x26ac5a988548003) (w 0x1f74085814d106e 0x1d540bc8793002e 0x2841068e1902fe 0x20da075c00110b6)))))) (q (q (q (q (q (w 0x24c4078c8630012 0x43e00b87dd01d6 0x30e400881a1194d 0x1f1405d8127024a) (w 0x1f7408787f305d2 0x6841ae40bb802e 0x443f982e90f8a 0x49c09280eb0566)) (q (w 0x442d80170fba 0xab40f940eb8176 0x8a461c82090172 0x2ec00b87dd0142) (w 0x6000885b01d6 0x1fcc0638afb01e1 0x1f7400087c505d2 0x1a02000c0eb002e))) (q (q (w 0x280c44a844f076e 0x22b447086791c1a 0x2a9c31482fc8173 0x11844568a37099e) (w 0x218465e87c48177 0xd342d48ab0818f 0x222c67940eb836a 0xf1c1308001111e)) (q (w 0x2f545fa40f18402 0x9dc12a410f83ea 0x142432086ea8223 0x11403184e7037a) (w 0x133a022c1370b96 0x10ca098c5250776 0x2cf470e4139884a 0x53614782628297)))) (q (q (q (w 0xeb20b0c43f0751 0x64629f83bb081e 0x216c426851309f1 0xfb4292852b0386) (w 0x3c43f941b59032 0x218c3c982e31a72 0x1494447845308aa 0xef413088370002)) (q (w 0x135426d40f19032 0x109c42641bd9a3e 0x23742488855037a 0x20a441b88190002) (w 0xf943c941c584c2 0x57c0b981690fe6 0x3c43ba853e83ff 0x7fc41488190002))) (q (q (w 0x6d4397886081e3 0x3c442d8209038a 0x984414800103fe 0x2fca078c819077a) (w 0x83458041b581b6 0x1f40bf8948838b 0x31a0ffc0f10eaa 0x109c42681a3119e)) (q (w 0x154c2a883b1097a 0x6ac39884ff10f2 0x2064000885507da 0x83c1308829106e) (w 0x34340dc807d17aa 0x7fc3f980f10eaa 0x3c43aa8d0d0386 0x3c43278754818f))))) (q (q (q (q (w 0x92e0b5849c83ff 0x19ec20e844f15a5 0x6e419b84870d96 0x151c28181f903e6) (w 0xcb425a84bd1102 0x109c62e884d0656 0x26c40ff849110aa 0x222c39986ef11ce)) (q (w 0x31c42d85250776 0x984078875500fa 0x201c40c88371052 0x309a000c0011086) (w 0x5f459440c78886 0x52e0a589b681e3 0x10941f541ff857a 0x14644ea424f8506))) (q (q (w 0x76415a42618646 0x30e2136c1a303e2 0x9b40d188a70452 0x12f42c142758396) (w 0x1ccc37788e70a8e 0x7e429283bf11ea 0x257c10387430fca 0x177410481d10fe2)) (q (w 0x28413a87cb0376 0x3d213ac1a319ea 0x9d42488c070346 0x68c54c81a3132e) (w 0xab610483f4850b 0x68c142899512bd 0xabe0898780850b 0x4b6097812d0cbd)))) (q (q (q (w 0x4be3bc80090ed5 0xac620383fb0ae5 0xad6294869518b9 0xb1e1618ac9164d) (w 0xa92166c2db1375 0x183c168cc03162e 0x29ba16dc21f0ca6 0x29820f3c1e715ba)) (q (w 0x230c04981e70702 0x34341078bd514d6 0x1dbc3b9807d01ae 0x14a429585250ee2) (w 0x230c5ab40d78ece 0xbbc0af86150796 0x36ac03e8bd5041e 0x24c012833883cf))) (q (q (w 0x83c5ea81e70aaa 0x24e6d5807d02be 0x29dc2608ca30831 0x12f425c876f0666) (w 0x1bbc34b86a30a8e 0x1db43ae888b115a 0x106c7148cd883cf 0x1f40af85ea85db)) (q (w 0x1f44cb42fd9b56 0x18141798654860f 0x12ac02683690982 0x1b542ad8d0f14ee) (w 0x1ccc32986970d46 0x1dbc19985e3115a 0x6540d081a50ebe 0x47c6dc8017060e))))))) (q (q (q (q (q (q (w 0x1db43b2875d02ba 0x57c30a80d70bee 0x1d9c3b482ef17ee 0x1dcc2b28dab00fa) (w 0x13617e80130126 0xbc53481f903cd 0x31407081e9005a 0x159417e8013009a)) (q (w 0x35c2fb80930ee6 0xbbc5fb815f1b56 0xea2009c7670ed2 0x106420f84731946) (w 0x1a8c34b83331466 0x282c222402f915a 0x11bc2068446809b 0x121404e85668127))) (q (q (w 0x248431286330232 0x11141b4837305e6 0x107c20e846f0dda 0x35e1ed816b0bee) (w 0x46622784511241 0x11d20b0c16108e9 0x1dca0f3c4510766 0x17bc2f9877716ba)) (q (w 0x30220f4c5e90ef2 0x1f0a17ec20505aa 0x17cc41a431f8be6 0x20d44558b44864b) (w 0x33c3e143398f86 0xef450b433b8ee6 0x17bc23e43458666 0xcec4558a70869b)))) (q (q (q (w 0xe062f98964869f 0xee62ee82fd1a9d 0x17745ae85e91015 0xf662f488468797) (w 0x17721f0c5e90eb1 0x17a43e441e983d2 0x1f821f6c5dd0142 0x17a43cb43ef8bd2)) (q (w 0xfd62bb800087e3 0x1e42212c5f30fb5 0x255c000442f8be6 0x12042af83f48863) (w 0x44c192443387a2 0x287c32686590556 0x2fea192c0cf043e 0x164c46989bd07f6))) (q (q (w 0x5e421783250002 0xb1447843258bba 0xf4420a442f8226 0x11ce46980008887) (w 0x20ea242c5e91075 0x834347449d968a 0x25b428d85dd12da 0x8145518910898b)) (q (w 0xc9402a44cd8bba 0x5f40f48ced04d2 0x13145ae831f1222 0x327411985dd0142) (w 0x28426681b903ae 0x17742628b5d084a 0x17742628b5d0772 0x218fc5dd05be))))) (q (q (q (q (w 0xc7c6664325930a 0x3c62ee80f10773 0x3c4212c20d1a9d 0x1772078c31f0bba) (w 0x353a212c31f084a 0x352c18544c5863e 0x10941dc85dd0142 0x10940f98155098a)) (q (w 0x10940e9830a884b 0x1092266c5dd041a 0xdbc04f44cf83a6 0x241c4768aab09a6) (w 0x11dc36386bb0c42 0x1ebc02a8d6b019e 0xec42428c950086 0x154c2a883ef0702))) (q (q (w 0x9a40eb81bf0386 0xfc41f084cf127a 0x3c40bc817f03d2 0x57c1e583d907da) (w 0x284262820d099a 0x10941dc831f0bba 0x215c65b8838813f 0x312445e40f1813e)) (q (w 0x7a615d82b902ce 0x313418fcc490571 0x213c323882a8703 0x1cc437e81e90002) (w 0x20e404f82191876 0x7a42478bbb10ae 0x2194004883883d3 0x7a417481bb05aa)))) (q (q (q (w 0x4411487c70702 0x7a615d8167063e 0xaf416b86430b91 0x27c54f88650572) (w 0xdec1a1867a85ab 0xde42c083af0756 0x25dc464800106ce 0xc7e0f081d91286)) (q (w 0x10441a1801f0679 0x3c41b886ed075e 0x64c332831f10ae 0xb54121826f0c02) (w 0x194c38e825704a2 0x22b42f1888b0d2e 0x206c3d688451012 0x86441c80090936))) (q (q (w 0x1b470f87f50576 0x65416b864318e2 0x7640f881a30f8e 0x155a00fc09f0572) (w 0x2324285838f095e 0x1494700885d12ee 0x7640f081f1003e 0x2a7c432881b0572)) (q (w 0x24da00fc1cb03d2 0x7e00f82438102 0x2cfa16ac0a111a9 0x37c48a81e903da) (w 0x1fd417487c70452 0x1fc121801105aa 0xef407840df8102 0x380440d80df00da)))))) (q (q (q (q (q (w 0x7e03e8757003e 0x29ba06fcb7b0001 0xfa466183270a96 0x22e45f78c6b0ad6) (w 0x122c0068121034a 0x7a60e184388243 0x8a62c982eb07c5 0xb642ea81dd1811)) (q (w 0x33c0098c508487 0xc7e009876285ab 0x5c40b78b130e85 0x252219ec31f1872) (w 0xcf60af833d1872 0x47c0f982071b91 0x57c06c815d0566 0xe040b380108703))) (q (q (w 0x8bc19e8e1f1872 0xcf60928c66845f 0x441c0c1a5132d 0xcf445c8c39091a) (w 0x1232117c22f02ce 0x15e46b889850ada 0xaf455985c91392 0x1c743598e05013e)) (q (w 0x3254117888b115a 0x30dc0508d5f013e 0xedc08b8a18867b 0x11d40f38aeb197e) (w 0x1aec48286970d66 0xdc44458731115a 0x1fac3fb84530dda 0x37943f287e90f3a)))) (q (q (q (w 0x36e40b88423002e 0x27c0738c69063e 0xee60af83e48757 0xcf611783ab067a) (w 0x30b40cbc1970fc1 0x13546c143cb802e 0xf866a38def07b3 0xeac05083cb067a)) (q (w 0x7ca19ec22f02be 0x1f40a682070cee 0xcf414788a901b6 0x30e468b815c8757) (w 0xeac6e480db152e 0x57c050828f1152 0x13fc2b743ab867a 0x48c1e887530af2))) (q (q (w 0xa8429482c31536 0x1d043ac8b5f0dda 0x5cc6f08ddd1bbe 0x8bc1d583cb05de) (w 0x102c23a42ef813e 0x222c50482b50d76 0x37941b88453077a 0x377c3f787f70e86)) (q (w 0xbbc31e809f1bba 0x8bc073815f0796 0x2ca2177c3ab067a 0x165435343ed8416) (w 0xfbe112848d130a 0xfbc22982a10fe1 0x1fdc3e587e50fd2 0x19c2df42a18fde))))) (q (q (q (q (w 0x22e4008848d095e 0x42c0ae80d5005a 0x9a417a82190552 0x23a4307825504ae) (w 0x6540af87310bc6 0x8946f74067813e 0x10cc37642259a8e 0x95c22983370432)) (q (w 0x1f843ec87cf0fa6 0x1ccc03388e91362 0x6e415082250e62 0x31d40fa81f3032a) (w 0x8bc0af833d07da 0x27c177807d0756 0xfbe10382ee80cf 0x25f419b84811171))) (q (q (w 0x1edc565877d0432 0x1f043e487b10f76 0x6e4150806702d6 0x1ccc4d8807d03e6) (w 0xfb463a83ef044a 0x8bc0af833d05de 0x11d2033c09f0756 0x18d46f88c950126)) (q (w 0x23404880230762 0x3140ae810b03aa 0x22b435d86b300ce 0xfbc0f982251116) (w 0xbbc1f68c7500fa 0x57c117833d0756 0x1f2a033c09f01ce 0x144c24840939386)))) (q (q (q (w 0x22b2112cac3119e 0x14942b8422f813e 0x71c55242a1813e 0xa146f442ef92ee) (w 0x841ff8054867b 0x1e9c41e8a0a8757 0xfbe1048cf487db 0x2b4a1f8c9430001)) (q (w 0x1f0c3be87c908c2 0x308c39144118f6e 0x156411b4425938e 0x10ce2b98000846f) (w 0x167223bc48b0001 0x15642cf44858ab2 0x12462ac84908917 0xbfa262c5690001))) (q (q (w 0x27c18042ff813e 0xbe604f82f88603 0x11e223ec09f08f9 0x164c0004479813e) (w 0x133e04f85ae899b 0x16b2268c09f0b61 0x15641f344d3813e 0x139e04f854487cf)) (q (w 0x1712278c09f0a81 0x27c2e544f3813e 0x13f604f85c689f3 0x11d223dc09f08f5) (w 0x27c2e44475813e 0x8ae11580008a0f 0x2119c5590465 0x8b400045098b2a))))))))) (q (q (q (q (q (q (q (q (w 0xbee04f82fa845b 0x123a285c09f0a8d 0x27c4c5448f8ab2 0x14ee04f8a168a27) (w 0x280a2a0c55913b5 0x27c5164545813e 0x152e04f88ae8a8f 0x29222abc9eb0001)) (q (w 0x27c396455b813e 0x159604f8a288abf 0x2b322b4ca310001 0x28e4000456b8ab2) (w 0x15c604f888a8adf 0x178a2b9c09f1121 0x27c3984577813e 0x162604f8a348b07))) (q (q (w 0x1bb22c6c09f0e65 0x2a5c0004593813e 0x167604f8aec8b2b 0x2db22cfc09f148d) (w 0x156458e45a9813e 0x16be5ad80008b5b 0x1cd22d8c5591611 0x27c07445c5813e)) (q (w 0x171e567800081d3 0x2f022e4ca410001 0x27c18e45cb813e 0x17762ac8b1a863b) (w 0x2fc22efc09f1129 0x27c21e45e38ab2 0x179604f888c887b 0x22722e8c5590ba1)))) (q (q (q (w 0x27c59d45e9813e 0x17ce4a080008bdf 0x22fbc5591931 0x27c44745fd9882) (w 0x13a62ac84e88bff 0x2300c6f10001 0x156411a4603993a 0x181604f89dc846b)) (q (w 0x230acd090001 0x2fbc000461795de 0x16ce2ac85b28c47 0x2312c09f1489) (w 0x231cc09f12ce 0x27c37a4641969a 0x19162ac8b968c87 0x232fc09f10ed))) (q (q (w 0x24bc0004661937a 0x27c49680008ccb 0x1a3638a80008cef 0x16aa348c96b0001) (w 0x27c0fd45ab813e 0x1a5604f869e83f7 0x224a34fc09f13bd 0x156455246b1813e)) (q (w 0x1b0e04f8c308d83 0x34ba366c09f178d 0x27c55446d38ab2 0x1b6646880008daf) (w 0xa1a36fc09f113d 0x27c6de42878ab2 0x12ce04f84b28dc7 0x2372c9ad0001))))) (q (q (q (q (w 0x27c6fd46e79522 0x1bb65f480008dd7 0x2812378c09f1bc5 0x27c59b46f5813e) (w 0x27c33c47018002 0x1aa604f86a88cf3 0x2086c09f0219 0x27c543470993de)) (q (w 0x1c5660c80008e1f 0x2391caad0001 0x1564709472592a2 0x1a6e34d80008e4f) (w 0x254a396c09f1199 0x1b12398c09f0ab2 0x27c22d46c5813e 0x1cce04f8a3288b7))) (q (q (w 0x3f22a1c09f0a85 0x2d5400040fd813e 0x6ae04f81aa8e6b 0x109a2dbc09f0b6d) (w 0x27c5454427813e 0xbae17580008e77 0x9fa3a4c55913ad 0x156457f427f8ab2)) (q (w 0x1dd604f8c008eab 0x2f62014c0290001 0x2dbc00047878ab2 0xf8e1f180008f27) (w 0x33c23d7c9610001 0x32bc00047b9813e 0xb9617280008f8b 0x2a9a2a6c09f0a99)))) (q (q (q (w 0x27c38547dd813e 0x27c2ac8cca8e17 0x5162ac81448fe7 0xa220d8c09f0361) (w 0x165c0004289813e 0x1c6e38d80008b2f 0x2403c8f30001 0x156416941298252)) (q (w 0x156404f81de85a7 0xfe62ac83f883bf 0x6a05cc09f0171 0x156406e401b813e) (w 0x11604f804481bb 0x2ea40cc09f1575 0xffc00040bb813e 0x20a6528800087ff))) (q (q (w 0x1cba125c09f0495 0x2404000472f813e 0xac61588000906f 0xb1a15ac09f0569) (w 0x27c01742c7813e 0x58604f8160805f 0xd120f3c09f03cd 0x27c1a74345813e)) (q (w 0x4860908000813f 0x2114c2290001 0x1564112406780ce 0xd3e5c28000844b) (w 0x2177c55905dd 0x156421240018756 0x13ec02c8c428757 0x68c0e181f7193e)))))) (q (q (q (q (q (w 0x19c4470847a80b3 0x372464a8301084b 0x55451f814312c6 0x16454e80af014e) (w 0x7e410381d903b6 0xfbc0e181f703e2 0x9a413a81a30142 0x22c43ed405997e6)) (q (w 0x4140bd803e8287 0x2ac053800d0206 0x29c1b240ab84b2 0xa3c2df82370156) (w 0x4160b88db68157 0x147c28a81c3183d 0xc060508dc9046f 0x31ca1b2c2c10fb9))) (q (q (w 0x6ea2acc47f0012 0x120c19b42e985d2 0x1eec00487c8866f 0x20cc00488589087) (w 0x21562b8871c909b 0x216e6f784d51a8d 0x1d62430c2710fb9 0x3de40e89a301ee)) (q (w 0x1ae2431c3bd0bfd 0x1fc5e746b99c0e 0x14a43ec400b8016 0x28840f948758f9e) (w 0x73424880f490ef 0x5c0df87b0839b 0x13fc2268e269103 0x1aac3db81ab0b26)))) (q (q (q (w 0x222e3e088810372 0x34a2446c1ab0f6d 0x20e2447c58d0906 0x65c3e948918842) (w 0x22343e04197802e 0x1b34074847a911b 0x1eb43fa879508aa 0x2e2a074c7df108a)) (q (w 0x108439d88939232 0x14843e1489588aa 0x11342a2489d8f82 0x22b60b88012913f) (w 0x9fe3d9821f04fd 0x151a457cc7d0a89 0x1f6c1b888b18776 0x22d600b862d0fb2))) (q (q (w 0x22e63ed853f0f9d 0x1f043e18dbb0f6d 0x230e4888294917b 0x28da466c1130d51) (w 0x182c15b48d182ca 0x1e1a305c0170f62 0x14fc3e148d3837e 0x1df422a87ba91ab)) (q (w 0x5ac17e87b291e3 0x1eec46685450f62 0x1df4018841b11e2 0x1042478c0550c16) (w 0x1ecc39f8b29042e 0x1d7c0af816b02d2 0xc420d88d1146e 0x182c47887c90efa))))) (q (q (q (q (w 0x4b435487ba8823 0x1df420d8a3708c2 0x23c43e485710e3a 0x1f1c01880550c16) (w 0x24142c1412d8822 0x15ca468cb890823 0xb841848269135e 0x2a1438748f18836)) (q (w 0x15f42bf85a50d02 0x1ecc16e8c868afb 0xb840c145a582e2 0x1ecc39f877d0307) (w 0x1d7c0b8816f02ca 0x358c0b4873e91e7 0x230a47ac16b0f66 0x5cc3d986b70522))) (q (q (w 0x23d43be88f302be 0x5740328c109187 0x232047c13b011e 0x5746088065040e) (w 0x55c0c0406580fa 0x23c4398065027a 0x1cfc56b803d00fa 0x23cc47a877d1186)) (q (w 0x18d45da406582be 0x81c5ab408f8076 0x1940af808f00fa 0x5ac6b187b280cb) (w 0x196032808f8efa 0x1d7c0c181710f65 0x1cfa032c08f00ca 0x1cfa032c0651186)))) (q (q (q (w 0x1df40af81691106 0x4ee35d8474811f 0x7e417c85710cd1 0x23c0b587b2827b) (w 0x6061dc808f8efa 0x60e0f98a211615 0x230e103807b03ea 0x1cfc03e897d02be)) (q (w 0x23c0c087b302e6 0x23ce10c84328303 0x5bc39f820b0b49 0x1d7c0b887b3011e) (w 0xb0c3ee408f8302 0x6063d8808f0f92 0x2b22d2c8e70b19 0x1efa056c4bd09aa))) (q (q (w 0x11dc23148f588ee 0x379c22a8cd29203 0x243616c82349217 0xb8c0e98d0d1b91) (w 0x1a3a496c15f12b6 0x2682497c51b042a 0x24bc6e4851f0412 0x57c28d895b125a)) (q (w 0x24be5c787f4925b 0x24c63e5816b0efd 0x2ae2220c2090881 0x9245ae895b10fa) (w 0x1cbc6d7879490fb 0xd943e7493d8bfe 0x16421b2c7e50f0a 0x181c38286dd0266))))))) (q (q (q (q (q (q (w 0x4ce135826f0c5e 0x8243ee82bd0d1d 0x14b43ea879b0266 0x273c496851b0b82) (w 0x21f417485830dfa 0x18be10481fc8c0f 0x1b22303c6070492 0x17c2d186071c4a)) (q (w 0x38943e54607891e 0x181e43e86070dbb 0x1c7c15e87dd0f95 0x24fe28d84e9121a) (w 0x24fc3038e250fad 0x21f4174892d0492 0x24e40fe8d9e8c0f 0x123c12486070412))) (q (q (w 0x181e2478e2083fb 0x1e343f682c10d85 0x304c099493f9b26 0x62c0dc882f134e) (w 0x18fc15282730226 0x170429682c10d8a 0x19cc10f848f125a 0x1bf44e785770c1e)) (q (w 0x181c49f82e90b06 0x62e220887d03fa 0x269c2ea857904fd 0x1cb436181b9057a) (w 0x9240c587e90226 0x7f4247887d0a36 0x120c3c7418b8c0e 0x15e402f8ac484ff)))) (q (q (q (w 0x4ca361c51b0baa 0x1f744d3827304fe 0x1e2c36182bd03a6 0x24fc0c5877b0f02) (w 0x181c2c189cf0dfa 0x14b424781fd043e 0xba4220892d0b82 0x7e4467413390fa)) (q (w 0x62e3ee865f09de 0x11ea0fec2af0fd1 0x134c2bc85d3089a 0x19b4338887911c2) (w 0x1f7c38f87cb05f6 0xe1a13fc551097a 0x1fa43c0847b0226 0xabe21282e905f6))) (q (q (w 0x7f42778273010d 0x11ec363860f0c7e 0x9fc2268249055e 0xaf40ec8bdd0762) (w 0x110467e890d09d2 0x24b443e82e90266 0xbea043c2490a36 0x320213fc4d310f6)) (q (w 0x15ac2748bdd03a6 0x21c0998cfd0a36 0x4ce139827e810f 0xec4059852b0bfd) (w 0xf8c22685530e26 0x36bc0c5427f8a36 0x9242ff85350266 0x4cc6f2418b85d2))))) (q (q (q (q (w 0x1104496818b1c02 0x154425e887d05d2 0x74c1f885530762 0x21c28d8aaf0d1e) (w 0x146c5ee86028317 0x1f1465d8230855f 0xc94235848d0562 0xf8c26682af072a)) (q (w 0x146c124818b119e 0x82414d80870882 0x4cc1048a728317 0x146c71282e90fbe) (w 0x1b740c5887d125a 0x1f5a099c18b10fa 0x15b416c81d904fe 0x62c0998603055f))) (q (q (w 0x21f4174892d0a36 0xec42124133810e 0xabc38f855305f6 0x76416c851b0f96) (w 0xa9c65e81fc8317 0x1afc700860f10f2 0x62c23d893d0d8e 0x24b443e82e9089a)) (q (w 0xfec21982190762 0x232c1f88551097a 0xe54235889900aa 0x2d640ec84410aa6) (w 0x4cc2bc851b0ba6 0x11ea0fec249010e 0x2f7437383b10d76 0x15b413f878d1062)))) (q (q (q (w 0x11340ec818b03fa 0x4cc2bc85d316b2 0x1104496851b0492 0x4ce043887d05d2) (w 0x101c23583951351 0x4cc15e85d90baa 0x1642099c51b0882 0x1a24383837509d6)) (q (w 0x9c405e86190c3a 0x90404b83d704e6 0x11243628383008e 0x19a409b81351746) (w 0x195c31486b30dfa 0xb04153865d0cb6 0x52a023c21f0226 0xbf43eb4097841a))) (q (q (w 0x136439240bd802e 0x4de1aa8bf8826b 0xf6c3ba85791725 0x284534830b0ed6) (w 0x1dcc54a8761043e 0xb841858065041a 0x57c18f899d0142 0x234410f87d28317)) (q (w 0x83452941fd8a96 0x9a4306424185c2 0x35ec35b821f1712 0x9c617e87db106a) (w 0x23845c488b30e95 0x287c32884230d46 0x340418482691b0a 0xb840af85e104e2)))))) (q (q (q (q (q (w 0x28403280cf05fa 0x34046c2427181ce 0x1ada13fc15f002e 0x108c0fe42a784d2) (w 0x9c413f82a703fb 0xbf403280cf0482 0x39c0c580a105c2 0x9060b8867e80cb)) (q (w 0x35543f783c90b61 0x2fdc3f28ad30b26 0x9fe08e815c84e3 0xca421182710209) (w 0x2f4c1ed88ad0376 0x1134073818b00ca 0x2e52032c46908ce 0x194082c31f02e2))) (q (q (w 0x1960328c371ac6 0x62e3bf81690e81 0x9c63c781690ea1 0xfd2153cb230205) (w 0x102453e80c30152 0x30e2bc88f28153 0xc420d808f11b5 0x2d2c1ea8464855f)) (q (w 0x1ed43de87bf18be 0x1f0c4f8849114da 0x4ac20d83bb076e 0x15421a8385025a) (w 0x151415787b70f92 0x241420d808f0bbe 0x2732095c0310b06 0x5c42187b11102)))) (q (q (q (w 0xd0c44d42af825a 0xa0413d80551716 0x177c3da87990f7a 0x160c4828451089e) (w 0xabc2a2812b0f8e 0x1eec018808f0836 0xd242be427b8f66 0x1ecc13d86df0ae6)) (q (w 0x177c3da87990f7a 0x151409587c708a2 0xc4047841b055e 0x5e4478427b8f76) (w 0x1514226812d04f6 0x1a0c3e4812b0f8e 0xc420d87bb055e 0x12f4610412b811e))) (q (q (w 0xec45c887c884f7 0x177c34187c3089a 0x1eec3db853f0a8a 0xc409582af15b6) (w 0x1f3a018c41b011e 0x4ae10c821f13d2 0x2ff43a081730f95 0x2f8412842af9bbe)) (q (w 0x18fc39682f50372 0x162432c858311d2 0x5cc3fb42b1843e 0xb866ef8b5f08a6) (w 0xd5660889e11bcd 0xcac25d85bd109d 0x1204251841b0b4e 0x34645c484190af2))))) (q (q (q (q (w 0x9a41aa83db0cde 0x23a437e8589143e 0x6e4152865b0cb2 0x87c0ad80c503ee) (w 0xf6c06b844686ab 0x1f343e987cb08de 0x1204622881486eb 0x111468c836709d6)) (q (w 0x203c1ed86ad131e 0x1f44be88c28707 0x122c0548102870f 0xc9c510890901aa) (w 0x16fc5d684af079a 0x27d40a640a98b7a 0xa9c51543cd81b6 0x3cc05142a782f6))) (q (q (w 0x2a404840a38812 0x7d40ea81d70352 0xf3410389b503e6 0x28c084803d01b2) (w 0x5ec2de807d054e 0x2464928010807b 0x203c3d087f90639 0x28e4f9809f0a4a)) (q (w 0x2a66bd852519cd 0x3ce02a85ff0146 0x1752084cb0512e9 0x424182830317ca) (w 0x12440e181e483ab 0x17342358a610736 0xc0c2da871916d2 0x7960ea8599060a)))) (q (q (q (w 0x1762153c5cf1b49 0x3692153c2a705be 0x7540f282a70ba2 0x7560bc815502fa) (w 0x2d45cc820510ed 0x55424283fd0812 0x8cc0ea8153029e 0x7ca0eac0a105fa)) (q (w 0x5540ea82051196 0x203c1ed86cc83ab 0x27c45c85250f0a 0x1d842bd8b9c813f) (w 0x1f843bf87cf0e82 0x238435841e58fbe 0x300c4ae82a4854f 0x87c15386510cba))) (q (q (w 0x796050805503ca 0x1eec35586cd0ef9 0x6e40f287b1054f 0x83408781f3032a) (w 0x1541e587b9013e 0x5fc0bc815f0142 0x138204fc15502fa 0x189c6e08491021e)) (q (w 0x5e404f815302aa 0x1ee204fc1d502fa 0x70c1e588cf1bde 0x81465281f303ae) (w 0x5e40af80a1013e 0x27e0ea815502fe 0x75c4678a3f01e5 0x81463881f30796)))))))) (q (q (q (q (q (q (w 0x28424d809f19ba 0x5540be817f02be 0x5e40ea8c95029e 0x2cac1098224813f) (w 0x7561068dd2821f 0x1ee405181e58142 0x28402a849b19ba 0x1dca112cc95013e)) (q (w 0x35ac673810f0262 0x15420d84231b02 0x2374051410f8142 0x126c08787b907c2) (w 0x89464a80a100aa 0x35c2087cc37013e 0x325466e8ad303ca 0x23343b542259ade))) (q (q (w 0x2b4c2118d811afe 0x35442b68d710a4a 0x1546b782251abe 0x43c64a809f0142) (w 0x23e40518544844b 0x792051c05501e6 0x126c0518ae50ada 0x43c64a809f0142)) (q (w 0xcc0cb40f3844a 0x207421787ce821f 0xf6c2c987850f6e 0x1d2c0b4886283cb) (w 0x8964078de70f12 0x1e3c3e0842f0fb1 0x8941ed81e510b2 0x43c64a8e1f1106)))) (q (q (q (w 0x7960508055013e 0x1d64549816908f5 0x1cfc0988044844b 0x18fc154808f0f6e) (w 0x1aec38e8225058a 0x1ad4476862b0c1e 0xf6c4668ba30226 0x1f6c0c58130844b)) (q (w 0xc0e3f0877f0f9e 0x14bc3ba841b16c5 0x1e5c10f852515a6 0x8943be87850f22) (w 0x4c2182c0a107b6 0x20ec3c4874b02d2 0xc0c1828835101e 0x387c0f2888311ba))) (q (q (w 0x43c02a8c9501e6 0x22e2079c0a1013e 0x23543db410f9b0a 0xf940794131811e) (w 0x9dc50040f3813e 0x33c468883b1072 0x3cc04f891083cb 0x1c3c1ba8c8e813f)) (q (w 0x160c37e87cb0faa 0x3ce29285890d5a 0x2704393897d0305 0x7e4100874100fa) (w 0x92c3bf82e301e6 0x21c3ed83bb0a4a 0x1f2c3e980210936 0x3ce3d887cf013e))))) (q (q (q (q (w 0xfbc180853f0fb5 0x17743938491001e 0x36c0d1828d1b2e 0x1f3c13480f3051e) (w 0x1ab406b40f38e42 0x160c2c486a90dfa 0xeec2928ad300de 0x23743ed40d788a6)) (q (w 0x114c2c987d901ae 0xf6c39080f30fc2 0x1f4c3e587cf0ec2 0x27c24d87d50f9a) (w 0xe8423a40f38042 0x23b448286bb1716 0x224c5e841838d5e 0x60c222839f0746))) (q (q (w 0x2804041430187b6 0xc0446885450d52 0xc164be80108107 0x7e403e89c100ee) (w 0x1de5938667125e 0xdd606880d31415 0x23fc4768a1f088a 0x1dc422866907b6)) (q (w 0x87c35c879510ae 0x107c20e89170f5a 0x164c04f80830842 0x280203bc3db002e) (w 0x1dc3fa84210602 0x124203bc017013e 0x68c48a80f500b2 0x1e42041c5ad01b6)))) (q (q (q (w 0xe4450481490a4a 0x76c0ac815506ce 0x7dc27d822503b2 0x278464f872703e2) (w 0x23740e183db002e 0x300c4c08d18844b 0x60429287c28737 0x8940ca839b0f66)) (q (w 0x70c46e84390902 0x60600b8021013e 0x1604069841f1415 0x2a6c2a58ad3022a) (w 0x37bc42986a91412 0x20fc0de821f0586 0x12443e087ef0f52 0x5c2c9809f0302))) (q (q (w 0x20c03b802107b6 0x13203bc02104d2 0x1074356811501a6 0x1624354854b083e) (w 0xf6c00b852515a6 0x114c03b404d843e 0x60604187c900ef 0x380c29288dd10bd)) (q (w 0x654240828a844b 0x23a437e82511a32 0x87c03b82250b06 0x5c01082690302) (w 0x57c07d8dde80ef 0x18943ee80c50216 0x3ee3f480170a96 0x14946f388dd1069)))))) (q (q (q (q (w 0x87c16180fb0303 0x1dc3dd87e91076 0x1de0418269013e 0x21da07dc8890e99) (w 0x1f44be8727040e 0x2d442cd8424844b 0x8946ee8747164e 0x1ae43c280fb1036)) (q (w 0x308c1ed82c3043e 0x203c3f287b7103a 0x9a404f808300ee 0x2d443b940778042) (w 0x1f74180852519ba 0x1d9c3b582c308a6 0x1dc18f87630ef2 0x5c0108269013e))) (q (q (w 0x23743b9407781e6 0x14a429287710107 0x285424884da81f7 0xbca0a5c4d50296) (w 0x52c3b9853f16d6 0xaf415f81f90cf2 0x15c43ee870f0d76 0x1d943ae876d01f6)) (q (w 0x9a418f87630ed6 0x223207dc0170042 0x14543ba8bfd053a 0x175c2ec857909fe) (w 0x5c2c186fd057a 0x1e74026429d87b6 0xeec2ff808f05ee 0xafe14e844d002e)))) (q (q (q (w 0x287c17b88d90321 0xafc3dd87e91806 0x8bc34b858311d2 0x12041ab4191802e) (w 0x300c68c8ad7032a 0x20d43e18143053a 0x23a437e83f90322 0x64600b80210b06)) (q (w 0x50c28a88c9046d 0x1d4a11bc5251bde 0x50c387822502e6 0x23a0a1c09f0fe2) (w 0x15e42268cad055e 0x12f427f85b90bb2 0x10d451f82a109ce 0x160c37e809f044a))) (q (q (w 0x5c2b886ef0d76 0x124214ec51f0042 0x7d40f8802b0386 0x1aac547877c8057) (w 0xac0ca8c030f76 0x23a43568143053a 0x8dc2c185890322 0x64615e8017013e)) (q (w 0x1aec601808f1959 0x160c2b8814311d2 0x12041cd4143802e 0x20d43e18c61046f) (w 0x840a185251bde 0x287 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15167537238),(1,2292184662247784636626975202754589),(4,8389353535),(5,129208052793483),(9,83567246057496),(11,516155),(13,37783396443447392205013017),(15,136351992373368),(16,1523798),(17,11812282503),(19,1532087),(20,842273745229897842),(21,127005405528179),(23,149741357284124946465116886814337360117766),(24,119309226369078),(25,102816552321087),(26,12953542817),(27,16174817467),(28,27506309356490795795062810),(30,9187451427392408723601),(32,53198639705774138227523718),(33,616566985978876829631471657051),(34,4237528169261099921851696595575217305728270353),(35,168799163896800160522011105616102372409373),(37,100059249319959),(38,156548666157540923968525123577095504977954),(42,1491030),(43,1117025214175559856),(44,9298217486067921477782),(47,139104396075234),(50,1139532211961094177),(51,1135044010999431201),(55,4612181464419546939424),(58,707149264204210315),(59,9298199446930534064152),(61,6493974576208073072775),(65,129202817728536),(67,139104395092023),(68,1630431714076123171),(69,14026924169),(71,12214255649),(72,6899802943629921697926),(73,76171182126824896995754048),(75,1139543212648046780),(77,846853145309220565352855535686),(79,15503728755),(80,1581239),(81,4868228962204416073306387522240544),(84,131951596789849),(85,5050854837628040146489009100734579),(86,911199133143534068419785785398),(89,1139547611097399374),(91,15503540359),(92,8275495495325027470238759445069849),(93,1393946315766297906566141369546807754052837402),(94,1139537162514776127),(96,75263491412736369298186390),(97,115456573587507),(99,100949475320866992872972302),(101,3357667744022092029963),(107,1393953123574362071896198849071035831412047930),(110,837770146273615987),(111,842266599142613106),(115,704545),(116,5030513006901506387877722153680928),(117,277330306792439746886575341625),(120,614088986073710089791756288014),(121,8523233533297047322648),(122,127008760971398),(123,100954604150756171666276366),(124,56825417187140972429074572),(125,344407132231070574171977279670976705421336),(126,4058765635257266323498),(128,7859263322892843270280),(130,105563586494497),(132,1139547611298463896),(134,500915584819742854808022724324585392898082),(135,72542412050299484539174970),(136,93696215411453014768295958),(140,14315123812294747291714),(144,8671010148424208146546),(145,4612181473766201106491),(148,8671010148422463479922),(149,9334759629665683824691),(150,977381185167450166),(151,138548666163224),(152,1080963972033134646),(153,16980516919),(154,9335174024612338540658),(155,127008157278374),(156,12618117929805699014681),(157,226505570058320),(158,6530642833790481170488),(160,12323560080301177667598),(161,189339001193845074710522122357631451163650617736822822),(162,66497783073832329328820339),(163,990879889489084564),(165,76473745654668519064076403),(166,1121496924475826326),(168,886440332763443118275648077862),(176,7140235157680448366439184820985926),(179,1532043),(182,1121528811051483319),(192,7449821263),(193,859165147976959396931688915023),(194,12953297041),(197,837755302262030369),(198,203417369329699),(200,23112771409781576932134951636812752494562787156024),(201,1819509228529057826),(203,16912957503),(206,1324087979945549830),(207,1324114368224616454),(211,8634098644228005576842),(213,3984978655114472964138),(215,59822521210098784988871188381136650310),(216,528181378281776867204016186344669364633632),(218,127005942538393),(221,12885426239),(222,136905372786914),(226,132504104665241),(230,8523165968858887536755),(231,129205234262155),(234,9150670534185221095576),(239,579425455900348409367077830706),(242,5111781273140382489432462289461273),(243,1585317102519705677),(244,1925346),(247,96768433111055),(253,11806208971389213605905),(254,3772812945736916388442510217912342),(255,1139543212647907389),(257,100616522317962),(264,12953460817),(269,131957100691567),(270,936836693960564878),(273,1338782651207984607975840436797446),(274,1040417835854209139),(275,14352080331592878678034),(276,139104932872306),(277,102816619585650),(278,100617327632498),(279,28723494974),(281,102266796662899),(282,1139547061005811827),(283,562059537810575832415046393894),(288,103370241644737436779225110),(289,16980541627),(293,4058693567767019765789),(295,5131994359915222903467264696385561),(301,1121499123901980838),(304,9335169526511208890573),(310,1040434330542162090),(312,1053928084376207393),(314,129208119910464),(316,33853797224871843798065186),(317,111229772150296315935154256),(318,101167351873674),(319,720662262109552779),(322,15503646784),(323,103371643597288691664085014),(324,106392335040046446148182074),(325,15503999142),(326,15503999159),(336,4169432579005372416048),(338,1414163272303001642),(339,55011880694578964448329760),(340,1414163272302936090),(341,1414162721943142426),(342,132506654802103),(344,2880386923175431233051237208563738),(346,3948013103325702045758),(347,100066296062006),(355,7708108006276379231926934898696224),(356,132506721935536),(358,1139531664554434669),(360,6369444191567960533318928238567474),(361,128658364096627),(362,58035154640940006470066199),(365,130872713745144500380434487),(368,1135012668878069793),(370,136355214319730),(371,129205234262192),(372,12885418039),(373,134155587002482),(374,8560154041395446489175),(375,1058456975657320563),(380,11806208975238779568176),(381,11806208975238779568160),(382,16980123835),(383,11806208975238511067168),(384,309519770534250554876477759567),(385,76171181910632320853327930),(386,707149263667282054),(387,1360017),(398,156547503123609431374476603121202731696160),(399,105563317084184),(400,14794739153262386675778),(402,1099002566376079474),(407,1558314196654506058),(411,109412029908202684592807978),(412,4868228962203051000725886990549017),(413,8855256894083166822423),(414,105565398097984),(416,108203104102101054196080678),(418,31133086873890274567962641),(422,1585333595194130464),(423,131956629979247),(424,837757502091370631),(426,56827864078654652958087927650840961079),(429,136903225057464),(430,16174629030),(431,132504104468637),(433,55616491349509745386061958),(434,475425195892077695659393089568),(438,12282085511),(442,16617195862012337906097615702759587863),(443,15705284811),(446,193521630494749),(447,12322920488329584156742),(448,15503310983),(449,1032476753476912633217871732791),(451,819743103648997521),(452,9187564043223495475352),(453,27808503953935104232103961),(454,126034501605920164077453324),(455,14027415690),(456,14832722058),(457,129207784259722),(459,1121528813870227632),(460,129207449002171),(469,623996737665277793736596062240),(474,6899884016120601165958),(476,12953296929),(481,1040434330072170638),(482,139104395952315),(484,132505379938449),(485,138550948839487),(487,1558361479949549659),(492,1121528813870129312),(497,139104932823154),(499,14228807795),(501,5131994359915222907970864323952672),(502,4665206776114060220146751226658822),(504,1062978720179241074),(505,1581213),(506,124258908258418),(508,24831221861),(511,124257364795506),(520,23019241534),(522,1932092624492707862),(531,32342566113845914806902846),(533,8356949506672030891834229574074393),(536,1139547607540310130),(537,134154512908402),(538,136903761952921),(540,15772434602),(541,16644776088),(542,62476231120297846563851675032787419202),(545,1932160244524965910),(555,129205166907546),(557,34759975013199154105229334),(559,129208119943329),(561,15772434619),(562,2515266406971510306941989988876316),(569,1139547609016713330),(570,193520221225040),(571,129208120270962),(572,193520221224992),(573,193520221159456),(574,193519952724000),(575,105565330817087),(579,194621209362531),(580,194621209395299),(583,15436898419),(584,15705333875),(587,1540297598853333062),(590,5111474264009975627830185374777369),(592,14352066846631714414598),(595,139104597278907),(600,1589821252104241226),(601,3394610785512663367712),(610,134705409581170),(611,977396031527518352),(614,139104933027954),(615,1693419988130136120),(616,1693419987324829752),(617,1693419988130267192),(623,76169410680890284292161568),(624,1117024664487215270),(627,13577312605488510795824),(631,9150404801458388541468),(632,13577312605488510992464),(633,1711436585663037532),(634,139102986395826),(636,1711436585126035516),(638,1711436585663037500),(643,1711436585662906428),(644,136905641074802),(645,13577312605488242360368),(646,7383693401798483623816631249633354),(649,13872496542212319518776),(651,129206375235754),(654,1121528812595183792),(655,16980222109),(664,8376924879037196996799359030321174),(665,36574175403855696391241760),(666,105563586011200),(667,132498466873425),(668,13023964301730452537376),(669,3247018814125625311254),(670,138555109081181),(671,508955141706596384),(672,9298280537014675341427),(673,264950301641537241042660229199),(674,495446542451720224),(675,33248707026690681051070496),(676,9150449852305653284927),(677,4058562950183015301142),(678,4058693559520279740445),(683,842273746773524594),(684,138551351492671),(685,36574064718886004769308697),(687,3394597274163891191830),(690,3394610785512663023642),(692,76171477279255118197964914),(694,136905372786877),(695,9187564043225643262066),(696,27716862014),(697,4464634543873532084280),(698,113648325319781065383968884),(699,28991930430),(705,28186624062),(706,1540278906014588953),(708,27918188606),(709,13724936103172250681428),(710,28455059518),(711,13724936101522781667380),(713,3948017612972844769342),(714,101167351881842),(715,1139527816330846322),(717,16106790929),(718,931043344219167655751412547668),(719,495428397959561242),(722,22482370622),(724,517249969341432039186687935647780430217282),(725,206716307021912),(727,134155586928754),(729,579425458482892567591250247694),(731,3800425639937143431200),(738,34760417753075723381891134),(739,124259378307186),(740,1058472920589443186),(741,11806208973589042167833),(749,1139544861982654621),(751,495444342891593760),(753,842273196212314227),(754,4685796227187585439156907138277398),(755,4612208498113751253054),(756,4243233078742872473638),(757,720659512994939014),(758,12953452701),(759,4280162599537480450110),(760,16175161483),(761,1139547610090455154),(762,792351447360743394244156686368),(763,9297807598024261525520),(764,14351864145614343323654),(765,13651153631026661179442),(766,1135043460707270770),(767,495446541914849312),(768,846779546565165170),(769,1139547610761625714),(770,13872496542762007986201),(772,4612208496464550920254),(773,12214329398),(775,3547451),(776,1058472918978617407),(777,3186959),(778,1098993770350174322),(779,1139547610493157490),(781,13356212883732445225039),(783,3449113),(784,3547417),(785,8338874179505261527154),(789,3547421),(790,639039),(791,132506587717814),(792,15772238001),(793,3187043),(794,10537361542),(795,3186983),(796,3610578428918263237625680748838938),(797,3350823),(798,136902150979737),(800,1058449279075934322),(801,4058639521273291980814),(802,138554908549235),(803,111829881547431942942285874),(804,100953940049936424962220046),(805,2892087),(807,1925265),(809,3547447),(810,465522895143708307142464802077541291606022),(812,3416379),(815,4058576464280767823904),(816,1139547609687883890),(817,3350845),(818,1139547609419415666),(825,3547457),(826,14647165200672710262850),(827,1032495794575179479632694444058),(828,1585317101915709472),(829,14942313105852063088706),(830,56219515188052594310389774),(831,12618437700773613142038),(832,15052993570294320398402),(833,4612181464420083810336),(834,9335174029561080512725),(835,14228807859),(837,921139219441970303187357958226),(838,6899911046513921441906),(840,9298181398442399359055),(842,34760011924706101771370518),(843,3514703),(844,3187027),(845,1058472917434712178),(846,842274297670189194),(847,391856603189739542),(849,3514711),(851,136905372631185),(852,34760676011998004210286618),(853,100063276326966),(854,3416411),(856,106394770402078996147396640),(857,3514715),(859,139101174431901),(864,846779546498056307),(866,11806208973589243494429),(868,8634112156672665083962),(870,3357703783266283421725),(871,102815746990234),(872,287236849531992826346637615142),(873,139104395731059),(874,3481959),(875,12987642871347265273888),(876,9335174029561080250482),(879,4464607518977232977976),(880,3416427),(881,34759975017706602023329814),(882,124255217016946),(885,96720965417101576290893856),(886,1139547610694262898),(888,4685796227187585439156907070922774),(889,4169360520860974448654),(890,4058698077415101939738),(892,1860111448459337810),(893,284758551601733291994249576486),(894,3449203),(896,4612199489264155058205),(900,842273747041992818),(901,36574286183411974834413593),(903,4058576464280499388448),(904,12617998490),(906,1139547610090733682),(909,9335174019113974956146),(912,12416393279),(913,1139547610090717298),(914,1139547610493419634),(915,127004734267507),(916,12550856843),(917,4464607512380096249918),(918,4243246565351491977242),(919,4464607509630847270944),(920,460559638038449812276249026592),(921,3800425643785434152982),(922,846779546565034098),(923,139103993028785),(925,1585333595462623264),(926,15827801854637481967630),(932,13651644583309428244530),(938,6899902032168378056819),(954,4280162599536406544434),(963,1139513522277138547),(969,1121520566325100658),(983,129208119541874),(988,5756032729822767071264),(994,1139547610694631538),(1000,83570467741777),(1006,4058576464280767889440),(1017,4280162599536138108978),(1027,1058472920589369458),(1036,4058680056418180210705),(1044,100616455217266),(1051,1058472917166243954),(1057,138550679429174),(1062,138554169442367),(1066,25569378366),(1069,136904903041135),(1072,33247858395388050483183641),(1075,102816619520151),(1076,1504264403250921542),(1077,12323542065895017365574),(1078,16108011631),(1079,1585333595462557769),(1080,12550717579),(1081,14832836817),(1082,128655343607866),(1084,3449209),(1086,139104395730999),(1087,132502963200105),(1089,12953321617),(1090,129207784317098),(1091,127005942538418),(1093,76473191986600939514191926),(1095,34760676084064395414978602),(1096,136345482371159),(1098,36574249204354885276139549),(1099,1080990364070625361),(1102,1080992565644091446),(1103,995355996694495264),(1104,614090803520930393326292025372),(1105,1116998272918601785),(1106,9150670557824788332711),(1107,129205166981262),(1108,101167351931015),(1109,131951865233501),(1110,10201079841),(1111,56220806491675595687542816),(1112,34156213084169693171335200),(1114,4868357717033895765368415124447264),(1115,130304745889946),(1116,8855274873293948534816),(1117,22951780374),(1118,100954161428919291143045174),(1119,87971266215951),(1120,8539466439743022005193428015923222),(1122,1044903840342433882),(1123,344402311548263275997368441055444105166870),(1125,16980541611),(1126,284759457890287650490668245021),(1127,1121528814205984944),(1128,34760676007492755315474454),(1129,139100771762291),(1131,37783396492987540009615392),(1132,3288653839),(1134,1974507),(1135,309520072027714082450652397600),(1136,3514721),(1137,2892097),(1138,1134992873239355453),(1139,3481935),(1140,3449143),(1141,684626314170916880),(1142,3383643),(1143,2892123),(1146,8670992131822111735862),(1147,3357667745123415752733),(1148,131951596609617),(1149,139102986444960),(1150,127005875372202),(1151,3383607),(1152,129208119943282),(1153,11843088949288446083094),(1154,3449175),(1155,3383639),(1157,128653330341981),(1159,12953551008),(1160,16980123808),(1161,102816619479187),(1162,127005875388566),(1163,136351656386614),(1164,2892119),(1165,3416445),(1166,15435948118),(1167,614090803521092542702476001312),(1168,14315123807345938333762),(1169,11812429963),(1170,842261101517365390),(1171,105560700477504),(1172,131954281144384),(1173,846779546699489414),(1175,1116998270368808993),(1176,864793393505976353),(1177,3357703773920434716701),(1178,102814740201606),(1179,12550627462),(1180,16175161570),(1181,864788442750910480),(1182,74959156695701799347666976),(1186,3383631),(1187,4464634533977860276256),(1188,12953321614),(1189,1544785255830536266),(1191,9298280537558256320614),(1194,12765664862997775466522),(1196,13577312602188029632529),(1197,139104395731104),(1199,127005875323022),(1201,1135009371148263485),(1204,1117025214578606256),(1207,102816686727315),(1208,132505715417264),(1209,3481969),(1210,16980541660),(1211,15772238013),(1212,3383667),(1213,3039553),(1214,86321931640974),(1215,309520072064607570598071566368),(1217,1630431715351429187),(1220,17115838850115866865010357157721423882),(1222,129208052793520),(1223,3416435),(1224,3088755),(1225,3732384315048053245169140466040967),(1227,1360014),(1228,1116998272919207993),(1233,1135035757279961163),(1237,129205167063182),(1240,3481963),(1241,16175136910),(1242,1548430),(1244,1974411),(1248,127005405356167),(1250,7261729108613627952497468728164422),(1252,14020088508102268911676),(1253,1139543212647907409),(1254,139100771664029),(1255,3449191),(1256,7084252354570109820987),(1257,121510599155912),(1260,121510196502728),(1264,15771943051),(1265,9150665990447110275104),(1267,9335169500118231785624),(1268,139100771729565),(1272,1139543212648243404),(1273,16107036779),(1275,14564253830),(1276,1585329197147226129),(1278,103366643826845),(1280,37783396492997435614281784),(1283,37783396470468992050004030),(1284,4612181464419681255486),(1285,2028466290842674116885172300431366),(1286,96718677547956825762299933),(1287,1860034480363200537),(1290,1121528813870252208),(1292,2028466291749516060052333485178886),(1293,132502963167313),(1294,2028461339989100619057313886584838),(1295,11437499272096421175318),(1296,127005069992082),(1298,103367400792108542871592982),(1299,1558314196654440474),(1301,693638465322098830),(1303,1585333594590093344),(1309,1085464276884332678),(1310,128102769434758),(1311,16107307089),(1313,3210093795282921119769),(1317,4058698075764693647385),(1318,1121530462130856089),(1319,16617114724944771795730637837180223498),(1324,2515308503280075497729613917339700),(1326,27808540869951695685419030),(1327,132505111232654),(1329,1121530463808970968),(1330,864774697312247872),(1331,129758144053323),(1335,129758144512204),(1338,76171476905389819678933024),(1339,12322934004626561294410),(1340,1121528814205984976),(1343,12282159242),(1344,9664413777),(1345,262474119589653374185372729350),(1348,13873068541700488462426),(1350,4888645085047202400040100240490528),(1351,1558295504352665629),(1353,138548129792081),(1354,83570467921944),(1357,4612208496463409823804),(1358,12617998483),(1365,1540278906819895321),(1367,139104865886438),(1374,132504104689824),(1375,16106864721),(1376,1139547609688015048),(1379,136903694680181),(1384,454635521119782121529873874434648889769998),(1385,508957341333971006),(1386,130874890785207120258596896),(1387,139103053611165),(1388,9187577558970179969174),(1390,8892380109250009637006),(1391,11806208975238779568153),(1393,14905419600110645731362),(1395,132506990485680),(1396,1085495067505336465),(1397,846851936235817990384456908807),(1400,67963555881682433734205539306254295058),(1401,4612208486567603830816),(1402,4464526432741718720537),(1406,1751929944545746950),(1409,12618036865563303231567),(1410,1121530462466408600),(1411,129205234262170),(1413,1035927981665697926),(1414,132506923581627),(1415,13282196222757367775281),(1417,12550545550),(1418,136352328261695),(1420,1139544862318362829),(1423,136905572950073),(1424,1116992773347090489),(1427,11806479192865622130720),(1428,1121502421899804825),(1430,139103993299146),(1431,1585335794418778144),(1432,11806479192865622065184),(1433,4169432585602442068000),(1434,1585329197147611168),(1440,139104395952285),(1441,139103993299101),(1443,87970459901975),(1444,136128068501605072126751667837006543773702),(1445,103367400792108542938767439),(1448,616566985867709920896671506464),(1454,139104932995265),(1455,138548129538064),(1456,132506923434129),(1458,9187582063123052830896),(1460,14832705692),(1464,117570471157442691406618630),(1465,106394327428013047157358624),(1466,85771571306524),(1467,132505111371936),(1468,100617260572735),(1471,136904768684089),(1475,9335137998011658223760),(1476,12618090910408166268950),(1477,12618090910408166268998),(1478,15436890223),(1481,139104597016753),(1487,31133086873890826404233238),(1488,136903694680169),(1491,1932092074401251350),(1492,128655075172406),(1494,1121528813870317752),(1495,34155954829757058545614870),(1496,132503702003847),(1497,1139543212648169617),(1499,100954161428869262558674958),(1500,129205167079563),(1501,129207784398986),(1503,940931148534558564588705980448),(1505,2535548816574497813508442351271970),(1506,1135033558256771143),(1508,132502560841870),(1509,16174629006),(1510,1035927981263011974),(1514,132502292406414),(1515,106115221553297),(1517,103366643761299),(1521,126456320352314),(1523,136355617013990),(1525,72542633429224076134252606),(1526,126456722677824),(1529,127005942538390),(1531,105563317551137),(1534,111829918476942290041921591),(1535,129204025663563),(1537,11437499272096421175334),(1538,4464607512378418135065),(1540,12617998512),(1541,1878064273109434418),(1543,5903665253401217843338),(1544,10268893322),(1547,72541304957388949941387292),(1553,16912195662),(1554,132506923581610),(1556,102816686727318),(1558,102266795933759),(1561,11811479567),(1563,85772108693537),(1564,1196175),(1565,136354877866095),(1567,100617260572807),(1570,15772434634),(1571,284753715308100463677694885914),(1575,1080990361923018823),(1576,7084369463005371957271),(1577,4464607510180603084832),(1579,16174596242),(1580,1360018),(1583,846820506821127387566534443087),(1584,16980467938),(1587,12550815898),(1588,1053947876122378273),(1590,96767761891467),(1591,105560029061184),(1592,12550619278),(1594,105565600006207),(1596,85769356927004),(1598,102265051127866),(1599,132506721845414),(1601,126456052449450),(1604,100949364703452945466384398),(1605,131954280898624),(1608,837758051913515024),(1609,14295900304),(1610,16912711773),(1611,136349106503761),(1615,1941670),(1616,132506923385002),(1617,2028466291749516073564784185065478),(1619,12550717582),(1620,74960964809927532383223956),(1624,34155954829757059821068320),(1625,272373408220917990300324544582),(1626,1053928082161393692),(1628,11812552719),(1631,12765628834750780792858),(1632,108202919603130170765598758),(1633,1117024664487215239),(1634,720660613043462279),(1635,139104060145757),(1636,14832722063),(1645,10201538649),(1646,16644243545),(1647,105563317542976),(1648,864776895597092923),(1649,127555698098265),(1650,864774697379110967),(1651,10201276494),(1652,1053925882802675799),(1653,702628066148712473),(1654,16980123832),(1659,106113677271068),(1660,16175161486),(1663,4464607497534541529120),(1666,15772033099),(1669,102816686727306),(1670,16174629009),(1671,12322888959833724805134),(1672,105563585888289),(1673,15906693303),(1674,14942425704639981224002),(1676,111829881506892948957519927),(1678,3320792277422692532264),(1679,136905372786896),(1680,837770698042949747),(1681,72539681625894416395173928),(1686,1121528813869990059),(1688,8707709976289287053457),(1689,132506721951920),(1691,138554169442397),(1692,12953297049),(1695,139102986404017),(1699,15705358447),(1705,9335174031757284933784),(1706,1080969473886650401),(1711,12953550993),(1713,16980123793),(1714,1135043455740772441),(1716,1035911484024758359),(1717,138548666663001),(1718,85767141728281),(1721,1085473625686122641),(1725,131951596798041),(1726,128653061865561),(1727,102264782659642),(1728,85772108242972),(1729,132506721984672),(1730,837753103238774817),(1732,12953542801),(1733,1134992876326314011),(1736,103371643597287042329468950),(1737,1035913683047768091),(1738,842273747645841542),(1739,136351924822074),(1740,1135035764393869423),(1741,138553901154415),(1742,138546787590233),(1744,128658296397914),(1745,126452226637917),(1746,12953551032),(1748,12550643857),(1750,136355548889177),(1751,136347495669789),(1753,108205022586004367595077735),(1756,864793393237540897),(1759,12765664863547799822362),(1760,1040434329468190862),(1761,105563317993505),(1764,105563586428961),(1765,102816283836555),(1769,9150454355355390705816),(1770,126456522260656),(1772,12766281934764289785882),(1773,131957099716687),(1774,105562780581921),(1775,105562780680225),(1776,1053921484755968033),(1778,128655746261056),(1779,15704383578),(1780,126456723005504),(1781,15435948122),(1782,132506923311291),(1783,16108044399),(1784,105563585986593),(1786,1080949679992610849),(1792,136355146301551),(1793,138554169589871),(1797,96722736381093846073147424),(1799,127005874397233),(1802,1121528814138876080),(1803,596747853951963501626255376520),(1807,1581243),(1809,16174776507),(1812,9187523502581048852632),(1813,136905372786875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076587 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc66486310921 0x11340a1819503ee 0x7742ea85d90b6a 0xa3c0c881d103f2) (w 0x1fc20a1c2bd04d2 0x1e743d987e9009a 0x1bf433483f905f2 0x13600b85830ae2)) (q (w 0x1f0c17c897b17f9 0x13429287f1106a 0x17542ec8579089a 0x27c0fc81dd03b2) (w 0x65411b404d802e 0x20d43e1802b18c2 0xb420c8c5251bde 0x23c3ee4237843e))) (q (q (w 0x23a432c82370f66 0x1340c885830b12 0x84134809f0286 0x52a026c28f002e) (w 0x3ec02682090ada 0x13603b80f3013e 0xa5468981d90469 0x68c01540fb813e)) (q (w 0x52e04f82950287 0x13603b804d01f6 0x25e417d829f0acd 0x1b1c35d84eb0ce6) (w 0x1cec2b2831d0966 0x10841ed80170a8a 0x37741128d1081f7 0x9a424d844d01f6)))) (q (q (q (w 0x1f943fc87a1101e 0x5d40a24191813e 0x1e140ed80db122a 0x52c0fc8933052a) (w 0x8440d84210322 0x51604f87e5101e 0x19ac5a1844d0705 0x80438782ff1bde)) (q (w 0x5c1128ddd0e8e 0x21c40b809f0fca 0xd9422a80468297 0x1edc0a58d110f0a) (w 0x1f943b38145051e 0x1dc2e0804d101e 0x27c01080f3002e 0x347c6f7404784d2))) (q (q (w 0xec440d82b912ee 0x11ec39d810b06ce 0x15c44708447088a 0x1bac334867111da) (w 0x3444611862d037e 0x1f9440782d705b2 0xae40ac895e809b 0x27c0df804d0d82)) (q (w 0x136406880f07b6 0x257a03bc04704d2 0x1b02079c9150566 0x5160df81f303b2) (w 0x3ce0ab815901e6 0x52e51f8def0bfd 0x23843348e0b16e5 0x4b4128865111fe))))) (q (q (q (q (w 0xde419385410836 0x52c5dd82ef095e 0xac7158dc9032a 0x32540a281d900fa) (w 0xae4390826905b2 0x27c14a82bb0432 0xae416b80f30bc6 0x76447e412d81e6)) (q (w 0x3cc15c812d028b 0xe3c65040f3837e 0x15b424881cf038e 0x331a096cd1f037a) (w 0x1de42ff8d13057a 0xa6c24d80d70fba 0xeec292876d0eca 0xb6439b82e68297))) (q (q (w 0x52c09782d30323 0xa4c14c812d0ee6 0xc7c3b1876b0ed2 0x9a4023807701e6) (w 0x2a7413e4047813e 0x1de174875f02ce 0x1d6c26c851f1581 0x1de466e8ce3089a)) (q (w 0x35c29f85ff0496 0x1db43b2829b0936 0x1dcc1dd85250ed2 0x4bc16c807681af) (w 0x1de464a88d680ef 0x388c15e82d905ae 0x35c0968cdd0eee 0x1d8c18f804700ee)))) (q (q (q (w 0x1de3b58767013e 0x35e22983010d05 0x1e1c2ac853f10be 0x15404f81bf025a) (w 0x4b441a80f3836a 0x3cc23f853e8297 0x3ce0da809f0296 0xf60bd83870079)) (q (w 0x20d43a582010541 0x1fda0a5c47f0fd2 0x80410c853513d2 0x1bc15085ff0eea) (w 0x234c2ac41cf8a4a 0x72c37c843883b7 0x1bc23d8def0d76 0x15e4469894f08a6))) (q (q (w 0x113410c84f4844b 0x73c2ff877516be 0xf6c2bc82250a4a 0x15425e8a3f0296) (w 0x16f42df803d03b6 0x27c24d80f30836 0x1b02079c12d036a 0x237c6f782bd0396)) (q (w 0x20720e7c57900de 0x166c31681cf11a6 0x308a0e7c8170402 0x27cc1cc831d094e) (w 0x106c21a85df1bde 0x18b42cd81cf0b7a 0x73e3fc87a1101e 0x73c3a3807d1625)))))) (q (q (q (q (q (w 0x126c09680f30fca 0x3ce0da8055013e 0x13604f88a30099 0x315a096c1270bc5) (w 0x3fa0e7c00d034a 0x56c6338755014e 0x2f2c51d815902aa 0x73c0df82091a1a)) (q (w 0x229c24841db836a 0x8960408cc3034a 0x31c41bc81551951 0x2f6c15d80a712ee) (w 0x72c008812501aa 0x28fc019872e846b 0x15403e8155003e 0x37bc008812518e2))) (q (q (w 0x3cc0ed8225046a 0x24200fc1b5025a 0x2f6a048c15f025a 0x7b461c8dc905ae) (w 0x27c0d2809100fa 0x7c0da84910516 0x56422b8dc88123 0x7c04f88a700fa)) (q (w 0xb64322401f8122 0x8d45ed85bb0b7e 0x7c25781a50022 0x4b404881cb1776) (w 0x7e0238077036a 0x2460d281ed0609 0xf6c3548183088d 0x34c0688a8281e7)))) (q (q (q (w 0x1a8c37e84191a32 0x197432d83730746 0xf6c39682ab188e 0x12f40a54183843e) (w 0x20e420d85bf175a 0xef46ef872f0bbe 0x60440741db8e96 0x95c5a3872c844b)) (q (w 0x2f5468681950372 0x160c474807d043e 0x106c01e8838846b 0x8de407853f0e5e) (w 0x287c0ca82f506a9 0x42c51580c504ae 0x20d455f82370562 0x160c4748905046a))) (q (q (w 0x31d40bd807d044a 0x87c04f87e90042 0x6d43dd801f0fa6 0x76a11bc0e3008e) (w 0x31d440782370302 0x8404f8047036a 0x1e120edc0e3003e 0x8de3f287cf0a9a)) (q (w 0x1eca128c5290305 0xaac154821f0582 0x44c54786b50c1e 0x1e3c46e87908517) (w 0xa763c285290a4a 0xa7414581c310e9 0xa860dc802107b6 0xaae22a828b0511))))) (q (q (q (q (w 0x1df43ca8ac717f9 0x106c21082ab0efe 0x1ee411b86fd0d76 0x6e415085830ae2) (w 0x27c02381b518ea 0x7c01081db07b6 0x8de0ba815f01c6 0x9bc0868bad1155)) (q (w 0x1bbc20d841f04d6 0x33fc38785ff127a 0x43624d85710f72 0x1dec3be8b75053a) (w 0x7e40108c750f02 0x37bc25784388557 0x1f3a157cbad0b7e 0x108436684b30746))) (q (q (w 0xace22a83db112a 0x22e215fcc9701d1 0xabc20d86cd1796 0xf6c63a82b3057e) (w 0x1aec14487ce8567 0x11541598571119a 0x11c0da8c750556 0x38c00f8021013e)) (q (w 0x7dc0ba815f03b6 0x8de0aa823703e6 0x15dc5c4841b055d 0x95c32886530d46) (w 0x4740ae8289818a 0x25f40ca81a50022 0x11c0da8c7503ee 0x38c00f8021013e)))) (q (q (q (w 0xf9a168c23703b6 0x35405f80b50182 0x5740ca8288816b 0x31d405a8c3903ee) (w 0x8cc11b81db0042 0x38c023801f036a 0x56416840b5813e 0xacc46640b5816a)) (q (w 0x840fb82ab08aa 0x7c02381b518ea 0x27c6e481db01c6 0x1624547829c8183) (w 0x346437f898f0d66 0x3040f580f50902 0x11c0da8c7506a2 0x840ed83db013e))) (q (q (w 0x30611b80e3003e 0x40c07f8137007d 0x56c0f58c39017e 0x221470041378102) (w 0x2e2468c84210902 0x194c351898f0aee 0x31412b86510c9a 0x6540d2863502ba)) (q (w 0x30405a813703ee 0x11c0da8c75043e 0x7c01081db013e 0xd3205ac23701c6) (w 0x1f1c48b8b891232 0x1bbc05640c1811e 0x30415785bf0ae2 0x69431a815d018a))))))) (q (q (q (q (q (q (w 0x27c63a813703ee 0x8dc0ed801f0042 0x1cfc3db83bd0062 0x2b60718047036a) (w 0xef405688f70ef9 0x2d43db87b30e7e 0x38c02381b5013e 0x1f6a056c1f903b6)) (q (w 0x31d408685250412 0xef43d8879b03f2 0x1f2c3a081730f9e 0x106c1578d96816b) (w 0xef401085ff0d2a 0x1f2c3a081730f9e 0x1f841718d3e8183 0x314060844d08a6))) (q (q (w 0x694008811d02ba 0x2d409b81f712fa 0x6d463a8021015a 0x38c00f809f008e) (w 0x42056c23703b6 0x23bc23d40b5839a 0x2b60e880ac8183 0x35406c8a210169)) (q (w 0x41c0118a3c816b 0xf42df8237015a 0x8e0718047036a 0x2fc6e48421057d) (w 0x2b40818c6d0022 0xf6c023809f046e 0x38c00f802103b6 0x41a086c0b50046)))) (q (q (q (w 0x7d4056817b0076 0x38c0238081034a 0x372415087b8826f 0x31b400880bf039b) (w 0x8dc056810d0206 0x27c02381b518ea 0x4dc0ed80e3003e 0x294008410d816a)) (q (w 0x1f4515810300b6 0x11c09b810d02f6 0x942086c0b501c6 0xa2c18887850ef6) (w 0x4de1ed8c470e5a 0x4dc4988c7d0ac9 0x42c02d80110236 0x12e202dc1b907b6))) (q (q (w 0x1f40f680ff147a 0x3fe0ba897d017e 0x22bc45c88dd10e9 0x28aa09bcc751262) (w 0x31d40e641eb80fa 0x106c018805b03d6 0x6d401081db021a 0x27c071801f008e)) (q (w 0x420e6c0b50936 0x2b40e68c6d01fe 0x27dc02d81eb046e 0x7c010809f0936) (w 0xc420d80b503b6 0x38c02381b5021a 0x2d610380ac80b7 0x16c04081a503ea))))) (q (q (q (q (w 0x16c05a81f280b7 0x1fc05f8010816b 0x1f40aa815b06c6 0x1b3460b878481ff) (w 0xe5c194410d98ea 0x4dc0868971086e 0x841ed841b080a 0xc0c210810c839b)) (q (w 0xde425a8491165a 0xc8c5b4835901d2 0x28f451d803f147e 0x37240e68023020e) (w 0x56c056836301fe 0x2d403f807d02aa 0x76c1ed805b016e 0x7c0da802118ea))) (q (q (w 0x7e04f80e3008e 0x4346c084550145 0x8e02a83db18ea 0x7f201fcd7f1171) (w 0x339441a80cf0a4a 0x8c3dd880f0ed6 0x8e63a8055007e 0x33c160890315bd)) (q (w 0x1dac6728789043e 0x116a01fc7bb0fd2 0x1d6c3be8b75019e 0x370c01f83db0d9a) (w 0x1354176403f80aa 0x1cc2023c05519ba 0x1f3c3d88741077a 0x31d40118047007e)))) (q (q (q (w 0xfe02a8dc30936 0x16e5ba86e31501 0x1fa46728ad51bcd 0x16c23e845b0d8e) (w 0x72c5c3405b819e 0x35c29487c90f82 0x370c02d87bb0f6e 0x16c09881870066)) (q (w 0xcc02a8dc30f72 0xfc03b8423030e 0xfe00f809f00aa 0x1c3c25e826919c5) (w 0x15c4377820112b2 0x50c01f405b8a4a 0x5540a983c2807f 0x177a051cc750066))) (q (q (w 0x13545838a3f10b6 0x370c08f8e2905ae 0x50c051803f003e 0x2a5419d403f813e) (w 0x1afc48388c11556 0x11f42ef821f0d76 0x12bc51f810f0262 0xac6e18e2909aa)) (q (w 0x11f2015c05507b6 0x33c1de8a1f0c96 0x1dac67287d30e96 0xfc01587bb101e) (w 0x28c02a801f1b86 0x1d8a015c09f0286 0x23ac2118d7b00b6 0x1546e1804719ce)))))) (q (q (q (q (q (w 0x35c0438778807f 0x14fc3b5875f0ee6 0x7fc17d404780aa 0x2aac3e48c510f82) (w 0x14a41ed80d708b6 0x241c36386731032 0x2b61de847d0d76 0x1eec54480cf0a61)) (q (w 0x21e435d899900aa 0x2b419d40b58d7e 0xef423e80b508b6 0x2b602a853f1332) (w 0x1a5405ac44d118d 0xf6c06b80cf0eb2 0x1d2c3ab873f0e86 0x266402a8047015a))) (q (q (w 0x3ec05a83aa815b 0x206c3e783db019e 0x1f943b387b7009a 0x2b440787a10ff2) (w 0x126c01f802b1332 0x28c02a801f1b86 0x28fa015c09f0286 0x1f4a01fc3b1142a)) (q (w 0x33946f38a1f1c16 0x177c067845b0cfe 0x1b1c329867305d2 0x13623e86bb120e) (w 0xba402680470ecd 0x27c6e180550062 0xac21d803f0836 0x2992015c143003e)))) (q (q (q (w 0xc66e188eb00b6 0x96c0ec80b71255 0x15401081a303a2 0x339c1048d7b0062) (w 0xac00f809f19ba 0x203429f88268063 0x27c018801f1b86 0x11e6e1853e807f)) (q (w 0x19cc5f9826905fd 0x1b1c062833b00b7 0x1dcc3f8847d08b6 0x16c3db40ad906a) (w 0x116c02686c7018a 0x203c3f2876708fa 0x28fc01f80ad008e 0x7e404f801f1b86))) (q (q (w 0xac10480310056 0x16466485d88063 0x257c68981d90c62 0x278453f891503a2) (w 0xae01582d30346 0x117c6e0888b03ed 0x11fc15b815502a6 0xba40158c750ab2)) (q (w 0x28a015c09f0062 0xc6015809f040e 0xaa011c1050045 0x2c4c011403f840e) (w 0x18d40ae402380fa 0x11e2023c07d02ee 0x272c485404d91c2 0x1342bb847d192a))))) (q (q (q (q (w 0x300c328865311c2 0x41466e8999026e 0x16e69681f280b3 0x337402c82a7026d) (w 0x41403e81f5032a 0xfc4e080470046 0x27c00f802b0062 0x8c02d8b130936)) (q (w 0x126c01f89c1008e 0xac03e801f013e 0xfc4e085ea8047 0x7c03e802302a6) (w 0x227c12740238056 0x82018c81b02e2 0x8541c4403f8322 0xac0d18726808f))) (q (q (w 0x9cc17d40238046 0x36141de847c8057 0x16600b87410c5a 0x16e4b189d10fed) (w 0x27e29088551391 0x28e01588e30e75 0x2b613984210a65 0x8ba05ac4b108f5)) (q (w 0x367443240e9974e 0x16c4b187ca81f7 0x8e4151822680b7 0x95412b809d0232) (w 0x1acc329844b088a 0x276117857701fa 0x105a07fc0cf0221 0x1124651839d01a6)))) (q (q (q (w 0x1a8c23883b70dea 0x1fe2083c22f0d66 0x6e40f9806d075e 0xc3c11780fd0d2e) (w 0x1fe2086c3150622 0x5c086810f8a52 0x43601b87cd041a 0x1a5c0dc8cb9075d)) (q (w 0xc44187822f01fa 0xba4088c529062a 0x29e44044137821a 0xec404284ff19fe) (w 0x1b841d783a91306 0xc3c11785890d2e 0xba43f184e30622 0x83c3a28529021a))) (q (q (w 0x2163fc813703f2 0x3852086c2c30055 0x7e40ff4137841a 0xae13982ff0056) (w 0x200c0a1c4771271 0x216011808502a7 0x61e1898311065d 0xc4467c806d0c85)) (q (w 0x20043fc830f0a56 0x14ac3fc4191810a 0x12b461983ae839b 0x160c2c689cf11ce) (w 0x14ac18a8311061e 0xba46f687cc83b7 0xe2a0c8c191002e 0x202c3b2878308c2)))))))) (q (q (q (q (q (q (q (w 0xbf40be81790ff6 0x2af40ed81fd8626 0x76e10680851002 0x76c3e680170221) (w 0x4460c88803041a 0x12941d4853709d9 0x16344e788e71362 0xc54188830f0b06)) (q (w 0x200408882e90a4e 0x1fe40c88803010a 0xc4c1878496810b 0x163447388688223) (w 0xca0c8c311061e 0x1f3412482e903fa 0x14943fc41db802e 0x76c0428805045e))) (q (q (w 0xc3c43487f883b7 0x1a5c04288050622 0x3140a6408583b6 0x108445d87651012) (w 0x1a4c65989050846 0xc4418788690776 0x1fec04287b50626 0x61c22980c083b7)) (q (w 0x347c35383b11b86 0x1c945d6880b051e 0x1ed405084d50ade 0x2d2060c7fd010a) (w 0x1e0a05ac3130622 0x114c22a880b1682 0x5cc05a8187889a 0x2843f183c90e8a)))) (q (q (q (w 0xec43fe80850f6a 0x61e0c387fc816b 0x1aec23a84210ff5 0xc440c3844511da) (w 0x24520fec7fd0626 0x1ed4115826d10ce 0x241408841ff810a 0x54a100c0170b06)) (q (w 0x20243fd82010a52 0x3040ff87cd0ff2 0x15a434385fc8183 0x172428880b514f2) (w 0x2d60608477100e 0x2418a831101f9 0x2d440187fd1016 0x2d440181b9021e))) (q (q (w 0x1ed40d1835c816b 0x7f205ac0b5010a 0x21cc1f188090762 0x153a07ec0b50182) (w 0x43e05a80fd0a36 0x10dc201840112e9 0x3f468f810f09ae 0x2bf205ac0c1016a)) (q (w 0x167426887030502 0x241c36a870d0952 0xc3c21081110d42 0x1f8c18d8005062a) (w 0x30604287b50142 0x3f618983111295 0x106c2118a4d0ec9 0x1952087c0850f6a))))) (q (q (q (q (w 0x1334087818701fa 0xc3c25e80c11012 0x143cf87ff0632 0x20043fe8317000e) (w 0x16ba002c5c1016a 0x13344f8848d0b8e 0x2d40028aaf0e4a 0x5ac36640058ff6)) (q (w 0x9843c187cd021e 0x17541ca8ad705b2 0x2843f183131632 0x1ed43fd80b50ffa) (w 0x1428c8323010a 0x142668aae800b 0x7345044005816a 0x2d440083130622))) (q (q (w 0x1440587fd0012 0x201429281da800b 0x2143da822b000a 0x5c0c840078ff2) (w 0x1fe429280070f9a 0x2002002c005100a 0x1fe4002852b0046 0xc3c2088412800f)) (q (w 0x1622004c7fb0626 0x36c0a682191816 0x108421188090eca 0x1ed418983150012) (w 0x1600287fb010a 0x1d9439080db1851 0x1ed400b87cd0846 0x6fc6864009810a)))) (q (q (q (w 0xeec1de88050e8a 0x5c3e680091966 0x1fec00387f9000a 0x161898311061e) (w 0x152c4688579163d 0x9c3ed40078eea 0x133c2bf82788013 0x33742a2408589a2)) (q (w 0x30666e8a4a816b 0x3f622688ad0169 0x2d466e81e501cd 0x3f43fa80a10f8e) (w 0x17ea05ac44d0eee 0xf6c4688a01049a 0x3f60f2876b0ef2 0x3040728a010fed))) (q (q (w 0x23c050831f0482 0x1a8c4c780b501fa 0x8bc2c4806501ce 0x2d62268cdd0a8a) (w 0x2040ac80df0021 0x1c52060c9ab0396 0x2ee424640e58b8e 0x16541ff822b0d1a)) (q (w 0x11442278a5881fb 0xd24123810f800a 0x11e423e84d101da 0x38c4238d650aea) (w 0x58c36241118b46 0x177c22a8abe82a7 0x4343ed41638a8a 0x217c3f887c310ba)))))) (q (q (q (q (q (w 0x61e0b188a0821b 0x20d401185c51095 0x5c0044191902e 0x5c43e87b08013) (w 0xca0e5c1970142 0x2840e58035806a 0x57c1df87308397 0x33b448887410e42)) (q (w 0x15431682df1abe 0x5c3d881cb0fb6 0x33b20e6c2fd0142 0x2841e541db8e42) (w 0x9ec25a41fd839a 0xcac3088491109a 0x2e7c2af88310dee 0x116c19c804d093a))) (q (q (w 0x4bc64a80cf0846 0x5f40bc8a3f1086 0x7f4019815f02fe 0x2842f08055039a) (w 0x28401a40338396 0x5fc6bf8058806b 0xf2a026c035002e 0x29ba02cc0a1006a)) (q (w 0x13fc28187d908ee 0x28641bd8063071a 0x1a7c05e83351946 0xd1429d8a5d0196) (w 0x30b463e804b0d7a 0x1dfc02a804d1afe 0x5fc0bc8741147e 0x72c3ed862d02be)))) (q (q (q (w 0xcc3ea879b0f62 0x28402c81db0ec2 0x1644888017006a 0x5c6dc8bae8067) (w 0x145453340358066 0x22d42a3804b8386 0x1f4c6dc83bb1afe 0xccc39085e10a5a)) (q (w 0x18b401980170042 0x1f646bf8542809b 0x5c3e988dd18fa 0x16d42ed80210c5a) (w 0x2b9c2a985510762 0x1343ed82090a36 0x3162026c0170e42 0x1660d180231052))) (q (q (w 0xcc17480170f62 0xd844e9851680c7 0x1994465871b091a 0x13341f182eb0c2e) (w 0x15e45bc8108817b 0x1b2437d86d10432 0xf6c0ca8c610fb2 0x1f4c05e8d21091e)) (q (w 0xba43d880210c5a 0x5c03187d70066 0x5c03187d7009a 0x2f5410788a4809b) (w 0xdc43ed87d90a1e 0x1dfc49880390de6 0x5c17487b10c5a 0x9f201cc03300fa))))) (q (q (q (q (w 0xe408e811b162a 0x1346cb87d30216 0xcc17487b1032e 0x14c0204039802e) (w 0xd43ed8d0d041e 0x31407080db14fe 0x1d0403e803902ba 0x365c3ef81bb0cfa)) (q (w 0x841998197009a 0xcc17480170f62 0x2abc3ed40398c5a 0x31406d803500a7) (w 0x1f5c0cb804d1b2e 0xba400b87b10042 0x13455740358066 0xcc2a440cb832e))) (q (q (w 0x4be0198b1481c3 0x248c49886311169 0x4bc13e811d00ba 0x57406580e1045a) (w 0xccc01c806d006a 0x8431685e10fae 0x65c0268d970fa6 0x5c01982e90f62)) (q (w 0x265c0ad8264806b 0xba400b87b1025e 0x1ec401a81a30066 0x13401982e9002e) (w 0xbc46584035832e 0x17841dd84bf0a16 0x1a844b980330376 0x1f5c029862d1606)))) (q (q (q (w 0x365c01a802307b6 0x1f4c0cb804d0fbe 0x31f201ac0170042 0x11f423c83bd1922) (w 0x18b45a589070d76 0x5c3eb803502be 0x365a01cc0170fa6 0x2ac132404d802e)) (q (w 0x2de414780db00a7 0xe420d804d1afe 0xcc17487b10042 0x7e40f74039802e) (w 0x2459983330de6 0x232c22680211afe 0xf8c25e872118ae 0x18b43928665099a))) (q (q (w 0xba400b87b11052 0x315a026c1970066 0xba400b87b11052 0x232c0fb405d8066) (w 0x17400486f300da 0x841998197099a 0xcc17487b10c5a 0x1f5c01c804d0836)) (q (w 0x13601a815f002e 0x9f44dc86d9032d 0x5c3d880390b2a 0x276202ec03305d2) (w 0x11cc37687c516d2 0x65c2f983e3091a 0xe4026805d04b2 0x5c01982e90f62))))))) (q (q (q (q (q (q (w 0x7cc68288b0809b 0x2abc0e08009116a 0xccc097859504fa 0x846cb87d3032e) (w 0x57c31685e102aa 0x1ec401c87d7006a 0x5c026803305d2 0x8c23b400980c6)) (q (w 0xd66148008802f 0x372c01ccd0b0011 0xd601a825f0012 0x25bc01a812704f9) (w 0x21c401c40358012 0x2201ac009006a 0xe604081a1194e 0x2409381250022))) (q (q (w 0xe44898010809b 0x365202ec0090392 0x17415d80638e52 0x17601c804d0012) (w 0x97412c80390769 0x134004803500ba 0x2601982e90c16 0x32240038b710231)) (q (w 0x20f43d3884f0896 0x239c19a840f0f7e 0x163415a84270d5a 0xdc4294846d0b12) (w 0xf6c20f84210b26 0xe4a003c009000a 0xd600580338386 0xe6011848f1092)))) (q (q (q (w 0x136222846d0751 0xfe4026818d1415 0x34c356898f11ce 0x3a42c4858d01a2) (w 0x107c01c83330a56 0x8c00383db083a 0x1f0201cc00900aa 0x123c0038039006a)) (q (w 0x67201cc0550046 0x130c0c4801d1692 0x122425284ad035e 0x19ec31d86cb0db6) (w 0xdc429583330d02 0x129202ec00506d2 0x13402e84950926 0x3a435689cf11ce))) (q (q (w 0x10842c485830b1a 0x14ac199841d083e 0x17601c80550012 0x7dc51f806d15a1) (w 0x26340e88209040e 0x12b424a81950312 0xccc24d8481094a 0x2c019852b00aa)) (q (w 0xec428e40338936 0x1b46878bb70157 0x188c00681a9132e 0x1e4c19981bf03a2) (w 0x2162065c49b091a 0x81c51f82b500de 0x19c0658c830412 0x126c019848d0e46))))) (q (q (q (q (w 0x239c2c189cf0666 0x2402a852b0b1a 0x21ac10480568067 0xccc24d885706e2) (w 0x6b44c4405780aa 0x94c12b823f022e 0x8640dc82a50b3e 0x118c1fa83931b2e)) (q (w 0x160c47485890cb2 0x1c3a065c009000a 0xebc33c80eb11b2 0x66c505802f10d2) (w 0x32c24084a5095a 0x21143d680570016 0x1aec01987c70fea 0x16342b889cf11ce))) (q (q (w 0xf441ee840d0b06 0x126c199852b00ba 0x15420e841f0842 0xbe00280090072) (w 0x1cc04e81fb033d 0x184c31b8049090e 0xcd420780f10c66 0x112c237846d0232)) (q (w 0x211420f8593009a 0x1624356885706e2 0x15dc339858d11ce 0xce00480050842) (w 0x1b2c68684870c35 0xecc1de867b0eae 0xcc20582b510d6 0x16242c686e111ce)))) (q (q (q (w 0xb9442b8e0106e2 0x1f1c42787f5108a 0x15420e841f0842 0x24002802f0072) (w 0x9a400c82548067 0x35ec024803d1432 0x11b468f8449147e 0xea41d783b10766)) (q (w 0x103420f841b10d2 0x23a42c486ad0816 0x6600480550b06 0xec41dd8d1f10a5) (w 0xf8c26c8ad680af 0x19c3c7805d8e4a 0x10fc02b85ff0496 0x22f2039c00906e2))) (q (q (w 0xec468f88410032 0x22403988690752 0x102c20d85890dc2 0x1f62039c00900aa) (w 0x380c69b82c916a2 0x14a4392820900ce 0x1ca04ec85b1bde 0x1ce004858d11ce)) (q (w 0x1f82065c0090b49 0x46463885f9022a 0x3224423806d0092 0x11b419a810b07c6) (w 0x2824026844b089a 0x1ab420f83710b26 0x38600480050b12 0x3ae22683e31a6d)))))) (q (q (q (q (q (w 0x3ac23d805d00cd 0x38402b824b0f1e 0x15c437086bb0112 0x27403980cb0b12) (w 0x15e00480550836 0x32c1b8801901c1 0x37943f7879d0f66 0xcc02a80570fd6)) (q (w 0x82428e40198072 0xad443483b11096 0x3841e8840b0f26 0x212424680cb06e2) (w 0x15400c87a71a8e 0x2401c8033005e 0x15e23b81e88033 0x225c0b9806f10a1))) (q (q (w 0x81c43686030e9e 0x263446e81d903ba 0xcc00c80570fda 0x660048039005e) (w 0x2eea017c20914bd 0x1f3c40a8033825a 0x1fcc2f7821f0906 0x8c2478813171a)) (q (w 0x2402a87b707b6 0x1f3c08f87108073 0x207415e88e50586 0x15c103898c80bb) (w 0x25fc03380739bba 0x1c9440e8c2300ba 0x16fc2bc82690072 0x27600487e50b72)))) (q (q (q (w 0x2a6c4bf807310b5 0x1f9440e8c2300ba 0x136424640738012 0xc3c286ed15ae) (w 0x205c1a782430f9e 0x1cc1f1813305d6 0x1e8440882690b6a 0x1ce00287b70fca)) (q (w 0x216c0fc80571319 0x1746ee8a9b11be 0x1cc332803d103a 0xf6004809d0fca) (w 0x23744c6886d0279 0x19c3ee40738012 0x1ce00480731a8e 0x135440a809f102d))) (q (q (w 0x308c02e807300ae 0x34c202ec009103a 0x37740fc84ff05c6 0x17fc28584f10f0a) (w 0x1f3c1e089730006 0xd3c12183210b1a 0x113417588170e0a 0xf8c09988cb0b16)) (q (w 0x16f4134805d0b82 0x1e84408803d0af2 0x27425e87b70fca 0xf600280091036) (w 0x232c64181d91725 0x66c50e405d8046 0x1d241a0836f0442 0xd9c0288c45102a))))) (q (q (q (q (w 0x20746118a090d52 0x160c4c789cf00ba 0x20442da8b8d0b12 0x108440d87b70f42) (w 0x123c02a83db097a 0x2400280231026 0x16f42bc803880bb 0x206c04e803d00ba)) (q (w 0x339c210841f083a 0x6602a841b0032 0x17a401cc195132d 0x2afc324883300da) (w 0x14ac247808718c2 0xf6004880f1062 0x15e43048bc309f9 0x66425e85b9118a))) (q (q (w 0x1e9424185e9094a 0x273c2c4891b105e 0x17600480050b06 0x20ec02e80351065) (w 0x14ac2c688e7007a 0x8c24788310666 0x1fa43dd880f00aa 0x2dfc38740358012)) (q (w 0x377c1bc832309ba 0x26340fc82070c62 0x1fa402b800b11ba 0xaf4604403d8012) (w 0x2c9c3ee81f90fa6 0x242bb867305fe 0x141422e84f280bb 0x9ac2de8d1d0af2)))) (q (q (q (w 0x19c02e826904de 0x162448d88331076 0x12bc183405d8012 0xbac55f848d0296) (w 0xf8c2668133097a 0x203c01e805d0e4a 0xd40c087e90f76 0x108420f841d1072)) (q (w 0x106c02a8019101e 0x263410488348033 0xd64188da10a46 0x1e9a01ec6850e29) (w 0x1760c4818f1982 0x26d403083770291 0x1a403f8175023a 0x383c59840618382))) (q (q (w 0x47c3c74069964e 0x289c33b84e50596 0x23b435e84530216 0xf3c30a40738d76) (w 0xb0c2bc88750e6a 0x23b427c84f3057a 0x21e35e891b0d76 0xaf417d8269110d)) (q (w 0x19cc11580730e6a 0xa1445680870d8e 0x21d2039c00908a6 0xa14456807300d2) (w 0x1aec2b886c70ce6 0x12642d440698012 0xf042c485e71236 0x347c6bd85210a02))))))))) (q (q (q (q (q (q (q (q (w 0x336c66e83b1068e 0x1a423c847b1afa 0x142298285115a 0x19cc16340698012) (w 0x1d8c2c485771236 0x35fc6b484230a4e 0x12346be83ff0002 0x2466e841b0142)) (q (w 0xaf4085863880e7 0x35fc115864118ce 0x15dc48d8673058e 0x337420d84530b12) (w 0x42c33b40878012 0x8ac3208c67057a 0x3866b48822813b 0x337a075c52b19cd))) (q (q (w 0x1cc07080eb010e 0x8ba039c4530142 0x242bb40f18012 0x4b6211847c823b) (w 0x13c2d982cd0355 0x1e342fc8049022e 0x282422a811910a2 0x164c226883d0f4e)) (q (w 0x2bac359895507b6 0x2e2c19683710d2e 0x212411786a31062 0x12600280091046) (w 0x264024840f0099 0x1acc4aa869707b6 0x20c44118371045e 0x3222024c0091092)))) (q (q (q (w 0x11b406d8175117e 0x1246c8800701c2 0x255408584550f1a 0x164c34b86a30d66) (w 0xdc441183db045e 0x2442488131062 0x123c0198d46800f 0x2c0ba8c0e8093)) (q (w 0x1dbc08584550f1a 0x1acc5558955088a 0x1efc11780070d46 0x24418882307b6) (w 0x13e69c8018809b 0x2666a388dd10d9 0xfb2097c06d009a 0x34c068841f083a))) (q (q (w 0x1a8c1d280e90826 0x1b43df822f009a 0x24418882307b6 0x1341d3812e809b) (w 0xc0402780e0809b 0xe4c0dc81831b26 0x1efc3d3800b1046 0x114c02487d70a52)) (q (w 0x351c436805f1b36 0x1260028831091e 0x48c6c98d390fd9 0x13dc01984ff0fae) (w 0x2aac504876f06ce 0x114c41183db0d52 0x123c02f88511062 0x2411786a30f7e))))) (q (q (q (q (w 0x3460028a4e809f 0x1fc2069c0091c15 0x2443040e98416 0x8bc34b8ad0825f) (w 0xa44081413d8012 0x3ca081c41b1b5a 0x4a46f740f38012 0x41c09d412990da)) (q (w 0x3cc09481630ae2 0x20d442087ab0206 0x2440b87910216 0x3cc00c8bea81e7) (w 0x22ac0a788270492 0x37d40c340f38012 0x53448a87f11b5a 0x15e407987c30142))) (q (q (w 0x3ce00481290866 0x3cc011886d0d51 0x2c449b811b1156 0x3408580af014a) (w 0x2441380d5106a 0x1a5c50583a8814b 0x313c09e822f00e2 0x8c20f841d10da)) (q (w 0x20d442087ab0322 0x1c60048817104e 0x25f4058c06d0279 0x1eac04a88ab089e) (w 0x205c41388351082 0x35405281eb147e 0x1074058815c81e7 0x3cc2ff847502be)))) (q (q (q (w 0x1eac04a85710d76 0x205c41388351082 0x35405281eb147e 0x68c41440b18012) (w 0x21b43d78dee81e7 0x1d4c51f80710162 0x3c06a80a503d6 0x15c6f7400f812a)) (q (w 0x35ec0c8407190da 0x263204ac009104e 0xdc428640a5840a 0x40e00482fe8163) (w 0x95208dc00904a5 0x242a241298012 0x4f60048a088277 0x28020a4c0091419))) (q (q (w 0x24341414b8012 0x5e6004854a82b7 0x15c20bfc0090ab5 0x242b941818012) (w 0x6260048ad28307 0x16220c6c0090b05 0x242c6418f8012 0x6660048592832f)) (q (w 0x11920cdc0091519 0x1433a419d800a 0x6a6002867a833f 0x1a020d5c0051241) (w 0x142fc41ad800a 0x7260028af08377 0x2bd20e5c0090b89 0x245df41cd8012)))))) (q (q (q (q (q (w 0x77600485de83b7 0x17920f7c0050879 0x242f441f78012 0x7f600485ee83f7) (w 0x34520ffc0090bfd 0x246294201800a 0x89e004865e8443 0x14fa117c0090dbd)) (q (w 0x2429942338012 0xe0028002846f 0x137a11cc00907d5 0x245f5423f8012) (w 0x92600486f08483 0x17d2126c0090d51 0x2439542518012 0x956004870e84a7))) (q (q (w 0x109a12bc0090e65 0x243dc42598012 0x97600489e284b7 0x228212fc0090fb9) (w 0x2438542618012 0x9ae0048a7484cb 0x77a0d8c0090361 0x2405c41df8012)) (q (w 0x2450340b9800a 0x88e002822284db 0x2ea137c0091031 0x93a05dc0050012) (w 0x24125424f8012 0x1600281188497 0x1cba08cc0090569 0x2421542798012)))) (q (q (q (w 0x9f6004893c84f7 0x28a06bc00901ad 0x2405640a38012 0xa0600488d0815b) (w 0x1ba144c0090561 0x2404f406f8012 0xa2e004888e813f 0xc211ac0090469)) (q (w 0x2409840318012 0x79600481e48263 0x41a07fc00901fd 0x2401541078012) (w 0x2d600480b48057 0x58a14ec0091809 0x2408641638012 0x61e0048186821b))) (q (q (w 0xf2004c0090321 0xf6246806701ca 0x5e2072c2190235 0x37ba061c1830186) (w 0x32220c8c86d1202 0x149c14542a18a52 0x15e01180568517 0x374a07bce0301ed)) (q (w 0x12f46d942a38142 0xa9e119881c854b 0x315a065c0cb0281 0x65a0a0c00d0342) (w 0xaae1a081a18daa 0x49400880291355 0x764384822b1772 0x155a014c1c70c82))))) (q (q (q (q (w 0x49c0928157034e 0x8ac1ff8c670052 0x71e00c81dc8053 0x5e4078855d0829) (w 0x99613b80cf04ca 0x1dba153c019054d 0x30da157c74f02de 0xac618f815f06be)) (q (w 0x1dcc10b829717ad 0x1de43b584530312 0x6243b982b1063e 0x85e3bc876b08a6) (w 0x1d4a14bc07d0e8d 0x30dc3a3852506be 0x5bc071815f1b86 0x379467c8d548563))) (q (q (w 0x149403e817101c6 0xd7c0e18dda8567 0x1f40af81f30566 0x83c07442b38562) (w 0x1e3c09b82a281d3 0xacc3c887810f1a 0x14a4295852501d2 0x5c40b280e302be)) (q (w 0x4fc6b942a38562 0xb4436808d02ba 0x82c03e81a5004a 0x35b43f2807d0bd6) (w 0x38c0af82b10546 0x249c074402582e2 0xb603e81f50416 0x94016816f0e8d)))) (q (q (q (w 0x4dc0ea408d82e2 0x14943a882af0ea6 0x28404685290a56 0x57c012802d1b86) (w 0x960b8816f01c6 0x1d9c292835f0ee5 0xb6012815f1a72 0x17dc2b1899109a5)) (q (w 0x30942408477043e 0x14a414b8948811b 0x256c3ab808d0ea2 0xc2c0e98d83097a) (w 0xb6c38b408d8426 0x1e3c1f8857b09a6 0x5a43ca879718f2 0x7840e98969011a))) (q (q (w 0xc2c25e818b057a 0x256c1098d83157a 0x28404782690522 0x7140af802d186e) (w 0x1d1a046c02d186e 0x234074c7530a4a 0x1e442928784827f 0xb4046813f02d2)) (q (w 0x24a40b980e8805b 0x7b441b408d805a 0x444be801f0d36 0x3a4040838081d3) (w 0x14ac3a8874f0be2 0xc7c6e48ddd0a52 0x206046802d004a 0x24407a82750241))))))) (q (q (q (q (q (q (w 0x17c45dd801f0d36 0x37a46f280171b92 0xc7c046808102e6 0xc0200bc025005a) (w 0x385c194402d88a6 0x89a040c0d5017e 0x3c2046c2cb0176 0x24629583330e7a)) (q (w 0x2ee40785251069 0x308c6cd852b1b45 0x7440ec82b881d3 0x232c0a285d481eb) (w 0x8e209fc1a3193e 0xecc0ce4145889a 0x884517814b0a26 0x20e466e8283053a))) (q (q (w 0x60438686bb01c6 0x2afc1d640e3905e 0x8040c9414b976e 0x1fdc0b987588317) (w 0x1fb40b9874e8327 0x82c16e8270833b 0x7460af8309061a 0x59c008807d1249)) (q (w 0x420eac11f198a 0x7ac06a81ed80c2 0x4041f441f58c6a 0x123442481cb0c46) (w 0x644cb8833034a 0x1e401d881506da 0x7540fa800d01b2 0x31a46f0816b0f1e)))) (q (q (q (w 0x36073815f0fde 0x744006403b830a 0x3662c3818a80f3 0x11d406c891110b1) (w 0x214c1e384c90996 0x1084267822f06be 0x1e4134829110ae 0x6043b888e10e1a)) (q (w 0x1d4400b816f01e2 0x57c41f87a90076 0x1d4201dc00d01ce 0xec3c781691106) (w 0x220a01dc15f001a 0x8cc40a407982fa 0x1f0206cc8530076 0x2052080c0a10266))) (q (q (w 0x1d4401d81dd077a 0x114154416980f2 0x34e43c782c50226 0x1af4315860f1236) (w 0x20cc69b8b2f0d8e 0x1e43a8803b0a5a 0x364080885902d2 0x215c2108824808b)) (q (w 0x36602281c50522 0x2ca40fc8ba10a15 0xec13c88570522 0xf1c022841b02fa) (w 0x1e43a880d910a6 0x37bc41281810dde 0x387c3ec403b81b2 0x2384096403b8076))))) (q (q (q (q (w 0x286c11740458762 0x394219407983ba 0x251c36385790ca6 0x128400240d988f2) (w 0x13441a58015036e 0x1c3407780ff0e76 0x241c31086530d76 0x33c09c853b0d4a)) (q (w 0x194c08d400584ee 0x3960d48ae2802b 0x120407fcc451af9 0x7fc2b0836709d6) (w 0x1da43b583db088a 0x11ec35d897911da 0x1f4422680650203 0x1962bc8cdd099a))) (q (q (w 0x44e0af88fb063d 0x120c2738b0f09e1 0x13fc0c081fd0dde 0x1b6c67485d90a42) (w 0x1d6c0d48b4305c6 0xf6c080845508a2 0x10743b68cdb0ed6 0x13343e88769083e)) (q (w 0x194089857919ba 0x113408040659ad6 0x1334369831f0af2 0x166435388eb077a) (w 0x106c66e80b30ed2 0x7645b2816c8167 0x146c3af80b30bb2 0x33740328d7b0266)))) (q (q (q (w 0x7451240659ad6 0x38450583330956 0x1db408a80230ece 0x93420f841d0eba) (w 0x22dc2ea401d8ed2 0x111400e8d7f05b2 0x42c35186b3139e 0x35ac12680f1031a)) (q (w 0x337403285b9097a 0x1da43b583db0836 0x1d9c29580e0803b 0x113400e80b38046) (w 0x766b5806512ea 0x406032813f1ad5 0x38419981a10949 0x12f43b487670202))) (q (q (w 0x7417584810b72 0x106c6b5806512ea 0x2d7447c410199ba 0x25d422681ff0032) (w 0x40466e8d6b00ca 0xb7c218830a8203 0x4560af831f0227 0x216a09cc1d70c01)) (q (w 0xbac2dc834f11ba 0x7408a89750202 0x106c66e8d6b00ca 0x123c0cc80fe803b) (w 0xb1c6bf80770ece 0x106c050831f0ec6 0xf6c09e836719ba 0x1c74334876b08a6)))))) (q (q (q (q (q (w 0x1963b4801d0302 0x1d9c07083751449 0x10743ae876d0046 0x1943af8769083e) (w 0x7409e80f10d46 0x2cc3b5876907b6 0x21c034807280cb 0x743b580a10ec6)) (q (w 0x8442f6407780ca 0x64380806f0eb6 0x1943b5801d00ee 0xef46c48738810f) (w 0x35fc03b801900de 0x1dac00e8767010e 0x1d8c5a880a880ef 0x1dac22980a100e6))) (q (q (w 0x1dc66e8065003a 0x35f409b80e0810f 0x1494294852b1af6 0x337404380190ece) (w 0x11dc034407780ee 0x62039c3ff00e6 0x1dc6bf80731c3e 0x1ce032876b003a)) (q (w 0x1de03983b9063d 0x30dc3808d891afd 0x743b580771b02 0x76039831f00ca) (w 0x357c070856d1af5 0x7400b80eb0a4a 0x3374039831f0ece 0x1960468d80803b)))) (q (q (q (w 0x2c44e6837d1b01 0x120c19b86e90372 0x19e40708d7d033e 0x1b844068023007e) (w 0x35ac078818f11c2 0x20840108429085a 0xfe00e8423103e 0x319c085863500c9)) (q (w 0x20843d1802100c6 0x18e02a80a10fce 0x1bc0318bb111f1 0x207c02a8021007e) (w 0x7201fc01d0846 0xfe01f80e70846 0x84031c4cd0485 0x274335814880cb))) (q (q (w 0x98c6c081a704d2 0x55c08f81270aae 0x207c1ff8453024a 0x319c05087e701ce) (w 0x35ac01080550456 0x337400e842300ca 0x82470a401d807e 0x14a46bd80e11afa)) (q (w 0x337467385250a56 0x214081401d803a 0x2fb44278283046e 0xfe5c581cb065a) (w 0x1fa4141815301c5 0x1a8c01f88390fa6 0x604386866901e2 0x6344e7802300ba))))) (q (q (q (q (w 0x1aac62f40658042 0x364406780650142 0x3c4351801d0046 0xc413540658042) (w 0x7405087e50063 0x1eda037c0650042 0x194037881b04ca 0x2fb2032c021003a)) (q (w 0x2fdc0118b8b02e2 0x2e2441c406f803a 0x28404780cf04ca 0x74010806500de) (w 0x20b2032c0f10d46 0x56c09d8283028a 0x1ce415881f0fce 0x2e2403bcd91101d))) (q (q (w 0x17401f4085803a 0x1c3433480f10d46 0xc40c689cf0302 0x3c43518b8b17da) (w 0x7405080730046 0x2d4127883a8063 0x2a2441c87e90af6 0x7405080730062)) (q (w 0x1efa018c1810e1a 0xfe3db87bb0396 0x8c01f80cf0109 0x1a8c00e803100aa) (w 0x794047403181e2 0x39c03780a105fa 0x3c435180650062 0x51409d4031803a)))) (q (q (q (w 0xc40118c3a80cb 0x1ce16181cc80df 0x17c042c0e91b36 0x351c4368be31bd2) (w 0x2840188023091e 0x2c34436408780de 0x21c011848f1a8e 0x28419e40878062)) (q (w 0x2761d8827a811b 0x122054c90704f5 0x17c13b83ab0a56 0x123c6a3886d007e) (w 0xc400e806f0046 0x19c2024c08700aa 0x143c015819b008a 0xd4c0548584808b))) (q (q (w 0x94024406f8656 0x14e459740318062 0x11545a087948093 0x56c09d8865089a) (w 0x1fc2043c83904ba 0xa143f28233155e 0x2a604380a10506 0x8cc137893b00f1)) (q (w 0x19414287e5123e 0x7404380a10152 0x6cc03c8d228153 0x9141c283f7076e) (w 0x774117818303f2 0x95412f82370276 0x2a411f826b0506 0x1e6050801d010e)))))))) (q (q (q (q (q (w 0x28423b829901f9 0x50c12e408787fe 0x40a054cc3b1c02 0x1b1c4b4867303f2) (w 0x11dc0cd83b1025a 0x1c4141805f0a1e 0x351c14c82ac80e3 0x28400e80711bde)) (q (w 0x2074611807280e3 0x2145f140738f9e 0x11dc0a184e0810b 0x1a470140b18346) (w 0x2140588de70167 0x234014802100e2 0xc400e80790152 0x9e40c0809c8053))) (q (q (w 0x60c2e1825e80e3 0x18d203cc2830276 0x95c062815d06da 0x414073815f003a) (w 0x1f414287ed0fca 0x1552046c0a11b86 0x5c4046409d842a 0x217a014c029011b)) (q (w 0x1e40328071046e 0x1e5467b89e680e3 0x4ec0ee88651b5e 0x7441c87f502b6) (w 0x1f2435b8cea80f3 0x26643dd815b08aa 0x1552054c26904ee 0x5fc3d981310426)))) (q (q (q (w 0x2ba455f40b5847a 0x17040ad823f0dae 0x6a438380b50b1e 0x60c25e834907ee) (w 0x1c342d580a9045e 0x6041c283b111c2 0x7409d81dd01e2 0x1e401480550062)) (q (w 0x5600a86a480f3 0x392054c47703ed 0x161409485cb0686 0x1f1c3ef844f019e) (w 0x1c441c88450f5a 0x19a43298b2104aa 0x47403c83850d46 0x4ec0ee80f10302))) (q (q (w 0x2d60148055003a 0x97461d847700bd 0x1f7c02488651c02 0x2d4018801d1072) (w 0x12070c0291642 0x11dc002c2490656 0x1ec43ea8be3019e 0x95c47a40e380aa)) (q (w 0x15409887b700be 0xd3c420800481cb 0x154072804510da 0x14ac47a4045846e) (w 0x33c19d87b700be 0x7411b8055008a 0x211c0678004808b 0x1f2403980850d22))))) (q (q (q (w 0x740718049008a 0x1bc19f400580aa 0x20c409084770492 0x1eec05d852b019e) (w 0xc400e8005101e 0xa459080b500aa 0xf44507400581c2 0x1be23c80d90d76)) (q (w 0x12470181331751 0x146f38def10ea 0x2d4014801d1642 0x9740a18c3a800b) (w 0x21646e813080e7 0x2ee014801d04ee 0x1814123834b021d 0x3bc23c8b2f0b56))) (w 0x188435d870d01da 0x161429d86a5120e 0xd9819e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15167537238),(1,279807698028294022475595137053),(2,9150422813657874563097),(3,1053968764360310886),(4,1080927140004429911),(5,129208052793483),(6,128655746220065),(7,131951664193648),(9,83567246057496),(10,1544765462205054998),(11,9664585761),(12,12886392921),(13,37783396443447392205013017),(14,1245273),(15,15503401075),(16,1523798),(17,1892467),(18,7449354265),(19,1532087),(20,136351724011545),(21,792358098593123057195991621664),(22,37783175114043707229921359),(23,16174940302),(24,136349643333657),(25,1058470169796853875),(26,126456051916890),(27,16174817467),(28,1163303),(29,128655813714026),(30,9187559541276222046241),(31,8486321992266400063542),(32,53198639705774138227523718),(33,616566985978876829631471657051),(34,2821364163282049639542463084595145320763228185),(35,9187564043223495278737),(36,37782289566731082144350240),(37,16980467787),(38,8486321992267339522063),(39,72846451637424028837068902),(41,5050854837628077057998152099086451),(42,1491030),(43,1925351),(44,1892535),(45,1135012671697158205),(46,13208904645169312817187),(47,139104396075234),(48,128653397794955),(49,139104932552818),(50,76469022698135474896568352),(51,1135044010999431201),(52,70730683667460163615211611),(55,20106885858749235674625604839981391894),(56,299614738214120234706241060889),(57,74962071326316287218090016),(58,707149264204210315),(59,103371643597288141908271126),(60,9150269668180732674073),(61,6493974576208073072775),(64,4888585662718420348330140771704968),(65,129202817728536),(66,129204830797878),(67,9150643509288989032562),(68,1630431714076123171),(69,14026924169),(70,100615514759193),(71,12214255649),(72,463918595677175822),(73,76171182126824896995754048),(74,131951596822640),(75,1139543212648046780),(76,1884271),(77,846853145309220565352855535686),(78,132506722107537),(79,563012083009683516),(80,1581239),(81,36573400636101000828477472),(82,129208052883638),(84,4766938245002585091763329097457686),(85,1121528812594921553),(86,4464621020428722692128),(88,1117021915707793522),(89,623992510483499118712035598427),(90,9150422813660894461977),(91,15503540359),(92,123314492334798387739361305),(93,9150643490043374018585),(94,1139547610358939762),(96,1058448728581554290),(97,519971390712256151137225728022),(99,100949475320866992872972302),(101,9298240005711365783566),(104,2028456387322359838346022978994186),(105,11806974655895244832800),(107,37783175023970065347895328),(108,20106885856273355596117895236265705497),(110,837770146273615987),(111,842266599142613106),(113,319896333148282318762209669762182453395481),(115,704545),(116,138553901047901),(120,3506286),(121,127005875134578),(122,12550807706),(123,12323560076996602986510),(124,56825417187140972429074572),(125,138555109113945),(129,1441187618644951072),(130,105563586494497),(131,149740858641077413048637665338548541464602),(132,1139547611298463896),(134,6490995069910590485377454237941792),(136,34349213789589285292483401352783769635786288472086),(137,1139547607875715186),(140,481935193277063238),(141,1396146674501828630),(142,3539054),(145,4612181473766201106491),(149,9334759629665683824691),(150,1585314902959194137),(151,4058576463180920520729),(152,131953609867318),(153,16980516919),(154,9335174024612338540658),(156,1067456478330675314),(157,60479314264096),(159,139104597369015),(160,16174735495),(163,990879889489084564),(165,100954161428879707919138830),(166,1121496924475826326),(168,886440332763443118275648077862),(173,563010432668467232),(176,7140235157680448366439184820985926),(177,1080924389614288925),(179,1532043),(188,495426749027729430),(192,3383406),(193,544999333968937016),(194,12953297041),(195,614090803520930393327768633376),(196,62128581705807),(198,3440750),(199,3407982),(200,131953945624687),(201,1135012668878323745),(203,3473518),(204,481935743771099215),(205,596758433233301074223644999712),(206,1035933477075992609),(212,1824012830304206920),(213,1747451636638908488),(214,1837523629186318408),(215,59822521210098784988871188381136650310),(216,64475265903537215234865257122017591328),(218,127005942538393),(221,1751918947952836614),(222,136905372786914),(227,864791191395893280),(228,8296332505088187711695009974771730),(229,4243215057748501389391),(231,16175128711),(237,114859759342597481028821024),(238,60479045763104),(239,70730646472210499190317106),(243,1585317102519705677),(244,1925346),(245,84672664223889),(246,1053928634736328838),(247,7626493056676983223126425174900808),(253,517972787932479526),(255,60479314198560),(257,100616522317962),(267,623996739915947203915440988184),(269,131957100691567),(270,936836693960564878),(273,143617366974359995321851920390),(274,909402),(275,495431697165582368),(276,139104932872306),(277,102816619585650),(278,100617327632498),(281,62128313196576),(282,72843684242970170102341687),(287,9298023764757114781728),(288,8855301932278329606232),(293,495445992159059997),(296,96722588789153246367678496),(297,544996034226085968),(299,463919145969901590),(300,3948067152569081397327),(301,702640714089693216),(302,1117024657037000736),(304,74962256289176073404088348),(310,4612231014461546881104),(311,495444342824181777),(318,9150287682580786053152),(319,720662262109552779),(320,4243246582945892982806),(322,15503646784),(323,103371643597288691664085014),(324,351609731832938381291288797210),(325,517973337956999210),(326,15503999159),(331,9597206544),(336,12322906976431257542670),(338,108207457790412026859577447),(339,9298023804341949702176),(341,4243246591743059877926),(362,58035154640940006470066199),(368,1135012668878069793),(370,136355214319730),(382,16980123835),(386,707149263667282054),(399,105563317084184),(402,1099002566376079474),(418,31133086873890274567962641),(422,1585333595194130464),(423,131956629979247),(424,837757502091370631),(429,136903225057464),(433,55616491349509745386061958),(447,12322920488329584156742),(456,14832722058),(457,129207784259722),(459,1121528813870227632),(482,139104395952315),(492,1121528813870129312),(497,139104932823154),(505,1581213),(508,24831221861),(538,136903761952921),(540,15772434602),(545,1932160244524965910),(561,15772434619),(570,193520221225040),(571,129208120270962),(572,193520221224992),(583,15436898419),(601,3394610785512663367712),(610,134705409581170),(611,977396031527518352),(614,139104933027954),(615,1693419988130136120),(631,9150404801458388541468),(636,1711436585126035516),(643,1711436585662906428),(644,136905641074802),(655,16980222109),(666,105563586011200),(670,138555109081181),(694,136905372786877),(706,1540278906014588953),(714,101167351881842),(715,1139527816330846322),(725,206716307021912),(727,134155586928754),(731,3800425639937143431200),(766,1135043460707270770),(783,3449113),(791,132506587717814),(798,136902150979737),(803,111829881547431942942285874),(807,1925265),(809,3547447),(810,465522895143708307142464802077541291606022),(816,1139547609687883890),(817,3350845),(825,3547457),(837,921139219441970303187357958226),(843,3514703),(844,3187027),(846,842274297670189194),(849,3514711),(856,106394770402078996147396640),(857,3514715),(871,102815746990234),(880,3416427),(882,124255217016946),(900,842273747041992818),(904,12617998490),(914,1139547610493419634),(918,4243246565351491977242),(932,13651644583309428244530),(1078,16108011631),(1079,1585333595462557769),(1081,14832836817),(1082,128655343607866),(1084,3449209),(1087,132502963200105),(1089,12953321617),(1096,136345482371159),(1102,1080992565644091446),(1108,101167351931015),(1125,16980541611),(1127,1121528814205984944),(1134,1974507),(1136,3514721),(1139,3481935),(1142,3383643),(1150,127005875372202),(1152,129208119943282),(1154,3449175),(1155,3383639),(1157,128653330341981),(1159,12953551008),(1160,16980123808),(1165,3416445),(1166,15435948118),(1175,1116998270368808993),(1176,864793393505976353),(1178,102814740201606),(1179,12550627462),(1186,3383631),(1188,12953321614),(1204,1117025214578606256),(1210,16980541660),(1212,3383667),(1214,86321931640974),(1222,129208052793520),(1223,3416435),(1225,3732384315048053245169140466040967),(1228,1116998272919207993),(1233,1135035757279961163),(1241,16175136910),(1244,1974411),(1248,127005405356167),(1250,7261729108613627952497468728164422),(1255,3449191),(1267,9335169500118231785624),(1276,1585329197147226129),(1278,103366643826845),(1292,2028466291749516060052333485178886),(1296,127005069992082),(1299,1558314196654440474),(1311,16107307089),(1313,3210093795282921119769),(1329,1121530463808970968),(1339,12322934004626561294410),(1353,138548129792081),(1365,1540278906819895321),(1367,139104865886438),(1375,16106864721),(1387,139103053611165),(1388,9187577558970179969174),(1390,8892380109250009637006),(1397,846851936235817990384456908807),(1401,4612208486567603830816),(1409,12618036865563303231567),(1410,1121530462466408600),(1413,1035927981665697926),(1417,12550545550),(1424,1116992773347090489),(1427,11806479192865622130720),(1431,1585335794418778144),(1434,1585329197147611168),(1441,139103993299101),(1454,139104932995265),(1455,138548129538064),(1456,132506923434129),(1467,132505111371936),(1476,12618090910408166268950),(1477,12618090910408166268998),(1492,128655075172406),(1494,1121528813870317752),(1496,132503702003847),(1497,1139543212648169617),(1506,1135033558256771143),(1508,132502560841870),(1509,16174629006),(1510,1035927981263011974),(1514,132502292406414),(1523,136355617013990),(1531,105563317551137),(1535,129204025663563),(1544,10268893322),(1553,16912195662),(1565,136354877866095),(1567,100617260572807),(1579,16174596242),(1591,105560029061184),(1599,132506721845414),(1601,126456052449450),(1605,131954280898624),(1609,14295900304),(1610,16912711773),(1615,1941670),(1626,1053928082161393692),(1631,12765628834750780792858),(1636,14832722063),(1648,864776895597092923),(1659,106113677271068),(1670,16174629009),(1672,105563585888289),(1679,136905372786896),(1680,837770698042949747),(1686,1121528813869990059),(1689,132506721951920),(1691,138554169442397),(1692,12953297049),(1699,15705358447),(1705,9335174031757284933784),(1706,1080969473886650401),(1713,16980123793),(1729,132506721984672),(1733,1134992876326314011),(1736,103371643597287042329468950),(1739,136351924822074),(1740,1135035764393869423),(1741,138553901154415),(1746,12953551032),(1748,12550643857),(1750,136355548889177),(1751,136347495669789),(1759,12765664863547799822362),(1764,105563586428961),(1770,126456522260656),(1772,12766281934764289785882),(1774,105562780581921),(1775,105562780680225),(1778,128655746261056),(1779,15704383578),(1780,126456723005504),(1781,15435948122),(1783,16108044399),(1784,105563585986593),(1792,136355146301551),(1793,138554169589871),(1807,1581243),(1809,16174776507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076587 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x289a04bc2df012d 0xe8c08d84f9053e 0x194c476891b09fe 0x1aec35e85511026) (w 0x2cbc25e849f0d8e 0x25c6cd80e90036 0x2a44368de9041a 0x33c07180d90656)) (q (w 0x2ec042822500aa 0xa4018801d00e6 0x380a002c005016a 0x9dc037813308a6) (w 0x38046f78ba9019e 0x7405a80051bce 0x1601480550062 0x1d5c1d88bb310b9))) (q (q (w 0xccc1a28a430466 0x21942318477109e 0x1f1c40d815b019e 0x7403880551072) (w 0x2c8400280550062 0x2cbc088401b8052 0x19c443c861f11c2 0x240461d40738cda)) (q (w 0x14ac48087be816b 0x1cc06940bb8f6e 0x2d4590801d008a 0x1400d80bb019e) (w 0x11601480550062 0x203c29589011061 0x14018801b008a 0x36bc33182ce8037)))) (q (q (q (w 0x5e409d80b90476 0x206c0ad80cf025e 0x1c441c88450f8e 0x1414d8055003a) (w 0x1c42022c0291642 0x114c08f8e0305b2 0x2ea4067806f1216 0x6c0228de71c02)) (q (w 0x154018801d1642 0x161200dc0050052 0x17f41958219002a 0x9dc06784770152) (w 0x11600d8078802b 0x1c6014801d0109 0x37a4106800b0181 0x36419580a910da))) (q (q (w 0x2d403880cf04ee 0xa402a8031003a 0x1c6022801b000a 0x1ce3d980371139) (w 0x215c290803710b9 0xbf470140378fea 0x9dc03784531bca 0x1c403980cf006e)) (q (w 0xa402a8031003a 0xde022801b000a 0xc400e80151bd5 0xa43dd883900aa) (w 0xdc3f48de705fa 0x16002801b008a 0x9dc07884430185 0x6e16b8710802b))))) (q (q (q (q (w 0x1d5c3ca81850fe9 0x140b8816502de 0x33c018801d002a 0x940148055011e) (w 0x95c3f64005800a 0x19cc06940158fca 0x8c3b740298ec2 0x1d9c3b4801d0396)) (q (w 0x273c4e240318ed6 0xccc2db818d0762 0x120423b876f0a56 0x1d84119877300be) (w 0x4c3b4801d010e 0x1401887670ec6 0x14ac058876e806f 0x7401b877902b6))) (q (q (w 0x1dac3b387630026 0xd3201bc0050062 0x66c33883b111c2 0x8cc3b9850f0056) (w 0x1d8c0098777003a 0x2664002875f0ece 0xa4363402b806e 0xac3bc8b2f0092)) (q (w 0x4c3b580371332 0xa6002801d0ec6 0x8cc015c0970ee5 0x1d9c0028029003a) (w 0x279c3ad4037800a 0x624015404588aa 0xa400e876b008a 0x1d9c01b815f000a)))) (q (q (q (w 0x8cc041402b800a 0xa4050801d042e 0x143b380050056 0xae00280308053) (w 0x1ce40f784bd0139 0xef41db870d089e 0x4ec3b983b10766 0x1dac11981dd0302)) (q (w 0x1dc43bb801d0a52 0x4c2e0802b0052 0x143b380050ec6 0x14a40ad876a8027) (w 0x4c3bc8771003a 0x143b38029000a 0x112009c005063e 0x4ec3bc845519ee))) (q (q (w 0x743b5815b03ba 0x1d9a015c0050026 0xa43b8802b0a52 0x34432a402b800a) (w 0xecc1db811715d6 0x1a8c1e983dd020e 0x66412987610d2e 0xdc402282fd01e2)) (q (w 0x1d9c3b582170a52 0x2843af802b02be 0x1ddc01487710026 0x143b6875d0ed2) (w 0xd6c2634005803a 0x1468f8047175a 0xa614080768027 0x20b422683c50129)))))) (q (q (q (q (q (w 0x207c0ad813b0466 0xae00e8021101a 0xec40048bb31789 0x77411980d70e9e) (w 0x2e2c0e5800704de 0x34da01bc0f10d46 0x146c5b081af0906 0x8540d485530db6)) (q (w 0xec455f83b707aa 0xccc581874b06fe 0x9bc09d81dd0466 0x168c00e80371062) (w 0x3c43518697000a 0x263c1fc818d139e 0x205201bc02b031e 0x1c1c34584831686))) (q (q (w 0x114422a81a90f0a 0xcc42268c23089e 0xf6c5c5813b02b6 0xac01b880f1026) (w 0x63c351898f07f2 0x142d1801d01e2 0xb4418402b8046 0xa7c0d8402d8a56)) (q (w 0x1442b381bb0446 0x2aac06480cd0946 0x2e245c584b31b7e 0x1e84407881307b6) (w 0x246c0ed83f9005a 0x19cc48388ed12f2 0x11e436386bb0d7a 0x21b402f80e91b36)))) (q (q (q (w 0xac48e8d471bd2 0xae011848f003a 0x11dc03480631059 0x154010881f0002) (w 0x7e447e402d800a 0x9a436386730206 0x232c2268b0508f2 0x1400e84cd07c6)) (q (w 0x142668108806f 0xec468f885e808b 0x1401b81dd0466 0x11e00e815b050a) (w 0x56c02380371039 0x217a023c285003a 0x4c022815b054e 0xac00e80470526))) (q (q (w 0x1f4c09c88ce808b 0x19cc0818b2703f2 0xec4134812d0d8e 0x1468f80130ada) (w 0x8ac4fe402d805a 0xb2c16187890fa6 0x1b1c3398251057a 0x20ec0168835166a)) (q (w 0xb6407801d006e 0xa4c00982331069 0x11440787e9005a 0x4ea022c02b003a) (w 0x74023c3e3089a 0xdc1424049800a 0x1c944398660806f 0x135468f856d0166))))) (q (q (q (q (w 0xb4146834f08ee 0x37ba016c005050a 0xa4c009805180ae 0xb60158045005a) (w 0x5dc10a806d0081 0x3254549809100d6 0x214440e81411346 0x40ad813b03ba)) (q (w 0x600e88dd091a 0x56c40e823310bd 0x6aa000c01d0002 0x11641db809b0d32) (w 0x77448288e706fe 0xccc0c681970276 0x20bc418883b0083 0x74000881f101e))) (q (q (w 0x6015802d0092 0x1f2440e80cf04ad 0x20c2022c05510a2 0x56c407882f0082) (w 0x15400e8049008a 0x264015802d0002 0x5c41424001805a 0xb8c6a9402b8002)) (q (w 0x622016c005099a 0x35543f287f708a6 0xa4c009802d02e2 0x2fdc01181050056) (w 0x2015c001003a 0x5c400a402d811a 0x74016808f05aa 0x6015800101ce)))) (q (q (q (w 0x2d740ee8d63147d 0x2d7a00ac005003a 0x3254611826f030a 0x400a801d0276) (w 0x33c4828028802b 0x2f2a014c03f031a 0x84c6c18d2d02aa 0x14028802b89aa)) (q (w 0x351a016c0150002 0x5400080a1014a 0x10c2a84015805a 0x320c4c681d71b32) (w 0x84c5ae80a1006a 0x8c0128028805b 0x28402a8015003a 0x44c03340258002))) (q (q (w 0x57c01280570053 0xd60028001002a 0x4020c0a10149 0x540af8029006a) (w 0x601280050002 0xdc3bc40158062 0x4c23b829300d2 0x43b5831f037a)) (q (w 0x1d9a009c005002a 0x7400987730466 0x1de2009c001063e 0x1d9c295815b0092) (w 0x743b580130ede 0x4e00a8001063e 0x740ad80470ef1 0x1400a80010ed6))))))) (q (q (q (q (q (q (w 0x14940158772804b 0x4c00080250ece 0xb43b94029800a 0xa43b780250a46) (w 0x9600280130002 0x113422983e30ef1 0x14000876b002a 0xf640c48772802b)) (q (w 0x1d9c0af8013003a 0x540008005004a 0x11d41d88b76800b 0x6240c087730d76) (w 0x54002876f0a56 0x74012815f0ece 0x7a2000c0010026 0x1ac2002c023091e))) (q (q (w 0x34340aa815901f2 0x78c0f080111796 0x26e45578be703ae 0x15e40a840138002) (w 0x6543a481df0666 0xa3c0a68d210432 0x8400380db0026 0x60435d800101ba)) (q (w 0x6344e7818f131e 0x5601180051a8e 0x6fc0f882a51a65 0x208c41282091c46) (w 0x766a3818d139e 0x1fc012c28f0d39 0x60435d801301b6 0x6fc10481f31762)))) (q (q (q (w 0x540008d47003a 0x308a009c0050046 0x71a00ac7490256 0x320c0eb85530762) (w 0x140118d470412 0xdc453b40138026 0x36b4448881b10ae 0x14c0a6401d8842)) (q (w 0x420d801d051e 0x86c00380f10d2e 0x5ec10e40298042 0xec451f8785052e) (w 0x58c0ee823313f2 0x1aec01080290012 0x86c00080db0302 0x4012801c8053))) (q (q (w 0x4c0138028804b 0x1e12013c0050046 0x58c09d8233002a 0x263c00c803f0012) (w 0x8c009821b031e 0x4e0138055000a 0x377a00ac20f18fd 0x99c00a82190c8e)) (q (w 0x7ec2528195097a 0x120c00080db01ce 0x4c0068023000e 0xa5c03a8304802b) (w 0xccc0b98d111bba 0x4c073801518de 0x374011800701b6 0x1b401c40158002))))) (q (q (q (q (w 0x9e199814b03f6 0x377403a807d0609 0x37400a80271a22 0x36c009800d01ce) (w 0x1401180070002 0x24dc3678dc8802b 0x9e0df8bb11a1a 0x72c0368b131bbd)) (q (w 0x3772014c3330296 0x940148d111b52 0x1c00a8167004e 0x39c011800101b6) (w 0x263c4e780050026 0x3c40c7818d0d2e 0x8c0028d46802b 0x72c6ef4005802a))) (q (q (w 0x72c3e940159bba 0x13c00a82350f9e 0x4c04780e702be 0x8c24780330032) (w 0x31c3964025800a 0x1f5c418804d0312 0x9e07886971026 0xa6144810b03d5)) (q (w 0xa1c3f287cf018a 0x4c04780e70396 0x6401180f10d46 0xae000807d000a) (w 0x1fa460880290fa5 0x9c00a807d0056 0xe4c0dc80250012 0x400c800b0066)))) (q (q (q (w 0x23c0738023091e 0x5a005c013000a 0x2e009800b0c9e 0x654145887f0555) (w 0x34341078bd50372 0x13040d6401780fa 0xf7c1ea836b0392 0x364453b83bb094a)) (q (w 0x1a5c02e83331606 0x6344e780f10d46 0x3140f540258906 0x203c0158281023e) (w 0x5c00480251a22 0x6400383f9002a 0x8c000818f131e 0x2c006800501ce))) (q (q (w 0x8c0058d470026 0x25a41488da4800b 0x28464181d703a6 0x7fa003c001041a) (w 0x1c0024009992a 0x28fc004400b8046 0x21b40be88831222 0x2c01180050002)) (q (w 0x2600080051a72 0x2841028dd5121d 0x2400f800502be 0x10d409a40058002) (w 0x41f1851f15ae 0x3cc62b4009800a 0x32d2005c0050346 0x242c0518ce10582)))))) (q (q (q (q (q (w 0x37945d488751c02 0xec403e802e8027 0x4c010827d04b6 0x237400580190042) (w 0x35437281ea8027 0xbc4d98a2115ba 0x372403e8bc917aa 0x4e00280010026)) (q (w 0xef450c81170e81 0x9b42d5886f15d6 0xdc40cc8cbf03ce 0x64c49782e10112) (w 0x560068ddd1bbe 0x25f405f807d06c5 0x73c4dc801101aa 0x2c0098175052a))) (q (q (w 0x2b43c840138002 0x4c40b1825d0f02 0x974056810c802f 0x4743398131047e) (w 0x1c3435d8015003f 0x1acc35186970302 0x37bc0c786e101e2 0x8e00282e4802b)) (q (w 0x15e43ca84ef099d 0x14d46f889750496 0x5c2268471192a 0x60438680190482) (w 0x4c02c80231bde 0x9cc03240178042 0x9740ee801f1916 0x8401181311bde)))) (q (q (q (w 0x7e00980590032 0x81c4be89c103d9 0x7b2012c00100fa 0x7bc25e84b9034a) (w 0xcb4036844f12fa 0x11d42e081e70656 0x377449781190542 0x7c00680151bbe)) (q (w 0x60438686bb0032 0x846f780f10d2e 0x8c00b8025147e 0x4c002800100b2) (w 0x327c1168202801b 0x26e45578be70bfa 0x345574013800a 0x24c46c58dd8802b))) (q (q (w 0x325402d813b0a0e 0x641928579002a 0x3c438e86b30026 0x23742468d470302) (w 0x51a00ac00d000a 0x8c405780a7080e 0x4c19285fd0b42 0x5d455788dd091a)) (q (w 0x340008005002a 0x1eb400187948027 0x10846d687f5108a 0xe0108d971122) (w 0x15e4130816b030d 0x904226853512ea 0x34009886d0006 0x32540018240802b))))) (q (q (q (q (w 0x34009886d002a 0x29dc025801c8007 0x10846d6881b109e 0x56009800d0042) (w 0x13ec664827f0721 0x5d40e185151686 0xeec12c40178002 0x20e442e884f10ae)) (q (w 0x1654008401d9036 0x60c134801f9152 0x1842d78579003a 0x165c00a8017091a) (w 0x400280db05c6 0x3c434b80030042 0x56006801310da 0x377c581833302c1))) (q (q (w 0x28fc0ee819d1bba 0x1a8c34b81810d76 0x2c2a00bc86d01e2 0x1f4103897d00f6) (w 0x54013c019002e 0x5d4009800d0042 0x2ffa00ac0010006 0x740918a770386)) (q (w 0x1fd440d853d109e 0x365c2108dad01f6 0x5407886970042 0x56006801310da) (w 0x81c03a807b0609 0x36c00a801700fa 0x5d4009800d0042 0x8401380010006)))) (q (q (q (w 0xc0ba8013001a 0x16842d740038002 0x2ddc6c18c93095e 0x74c0f88911000a) (w 0x3a006c2050616 0x346f780cb013e 0x1b403f82bd0022 0x252401d8c950616)) (q (w 0x220c0118911040a 0xc0be83f306a2 0x94c00e400d8002 0x28fc4888041192a) (w 0xfcc006800710da 0x4001817d1106 0x251407b40038042 0x16c23c8af30d76))) (q (q (w 0x2042bc8dc9192a 0x146c21a8c9314c6 0xe5c036815500fa 0x154400c80110116) (w 0x73c68f82091366 0x135400588dd1372 0x902003c0030002 0x2409f800b8032)) (q (w 0x8a41f1834f089a 0x1c0028003099a 0x3614781b48013 0x37bc00c8c950481) (w 0xc000800d00ae 0x772007c009000e 0x19c0078025147e 0x37bc00c80050012)))))))) (q (q (q (q (w 0xc000800d00ae 0x81c00b4007800e 0xa3c64180190412 0x426688cb017a) (w 0x1c00280030042 0x4147801e8013 0x1424055400d800a 0x3400c832503ba)) (q (w 0x8242468d4700ce 0x2400389b911ba 0x89a007c0050006 0x7cc01e809303f2) (w 0x1fc0e084c50872 0x36c006814d15b2 0x140018001051e 0x16c003800f10da))) (q (q (w 0x2464a800b0012 0x26003800f10da 0x13140f480610019 0xa3c06d814d15b2) (w 0x3c00280030002 0x240ba80270012 0x1c0108001001e 0x1c0be863c800f)) (q (w 0x37a001c0010006 0x6fc05b8011024a 0x1e0018167000a 0x902004c00500c5) (w 0x1c22005cc950322 0x41158c3f126a 0x264c5e6400d800a 0x4940ac8157029e)))) (q (q (w 0x3414a8c8301ea 0x1c0b38001037e 0x6400540018006 0x59c00680090c5e) (w 0xc0028001037e 0x47c00d4001800e 0xc70f80030002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h48 h59 h61 h79 h84 h86 h87 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076587 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4091,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1202,(R u98 Z2154 98),Z3323⟩,⟨(R u87 (R u79 Z343 79) 87),Z1412,Z2488,Z3641⟩,⟨Z613,Z1632,Z2755,Z3841⟩,⟨Z814,(R u34 Z1911 34),Z2971,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1251,(R u48 Z2229 48),Z3439⟩,⟨(R u1 Z426 1),Z1455,Z2601,Z3721⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),(R u63 Z2808 63),Z3875⟩,⟨(R u87 Z960 87),Z1964,(R (R Z3017 u90 90) u114 114),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4145,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u18 Z1302 18),Z2283,Z3525⟩,⟨Z498,Z1503,Z2653,Z3761⟩,⟨Z706,Z1799,Z2880,Z3902⟩,⟨(R u87 (R u86 Z1052 86) 87),(R u48 Z2025 48),Z3177,Z4045⟩⟩,⟨⟨⟨Z244,Z4165,Z244,Z244⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2345 48),Z3602⟩,⟨(R u79 Z555 79),Z1542,(R (R Z2699 u84 84) u114 114),Z3803⟩,⟨Z788,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z3924⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2083,(R u63 Z3245 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u87 (R u86 Z1212 86) 87),(R u98 Z2163 98),Z3333⟩,⟨Z378,Z1418,Z2513,Z3661⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R Z2776 u22 22),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z2984,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4121 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1273,(R u48 Z2236 48),Z3456⟩,⟨(R u65 Z441 65),(R Z1471 u61 61),(R Z2618 u59 59),Z3730⟩,⟨(R Z669 u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2820 63),Z3879⟩,⟨(R (R Z967 u81 81) u84 84),(R Z1979 u47 47),Z3091,Z4007⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1341,(R (R Z2300 u47 47) u61 61),Z3561⟩,⟨Z516,Z1513,Z2664,Z3765⟩,⟨Z721,(R u34 Z1811 34),Z2897,(R Z3907 u107 107)⟩,⟨(R u87 Z1063 87),Z2053,(R Z3200 u61 61),Z4049⟩⟩,⟨⟨(R u86 Z281 86),Z1394,Z2375,Z3614⟩,⟨Z581,(R u63 Z1560 63),Z2706,Z3813⟩,⟨(R u48 Z792 48),Z1854,Z2947,(R Z3929 u107 107)⟩,⟨(R u87 Z1158 87),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 (R u48 Z3267 48) 63),(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4106 u103 103),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u86 Z1222 86),Z2185,Z3341⟩,⟨Z403,Z1439,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3682⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),Z2782,Z3860⟩,⟨(R u18 Z885 18),(R u98 Z1936 98),Z2991,Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4127 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1282 u81 81) u90 90),Z2247,Z3493⟩,⟨(R u65 Z450 65),Z1481,Z2630,Z3738⟩,⟨Z677,Z1754,Z2862,Z3883⟩,⟨(R u18 Z981 18),Z2011,(R Z3096 u59 59),Z4034⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1363 u59 59),(R u48 Z2331 48),Z3578⟩,⟨Z528,(R u86 Z1528 86),Z2671,Z3786⟩,⟨(R u79 Z755 79),Z1824,(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2064,Z3222,(R Z4054 u107 107)⟩⟩,⟨⟨Z307,Z1400,(R u48 Z2450 48),Z3618⟩,⟨Z591,Z1614,(R Z2724 u61 61),Z3828⟩,⟨(R u48 Z796 48),Z1866,(R (R Z2960 u123 123) u125 125),Z3935⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u34 Z2126 34),(R u63 Z3271 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4111 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨(R u1 Z417 1),(R (R Z1446 u84 84) u90 90),(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R Z639 u15 15),(R u34 Z1715 34),Z2793,Z3866⟩,⟨Z926,(R u98 Z1948 98),Z3003,Z3983⟩⟩,⟨⟨⟨Z159,(R Z4131 u109 109),Z159,Z159⟩,(R u18 Z1290 18),(R (R Z2271 u107 107) u112 112),Z3500⟩,⟨Z471,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨Z697,Z1766,Z2871,Z3895⟩,⟨Z1023,Z2017,(R (R Z3118 u123 123) u128 128),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4161,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1369,(R u48 Z2341 48),Z3591⟩,⟨(R u79 Z543 79),(R u86 Z1535 86),Z2681,Z3794⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1829 98),Z2912,Z3917⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2071,(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u79 Z331 79),Z1406,(R u48 (R Z2458 u47 47) 48),Z3633⟩,⟨Z600,Z1628,(R (R Z2748 u119 119) u125 125),Z3833⟩,⟨(R u79 Z806 79),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2965,Z3939⟩,⟨Z1182,(R u98 Z2145 98),Z3317,(R Z4079 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4093,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1203 u22 22) u23 23),(R u98 Z2157 98),Z3325⟩,⟨Z356,Z1413,Z2499,Z3642⟩,⟨Z614,Z1644,Z2756,Z3842⟩,⟨Z815,(R u34 Z1912 34),Z2972,Z3947⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1256,(R u48 Z2230 48),Z3445⟩,⟨(R u65 Z434 65),Z1464,Z2606,Z3722⟩,⟨Z652,(R u98 Z1735 98),(R u63 Z2811 63),Z3876⟩,⟨(R u87 Z961 87),Z1970,Z3071,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,(R u18 Z1303 18),Z2285,Z3546⟩,⟨(R (R Z510 u66 66) u90 90),Z1504,Z2654,Z3762⟩,⟨Z718,(R u34 Z1800 34),Z2881,Z3903⟩,⟨(R u87 (R u86 Z1053 86) 87),(R u48 Z2028 48),Z3196,Z4046⟩⟩,⟨⟨⟨Z262,Z4166,Z262,Z262⟩,(R (R Z1390 u95 95) u123 123),Z2348,Z3604⟩,⟨Z565,(R u86 Z1546 86),Z2700,Z3806⟩,⟨Z789,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z3925⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2088,(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4101,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1216 87),Z2172,Z3335⟩,⟨Z386,Z1426,Z2525,Z3670⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R Z2778 u22 22),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1924 34),Z2986,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4122 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1274,(R u48 Z2240 48),Z3458⟩,⟨(R u65 Z446 65),(R Z1473 u61 61),(R Z2619 u59 59),Z3733⟩,⟨Z671,Z1746,(R u63 Z2823 63),Z3880⟩,⟨(R u18 Z971 18),(R Z1982 u47 47),(R Z3092 u59 59),Z4009⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1343,(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨Z520,Z1516,Z2665,Z3773⟩,⟨(R u79 Z751 79),(R u34 Z1812 34),Z2898,(R Z3908 u109 109)⟩,⟨(R u87 Z1064 87),Z2056,(R Z3201 u61 61),Z4050⟩⟩,⟨⟨(R u86 Z287 86),Z1395,(R (R Z2377 u109 109) u112 112),Z3615⟩,⟨Z587,(R u63 Z1566 63),Z2712,Z3817⟩,⟨(R u48 Z793 48),Z1855,Z2948,(R Z3930 u109 109)⟩,⟨(R u87 Z1161 87),(R u34 Z2119 34),(R u63 Z3268 63),Z4071⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4108 u103 103),Z88,Z88⟩,(R u86 Z1223 86),(R (R Z2191 u47 47) u59 59),Z3382⟩,⟨Z404,(R (R Z1441 u84 84) u90 90),(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R u86 Z2783 86),Z3861⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1937 98),Z2992,Z3958⟩⟩,⟨⟨⟨Z139,(R Z4128 u109 109),Z139,Z139⟩,(R (R Z1283 u81 81) u90 90),Z2265,Z3495⟩,⟨(R u65 Z452 65),Z1490,Z2636,Z3739⟩,⟨Z693,Z1763,Z2865,Z3884⟩,⟨(R u18 Z983 18),(R u48 Z2013 48),Z3111,Z4035⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4158,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1364 u59 59),(R u48 Z2332 48),Z3579⟩,⟨Z532,Z1529,Z2673,Z3787⟩,⟨(R u111 (R u79 Z757 79) 111),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z3914⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2065,(R (R Z3224 u125 125) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1401,(R u48 Z2453 48),Z3619⟩,⟨Z593,Z1617,(R Z2726 u61 61),Z3829⟩,⟨(R u48 Z797 48),Z1867,(R (R Z2961 u123 123) u125 125),Z3936⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u34 Z2131 34),(R u63 (R u48 Z3272 48) 63),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4112 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1242,Z2223,Z3417⟩,⟨(R u1 Z421 1),Z1447,Z2594,Z3716⟩,⟨(R u79 Z645 79),(R u34 Z1716 34),(R u86 Z2794 86),Z3868⟩,⟨Z937,(R u98 Z1949 98),(R (R Z3013 u90 90) u114 114),Z3985⟩⟩,⟨⟨⟨Z172,(R Z4132 u109 109),Z172,Z172⟩,(R u18 Z1293 18),(R (R Z2272 u107 107) u112 112),Z3506⟩,⟨Z472,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3758⟩,⟨Z701,Z1769,Z2872,Z3896⟩,⟨(R (R Z1044 u22 22) u23 23),(R u48 Z2019 48),(R (R Z3119 u123 123) u128 128),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4162,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1370,(R u48 Z2342 48),Z3593⟩,⟨(R u79 Z544 79),Z1536,Z2690,Z3799⟩,⟨(R u111 (R u79 Z768 79) 111),(R u98 Z1836 98),Z2920,Z3918⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2076,(R Z3229 u128 128),Z4061⟩⟩,⟨⟨(R u87 Z332 87),Z1407,(R u48 (R Z2459 u47 47) 48),Z3635⟩,⟨Z603,Z1629,(R (R Z2750 u119 119) u125 125),Z3835⟩,⟨(R u79 Z808 79),Z1905,Z2966,Z3941⟩,⟨Z1199,(R u98 Z2148 98),Z3318,(R Z4081 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4095,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u87 (R u86 Z1210 86) 87),(R u98 Z2158 98),Z3327⟩,⟨Z362,Z1414,Z2511,Z3651⟩,⟨Z615,Z1649,Z2761,Z3847⟩,⟨Z817,(R u34 Z1916 34),Z2977,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4119 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1259,Z2233,Z3449⟩,⟨(R u65 Z437 65),(R Z1469 u61 61),(R Z2615 u59 59),Z3724⟩,⟨(R u79 Z656 79),(R u98 Z1736 98),(R u63 Z2814 63),Z3877⟩,⟨(R u87 Z962 87),Z1971,Z3086,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4149,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨Z512,Z1510,Z2655,Z3763⟩,⟨Z719,(R u34 Z1802 34),Z2883,Z3904⟩,⟨(R u86 Z1057 86),(R u48 Z2029 48),(R Z3198 u61 61),Z4047⟩⟩,⟨⟨⟨Z275,Z4167,Z275,Z275⟩,(R (R Z1392 u95 95) u123 123),Z2354,Z3610⟩,⟨Z571,(R Z1549 u90 90),Z2703,Z3808⟩,⟨(R u48 Z790 48),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3926⟩,⟨(R u86 Z1126 86),Z2089,(R u63 Z3265 63),(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4103 u103 103) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1217 87),Z2174,Z3337⟩,⟨Z400,Z1427,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3672⟩,⟨Z624,(R (R Z1657 u95 95) u128 128),(R Z2779 u22 22),Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),Z1929,Z2989,Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4123 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1277,(R u48 Z2241 48),Z3488⟩,⟨(R u65 Z447 65),Z1478,(R Z2620 u59 59),Z3735⟩,⟨Z674,Z1751,Z2859,Z3881⟩,⟨(R u18 Z972 18),(R Z1983 u47 47),(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1344,Z2329,Z3574⟩,⟨Z521,Z1519,Z2666,Z3774⟩,⟨(R u79 Z752 79),(R u34 Z1813 34),Z2904,Z3910⟩,⟨(R u87 Z1065 87),(R (R Z2058 u103 103) u112 112),Z3220,Z4051⟩⟩,⟨⟨Z300,Z1397,(R u48 Z2446 48),Z3616⟩,⟨Z588,(R (R Z1574 u15 15) u23 23),(R Z2721 u61 61),Z3823⟩,⟨Z794,Z1856,Z2958,Z3932⟩,⟨(R u87 Z1167 87),(R u34 Z2122 34),(R u63 Z3269 63),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4109 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u86 Z1224 86),(R (R Z2193 u47 47) u59 59),Z3384⟩,⟨Z406,(R (R Z1442 u84 84) u90 90),(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨Z637,(R u34 (R u1 Z1669 1) 34),(R u86 Z2788 86),Z3863⟩,⟨Z917,(R u98 Z1942 98),Z2994,Z3959⟩⟩,⟨⟨⟨Z146,(R Z4129 u109 109),Z146,Z146⟩,(R (R Z1285 u81 81) u90 90),Z2269,Z3496⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3741⟩,⟨Z694,Z1764,Z2866,Z3885⟩,⟨(R u18 Z985 18),Z2014,Z3112,Z4036⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4159,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1366 u59 59),(R u48 Z2333 48),Z3582⟩,⟨(R u79 Z539 79),Z1530,Z2678,Z3789⟩,⟨(R u111 (R u79 Z759 79) 111),(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z3915⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2067,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u79 Z328 79),Z1402,(R u48 (R Z2456 u47 47) 48),Z3620⟩,⟨Z597,Z1618,Z2733,Z3830⟩,⟨(R u79 Z804 79),Z1875,(R Z2962 u123 123),Z3937⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u34 Z2132 34),(R u63 Z3273 63),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4113 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1247,(R u48 Z2224 48),Z3418⟩,⟨(R u1 Z423 1),Z1452,Z2597,Z3718⟩,⟨(R u79 Z646 79),(R u34 Z1719 34),(R u86 Z2795 86),Z3873⟩,⟨(R Z938 u23 23),Z1959,(R (R Z3015 u90 90) u114 114),Z3987⟩⟩,⟨⟨⟨Z185,Z4141,Z185,Z185⟩,(R u18 Z1297 18),(R (R Z2274 u107 107) u112 112),Z3517⟩,⟨(R Z483 u2 2),Z1500,Z2647,Z3759⟩,⟨Z704,Z1770,Z2875,Z3898⟩,⟨(R (R Z1046 u22 22) u23 23),(R u48 Z2020 48),(R (R Z3120 u123 123) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4163,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1375,(R u48 Z2343 48),Z3595⟩,⟨Z546,(R u86 Z1540 86),(R (R Z2696 u84 84) u114 114),Z3800⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1837 98),Z2922,Z3920⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2077,(R u63 Z3234 63),Z4062⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1410,(R u48 (R Z2460 u47 47) 48),Z3637⟩,⟨Z608,Z1630,(R (R Z2752 u119 119) u125 125),Z3837⟩,⟨(R u79 Z809 79),(R u34 Z1906 34),Z2968,Z3944⟩,⟨Z1200,(R u98 Z2151 98),Z3319,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4097,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u87 (R u86 Z1211 86) 87),(R u98 Z2160 98),Z3328⟩,⟨Z365,Z1415,Z2512,Z3654⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),Z2767,Z3848⟩,⟨(R Z829 u112 112),(R u34 Z1918 34),Z2978,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4120 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1260,(R u48 Z2235 48),Z3451⟩,⟨(R u65 Z440 65),(R Z1470 u61 61),(R Z2616 u59 59),Z3726⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),(R u63 Z2817 63),Z3878⟩,⟨Z963,Z1974,Z3087,Z4005⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4151,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1308 18),(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z515,Z1512,Z2657,Z3764⟩,⟨Z720,(R u34 Z1810 34),Z2884,(R Z3906 u103 103)⟩,⟨(R u86 Z1058 86),(R u48 Z2031 48),(R Z3199 u61 61),Z4048⟩⟩,⟨⟨Z277,(R (R Z1393 u95 95) u123 123),Z2374,Z3613⟩,⟨Z575,(R u63 Z1557 63),Z2704,Z3809⟩,⟨Z791,Z1852,(R (R Z2938 u59 59) u61 61),(R Z3928 u103 103)⟩,⟨(R u87 Z1156 87),(R (R (R Z2111 u97 97) u107 107) u109 109),(R u63 Z3266 63),(R Z4068 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4104 u103 103) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1218 87),Z2179,Z3339⟩,⟨Z401,Z1430,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3680⟩,⟨Z625,(R u34 (R u1 Z1663 1) 34),Z2781,Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z2990,Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4125 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1280,(R u48 Z2242 48),Z3489⟩,⟨(R u65 Z449 65),Z1479,Z2624,Z3737⟩,⟨Z675,Z1752,Z2860,Z3882⟩,⟨(R u18 Z974 18),(R Z1984 u47 47),(R Z3094 u59 59),Z4015⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1358,(R u48 Z2330 48),Z3575⟩,⟨Z522,(R Z1525 u22 22),Z2670,Z3784⟩,⟨(R u111 (R u79 Z754 79) 111),(R u34 Z1815 34),(R (R Z2906 u119 119) u128 128),Z3912⟩,⟨Z1069,(R (R Z2059 u103 103) u112 112),Z3221,(R Z4053 u103 103)⟩⟩,⟨⟨Z304,Z1399,(R u48 Z2448 48),Z3617⟩,⟨Z590,Z1606,(R Z2722 u61 61),Z3826⟩,⟨(R u48 Z795 48),Z1860,(R (R Z2959 u123 123) u125 125),Z3934⟩,⟨(R (R u87 Z1176 87) u95 95),(R u34 Z2125 34),(R u63 (R u48 Z3270 48) 63),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4110 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1228,(R (R Z2195 u47 47) u59 59),Z3399⟩,⟨(R u1 Z415 1),(R (R Z1444 u84 84) u90 90),(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨Z638,(R u34 Z1714 34),(R u86 Z2789 86),Z3864⟩,⟨Z925,(R u98 Z1943 98),Z2997,Z3960⟩⟩,⟨⟨⟨Z158,(R Z4130 u109 109),Z158,Z158⟩,(R (R Z1286 u81 81) u90 90),(R (R Z2270 u107 107) u112 112),Z3498⟩,⟨Z460,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3745⟩,⟨Z695,Z1765,Z2869,Z3886⟩,⟨(R u18 Z986 18),(R u48 Z2016 48),Z3113,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1367 u59 59),Z2339,Z3589⟩,⟨Z541,(R u86 Z1534 86),Z2679,Z3791⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 Z1828 98),(R Z2911 u128 128),Z3916⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2070,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u87 Z329 87),Z1404,(R u48 (R Z2457 u47 47) 48),Z3632⟩,⟨Z598,Z1620,(R (R Z2747 u119 119) u125 125),Z3831⟩,⟨(R u79 Z805 79),(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R Z2964 u123 123) u125 125),Z3938⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u34 Z2134 34),(R u63 (R u48 Z3274 48) 63),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4114 u107 107) u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1248,(R u48 Z2228 48),Z3434⟩,⟨(R u1 Z424 1),Z1453,Z2600,Z3719⟩,⟨(R u79 Z647 79),(R u34 Z1724 34),(R u86 Z2799 86),Z3874⟩,⟨(R Z940 u23 23),Z1961,(R (R Z3016 u90 90) u114 114),Z3989⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4143,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z1299 18),Z2281,Z3524⟩,⟨Z486,Z1501,Z2652,Z3760⟩,⟨Z705,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2878,Z3901⟩,⟨(R u87 (R u86 Z1051 86) 87),Z2021,(R (R Z3122 u123 123) u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4164,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1381,(R u48 Z2344 48),Z3596⟩,⟨(R u79 Z550 79),(R u86 Z1541 86),(R (R Z2697 u84 84) u114 114),Z3801⟩,⟨Z777,(R u98 Z1838 98),Z2932,Z3923⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2080,(R u63 Z3236 63),Z4063⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1411,(R u48 Z2461 48),Z3639⟩,⟨Z612,Z1631,Z2753,Z3840⟩,⟨(R u79 Z811 79),(R u34 Z1910 34),Z2969,Z3945⟩,⟨Z1201,(R u98 Z2152 98),Z3321,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
