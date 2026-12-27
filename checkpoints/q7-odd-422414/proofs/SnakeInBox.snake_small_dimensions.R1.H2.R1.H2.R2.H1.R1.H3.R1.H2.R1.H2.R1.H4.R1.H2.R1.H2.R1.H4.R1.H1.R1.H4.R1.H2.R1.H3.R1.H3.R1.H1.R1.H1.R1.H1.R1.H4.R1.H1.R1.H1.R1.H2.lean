import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119858981978166) (lf 155655) (lf 155655)) (lf 11879653543) (lf 129207314800843) (lf 13577380161132188794928)) (node (lf 3154239499) (lf 96768768655502) (lf 123709085556881) (lf 3326211)) (node (lf 47830433718291) (lf 16443154581) (lf 16711852185) (lf 3260741)) (node (lf 1288081172622163990) (lf 103916399599773) (lf 1892455) (lf 3309941))) (node (node (node (lf 10134610055) (lf 1523770) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 13758980237) (lf 16443662563)) (node (lf 927820697673220230) (lf 97318524493969) (lf 12470404365078758055954) (lf 3408159)) (node (lf 118209782161559) (lf 101167352037526) (lf 14832853195) (lf 3359063)) (node (lf 2214830097) (lf 1630279) (lf 66527500755017) (lf 3506559))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 114912858267791) (lf 136355885252788)) (node (lf 1812111379) (lf 63225610002451) (lf 7852433491) (lf 3309867)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 123709890928797) (lf 3440993)) (node (lf 1482921) (lf 127007486173319) (lf 1080992019110232232) (lf 1179664))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 26941189349415) (lf 62128917192781) (lf 133056612221114)) (node (lf 14161436819) (lf 3825639475) (lf 14430134471) (lf 3506487)) (node (lf 120407060603019) (lf 1414163272302936090) (lf 12987084341976450695248) (lf 3342697)) (node (lf 127005875314855) (lf 15638077641) (lf 1941613) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 1053962173263995018) (lf 132506990739664)) (node (lf 5301723143) (lf 3288719401) (lf 132505178546321) (lf 3514795)) (node (lf 47832447000599) (lf 31339772796951) (lf 16711753881) (lf 3211591)) (node (lf 1318945) (lf 4094042145) (lf 1612345298024710182) (lf 3424633))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 10994736881380184383498) (lf 15906611405) (lf 133605898215603)) (node (lf 97316511015049) (lf 132503030800529) (lf 118211795902611) (lf 3522847)) (node (lf 963853893275631750) (lf 3825655849) (lf 53332555817045) (lf 3490135)) (node (lf 6509830161) (lf 47834057990151) (lf 13282160193960348811304) (lf 95667175669776))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 114363102478478) (lf 1693423836756607032)) (node (lf 5570224147) (lf 11289920815357093109778) (lf 1745107) (lf 3457327)) (node (lf 3959660571) (lf 136901614182553) (lf 1008927827197264028) (lf 3162467)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 59930565173291) (lf 113259898847256))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 101553310987325458780586000) (lf 8658034785)) (node (lf 99516071190675) (lf 7852204085) (lf 118211594469526) (lf 3506491)) (node (lf 1286173) (lf 12550824107) (lf 15101305041) (lf 3178861)) (node (lf 127005875298439) (lf 50033081294923) (lf 1639371844329504812) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 6241755211) (lf 132506722107568)) (node (lf 96216999387275) (lf 3288702993) (lf 50033618231379) (lf 3178773)) (node (lf 5838659591) (lf 1396146124410372118) (lf 1117015867118911640) (lf 3440975)) (node (lf 6509830173) (lf 1441222253529727008) (lf 127558852821158) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 136353267253326) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 1695823) (lf 66528306159669)) (node (lf 114910844559497) (lf 1080961229026295952) (lf 133605092909203) (lf 3260709)) (node (lf 10330428900450345598996) (lf 3825639449) (lf 53332555702301) (lf 3440987)) (node (lf 123705863905425) (lf 12027736546106405347334) (lf 132506789404873) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 1785946) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 53331750412365) (lf 16712016057)) (node (lf 10403094675) (lf 102816485367955) (lf 1745045) (lf 3162419)) (node (lf 6107127827) (lf 1116994424494424216) (lf 794719) (lf 3408231)) (node (lf 56628540203047) (lf 7047094345) (lf 1630361895557480490) (lf 126454038577176))) (node (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 114912858316945) (lf 1056865)) (node (lf 117110136283283) (lf 12685058227) (lf 15101255881) (lf 3375425)) (node (lf 8117414157133615939724) (lf 1548349) (lf 63229100089443) (lf 3375473)) (node (lf 1384489) (lf 58829174300683) (lf 131957302050988) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 7315628109) (lf 1666395641519816786)) (node (lf 113811198713999) (lf 7583703057) (lf 63228026216531) (lf 3490073)) (node (lf 100615582834835) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3244369)) (node (lf 6509830161) (lf 1679561) (lf 1908841) (lf 3383707))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (lf 1053944579064430763) (lf 12322848423588720623686) (lf 136905641320629)) (node (lf 7674638247921714299016) (lf 63225610018867) (lf 1089988771796639890) (lf 3211559)) (node (lf 10268893321) (lf 8120639513) (lf 123709890977997) (lf 3244381)) (node (lf 368681) (lf 113812943986823) (lf 136905372803273) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 133055940280416) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 44535523123217) (lf 1990843)) (node (lf 12013723795) (lf 133602945163411) (lf 1540282755446358086) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 33539064422427) (lf 6376054863) (lf 3539303)) (node (lf 10847144912192706764806) (lf 1646791) (lf 15772442795) (lf 136349643374616))) (node (node (node (lf 1140973579) (lf 2031736) (lf 1140973579) (lf 1140973579)) (lf 792729753094504590) (lf 132506252353743) (lf 3227907)) (node (lf 954862087250813074) (lf 12416622741) (lf 14430052505) (lf 3547567)) (node (lf 2214813711) (lf 4094074909) (lf 133606435250403) (lf 3424627)) (node (lf 3825606697) (lf 120410416455883) (lf 62129722695761) (lf 1425454))))) (node (node (node (node (node (lf 141838208024582) (lf 123157516910646) (lf 141838208024582) (lf 141838208024582)) (lf 12416524455) (lf 120410416439435) (lf 13577380161131920359472)) (node (lf 5301723147) (lf 96218677297294) (lf 132505178579089) (lf 3350935)) (node (lf 1677910023) (lf 9002857885867424759956) (lf 16711950537) (lf 3293509)) (node (lf 1288081172622163982) (lf 103916332548268) (lf 1612345848116297798) (lf 3342709))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 58827831861259) (lf 14832771277) (lf 16443662515)) (node (lf 1187857) (lf 132503030849705) (lf 12470512451469814947858) (lf 3440927)) (node (lf 118209782145171) (lf 100617260679318) (lf 14698504347) (lf 3408215)) (node (lf 6509830173) (lf 47834058006599) (lf 66527500754985) (lf 3539327))) (node (node (node (lf 5033385995) (lf 1753174) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 113813078204559) (lf 2039929)) (node (lf 3422724115) (lf 63225878437907) (lf 7852499029) (lf 3359023)) (node (lf 1269787) (lf 136901614297257) (lf 123709890863261) (lf 3490145)) (node (lf 1482925) (lf 127008023044231) (lf 1117020816129196200) (lf 85772107743256))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 26941189349391) (lf 62128917192777) (lf 1056863)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 14430134423) (lf 3522871)) (node (lf 120409073868947) (lf 1414162721943142426) (lf 12987084341976450695200) (lf 3359083)) (node (lf 100617059360903) (lf 1908937) (lf 62129722712141) (lf 117658213859356)))) (node (node (node (node (lf 9799024774) (lf 136351656640566) (lf 9799024774) (lf 9799024774)) (lf 11879653513) (lf 1053962173398212746) (lf 132506990739632)) (node (lf 43433863536647) (lf 3288719377) (lf 132506252353681) (lf 3547567)) (node (lf 3691175955) (lf 1396146674501828646) (lf 1117015867253227720) (lf 3342663)) (node (lf 2214830105) (lf 3825606689) (lf 128108608643239) (lf 3449251))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 14832738445) (lf 1099011914909499570)) (node (lf 97317584773263) (lf 797232803100295312) (lf 133604958691475) (lf 3178789)) (node (lf 963870386017198226) (lf 3825655833) (lf 53332555817037) (lf 3539287)) (node (lf 88521223381137) (lf 56630151012359) (lf 13282196222757367775272) (lf 100065222246416))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 114363102445710) (lf 1693423836756508728)) (node (lf 3422773267) (lf 102816619602099) (lf 14832804051) (lf 3506479)) (node (lf 6107144219) (lf 833265998702641304) (lf 6510338139) (lf 3309923)) (node (lf 56628003282983) (lf 1035945575462789254) (lf 1630362445917470794) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 101553901283135817486237712) (lf 1056889)) (node (lf 117108257235091) (lf 4094074901) (lf 15101255893) (lf 3522875)) (node (lf 6936696433977169445004) (lf 12550824091) (lf 15101206689) (lf 3244397)) (node (lf 819750800968704134) (lf 58829979623499) (lf 132507057873101) (lf 128653330300956)))) (node (node (node (node (lf 1543626759) (lf 119859250413626) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 7315497035) (lf 1990771)) (node (lf 113809185431691) (lf 7583703085) (lf 63227757764691) (lf 3277077)) (node (lf 5838921751) (lf 101717107957927) (lf 1794139) (lf 3457359)) (node (lf 270361) (lf 1441222253529661472) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 1687630) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 44535523139599) (lf 1675403390463148084)) (node (lf 114910844690577) (lf 1080961228892078224) (lf 133605361344659) (lf 3309861)) (node (lf 10330428900450345598984) (lf 8120639541) (lf 12839352759550854397980) (lf 3490139)) (node (lf 88521156264080) (lf 12027736550504451858438) (lf 132506789404841) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 126458870415456) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 62127843434573) (lf 136905574121656)) (node (lf 12013707411) (lf 133602810945683) (lf 14832803989) (lf 3277107)) (node (lf 3959644171) (lf 1531963) (lf 6376087639) (lf 3424615)) (node (lf 56628003266567) (lf 5436416009) (lf 15906726091) (lf 128653061865496))) (node (node (node (lf 918828892453707914) (lf 1966192) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510351) (lf 123709085573321) (lf 3162371)) (node (lf 99516339658901) (lf 12148170901) (lf 16711950551) (lf 3440961)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 194620672491619) (lf 3457393)) (node (lf 3288670247) (lf 12175256455500821782538) (lf 130307833036972) (lf 1277980)))) (node (node (node (node (lf 4764917767) (lf 131953878499386) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 14027432139) (lf 1666395641519816754)) (node (lf 113811198697611) (lf 91882494582086001678942224) (lf 50033618214931) (lf 3522841)) (node (lf 118207768879251) (lf 101167352135846) (lf 12765570287955625000986) (lf 3342673)) (node (lf 794657) (lf 1745097) (lf 66528037642343) (lf 3408255))) (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 1053937981860438154) (lf 12322848423588720623630) (lf 136905641074869)) (node (lf 7674638256168252850316) (lf 63225475784723) (lf 1089990970819895442) (lf 3309863)) (node (lf 10805780629) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3342685)) (node (lf 434217) (lf 127008023060679) (lf 136905372803241) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 62128917192783) (lf 1925339)) (node (lf 14161207443) (lf 1089971177462849682) (lf 1540282755446358038) (lf 3408183)) (node (lf 102814874558611) (lf 32439015923739) (lf 778327) (lf 3178857)) (node (lf 100617059377319) (lf 15638012103) (lf 129207851638955) (lf 1245208))) (node (node (lf 1140973575) (lf 96768768688294) (lf 123709085573265) (lf 3260675)) (node (lf 954862087519273109) (lf 16443187381) (lf 16711868569) (lf 3178821)) (node (lf 2214780943) (lf 4094009373) (lf 15705358563) (lf 3178869)) (node (lf 3288670217) (lf 129206509478091) (lf 62129722695729) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 11342766217) (lf 129206509461643) (lf 132507057856689)) (node (lf 43433863536651) (lf 1450033) (lf 132506252353737) (lf 3449251)) (node (lf 3691192343) (lf 1499191) (lf 15101141145) (lf 3342661)) (node (lf 1288081172622131214) (lf 4094107697) (lf 1612345848116297766) (lf 3252619))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 10994520702001000833034) (lf 15906513101) (lf 16309313715)) (node (lf 44531361898505) (lf 132503030849681) (lf 120410953392339) (lf 3473695)) (node (lf 118209782145159) (lf 1515577) (lf 990912328639266970) (lf 3424599)) (node (lf 53328528744465) (lf 56630687899719) (lf 66528037642313) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 123159932829786) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 114363102478534) (lf 1693423836756607080)) (node (lf 1812127763) (lf 11289668611578937106450) (lf 6241820693) (lf 3408175)) (node (lf 1946378259) (lf 136901614297241) (lf 1008927827197329612) (lf 3514795)) (node (lf 12081004712) (lf 1035945575865450695) (lf 1117024664621220008) (lf 100065759117336))) (node (node (node (lf 112710479093899) (lf 136354877866086) (lf 112710479093899) (lf 112710479093899)) (lf 26941189316623) (lf 53331750363153) (lf 25636634718)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 14430036119) (lf 3211577)) (node (lf 120409073868939) (lf 12685107379) (lf 106390194929471084095471648) (lf 3391851)) (node (lf 127005875364007) (lf 1646729) (lf 62129722712109) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 1679437) (lf 1085497268139327664)) (node (lf 5301985295) (lf 7583703087) (lf 8855446076609772716176) (lf 3383707)) (node (lf 5838659603) (lf 1396146674501828630) (lf 1008923978503880856) (lf 3293515)) (node (lf 2214830097) (lf 1441184869865881632) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 15906480269) (lf 2007157)) (node (lf 97317584773261) (lf 1080961229026328744) (lf 133605361377491) (lf 3195173)) (node (lf 963870386017198214) (lf 8120639543) (lf 53332555816989) (lf 3359067)) (node (lf 123705863938201) (lf 56630687883271) (lf 13282196226605859799080) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 133055537627226) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 113813011087502) (lf 16712114409)) (node (lf 5570256915) (lf 100617462112403) (lf 1810645) (lf 3522863)) (node (lf 50031738724379) (lf 1116994424628740248) (lf 6510338135) (lf 3342691)) (node (lf 56628540153895) (lf 5436416071) (lf 1630362445917470762) (lf 119856968712216))) (node (node (node (lf 112711552868493) (lf 1917034) (lf 112711552868493) (lf 112711552868493)) (lf 1360113478899384334) (lf 123709085573325) (lf 8657969249)) (node (lf 99516339626131) (lf 7852236853) (lf 16711868629) (lf 3277117)) (node (lf 8117288054694580748428) (lf 12550758555) (lf 123709823778976) (lf 3342701)) (node (lf 1035923583082487942) (lf 58829979639883) (lf 132507057873069) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 123157785346106) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 6241787981) (lf 64329148424243)) (node (lf 96216999387271) (lf 3288670225) (lf 63228026200147) (lf 3211543)) (node (lf 47832446984199) (lf 101717107957911) (lf 51133398278171) (lf 3490127)) (node (lf 6509830169) (lf 1441222253261226016) (lf 127558852591782) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 119861129461846) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 44535523106831) (lf 1675405039931916340)) (node (lf 6493974569610265067656) (lf 1466419) (lf 1089990970954121427) (lf 3326245)) (node (lf 10268893333) (lf 3825541145) (lf 12839366271999003951132) (lf 3539291)) (node (lf 123156108116120) (lf 118211393167559) (lf 136904835915977) (lf 123154966773776))) (node (node (node (lf 11476885643) (lf 128657893703776) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 53331750412361) (lf 1990891)) (node (lf 14161191059) (lf 102816619585683) (lf 1761367) (lf 3309875)) (node (lf 6107127819) (lf 33539064487979) (lf 6376087631) (lf 3457383)) (node (lf 10846928735012546469894) (lf 7047028745) (lf 15906726059) (lf 131951596797976))) (node (node (node (lf 918828892453732493) (lf 136355683172466) (lf 918828892453732493) (lf 918828892453732493)) (lf 97318524477583) (lf 132505178595529) (lf 3187075)) (node (lf 117108525703317) (lf 16443154611) (lf 15101255833) (lf 3506497)) (node (lf 8117414157133615890572) (lf 4094124077) (lf 194621209362531) (lf 3482023)) (node (lf 3825541159) (lf 12175328513094859710474) (lf 131957301805228) (lf 131953073193006)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 14832738507) (lf 1666395641519685682)) (node (lf 113811198697607) (lf 97318524526737) (lf 63227757748243) (lf 3244315)) (node (lf 100615582834823) (lf 101167352135830) (lf 12765570287955624935450) (lf 3277139)) (node (lf 2214830105) (lf 1745101) (lf 62129454243913) (lf 3441023))) (node (node (node (lf 2885804043) (lf 131955757547606) (lf 2885804043) (lf 2885804043)) (lf 1053944578930204810) (lf 12322848423588720590862) (lf 136355885498580)) (node (lf 7674638256168252850312) (lf 32439284424723) (lf 1744981) (lf 3162411)) (node (lf 101715094446217) (lf 101717107974297) (lf 121510733455517) (lf 3318163)) (node (lf 160532187676712) (lf 127008023109831) (lf 136904835670185) (lf 133050571571216))) (node (node (node (lf 86321394720907) (lf 1835104) (lf 86321394720907) (lf 86321394720907)) (lf 8707709976289488486540) (lf 53331750412305) (lf 1925307)) (node (lf 12013756563) (lf 1089973376486105234) (lf 1540282755446259734) (lf 3424567)) (node (lf 120407060603027) (lf 1414163272303001642) (lf 778319) (lf 3211625)) (node (lf 127005338443943) (lf 13490512009) (lf 15772246187) (lf 100066027552796))) (node (node (lf 3154255887) (lf 792729753094504590) (lf 132505178595473) (lf 3285391)) (node (lf 1237015) (lf 12685058197) (lf 16711950549) (lf 3195205)) (node (lf 1812127759) (lf 11658617006051033448476) (lf 16242229475) (lf 3228021)) (node (lf 7046832169) (lf 113813212455051) (lf 62129454063665) (lf 113261912113206))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 15637749927) (lf 1053955576194228362) (lf 132506789224625)) (node (lf 3154239495) (lf 3288719405) (lf 123709085524113) (lf 3482023)) (node (lf 5838675991) (lf 31339772796967) (lf 16711950489) (lf 3162439)) (node (lf 1288081172219478030) (lf 4094107681) (lf 1612345848116068390) (lf 3375481))) (node (node (node (lf 11208417415) (lf 123159127523406) (lf 11208417415) (lf 11208417415)) (lf 10994736874783114616842) (lf 14027432077) (lf 16309182643)) (node (lf 44533509398543) (lf 132503030833297) (lf 133605092925651) (lf 3490079)) (node (lf 819738705199775878) (lf 3825655861) (lf 1810525) (lf 3473751)) (node (lf 6509830169) (lf 56630687948871) (lf 66528037642281) (lf 85771570872336))) (node (node (node (lf 9597722763) (lf 126458467762266) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 936862535504150670) (lf 13872528070710125199416)) (node (lf 3422740499) (lf 11289920813158069854226) (lf 7852433429) (lf 3440943)) (node (lf 1946378251) (lf 136901614280857) (lf 1008927827197329564) (lf 3539297)) (node (lf 1368103) (lf 963883583378350214) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 112711552835723) (lf 1884262) (lf 112711552835723) (lf 112711552835723)) (lf 25841409253391) (lf 62128917192721) (lf 8658034801)) (node (lf 86321931657363) (lf 4094107701) (lf 118211661586583) (lf 3391803)) (node (lf 981886983751221386) (lf 12685107371) (lf 12987084341976450596896) (lf 3457387)) (node (lf 127005338427527) (lf 1663051) (lf 1639370194860736556) (lf 123155772080156)))) (node (node (node (node (lf 1006706695) (lf 113262180548666) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 5436448843) (lf 132506990543024)) (node (lf 81605370723237347941498886) (lf 62125695688721) (lf 1728595) (lf 3244303)) (node (lf 3691175943) (lf 1396146674501730326) (lf 1117010369560772760) (lf 3342667)) (node (lf 270365) (lf 1441222253529727024) (lf 127558852821190) (lf 3539321))) (node (node (node (lf 84122371432583) (lf 133054732320846) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 8707854109071898132620) (lf 66528306159701)) (node (lf 114910844559501) (lf 1080961229026328720) (lf 120410953375891) (lf 3227941)) (node (lf 1253401) (lf 66524279136281) (lf 53332555767837) (lf 3391835)) (node (lf 123705863938193) (lf 12027664488512367419398) (lf 136905372803303) (lf 113259361976336))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 1712209) (lf 16712114361)) (node (lf 10134659219) (lf 133602945179827) (lf 2007253) (lf 3211569)) (node (lf 3959644179) (lf 1116994424628641944) (lf 6510338127) (lf 3359079)) (node (lf 30239724199943) (lf 7047028807) (lf 1630362445917274154) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 133057014022256) (lf 112711552966797) (lf 112711552966797)) (lf 1360112928808026126) (lf 132505178595533) (lf 1056881)) (node (lf 117108525670547) (lf 12416622771) (lf 14430150809) (lf 3350935)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 1859683) (lf 3285391)) (node (lf 1035927981128999046) (lf 50033081278475) (lf 132507057627309) (lf 133051376877596)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315529805) (lf 63228563054643)) (node (lf 113809185431687) (lf 7583703081) (lf 63227623530515) (lf 3375385)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 51133398212635) (lf 3539279)) (node (lf 270353) (lf 178126521466952) (lf 127008761233574) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 123159664394326) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 43435743043599) (lf 136905641320661)) (node (lf 7674566190327676371080) (lf 32439284441139) (lf 981902380739747986) (lf 3162407)) (node (lf 10805780631) (lf 8120639529) (lf 123709890978005) (lf 3178845)) (node (lf 123156108083344) (lf 127007486189767) (lf 136904835915945) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 131956428636256) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 62127843434569) (lf 1990875)) (node (lf 10403111059) (lf 133603213631667) (lf 47834326425623) (lf 3326259)) (node (lf 6107389979) (lf 33539064487963) (lf 778331) (lf 3506535)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 130307900137643) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 1982578) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 114912858284177) (lf 3195139)) (node (lf 954848893111279762) (lf 12685090997) (lf 16711868617) (lf 3522881)) (node (lf 2214813719) (lf 4094124061) (lf 194621209395299) (lf 3391859)) (node (lf 7046766631) (lf 12175328519691929477130) (lf 1974385) (lf 136351119769646)))) (node (node (node (node (lf 13355786375) (lf 136351925076026) (lf 13355786375) (lf 13355786375)) (lf 58827831894059) (lf 15906480331) (lf 1666395090623021106)) (node (lf 783705509597364358) (lf 132503030849709) (lf 63228026183699) (lf 3359007)) (node (lf 118207768879239) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3342675)) (node (lf 53328528777241) (lf 14228750536) (lf 62129454243881) (lf 3473791))) (node (node (node (lf 5033287691) (lf 133055269191766) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 12322848423038629232654) (lf 134706416484532)) (node (lf 1204243) (lf 63225878470707) (lf 6241820755) (lf 3244331)) (node (lf 12416458905) (lf 136901614297269) (lf 121510733389981) (lf 3375457)) (node (lf 1417385) (lf 118211393151111) (lf 1117024664621465800) (lf 136349106503696))) (node (node (node (lf 95117487743115) (lf 128658296356966) (lf 95117487743115) (lf 95117487743115)) (lf 1433647) (lf 62127843434513) (lf 1794235)) (node (lf 14161240211) (lf 1482805) (lf 12617996332616565440534) (lf 3473719)) (node (lf 102814874558603) (lf 1414163272303001626) (lf 1843297) (lf 3309929)) (node (lf 100616656707719) (lf 1712329) (lf 1062978719843958954) (lf 102265050841116))) (node (node (lf 5301739535) (lf 96768768688270) (lf 132506252353741) (lf 3293443)) (node (lf 1677910035) (lf 16443220149) (lf 15101239449) (lf 3227973)) (node (lf 1288047087359016974) (lf 103916399665309) (lf 16242262243) (lf 3277173)) (node (lf 7046897705) (lf 120410282221707) (lf 13577380161132188991536) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea614c828d0f51 0x112243dc3df073d 0x160a43ec44d07ae 0x1f4135487f8742) (w 0x1d3e3cc874e9103 0x1bc434fc7990d3d 0x1b1a442c1811107 0x166c42d46c78f16)) (q (w 0x1e64378488790a6 0x222e0ab81809113 0x264446c4710891 0x1bde34586f6911f) (w 0x1a9c1ca86890de9 0x224e3c587889123 0x55c40a46f38de6 0x225e2bc858e912b))) (q (q (w 0x1b0a27cc4f9073d 0x1e2c3a046c38f32 0x1d0632485670f12 0x19123c4c5510acd) (w 0x55c40b48998b36 0x1a7c39f489b908e 0x227e3d08664913b 0x228e35388a18d12)) (q (w 0x1e5c33248a5830a 0x229e3c3868d8d1a 0x1cfa454c7990f0d 0x1e643cb48ab8f32) (w 0x159c456c6650e7e 0x1c0c39e86b2915f 0x1922458c397037a 0x1a1c3aa48b3914e)))) (q (q (q (w 0xc7245bc589116b 0x229c44c48b98406 0x22a645486d89177 0x171245ec3250639) (w 0x106c43d48bf840e 0x1dc2461c44b1183 0x199430187970f32 0xe6420448c58b36)) (q (w 0x11c423b839e918f 0x1aa634586a888ef 0x179c35787850ed5 0x8d414148c9837a) (w 0x23360e882689197 0x1e8a467c28d0729 0x1a92468c6650d16 0x1fb2469c6c90eea))) (q (q (w 0xe8422548d586ee 0x236607e831c91af 0x159a46dc1c70645 0x60a0d2c467034a) (w 0x230c22648dd82ae 0x237e10f826a9187 0x23860cd81970f69 0x211a471c73f0acd)) (q (w 0x112a472c835077a 0x1e4436848e788f6 0x6f416386ab0da3 0x23ae196830a91d3) (w 0x182a17dc2fb0c81 0x612320c611084a 0x2302476c195020a 0x1e1437f48c18992))))) (q (q (q (q (w 0x23c60f2859091df 0x1d0a479c3410281 0x1bd637a87438e8a 0x1dd438948f58aca) (w 0x1c563a2871491ef 0x1cb2342c6850db9 0x23ee39f88f98f32 0x1b9a374c6890dd1)) (q (w 0x23fe35088fd8f2a 0x2a374c6e90e65 0xe4a480c15b02be 0xef422248f591ea) (w 0x1e763ce86649207 0x13e2468c8d10dc5 0x1a1c36444f989de 0x241e236839e920b))) (q (q (w 0x208a484c55b1085 0x1b62485c55d0ab6 0x243637886d98f32 0x1a8c392c78b0e49) (w 0x1c82488c4dd121f 0x1a1435147218f32 0x1b243ba879e9227 0x245613686c98cca)) (q (w 0xc8a366c68b0d99 0x1c8439f491783ca 0x1a2634486a68e43 0x1a9e401832d10b5) (w 0x6f437287930d59 0x24661a2831c8dcb 0x1ac4164867d0da5 0x246e37d83968cfb)))) (q (q (q (w 0x1a0e0de86830d69 0x1cba35ac6f50725 0x247639186f58f2a 0x244c0bf491f8a36) (w 0x219c2d7887282ff 0x20cc23c88729243 0x249647b86a49247 0x1b72493c8b50e4d)) (q (w 0x14c04f46c78d8e 0xe7a36ec44b088a 0x24a62b68445083a 0x24a2495c9110309) (w 0x1e2c388492988da 0x156c2ab88348e23 0x24be0f28594925b 0x164498c1e50505))) (q (q (w 0x26c22584490796 0x24d61bb87f29267 0x19941c988890f2d 0x183c128827a926f) (w 0x161a49cc479053e 0x22440c2493b8b36 0xcee372833a9123 0x2112372c57110a9)) (q (w 0x9fa49ec7e70296 0x250604d893f8466 0x183623785ef0c19 0x183c30583e10b85) (w 0x1e863a287a09287 0x251608c82d50639 0x251e1ef83e30c21 0x11341ef841b0919)))))) (q (q (q (q (q (w 0x1a1c3b949498896 0x17d621285f48ee7 0x252e1cd839d0919 0x112a3b1c7990ec5) (w 0x7041a647998782 0xa2c1ca434d869e 0x1de63c58778869f 0x11344a6c41b0811)) (q (w 0x1e44339494f8896 0x6f400186ab12a3 0x255610d822112a7 0x1dda4abc62f0c91) (w 0x87c13747778f2a 0x256e196886a92b3 0xc624aec3e70b95 0x19cc001495f856a))) (q (q (w 0xf5c1e546738cea 0x2586014844a8ceb 0x19d622686750891 0x1b124b1c24d0479) (w 0xcb43ec46c58f2a 0x87c3fb49658656 0x11d41cf47f7903e 0x25a615f836292cf)) (q (w 0x1922345c68b0dd5 0x7442c446eb865e 0x1a1e34386de92d7 0x192a36fc4010899) (w 0x5fc186496d8b36 0x1d9a0bfc32f020a 0x94c13f432f8eea 0x80413f424f849e)))) (q (q (q (w 0x1a1e34387548ecf 0x1b6c3aac7950ec9 0x25be23a844a8db7 0xd724b8c5710ba1) (w 0x1b143b249738d16 0x1d9614282808d8b 0x25d63fa828b0f75 0x25d24bbc25f051a)) (q (w 0x198c4b647a98f52 0xed4275839e8cc7 0xf641e4496d89d2 0x13241cf43c989d2) (w 0x112a4b6c4f112da 0x1e2c3a949758046 0x22e645c81ec8f17 0x11224bcc3bd0899))) (q (q (w 0x14e41cf497b809e 0x9c01584e892fb 0x2606266839e92ff 0x260e011802b088d) (w 0xaca4c2c3b50889 0x8342e149878386 0xe7a4c4c6090c1e 0x13a24c5c4eb09e2)) (q (w 0x1b1c134498d877e 0x140c1cf498f861e 0x264e0df83509323 0x25f2265c4cb073d) (w 0x6fc157497d8a6e 0x1a1c18742af8562 0xcbc2e742b18b0e 0x241e23989068d0f))))) (q (q (q (q (w 0x11124cac90504d5 0x22e4191499788f2 0x1b1e363830e9173 0xe5c00189510df5) (w 0xadc15e89528df7 0x1216242839e92a3 0xe644ccc39d0a1d 0x26761ec83c69337)) (q (w 0x152235ac6b50ac5 0x159a2a3c547073a 0x19f40de454988ce 0xa1413f87a88cfb) (w 0x156c0838180933f 0x268e166831c9343 0x158a4d2c7950d41 0x1bd43cd49a7915a))) (q (q (w 0x26ae33285191353 0x26b618689130309 0x187a4d7c4290be5 0xda4d8c5d106b6) (w 0x184200fc01f07ba 0x1c842b343dd8b5e 0x2694397472189ba 0xe5c47787188e5f)) (q (w 0x124437d48ef88d2 0x13fc1cf44918936 0x166430849a58a0a 0xce41ca864b050a) (w 0x264627e89909367 0x1472242c47f0909 0x26ba4dac3ed0296 0x26de308860904ae)))) (q (q (q (w 0x60c44ec89d0acd 0x6024dcc07f08ba 0xef427449bb8292 0x1d9e3b38282937b) (w 0x26fe22580230db9 0x19924bdc05712f5 0x23ec2b1479b8f36 0x228439949c18a36)) (q (w 0x1a04377870e9143 0xc321fac00307ea 0x1e7c33248d191a2 0x1c4e38987750f3f) (w 0x228c0c04775887e 0x2716489830c9387 0x271e26d890f0309 0x60244ec89d0301))) (q (q (w 0x272608989119222 0x16424e5c05d00b5 0x159a4e6c1e10b66 0x8040f649cf88aa) (w 0x19943d0872893a3 0x222a4e9c4dd0f43 0x1e543cd49d59146 0x1c1638283968f2b)) (q (w 0x1e5e3cb88ab0ac1 0x274a394c7450e51 0x1a2c3d148ab8226 0x1b8a4e9c66506c6) (w 0x6c404f46e38df2 0x1124012844493af 0xc424edc47913b3 0x27641e549dd8dc6))))))) (q (q (q (q (q (q (w 0x9c0f649df888a 0x6024f0c31b063a 0x1cf43c049e38226 0x27961cb86330e06) (w 0x16424f3c59b0b05 0x27ae2db89e983c2 0xf1a37fc6ff072d 0x163c4f6c5910056)) (q (w 0x27c61e0859693df 0x22fe2c788bf0b2d 0xd84373c7950dcd 0xd8e0ab83628f2b) (w 0x17024f9c3fb13bd 0x55c28e49f5840e 0x13a4090851093ef 0x1c0e381839693f3))) (q (q (w 0x16b24fdc4830c1d 0x7de2c1858903ee 0x1cca3cbc7970cc9 0x222439647338e8a) (w 0x2226089830c8e5b 0x1d4a373c6e706bd 0x22b42b247118e22 0x19944d4851a8ea7)) (q (w 0x26a6266856c915b 0x18224fec3a70871 0x1fc0c149ff8b5e 0xc74013831a9403) (w 0x226633388989407 0x1baa476c55111d9 0x155c44546eb8cd2 0x69633681a49117)))) (q (q (q (w 0x1c822a4c66d0a91 0x19c435a47218a9a 0x26e62ae89b88d6b 0x270244ec5511139) (w 0xe64494454b8a96 0x238e33588e29253 0xa33fc67f0005 0x19dc00146818d02)) (q (w 0x19e633c80028cef 0x6f2001c67b0005 0x1ab40de467b8d56 0x1ab635781bc8d57) (w 0x6f2357c6b10379 0x1bf41cb41bd8d66 0xe5e38083968d63 0x1a62332c7a30cc9))) (q (q (w 0x1be434d46998e8a 0x1ace3c887488d37 0x1ada37cc7910e0d 0x1e4435e46b78f22) (w 0x19de3c986768d7b 0x1ac2355c7930d55 0x1e143be46b18f26 0x19e63c286788dfb)) (q (w 0x1bfa356c7850d59 0x1dbc00146ff8f0a 0x1abe3b786ae8007 0x1c321cbc76f072d) (w 0x1cf433f47018e7a 0x1c0e39e87028cff 0x1a0236bc6ef0dad 0x156c4f146818dde))))) (q (q (q (q (w 0x1c1e00289328ddf 0x22aa386c1991371 0x249c2c1473d8ab6 0x137c0be843e8e8b) (w 0x1bd439288f70a3e 0x1d263cd879d0f3e 0x18423b7c3ed13f9 0x17cc12b81bf0b86)) (q (w 0xe423c2c9890efb 0x10a4307479186ee 0x16842d188b08f27 0x1c06d88b88f47) (w 0x249e34686f09157 0x277a499c67f0da9 0x1b8c18649b987f2 0x278e48e851e9383))) (q (q (w 0x11144fec0530811 0x95c2f94a058896 0x1a02503c6090c22 0x28260c28111021a) (w 0x282e1d483a30df5 0x12da506c9270729 0x1c4c21d40db81b6 0x283e0d7856c8e27)) (q (w 0x1242508c5430902 0x115e041808908ae 0x284e1ca86f30c95 0x26da50ac6810e3d) (w 0x1141f94a178b5e 0x286e25884e89433 0xe4250ec3c309d1 0x17843074927924e)))) (q (q (q (w 0x141e5844a943f 0x288e2048a2180a6 0x2a512c10909b5 0xad446c4a278046) (w 0x1d763ae85a891b3 0xcbc3934a298d56 0xe9c2b884d90b96 0x2802515c49907da)) (q (w 0x16bc4f748a39146 0x22ae07088aa945b 0x5d40b880d101f1 0x28be01284e881a3) (w 0x1e5a4d5c3ed1355 0x1a0c3b6479788b6 0x28ce0d383909463 0xeec51ac5b10b1d))) (q (q (w 0xeee1dd858e946f 0x28e61ed83d70c11 0xea426e8013087d 0x192c17486328753) (w 0x104421c42e98c8a 0x107c2034a3b882a 0x1bfc39c8532947b 0x1ce621080b68a67)) (q (w 0x172a50ec1251439 0x1d8251fc4190822 0xcc10a4a418d06 0x165c1ed85908067) (w 0x290e3788394842b 0x46e08f811b0015 0x15b208fc0e701c5 0xf8c5034a45890a)))))) (q (q (q (q (q (w 0x29261d384d8948f 0x281a525c4eb1489 0xc6a526c3990b62 0x14f41cf4a4f85ae) (w 0x18b4329453d8a7e 0x1afc113453f864a 0xb0c30e46ad8d5a 0x163c01581ea94a3)) (q (w 0xbbc16e4a538b22 0x137a52ac3230642 0xe7a52bc49d021a 0x13b41cf4a598b72) (w 0x16d42c74a5b89ee 0xeee2da83ba94bb 0x297e2c783d913dd 0x29862848501073d))) (q (q (w 0x21ea531c1071139 0x182243dc4cd0846 0x8240e24a658bd6 0x29a6192895e94cf) (w 0x892535c67f0d75 0x1862536c67b0d7a 0xc8a537c79d0ef2 0x16642c34a7185aa)) (q (w 0x162e2c5832094e7 0x162a47dc8fb0a39 0x113c308458b8ca2 0x292624c8a4894eb) (w 0x2922532c48514c9 0xf7c52647a18f42 0x29e603480b494ef 0xe7a28dc1770a35)))) (q (q (q (w 0xef42c74a7b8bd6 0x11141ec89de94fb 0x2a062b8858294ff 0xa6e14d86ab0d9d) (w 0x1b3e2dd85af03d9 0xec2541c2970d05 0xec626d84d90036 0x38a542c0510891)) (q (w 0xa4c54140eb81d6 0x168c0e685849507 0x2a260898184950f 0x7aa545c2e111d1) (w 0x10744c04a8d8046 0x2a3e1ed84449303 0x1822446c3fb1119 0x16bc4818a91883e))) (q (q (w 0xfec2224a9388de 0x259e2378966952b 0xe7c23a85b9140d 0x261623a8984952f) (w 0x112a4f9c39913e5 0x27f61de890313fa 0x2a661cc839d0a15 0x1df254dc1131115)) (q (w 0x2a44503477d883e 0x1df63be89889523 0x195450283db140d 0x2a7623a83990cae) (w 0x192a265c41d0995 0x1b4c16248a7914e 0x2a863818780953f 0xfe42c18599140d))))) (q (q (q (q (w 0x2a8e22584490742 0x2a9627484430a49 0x1652553c1e913e1 0x12ea554c1e90782) (w 0x35c4de4aab8992 0xf8c45f4aad81be 0xedc52e4aaf8b1e 0x2ac610081ea94bb)) (q (w 0x2ace2db83430ca5 0x159c32585fd0729 0x1a343a188930de2 0x136a2b3c89f0f3a) (w 0x126426c45fd8932 0x41c24c89c6956b 0x146448e84de938f 0x2ade05589be8a33))) (q (q (w 0x2812374c6e906c1 0x1b5c3824ab987b2 0x4144d646d7858a 0xe7c2148608935b) (w 0x2af62d7858e9577 0x18fa55fc46d1321 0x2b06329863f899e 0x8a2561c42100e1)) (q (w 0x24da562c67b0d7a 0xce44054ac786ee 0xcdc17381bc9593 0x11c42044acb8496) (w 0x13244614acd889a 0x19ea567c98d077e 0x19fa568c2870512 0xe7a569c15102aa)))) (q (q (q (w 0xe422a0c5430a82 0x6f256ac3730662 0x2ac256bc2870512 0xa02558c02304ea) (w 0x23ec2b04ad9812a 0xa7c13f48fb82ae 0x2b7604d844c95b7 0xa0a56fc4c9096d)) (q (w 0x247a570c76703de 0xfd248fcab50932 0x258c1414ae3807e 0x41c4954ae58502) (w 0x13f453289909257 0x2b9e0ee859094cb 0x292206dc4c901b5 0x13624f1c49913c6))) (q (q (w 0xba248ec51f123a 0x11ec2b64a499542 0x2ba650889a49543 0x227a575c15b02dd) (w 0x82c00f4aed8ce2 0x2baa577c0b70176 0x166c5094aeb81da 0x81c0f74a13851a)) (q (w 0x2bce0ee827a95e3 0x5b40b7825900e1 0x52c2ab818284b3 0x2bde1db839e95eb) (w 0xcac35384fb0f9d 0xefc04b844695f3 0xefc04b844a95f7 0x2bfe0e3826c95fb)))))))) (q (q (q (q (q (q (q (w 0x2c0609181250015 0x2a581ca470ef9 0x2bfa582c09b013a 0x196c2bf4aff8d9a) (w 0x2c262a8885c960f 0x2632585c60704fd 0x3640054b0d9556 0x25364a6844a961f)) (q (w 0xf22460c8c10895 0x90c4a94b11895e 0x2c560f283209627 0x163c2cb820703d5) (w 0xddc0d08392962f 0x2be657c88029633 0x1ed258dc4c91319 0xa2c42b8b1d88fa))) (q (q (w 0x1b142e74b1f851a 0x2c861de85968d8b 0xc72591c3bd162d 0x7b40e0820305ba) (w 0x2aac2744b2594aa 0x74c0e58952964f 0x2ca614787ac8397 0x1232595c6bd0cf5)) (q (w 0x1ddc30e4b2d8846 0x2cbe36682688c3b 0x26f2598c2bf0615 0x23061de89791182) (w 0x2cce26484e11185 0x165259ac3fd0891 0x8c52a4b37877a 0x942cb4b39964a)))) (q (q (q (w 0x12c42bf4b3b8046 0x2cfe2bf8596967b 0x25ba5a0c1d110a5 0xf6c225496f8772) (w 0x16425a1c475140e 0x26042b64b458b5e 0x29ee4a38a7a968f 0xf2a5a4c41d0811)) (q (w 0x9740e24b4b87b6 0x2d3e1ec83ca969b 0x1eba5a8c5b90c11 0x10f25a9c08d00fa) (w 0x117c3014b55874e 0x1b26364826e96af 0x200a5acc08d1149 0x44c26d4b419682))) (q (q (w 0x203c0a487e096b7 0x206c0a487ec96bb 0x2d86337887296bf 0x19925b1c45b0875) (w 0x19fc360497392e6 0x289a112c22516cb 0x289e13f827b009e 0x2d9e1b7865905b5)) (q (w 0x18445b4c4250be5 0xdb41414b6b8c16 0x2dbe1e0802c96db 0x165a5b8c215078d) (w 0x80c13d4b738af2 0x8bc5724b758412 0x119c4164b778506 0x14b43f94b7988ba))))) (q (q (q (q (w 0x2df60f1828296f7 0x18425bfc3e30b85 0xbbc1914b81890a 0x2e161f684389707) (w 0xc8a5c3c1e30645 0x2dec4284b8986d2 0x18c43d1886696f7 0x2c9e32c8b269717)) (q (w 0x2e361b780d916cd 0x2dd25c7c5711009 0x10ac0384b9186ce 0x2dee5bd885c9727) (w 0x2e5659d81e70501 0x197432c857f0b21 0x1204243839e972f 0x8401382808903))) (q (q (w 0x177c32a857c890f 0x194c1f189f48bbf 0x8f25cdc63f1733 0x6fc5ba828100a2) (w 0x17fa5cec2090406 0x2e861468b9f8b36 0x2e8e1cd84851499 0x1c4a5d2c5af0c15)) (q (w 0x1472389c55507da 0x12241cf4ba787da 0x1c4638885829753 0x8445d5c3e30b89) (w 0x87c2e64bad8ca2 0xf8c1ec8896975f 0x2ece2db85909763 0x2ed61e38007096d)))) (q (q (q (w 0x11225dbc05702cd 0x2642244bb98802 0x19c442e4bbb88f6 0x15c445b879e977b) (w 0x2efe1f085c4916f 0xb725e0c25b1285 0xc5c1414bc381c2 0xf8458585c0978b)) (q (w 0x2f1e1f6886c9617 0x9ea5e4c2f50635 0x36416e4bcb80a2 0xa025e6c3210636) (w 0xe644d24bcb9796 0x194c2678a7a979f 0xd9418d4a7b96d6 0x81c1404bd1979a))) (q (q (w 0x2c2c2254bd3841a 0xe645a14b0b9696 0xe64204887c9687 0x2f5e2dd8b6a97ab) (w 0x23d25ecc04d00e5 0x25f247ac3770346 0xe742864bdb89e2 0x138c06d4bdd8732)) (q (w 0x2b0e0268ac281b7 0x2baa4fbc55713ed 0x11d45a84aeb86fe 0x2d462ad8b5a88eb) (w 0x2b6a2fec5530bf9 0x4945c34b5b845e 0x26d62aa89b4970f 0x28023b7c5550edd)))))) (q (q (q (q (q (w 0x155c46e4a018aba 0x295e2ad8a5691bb 0x2bb2544c55b1511 0x199c5d04aed8aa2) (w 0x28ce3388a329743 0x1e82494c39d1251 0x6fc5eb47a18aaa 0x22ee33388ba97af)) (q (w 0x26e21d4c5590751 0x19b43cb49b98732 0x278e2aa89e28f2f 0x146248ec5531239) (w 0x155c4e345198aa6 0x24ae2ad892a938f 0x28225c5c62f1715 0x15743a44a098ab6))) (q (q (w 0x26ce33589b28e93 0x4ae09580070259 0x2ad2096c54d1449 0x153c5b1454d8aa6) (w 0x2ad632f8b26944b 0x26aa3cbc54f0f2d 0x154c48f49ab8aaa 0x28ae2ac8a2a923f)) (q (w 0x2c2a509c66f1425 0x1a3c0474b0b8ece 0x845174b278cf2 0x2d8e0f18a54945f) (w 0x225e44b857913d9 0x2bc24f6c5710b09 0x1f025efc02b0b1a 0x1f825f0c83308ba)))) (q (q (q (w 0x8f25f1c7a708ba 0x2f9613d8bcb04a2 0x219a5f3c3990be5 0x18aa5f4c833074e) (w 0x11042cb4beb891e 0x2f9e5f385c297db 0xf2a5f7c1e51731 0x2fbc1904bf197aa)) (q (w 0xe841f3891c97df 0x1545134bf38892 0x17662ec857e97eb 0x17162c882150b89) (w 0x2fde433859b10f1 0x16aa5fcc6b903a9 0xe942484a419482 0x2ff65bd891e97f7))) (q (q (w 0x209a5ffc2ff0ca5 0x2582600c7b508be 0xbd418e4c03813a 0x2dc42cb4c058ca6) (w 0x14202867496e3 0x21142fe8836980f 0xfb42e84c0990b2 0x18242168a069817)) (q (w 0x30362278784940f 0xa045e580210141 0x3046117827a981f 0x712609c1210639) (w 0x90c5364c158596 0x1bb635786ec982f 0x17f207bc0f70605 0xf845474c19820e))))) (q (q (q (q (w 0x15ac53f4a8f8b82 0x30762cd86469837 0x51e0a381450d01 0xdba60fc2a504fd) (w 0xc82610c37f0596 0x9c18e4c238052 0xc72612c2d7149e 0x309e01381df182a)) (q (w 0x15fa614ca830e09 0x30b62cb8c2b8cba 0x30be01180210641 0x30c627985070251) (w 0xc72610c15f1841 0x30ce16a836f01ae 0x2daa5fcc6ab17f1 0x48c18e4be797ce))) (q (q (w 0x30de0f2831a986b 0x71261cc2bf0619 0xc6a61dc33f0686 0x5243f24c3d859a) (w 0x31060c188dd187f 0x1b1610f86c511bd 0x211a529c5af14a5 0xfb44224c438ae2)) (q (w 0x55c61f4c45904e 0x44c08287ca987f 0xac60e882b0988f 0x31263fd821f100d) (w 0x9fa625c669115d 0x7bc0028023047a 0x1f1c0838810989b 0x1f1408387fe9023)))) (q (q (q (w 0x234c46e47ff988e 0x1992469c07d04d6 0x11f43084b2f965e 0x313e089830e988f) (w 0x9b4134803d1625 0x314e26782fa98a3 0xe4262ac28d0725 0x209a62bc32b0326)) (q (w 0x133c31e4c59811a 0x5ac035854498b7 0x1ca46044c5d82de 0x1440238b4c9813) (w 0xe9c1f6885e969b 0x217a62fc43d0876 0x9b446f880703a2 0x318e2a189a498c3))) (q (q (w 0x2832632c1930fa1 0x70c4c94a0d865a 0x1ba6374851c9327 0x23aa469c21f11a5) (w 0xce45194c678dc6 0x9b401e82289467 0x4741904c6984d2 0x31b63098bcc98d7)) (q (w 0x7624f8c1e713e1 0x31be134826b002a 0x1712638c01903ad 0x31ba639c59117a6) (w 0x1e62637c67b0d6e 0x24449f4c75812e 0x31de19785cc927f 0x112263cc09b04fd))))))) (q (q (q (q (q (q (w 0x19ca63dc0930806 0x16bc3294c7d82a6 0x2ece0ee8bb298ff 0x2daa640c5990b21) (w 0x183a641cba504a2 0x66c4934c858916 0x1cb44fb45518aa2 0x1004496472d8722)) (q (w 0x2ba43f1490b9216 0x65c0c788370f62 0x321e0c987cb0336 0xc425abc29916ad) (w 0x13f42424c89838e 0x323603b82809917 0x9e2647c46d1371 0x43c3394279838e))) (q (q (w 0x9f610b827c9923 0x30a2649c46d1349 0x8c5784c2988c2 0x18d6260863495e3) (w 0x15ca64ac6b70cf5 0x13f45224c978e9a 0x15b427f84809933 0x326e15f86e68903)) (q (w 0x2cb643e8b2d0891 0x24b260ec6671839 0xf3c2d64c9d8cae 0x27fa2c4c5850b12) (w 0xe7a64fc5eb0906 0x251e30789470852 0x31f2650c9a9148a 0x328e33d8c7d829e)))) (q (q (q (w 0x25ca648c10b1921 0x150c4c84973843e 0x18d430f45438ada 0x1e0c2b986358c36) (w 0x329633d86830d66 0x186a319c4c30c65 0x1d2c0de85730c62 0x21c040867e994f)) (q (w 0x32ae10c82689953 0x16aa656c03f0a3d 0x92c30085ff07a2 0x122c2b645ab848e) (w 0x251e2668946995f 0x29622a8c6710aa1 0x296630786110bde 0x29645d4c4831751))) (q (q (w 0x222e07e888a9963 0x2c3a659c0690175 0x2c5418d8bcb090e 0xbd45cd448783ca) (w 0x15c430f4cb59732 0x2f2c11e827a996f 0x27a610889e89973 0x161a65dc1c7063d)) (q (w 0x28c42f44cbd838e 0x32fe20985e89463 0x12262d884890c21 0x111a660c28d126d) (w 0x1db42f44cc387ce 0x1e6c3aa85d0998b 0x1d842c44cc78ae2 0xbc417b831a9993))))) (q (q (q (q (w 0x283e29d8a0e9997 0x150a666c08d11b9 0x2b5a667c47b035e 0x76c5e64cd19952) (w 0x12060d8848099a7 0x1f7253dca7b0c15 0x24cc1644cd5865a 0xdfc1c081c49267)) (q (w 0x287e50f887099af 0x56633c869d02b1 0x99434ec2810ff1 0x33661428077038e) (w 0xe52499c0cb1265 0x33761948cdb852a 0x271608989c50ddd 0x1d9a1bec6ed06f9))) (q (q (w 0xc9c33d46ed8136 0x20c044815899bf 0x96c1298ba499c3 0xe8c22a872099c7) (w 0x1c8604e82828747 0x2de43d7845b0f75 0x339609d830296f3 0x2b4a673c5b70b29)) (q (w 0x11744124ce9810e 0x13341f1850c99d7 0xaa43084ced8ca6 0x9fa677c47d0b76) (w 0x33ce1158cf1853a 0x2b264b28ac90f89 0x41c67ac08d0309 0xa840ed828099ef)))) (q (q (q (w 0x33ee48785fc99f3 0x245267ec41107e9 0xaa40e2491583a2 0xd3a680c2a719ff) (w 0xe842a64d03864a 0x1ca428a84da9a0b 0x145644f89a71386 0x1eaa683c45b115d)) (q (w 0x29d2684c7bf065a 0x175c51e4a758b32 0x19cc3b445d780b2 0x14c42978704947b) (w 0x3f457f83208a63 0x2f3257fc8a50cca 0x1bc46814d0b83c2 0x6f257fc68d15fe))) (q (q (w 0x1c0c199833706ea 0x71c19283209a07 0x2002686c26d072a 0x2bd2687c8350226) (w 0xa9c6594d118d12 0x103e207851c9967 0x14ac3cd87530dea 0x25c0f48b6e9a27)) (q (w 0x59a5b7c02f023a 0x2bfa0b3c005000e 0x3cc0a04aff80fa 0x345e14588d29a2b) (w 0x11ae37f871908d5 0x270a38cc7f710d5 0x1a5408b47f7821a 0x19ac1468a0c822f)))))) (q (q (q (q (q (w 0x2bfe1458afe8d2b 0x21c6548ad30fed 0x2b4435b81d88fef 0x33063378cc09a33) (w 0x1e9a10cc21904d5 0x2a68dc1a30352 0x1fc268ec57b03d2 0xcb44184cd599aa)) (q (w 0x68c5634d1f8ffa 0xd1c1a481c4958f 0x34863b585e88693 0x187a691c455115d) (w 0x2b1a692c2bf0932 0x96c5b54ac78ce2 0x18405a425b8c16 0x1bea05ac13914c2))) (q (q (w 0x2fec26e41398926 0x1684174460b89b6 0x1a0429487810e0a 0x5ec08689a70fee) (w 0x1e1c04380810c16 0xba63ce87250d1a 0x269c2b08179081d 0x1cfc37a82e90a56)) (q (w 0xd8a174c68d0f36 0x146c2fe4363843e 0x9340e2440f8932 0x15860e889ec8a37) (w 0x21ca2d0c1490305 0x87c434460b8cda 0x237441047f79036 0x349e046880e97f7)))) (q (q (q (w 0x1f9a594cb291035 0x41c28a418d831a 0x6540c887c28a2b 0x1f245ae89a09a53) (w 0x1f240cf87e096bb 0x1f540cf87ec9a57 0x5c426980f8833f 0x130c52444d382d6)) (q (w 0x13a401583c89a5b 0x2fec4284d2f8642 0x20840ab885097f7 0x34ce03e87c09a63) (w 0x1492288c39d0a21 0xef45574d3582c2 0x208410f886c955f 0x342e0e08d0a9a6f))) (q (q (w 0x2daa69ccb591065 0x107c5024d3b8b66 0x34f61de89030c1e 0x34b24dfc9bf1641) (w 0x22ec3c3846108c6 0x166c3468c4b134e 0xa4272899c9a5b 0x1f7c0a588129a7f)) (q (w 0x268e08c89a29a83 0x16426a1c02b03d9 0x2a6a2c1e1041a 0x2f844574d478806) (w 0x67c3cb8d2a9a93 0x15645aa419f934e 0x2d562aa8b848f2f 0x30125abc66f16ad))))) (q (q (q (q (w 0x19bc4674b85867e 0x153e2a789ce919f 0x33da4e7c667173d 0x156c4e445598ab2) (w 0x1d0633487408ab7 0x317a47ac67111e9 0x6e42d549c98aa6 0x16ae2ae8b588373)) (q (w 0x228a3bac5550ee9 0x154c20748a38aba 0x154e5dc8aa2881f 0x2e9a2a7c6690a9d) (w 0x19ac50645558aaa 0x2a8e1538cb0941b 0x1f0205ac1370169 0x2aac517413788ce))) (q (q (w 0x2d6612881c4945f 0x2e7e18e8bc31a5d 0x1ee25d3c1071375 0x2ee610f87f7051e) (w 0x14924d4c9a90a1d 0x2fdc4534bc38992 0x317e0c587f2980b 0x211a27fc4ff1489)) (q (w 0x13742fe8cb1874e 0x2ae655c89a899ef 0x2ae2695c45f0f2d 0xb54005499b9336) (w 0x34be0f285c49573 0x250a54fc003153d 0x1fc495494397ce 0x1f043ed883317d2)))) (q (q (q (w 0x6343da4be79086 0x26c603418d9a36 0x301660288729a37 0x205c3e88ba70fd1) (w 0x2f044a14d4b9072 0x250c1038cb89783 0x317c3ed4d4d96d6 0x62e0c587e698bf)) (q (w 0x11226a7c70b075d 0x334a6a8c5df04e6 0x5241af4cd38382 0x20842d087f29aa7) (w 0xef423c89be8b43 0x1ae400081d8937f 0x7cc000c6ab11d2 0xd84137824705c6))) (q (q (w 0x241410f88df06c6 0x55c35086a511fa 0x3556033842e91d3 0x2b926abc6310f45) (w 0xb5461a4d59838e 0x6660cc85489ab7 0x2f2a09bc137115d 0xb6461a4d5d83b6)) (q (w 0x358619c8a129abf 0x6d26b1cb7b134d 0x6d605e80b900ba 0x9a26b2c20503d9) (w 0x157c6b14d67851a 0x35a619c87da9ac7 0x69c3e34d6b980a 0xb5409188b89adb))))))))) (q (q (q (q (q (q (q (q (w 0x112412b85f49adf 0x101404d827f0bbe 0x179445845df846e 0x21b445d89cf0c5e) (w 0x118c32e886710ee 0x1dc419b833308c2 0xa343468c051896 0x17d6439819b0ff2)) (q (w 0x305449b837106dd 0x25ec3768cf3050a 0x113c04888331282 0x8cc62581371a0e) (w 0x25141928c04826f 0x35ac2fa81370016 0x4de32c88730336 0x6f45418375126d))) (q (q (w 0x22ec26187030e0a 0xccc230846310ce 0x301462589a7066e 0x21cc09b88210336) (w 0xc8c0708a54826f 0x22ee0498c068beb 0x2092313c6270645 0x2c924a2c80f13aa)) (q (w 0x6ac0a04a838c26 0x359405c4d6b81ce 0x3f44e149d193a2 0x348c232808e9ae3) (w 0x1a0433c87050d1e 0x1e8a047c013021a 0x28cc56a88a706ea 0x1a3e34686f10672)))) (q (q (q (w 0x119449b8d030729 0x29e34686f1014e 0xcea09bc13710f1 0xb7c0e2433b8b3e) (w 0x340e1ba86828f47 0x1bea629cc530c55 0x1534088810d074a 0x1ca443b8d238bfa)) (q (w 0x1d0c2b1852b0a52 0xf3437d4d73913e 0x17f42a68111021a 0x312c3948d7310c6) (w 0x1d0c2b1852b0a52 0x35ce01c8843113e 0x1d26bac8510cb2 0x164542407588de))) (q (q (w 0x11241da877c950b 0x35de3e080930896 0x174437f821b1a41 0x20cc1f6854f0b96) (w 0x1d0c2fb85711aee 0x219c3cd8755113e 0x113c57f886d10ee 0x269c62585290a56)) (q (w 0x2bfe6ba81370ff2 0x712690c091183d 0x25043768d75853e 0x8cc6908c211a92) (w 0x19746b18aff026e 0x1b5a376c8510cb2 0x29bc30f83cd0c62 0x15c424c84d9017e))))) (q (q (q (q (w 0x210c43b88670016 0x312c294852b10da 0x1de444f8729134e 0x32da36bc3050f3a) (w 0xd4c36b4aff8932 0xe4236bc6ed0cba 0x21dc5c58395048e 0x229c45986f10a56)) (q (w 0xc94610c68d134e 0x1bb436b800b1ab6 0x1e5236bc8510cb2 0x1744518824b0a2e) (w 0xccc19b8571175e 0x21dc610886d10ce 0x1e6c3aa88211a6e 0x1f1a376c9a70a56))) (q (q (w 0x4844d98d7102ae 0x1a34378879d1126 0x2c9465bcc4b089e 0x35cc6b1c009026e) (w 0xf342484d738dae 0x218c26e84db075a 0x2aac1e443ad8bfa 0x23e04788dc8793)) (q (w 0x1ca43448d23103a 0x269c2958529113e 0x205a40ec25f0072 0x14ac1d6881d011e) (w 0x312c34487290a52 0x97c01c889f134e 0x22dc3f4408f9086 0xbcc0b987eb0fde)))) (q (q (q (w 0xdc4192831d05ba 0xe841428937072a 0x1124225827f009a 0x295404d8a85038e) (w 0x14b42278cb70792 0x244d38c4b0a4e 0x23e34686f1011e 0x23a1d6c33719b5)) (q (w 0x23e6b981370dae 0x29a40ec1b702dd 0x1f045fd85290a56 0x269c62586891042) (w 0x8dc69080a7913e 0x1b5c09b8d73011e 0xba61748bfa811f 0x210c44f86890c26))) (q (q (w 0x21b2431c8670ff2 0x48445c82b506c6 0x14ac294868f0fb6 0x199434589a71042) (w 0x218c43386d70ff2 0x1f6a65bc6d7011e 0x17434780bb0356 0x2dec2278091054a)) (q (w 0x312c05385290a56 0x20842af8867134e 0x195436b8137196e 0xa8c6ae408f811e) (w 0x4dc2fb86ec996f 0x218c376c6d70ff2 0x22ac62948638dae 0x336e0058d5f05b2)))))) (q (q (q (q (q (w 0x1bb42bd808f10c6 0x1a0c03b82188ddb 0x112c382870315ae 0xf345f48333066e) (w 0x20842a68c210742 0x14a4295844f10ee 0x269c45787290d9a 0x29a10cc89f0cca)) (q (w 0x2dec1908d651ad6 0x208434787db0abe 0x219c4d385290a56 0x2c0918c21064a) (w 0x23c3fc82191086 0x1bb637686550dae 0x11141cc841f1311 0x2640534863940a))) (q (q (w 0x15341d08be90896 0x22bc394844f10ee 0x1b5c3768843113e 0x2dfc152860c9abb) (w 0x334c05384f9038a 0x1f6c19289a3173e 0x14ac433868f1842 0x48c41089a70a52)) (q (w 0x1a0c19b864a8c1b 0x2a5c5c6311716 0x1bb46ae81370c1a 0x712306c6d7011e) (w 0xd040d580771966 0xc740538bfb067a 0x113c34787db0232 0x1a24294852b16f6)))) (q (q (q (w 0x227c4d388af10ce 0x4dc00582d90abe 0x1b5c047860d1042 0xa8c0ed827a811f) (w 0x23e04788508c1b 0x23a376c4db1085 0x3f469c4b9f8cbe 0x34dc4b8886c9a73)) (q (w 0x34e26aec86710ee 0x3f437684e7088a 0x149424788ab164a 0x149c44f87290ff2) (w 0x1bb6457844f134e 0x1d5437683e71ab9 0x1fe4047865b0f36 0x12944b346ed973e))) (q (q (w 0x210a69cc6750892 0xe8400584d9095e 0x123c69c84450136 0x353411f8b8a9a73) (w 0x2f8422a82a50e0a 0x29bc2618d391066 0x21b42b88525091e 0x1ca4346878710ce)) (q (w 0x10542278527113e 0x19145c58cc497c3 0x172c2e88599048a 0x10545f083e71522) (w 0x15c43c38755089e 0x1a343cd89a7115e 0x196c433887710da 0x23c5cf86ed0bee))))) (q (q (q (q (w 0x22ac5924645826e 0x22ae1bb83608ddb 0x23e04786570c89 0x1982322c9670889) (w 0xc9461a46d78dae 0x58c0b2800a964b 0x24d469b879482c7 0x113c4bd4b8b9042)) (q (w 0x1fe469088af1a92 0x50c02a81611716 0x9fc03b85a0973f 0x24dc3ca8285042e) (w 0x227c4108689126a 0x2c0ae8b8b0ff2 0x1b5c0b18143173e 0x19740b1c08f026e))) (q (q (w 0x1fe46908d488b43 0x210c4288c070432 0x58c09b8055009e 0x214210cc5a1011e) (w 0x86610c85a11ac6 0x1b5e69080a710a1 0x4dc02a85a10432 0x12646564219811e)) (q (w 0x14a443388771a46 0x1ccc20a818310a2 0x269c45786890e52 0x23c4218143113e) (w 0x3745928c208b43 0x23c10c800b0b42 0x58e0b1865b10a2 0x19d210ccceb0f65)))) (q (q (q (w 0x58a02bc057009e 0xba443345a18cb2 0x214433286a90c26 0x3522174c8430ff2) (w 0x2c02a8d2100ae 0xe6c1ce8c0c964b 0x18b419282fb0e82 0x35c06f862b063a)) (q (w 0x4dc1748b2501ba 0x16842bd8163011e 0x5d409e831e85d3 0xad40d589d1016e) (w 0x29c3ed8d7106e2 0x14a4347836113a6 0x20844338d370a4e 0x1a2c2278049009e))) (q (q (w 0x344c00589a71716 0x1fe40a18665115e 0x29e04785a110a2 0x58c053800919b5) (w 0x1b5a053c2e90af6 0x29c047800b00aa 0x30d2053c5a1026e 0x37406f813d98a6)) (q (w 0x58c04782e9014e 0x19540b186570af6 0x302a047c19b02c6 0x11f446b40a78ae2) (w 0xba623e844a82c7 0x31ea09cc49d0271 0x23c43c42fb88fa 0x1a3e1fc89908b43))))))) (q (q (q (q (q (q (w 0x1b5e2ab855d1049 0x111a3a0c2090565 0x2c2246bc3f91672 0x11b446b49d19316) (w 0x2c2432b800713a2 0x235e4848125077e 0x27460f1809d15c9 0x20ca46bc00511ae)) (q (w 0x64c3e4455d8aba 0x197c46b855c964b 0xf0c2568b3e91af 0x242446b81e9143a) (w 0x235e49684ad8cb6 0x26322abc55710a1 0x189e46b81250c4e 0x263431380231665))) (q (q (w 0x263425d88d7024a 0x12b436b8b1b000e 0x2c32256c8d7024a 0x1c51744bb800e) (w 0x16545d6831e8c4f 0x111236bcb210c52 0x2c2427584e5120e 0x28be32b855691af)) (q (w 0x2c33180dd1179 0x14943a7804f0f0e 0x11141d084e113ce 0x15c41fc844911ae) (w 0x2c2443688771316 0x13ac483865b095a 0x13c44be88791612 0x28bc43388731612)))) (q (q (q (w 0x2422331c55d1212 0x155c3318b0909e6 0x306c4858b028cc7 0x2c2423c89b91322) (w 0x242c523474f925a 0x26e42b68a7f12fa 0x1d3c4968b0908f2 0x9d46a6474f8cc6)) (q (w 0x2c06e88b90646 0x13842f78aa5009e 0x265c22488d71312 0x13c43c2877d0a72) (w 0x2c2423c84ad09e6 0x196c32f874f0cc6 0x14e60b981b281bb 0x2c4206ec0dd0aad))) (q (q (w 0x3742ae46638246 0x2c5808a1a81bb 0x2ac4df474f8afe 0x292c59081e51a7a) (w 0xfe454a874f117e 0x13cc278898b1302 0x240c1de844b00a6 0x242406e84ad1612)) (q (w 0x1d3e19c88ce895b 0x1572256c4ad0ab9 0x22f62568b0908f2 0x196c2bf84f3155d) (w 0x157406e88bd1612 0x262a06ec9090aae 0x2c24256855d08da 0x342a06ec0dd193a))))) (q (q (q (q (w 0xfe44c544ad93d2 0x1f6c15f817e917b 0x21dc410880d10f2 0x197c06e85250286) (w 0x1dc584856d0312 0x1114270855d0892 0x13d4279855d117a 0x2c2206ec9091612)) (q (w 0x242458484eb120e 0x262a06ec55d01ba 0xa1413d417f87f6 0x195c06e85568abb) (w 0xc3c36d85ca81bb 0x155a36dc1c70ade 0x24245848bdb01ba 0x240c20e89fc81bb))) (q (q (w 0x37606e8556917b 0x23aa2abc28d04d9 0xae447548d783a2 0x202446b88609213) (w 0x242e49a882091af 0x1ca496c65d1409 0x1ce05b80bd04aa 0x297a3fac8d70fe9)) (q (w 0x8045eb48d78b5e 0x294c2d78591137f 0x286e1198ae093d3 0x21ca517c4090899) (w 0x3743464a47851a 0x294e33388728d1b 0x21b4419855510a1 0x2c2612a82b29607)))) (q (q (q (w 0x183a586c08d1065 0x63c3d34b1197ca 0x1fc3d947a7832e 0x251406e89d5114a) (w 0x1fc3e0494581ba 0x2e2e0cd8826967f 0xe4a5cfc19b10a9 0x1fcc43c83770cd6)) (q (w 0x55c2aa87350dee 0x1504428886d050a 0x15a427984f1128e 0x1954419885d0a4e) (w 0x24d419c872c8e6b 0x21e43ed85410cde 0x214429383ed10e6 0x13cc27a84f110da))) (q (q (w 0x20cc39a885d0caa 0x155406e88a08e5b 0x1f960c787e48e6b 0x317a450c18f0fd5) (w 0x217427a84f10a82 0x13ec3ed472d8e5a 0xcdc19a887917b7 0x2c0c1ac85cf1462)) (q (w 0x1bdc47c8763072a 0x1d1c39f837506e6 0x37443685630d6a 0x21b442883ed0336) (w 0x17dc4a382851066 0x108c20686550a4e 0x19c4266855f0a8a 0x3744d345458e5a)))))) (q (q (q (q (q (w 0xfb422d88fa8ec7 0x20cc436885110e6 0x195429386710a8a 0x196441080dd0e5a) (w 0x315c08288848a8b 0x744364472d81ba 0x66c42246c981ba 0x1e4e2118792910b)) (q (w 0x1f9a47cc0dd11f5 0xa0247dc19b031e 0xa9424449a7854a 0x2f86199867a8913) (w 0xd7a1c7c28d071d 0x2b241ca4c0782ae 0x24de06e8936981b 0x249a60dc66b10f1))) (q (q (w 0x63c3f9492781ba 0x1fcc4da886c9843 0x7443d549b59066 0x6fc69d4c538f6e) (w 0x2b660f38ad898f7 0x339a64ec45b10d1 0x79c2cb4cad83ba 0xfb464e4cc58786)) (q (w 0x327606e843f087a 0x280266dc2330015 0x7444044ce7832e 0x182c42e4ceb90c2) (w 0x342e03f87ac8c17 0x28323cec0dd0f39 0x66c42d4a0d81ba 0x348e0cd88029a43)))) (q (q (q (w 0xc72456c0dd1159 0x48c00540db81b6 0x60269cc323170e 0x3740c2418181ba) (w 0x136606e84d8830b 0x60a2b1c0dd0ac5 0x3740c3418381ba 0x69606e81a4830f)) (q (w 0x159228ec0dd0a39 0x37426e456581ba 0x137e06e84de89bb 0x147a26dc0dd09b5) (w 0x374471451f81ba 0x10ee06e843a91c7 0x10e221ec0dd0879 0x37421f443981ba))) (q (q (w 0x229606e88a4887f 0x1ad2448c0dd1121 0x3742a446b581ba 0x26ee06e89ba8a93) (w 0x22ca468c0dd11a1 0x37433248b381ba 0x1e6e06e879a8ccb 0x1e7a44fc0dd113d)) (q (w 0x3744e9479f81ba 0x270e06e89c293a7 0xec251dc0dd1475 0x37445743b181ba) (w 0x22de06e88b6915f 0x23d2537c0dd14dd 0x3743a948f581ba 0x310606e8c408ea7))))) (q (q (q (q (w 0x1ba2373c0dd0dcd 0x37462546e981ba 0x25ce06e89729897 0x2cba663c0dd198d) (w 0x37448a4b2f81ba 0x344e06e8d12922b 0x2b1a3cac0dd0f29 0x37428a4ac781ba)) (q (w 0x1a5606e86948a2b 0x33024d6c0dd1359 0x37464d4cc181ba 0x34b606e8d2c9937) (w 0x33da602c0dd1809 0x3746a54cf781ba 0x2e9e06e8ba69a77 0x67a453c0dd114d))) (q (q (w 0x374047419f81ba 0x4de06e8136811f 0x159a683c0dd1a0d 0x374462456781ba) (w 0x244606e8910918b 0x33d24eac0dd13a9 0x3740cc4cf581ba 0x37606e85a08333)) (q (w 0x2df22d0c63f18fd 0x344444f463f8042 0x277c20f8a2296fb 0x602511c4790c1e) (w 0x41c4884d118d52 0x352613f87f89223 0x13626a5c72909b9 0x1d165f488670e8a)))) (q (q (q (w 0x13cc23c868f14fd 0x36e06d862a9a9b 0x112c611c02b1845 0xb640058c2f1abb) (w 0x87c4664d6381b6 0x1cac3fc86cd1acb 0xf2c01584dd0e42 0x1b6c2ca4d718742)) (q (w 0x5cc61f46db91ae 0x123c56f891d01be 0x1b6c2bd8be90c56 0xbe419f880d0212) (w 0x17bc0e282f705de 0x8243048a070bc2 0x208442183250ca2 0x21b441983ed0cb2))) (q (q (w 0x1b6e32b88510caa 0x4cc3b780a5087d 0xa9434d88f70f82 0x13743fc872b0e4e) (w 0xfb4084832b0562 0xb3c6808be6814b 0x2fa4052880d01b6 0x31fc2cc89210af6)) (q (w 0x210c2fb86db0ca6 0x264432b885109e6 0x1f6c32a886d0312 0x36a36dc8330a0e) (w 0x3134588491d859e 0x42419582b10ff2 0x15ec5f4891d101a 0x16bc3288921038a)))))))) (q (q (q (q (q (q (q (w 0x18445eb8a590b32 0x23436242b18bee 0x27fc57285e10ff2 0xf14012802b000a) (w 0xac414286db133a 0x13cc421883307da 0x21b4242865710a2 0x208428387db0caa)) (q (w 0x962818659148a 0x11241d080771255 0x16bc54884450563 0x147a1e2c189090a) (w 0x55c16986f517d6 0x1c845fd800b0d42 0xb4e41081c50556 0x1fe40e886c718c1))) (q (q (w 0x2ac55882d3053e 0xcac6b8844b00ee 0x19446b1880d0212 0x2a4414289630b76) (w 0x29fc51183e71442 0x941e2857b10ce 0x62443687db1042 0x210c4288485148a)) (q (w 0x13cc32b86550cb2 0x263a012c5030a0e 0x20340e881090656 0x164418d821f10ce) (w 0x71415182010ff2 0x2e0430482850bde 0x1f6c41084851322 0x141c279886d1086)))) (q (q (q (w 0x195432c86230c42 0x94327864d0c72 0xe9c388843e804b 0x21dc27e802485a7) (w 0xe36485838c804b 0x21b448e80a51019 0xa7c0e286550af6 0x20cc1d387db10a2)) (q (w 0x1ba2052c84310ce 0x34dc1f68935029a 0x195432c886d1042 0x67405287f90fe6) (w 0x193432888330fe6 0x182453f85990b76 0x1f6c21489ff128e 0x141c4c089910a82))) (q (q (w 0x9429388770a06 0x942b484f310a2 0xf1648784de814b 0x294311c50312f9) (w 0x8c0f74025804a 0x9ec578827e814b 0xfb44e4883a8d8b 0x1b6e03e87b08d8f)) (q (w 0x2902374c07f0309 0x1c4630186010496 0x97248ec07d0309 0x26fc5cb492b8456) (w 0x1fe249ac5af0cba 0xc941428963890e 0x263e1c98c550722 0x9ec5b8822f0afd))))) (q (q (q (q (w 0x2dc24cec29d15b2 0x2f34126863f1856 0x18fe0f28b15090e 0x26fe0f483c11859) (w 0x52458c88830305 0x281e049844a9393 0x1802166c2cd1869 0x1cfc3b885650832)) (q (w 0x23421e441988c2 0x2b662f78d549443 0x2b7e228852b0ac9 0x24ae1c080691255) (w 0x334a578c1490305 0x2f2463f4b198412 0x240944b81867e 0x1cfc3c44bc9800a))) (q (q (w 0x33437d4bcd8d3e 0x7d413440cd897e 0x131406086fa84d3 0x640fa8b12898b) (w 0x9b413580c50082 0x1aa436681850306 0x12bc4de4b1385ce 0x16cc1a0803297d7)) (q (w 0x95c1ee403383c2 0x17b45d2425793fe 0x29060ff8a408683 0xb1a616c26918dd) (w 0x2c4c1c94c358da6 0x602589c6f7072a 0x30607f81310182 0x313637b86cd1a19)))) (q (q (q (w 0x61a637c0af02e9 0x1aa43324d0d8286 0x1ef26b1c1871aab 0x2ba43f74d71832e) (w 0x35c40cd8859031e 0x2fd60048bf48fdf 0x1f5a6b8c6e3189d 0xda6b9c7ef0326)) (q (w 0x87c4e943e587ca 0x1a8c3428c4e9aef 0xa3e14788809af3 0x2a440c1e31195) (w 0x147a6bdc7210136 0x9dc4a74d7d8dea 0x112403a805a9aff 0xc740f18ab880eb))) (q (q (w 0x7942cb4d818642 0x361623c82569b07 0x3ee25a80fb01c5 0x1532456c4991159) (w 0x126428f4d878e52 0x362e2b8886a9b13 0x2992397c72f0a3d 0x33ec4d04d8d8b5e)) (q (w 0x141c3ed8193020e 0x2a0645a8a8099f7 0x16bc532857f14bd 0x141c2798be714cb) (w 0xac6158899697cf 0x1c9c46188b510fd 0x271c2fe857100ee 0x2a4442885991242)))))) (q (q (q (q (q (w 0xac41fd868f10da 0x28440c4810717ce 0x9430985f70a86 0x1f6c279884309fa) (w 0x306c4c8847f0a0e 0x33ea393cbbd16c2 0xac434788510296 0x11fc2798843004a)) (q (w 0x1fcc0ce8b611322 0x306c28387db0e4e 0x197443642b1977a 0x1d1461f85711042) (w 0x219c5f48599123e 0x21444ff86090932 0x94293897d0852 0x11fc27988430a06))) (q (q (w 0x2ef45b08c1b1322 0x6ca347c2b10e4e 0x141c307842f015a 0x306c4c8847f0ada) (w 0x2e9a056cbbd16c2 0x16642c187590d52 0x15c428387db033a 0x28ac428865f1042)) (q (w 0x944c885eb10da 0x2fa405685e116c2 0x2ef460d84f31086 0xac4419868f10ce) (w 0x24423acc7270fe6 0x1c9c3f9819d0286 0x13cc42185070fb6 0x1862488cbbd1836)))) (q (q (q (w 0x1bdc3bb838d0a7e 0x123c26c872b0e46 0x190414289110a4a 0x15c4428865f0eb2) (w 0x17842f5886d1456 0x944338be9015a 0x1fcc0ce84f31086 0x20cc28387db0e4e)) (q (w 0x306c4c8868f0562 0x184c5328bbd16c2 0x306c2798b61004a 0x17a2056c2b1177a) (w 0x91401e819d947a 0x1d541d485cb0ba2 0x1d5c3a887150e52 0x1d142c182d3093a))) (q (q (w 0x21b42b886090b32 0x20cc20685f7004a 0x27fc5f4886707ce 0x264423f80ad083e) (w 0x306c279884316c2 0x2082169c2b1177a 0x21444f18c3f0cba 0x27fc43382d30cb6)) (q (w 0x20cc05683e7083e 0x210c01287270562 0x306c4c8847f09e6 0x2082012cbbd16c2) (w 0x2d6c0e240ad987e 0x1ed446988548563 0xe361fe805a85a7 0x259c1cf89ff13e5))))) (q (q (q (q (w 0x9ec3fc43a988ea 0x14fe15f881a88ff 0x156230cc90f09b5 0x2494500468f8326) (w 0x1cbc46e47238876 0x1a34521472782ae 0x1d1603e81828e5f 0x318440b89150ff5)) (q (w 0x1d5e012872e8ea3 0x137a3acc0251149 0xc9439748d38932 0x24460128926921f) (w 0x9440a87910fcd 0x2486012868c923f 0x200c3e7893d0e59 0x941c8472d804a))) (q (q (w 0x278e0128752924b 0x1b3c0158005145d 0x180c346877093e7 0x27bc1eb858e9403) (w 0x28ae1968c4e87af 0x274a517c10709b5 0x943cd4a3d804a 0x290a532c6f51487)) (q (w 0x9444f4b5b8eee 0x2ef601288d096c3 0x8bc6784be7857e 0x31860c989a09837) (w 0x29ba678c72909bd 0x1ca45b04a6f804a 0x363e0c787e099f7 0x1c540c384d7087d)))) (q (q (q (w 0x3646146872e89af 0x1e6a363c6c70875 0x2340c3461d8c3a 0x61c21b84de9b27) (w 0x9449b44378a3e 0x365e47b879e9b2b 0x1e7a6ccc47d0c1d 0x150427f46878d0e)) (q (w 0x47447944ff979e 0x1a245b040318062 0x1d8a5e7c18111e7 0xbdc5ff4d9b804a) (w 0x2ffe197879e85ef 0x29613f80a504f5 0x36762c288b50f3d 0x2bda48ac0251229))) (q (q (w 0x11dc224844b07f2 0x38607082da9b3f 0x36422b2c4670ac9 0xb8c33e4d918cde) (w 0x368622d87888cfb 0xa0430884410b25 0x28a60fe8a288b27 0x368e5488ab10891)) (q (w 0x162227fc1ad09fd 0xfb43434da5860e 0x369e6aa81828d0f 0x147a6d4c0250cc9) (w 0x201c24c8dab87da 0x2d426d6c8010ffa 0x1cc624c87310e4a 0x9b41378bb91651))))))) (q (q (q (q (q (q (w 0x4c10e89529653 0x270c0c18361007a 0x1e6c47e889f0d12 0x1c8e03f87229773) (w 0x26ca3b7cd970edd 0x22ba6d7c6f10f0e 0xddc3ca4db1804a 0xa6449b414d829a)) (q (w 0xddc6ca4db3804a 0x352c44f41a18342 0x943ce4db5874e 0x91c17589529b6f) (w 0x30409881fb001e 0x3060c28133072a 0xe44148829517c1 0x124426c41fb8726))) (q (q (w 0x112c1ec8980852b 0x66c42b42eb8892 0x2f860c7879087b3 0xe426dcc18f0fd9) (w 0x26417540c18182 0x36ee23d856d08f6 0x13722e8cbff0ba1 0x207a5ffc54d1a1e)) (q (w 0xbac2b64dbd865a 0x36fe012873c85d7 0x14145a34dc1901a 0x14144be4b4788f6) (w 0x34c18f45058902 0x4641368141038e 0x2c3328dc10d9a 0x1fe401282851086)))) (q (q (q (w 0x11ec54a83a109ea 0x24c04b8077134a 0x1992054cdbb0152 0x321a6e0c0251626) (w 0x37043f287ef081e 0x1e6c44f86f50e52 0x370e29380250fdf 0x2d440e783cf0921)) (q (w 0x33543ee88a70e7a 0x1ca40c787df149e 0x63c3f881c7113e 0x9b413588df0442) (w 0x73e01286650d9a 0x2282248c18f0fe1 0x37043f28c87039e 0x370c3fc850709ea))) (q (q (w 0x2ba428282850152 0x12044d2840d09ea 0x2a66dd87f900ee 0x1fe43f5818f1b81) (w 0x1cf66e087f8839f 0xa542d286590fed 0x137430480190442 0x1ca42cc826d04d6)) (q (w 0x199444f88a70d9a 0x1cf43f28c870922 0x13d401284450742 0x370c0e787f90a0e) (w 0x1fba0e7c7f909ea 0x13d401281cf0caa 0x1fe4214840d0a4e 0xa1403b80a9064a))))) (q (q (q (q (w 0x2ba42828b471b76 0x112424089a508f6 0x206a054cb4708f6 0x19920e7c84b02ae) (w 0x942e8429593ba 0x169601289728923 0x274a39ec03f0ce5 0xf7c24647ef857e)) (q (w 0x27760128b2e92e7 0x6f21d4c5eb0751 0x355446e4cd586e6 0xdd465181829aab) (w 0x1aa408783270652 0x1994452872f126e 0xdcc33d4dbb804a 0x370e0be8c9106be))) (q (q (w 0x270c4688c7d19bd 0x199434589511b86 0x20c0448cdf804a 0xe546dd83750652) (w 0x9434686f10726 0xc2c1aa83909b77 0x370e01281f303f2 0x31ba39cc41b0e71)) (q (w 0x23421f4c6f8166 0x24760cb891c9b8b 0x2f2a4a3c87b128d 0xb2c16b8ac1041a) (w 0x30026e3c317062a 0x1a943b9860316f2 0x21cc5cb8599030a 0x3f424385a1050a)))) (q (q (q (w 0x2384012809b00ee 0xf8c2e046a58122 0xf8e16582d71582 0x35d413d4b79862a) (w 0x371c3528b791803 0xc5c18a82cb05ae 0x183460046a58466 0x13cc31f4b798596)) (q (w 0xb2c16b81c507c6 0xc5c119831516f2 0x18fe04d86a51b8e 0x16aa352c3690505) (w 0x2bfc4114c01804a 0x2094417882b1052 0x66c0c987ce905f 0x36d60128db49b8f))) (q (q (w 0x20ba372c6e510a5 0x30043ce8779129e 0x9432e857f0b2e 0xc5c07e82b50f3b) (w 0x197c0148125185e 0x2ae408e8dc705ae 0x1a943fc4dc9862a 0xc5461783171b92)) (q (w 0x28444c84dc99572 0x234e1d388d29b97 0x1c25ecc42117b1 0x134c2a18dcb084e) (w 0x1e740df818918be 0xdac5e887f907c6 0xad432f86a50b2e 0xc5c07e82cb05aa)))))) (q (q (q (q (q (w 0xa4092811d185e 0x15fc55c83151b92 0x150a6e6c65d05ae 0x62462f8dcf9916) (w 0x197c35287f90f3a 0xc5c07e82d7056a 0xa4092811d185e 0x37246e68ab9062a)) (q (w 0x37261198b788f3b 0x373652d8a610251 0x2b6445283fd16a5 0x151c551825d0c0e) (w 0xe7403385ef11f6 0x3f416a8dcd1862 0x7141188025000a 0x37243fc8ac10b76))) (q (q (w 0xb5c5e8865f0f3a 0x19e1658317062a 0x229403b838d16a5 0x37341ce8aa311c2) (w 0x9400280fd1862 0x1fe41b5806700c6 0x2b042dd81c50462 0x372416582d505ae)) (q (w 0x18e18b879d062a 0x2092033cd4b16c1 0x8cc5e2423199ee 0x14b43a9425d8f3a) (w 0x1e7431f825c871b 0x37322a3c7f904bb 0x57c2a0817100ca 0x141c62f463f800a)))) (q (q (q (w 0x16f431fc63f0ea7 0x16d431f45bd8312 0xb5c56085bd07c6 0x18c3ce82cb05aa) (w 0x5aa2dec3150312 0x23840af805d026a 0x6242de8dc711f6 0x182c2d541358f3a)) (q (w 0x16ac3b188268b57 0x151c07e85270b57 0x16f6031860b026a 0x5c409d84d101f1) (w 0x18fe16582d502e6 0x18fc02e8b531149 0x4d42a380fd02be 0x1e742de80630c16))) (q (q (w 0x197c5bd85aa8b7b 0x151c07e85bd0c16 0x146188063026a 0x151e1b282d50f3a) (w 0x15fa09ac3650269 0x10165908979080a 0x22922d5c427088d 0x9409a80fd00ee)) (q (w 0x373423881b48b7b 0x182e09080051862 0x1430580b50251 0x2d469988a4816b) (w 0xb541f1820d0426 0x9409a879d01fa 0x1fe416583151582 0x18c12e854705ae))))) (q (q (q (q (w 0x12643d940638b7a 0x1b6c26f807d0f7a 0x945b088a50e52 0x16c1fe8dcc816b) (w 0xdac1d080b500be 0x197c2cb81c506d2 0x16f403185b7080a 0x3f416a865d0afe)) (q (w 0x151c3ce8005062e 0xc5416b8ac1026a 0x17e12e87f90596 0x1fca031c1070f9d) (w 0x301a05ac82115e2 0x1f9c4228ba711fe 0x4a640a87cf106e 0x4d60ab88e90305))) (q (q (w 0x18dc63f85010695 0x84e0df81c31546 0x10f212ecc8b04ad 0xf4452042d788be) (w 0xd2e2ae87f8862b 0xf8e19f863918fd 0xcfc167863901b5 0x151e4c1832081b7)) (q (w 0x15a2aec00500ad 0x2d3a02bc0551262 0x76c65c45b789ca 0x106c22545bd838a) (w 0x231c547441b889a 0x350c4ba460b93ea 0x1474428463f83da 0x30fc62086a10dea)))) (q (q (q (w 0x270c46c86e68d43 0x17e02f83208db7 0x13a23cec48f09b1 0x20de1de84b10246) (w 0x184202fc05f0635 0xd0c02f48d98b76 0x281c36e48e983be 0x23fe14687f68dbb)) (q (w 0x21724bac1df0c7d 0xcf44d149838336 0x27d60038d6e9347 0x3152331c0070cc5) (w 0xaa40194a078cde 0xaa633685648067 0x23a2b2c66d1b41 0x19b420c408f8cd2))) (q (q (w 0x2a60d880a88833 0x23e21d6c66b0759 0x63c4e4466b8ce2 0x15e027805691f3) (w 0x145236ec0050db9 0x199c4624515832a 0x19be337898e8ccf 0x159a462c4d517fd)) (q (w 0x1b5c4de45678ce2 0x1b5e5298c048ce3 0x16da1c9c0250725 0x190c04745b78052) (w 0x16860e185a0811f 0x341a02bc00500ad 0xef4338466d8cda 0x1b5e32186d68ce3)))))))))) (q (q (q (q (q (q (w 0x2da24c7c3b9073d 0x84e5d283dd0426 0x32324e4c41f0811 0x11dc57e4a41850a) (w 0x2a3e24587c094a7 0x1b1c21e8cb11069 0x1b1e08387cc887b 0x214c42c86e51b39)) (q (w 0x2da66b6881490b3 0x62e694818b0f9d 0x20025d3c19b10a5 0x21425e2c7cd020a) (w 0x34c458149b5936a 0x1f1c19c881e97a3 0x7ac1008c7a97ff 0x2b9c1068af283d7))) (q (q (w 0x20940ab880e95cf 0x301e0ab8daa980b 0x30c66208d410305 0x310600380090141) (w 0x1fea62acbc710a1 0xcb44384c8d9b7a 0x2f340c14cb19012 0x32e6046882c979b)) (q (w 0x33de3ed8daf10e5 0x1362683c2a31ae9 0x35ec1414d29874e 0x180c22d88329a83) (w 0x2c3c11b8d409a87 0x2c5461b81e50232 0x2e40d5801e961f 0x943f7401f8176)))) (q (q (q (w 0x187c15a89169a97 0x15f6309856f0afa 0x2aee266887b1575 0x23626b6c077087d) (w 0xa7447048d98546 0x32f62cc8cbc9adf 0x1ab26bac7a9126d 0xd740208d7b8482)) (q (w 0x2d1c5dd4d9d86be 0x2846508898a968f 0x18aa6d0ccfb0bf9 0x4f416c8d5f0c9e) (w 0xb6425888370af6 0x193e1928756827b 0x26aa606c0251819 0x9445649ab804a))) (q (q (w 0x357e012879e915b 0x36ae1d3857113cd 0x1f826dec18f0729 0x87c41547e186ee) (w 0x373624c8c069b93 0x1e5226bc68909ad 0x365c21e4dd1843e 0x374e0cb87aa887b)) (q (w 0x2c4a6eac1970f65 0x944bb87bb032e 0x293c10885949baf 0x281c6584a4f83c2) (w 0x1f726ecc0250722 0x35f26edcaf51512 0xfb45218b6109ae 0x2bfc43044d7811a))))) (q (q (q (q (w 0x20f4437884b10d2 0x377614686009afb 0x212441a8dab108d 0x2dc1574835909e) (w 0x17642cb42af84aa 0x377e2968d9a908f 0x22bc5f1852d0431 0x32ac33d42198ec6)) (q (w 0x14b6193832915a2 0x2f8e0ff81f50b09 0x2e965d2842507b9 0x32ae0c48a4511c1) (w 0x205a1d4c39d0751 0x201a6f0c8190ae2 0xf4c2624b8f971e 0x16b63b085ac9bc7))) (q (q (w 0x365a6f2c715087d 0x1b041144d97804a 0x379e60a83228d83 0x31aa6f4c1970f75) (w 0x13fc3d24c6b868a 0x21fa6f5c193032e 0x55c28f487f8b32 0x2744404ded8932)) (q (w 0x137c1d0844c9103 0x37c603e8b129bdf 0xa2c6f847bd8f7a 0x83c16583509be7) (w 0xb41918321005e 0x21c46258856841f 0x20fc63087d69beb 0x111c0148546907f)))) (q (q (q (w 0x37de1928c22888f 0x2dfa4dfc659137d 0x10225bfc2110ca2 0x17bc2044df98cba) (w 0x37ee00289d90c1e 0x182a5bfc9bf16fd 0x14474805f0cba 0xee41f0892c8c17)) (q (w 0xf8630585bf0732 0x78c015841b13e5 0x16fe02f865d185e 0xc8407e891d0f81) (w 0x2f4c3fc889f0d12 0x945ea85c3040e 0x144df83e10b7e 0x2dfc617865f16fe))) (q (q (w 0x65c3e043e18cba 0x150e55f85428b7f 0x16fc397460b8312 0x2476192802512ee) (w 0x1c84140822b0e81 0x24743fc809d03c6 0x2204611894e8e83 0x1d0432f8005013a)) (q (w 0x1ec46438df2923b 0x9448e86650ff2 0x111c01085468f63 0x1edc57f87b8888f) (w 0x24b66ea81970a8f 0x1eca2a3cdf10a8d 0x9449685471be6 0x19943d487f90f62)))))) (q (q (q (q (q (w 0x9448e879b0eee 0x1ef22a3c65f137e 0x1ea43fc85471ae6 0x1964012891d0cca) (w 0x151c15a8a028a8f 0x30222a3c65d0e82 0x214a3a0c89f115e 0x37cc3da47b18f12)) (q (w 0x2384332844f115e 0x1ef6012854708f2 0x182448ec41f1bf1 0x143fc87bd13b2) (w 0xf862a383e10cbe 0x253c01486a50645 0xf8404e81e31102 0x30521f0c65f000a))) (q (q (w 0x151e19083230422 0x182619287a90e5d 0x1a9642d8a1310ad 0x214c42d8d610f9d) (w 0x11ec6e388af1bea 0xf84012844f08fa 0xce435247bd8ff2 0x355a352c85b0f9e)) (q (w 0x192443782470986 0x192c6b08a330e5e 0x1e1c33286f70672 0x22bc3b184150d1a) (w 0x210428a884e9103 0x220632f80251102 0x159c23187031595 0x1f542948cc11742)))) (q (q (q (w 0x105444087cd0fb2 0x1dc435288af0ec6 0x371c32f80250d1a 0x1f4419c85668d4b) (w 0x1a94432886110a6 0x1d3c3e846a59b8e 0x21ca381c86510c2 0x199437b87031ac2)) (q (w 0x30643ec474f804a 0x22064208875109e 0xe9420b862f11dd 0xa343338ba11132) (w 0x1f5c44cc7d50a9a 0x22043a787cd0f96 0x1dc45b087290146 0x1a942af868d0f0e))) (q (q (w 0x199437b870307c2 0x1c0e21880250cbe 0x1f323a7c1930fb1 0x31943a781931132) (w 0x157c3818c871ae6 0x1ca43b887870d4a 0x28c0128b610d1a 0x196421887f907c2)) (q (w 0xbac6e346a58cbe 0x52c3e147038312 0xf9c4d48d89035e 0xf8404b89db12de) (w 0x1d3e3e5865f0f9a 0xe9420a852908d5 0x1f3c2a688af0ec6 0x1ca439987030e9e))))) (q (q (q (w 0x1f2c3e887d716c2 0x28c01284310f9a 0x17dc32f83e1012e 0x11ae3468dae874b) (w 0x91c14486311161 0x229c26183d1082a 0x312c493872f1166 0x1c0e42688450ec6)) (q (w 0xe940128dc708d5 0x25bc48e898888d7 0x25c32f800513b6 0x145442d474f87c2) (w 0x1d3c2358841109e 0x943de86a5074a 0x2bb21d2c6590cbe 0x21d4427885b1b0e))) (q (w 0x153443b446b9082 0x112c1d08b610e52 0x14561f0809708fa 0x21140cd8df70e05) (w 0xe8423580250a2a 0xf8404b847d0896 0x19643fc88430cbe 0x8d7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(15,515043206896254627164032450700),(18,129),(24,6752269527285920596103),(25,8892371075658583056529),(43,7896138809287613046923),(47,1121499123901980838),(49,1008889885857865751),(51,5839044630),(57,515044717463179285298995609736),(58,40047192331988312521137636160897663115),(71,1035928528602734689),(82,8486322025807343861928),(83,109412029908202684592807978),(84,1013423727491358865),(86,119859250954267),(90,1288131758478589966),(96,6491079259500535764906447581921290),(102,28110587807869520008265734),(104,544757697290793403921059741836),(109,9187573047676252905653),(110,9150620989088540393569),(112,1089987120515678387),(117,64383048328715367900954771),(123,4949432886693967323635782427803794),(125,329429556983314167756427346892381201023123),(139,118477903405421912725274630),(141,118207768879242),(143,63475173277808086433841299),(148,37222805977165798126282607023404498976),(149,117659959230615),(150,12618009843415447429145),(154,2312459644815663473045342135779342),(155,74962256289190918019350625),(156,34759827421229969580310534),(158,8966171580347039801491),(163,224852074258438),(166,576510784042254365),(172,27202970889757340920266758),(177,1085481319381712967),(179,119859250946183),(191,1058469621920293067),(192,157232310468630),(193,157232310468622),(194,157232310435854),(195,157231907782670),(197,123155772538913),(198,123155772473377),(204,193521630584849),(206,33853944681715447718035462),(207,72543149938081232161874012),(208,32438814482449),(210,1585329197751148561),(218,554660008236408864685138469000),(220,911232676960712175905661231149),(222,222104838832168),(229,31131758528153741401669642),(231,1080983769819512859),(245,72846414748439485005226118),(251,891425031574052344718489616454),(253,117277610995353480843231249),(263,5030527862485205598722681233064071),(265,616567590700045578468744102033),(266,127008761258150),(268,65894057930196373654478880),(274,17531121683048928624328710),(280,846820508149536170097108508694),(295,103915594293390),(299,1121528813870252205),(300,544755278406032920444406988938),(301,1085496168627544240),(302,1121528813870391469),(308,11142090152090762821673),(316,792729753094307879),(318,792729752825872427),(327,1360149213027319825),(330,576490992228941846),(333,33851841631294956146851856),(340,12987016787981905428497),(343,594274089530533616215502471304),(344,8892389088408227872910),(358,968375087236817043),(361,4746638487916962420415619037257760),(363,12322933991431280402446),(372,1085481322938507406),(373,1013424279260496014),(379,136904768463029),(381,1085487920612253835),(394,36271648864106050285371436),(407,3481963),(413,2434168958625181997713866424156184),(416,9187564045425672847533),(420,136901614207129),(421,93469628833838),(422,136351858475160),(423,11806492698715896414225),(433,11585037213481465954351),(446,2250764014361208225820),(454,4722803382066648186909),(455,11806492730052850417711),(457,175925887369248),(459,220457719136328),(465,38689205287875036433350678),(466,5030607098808854683768295827636359),(468,9187564045424532250829),(470,1441218403963764753),(472,103375185313601849316196424),(477,1121523315976626377),(482,1292580927314640918),(484,599232500292500697545736077446),(491,8560329705974331482318),(492,131956428636193),(494,1121528813870252208),(496,7896138811487173083271),(497,9187573055923462529205),(498,92369178402950),(506,32039412254177976394006534),(514,73148535450834849361936523),(519,104584701487576381735493665),(524,15200626076826045120544),(525,113813212414094),(539,7018560560291902968519433935601686),(540,1504246261309063238),(541,1504246261309063182),(542,579425459663930066662071066638),(543,1504245711217672206),(547,7674777890849063100551),(555,279801955150999487070983520271),(565,5030634336512291855662140653682823),(570,1121528814205788361),(571,116562259992721),(575,96768433111086),(576,123709823328401),(578,132506252378321),(579,1040432681274704047),(580,1085494517279613073),(584,58830449360938),(598,8929264587446643253417),(605,8929206034605582499975),(610,28110329535413350150782982),(613,121510196502728),(617,465519862336850895076083253388),(619,3948013107173992554522),(620,188022327492678),(621,188022327492630),(622,188022327394326),(623,1540278906820018198),(636,14430077081),(639,132506251927705),(642,123709756219537),(648,1117015866649149592),(652,27808651550416138681237526),(653,98967926169768),(654,1558296054712582170),(655,1558295504352788506),(662,117276946601783268303298598),(664,1837521980522823709),(665,3431499767861029175324),(668,544750442739634438176733528204),(670,121510733349021),(671,8855274888140710928435),(672,123709890822301),(673,1121520016166224029),(674,1094496220117393614),(675,8597025012095827361942),(676,1585329197751205905),(677,38689205310399632243949594),(678,1540294300586926150),(679,12987052816778052313120),(680,6510051384),(681,886437913989574825051809439842),(682,12765628834750780792858),(683,1360149213027287054),(684,10551929466763308433433),(685,391851654179455002),(686,1035945575932190859),(688,108203104088588605979025455),(689,1585337444088905760),(690,1585329197751590944),(691,544997683828817952),(702,111834013960417611940257874),(708,891425031574052344718489354278),(709,9187528014429362249878),(713,596757225156504630374375481510),(720,9187568552323835166893),(722,481918149437308975),(725,7637875395503328444557),(726,15053083657681976754216),(731,15436669079),(734,70729023460508926341406892),(735,1179681),(738,9150666051479267508390),(744,576519582752784426),(747,130305953980587),(748,16242204843),(751,8855495627750747005067),(762,8929174493463661822102),(766,1540294300586926102),(772,8855270416978824658976),(773,1121520016166199329),(774,1085468127255675049),(780,157785757728790),(782,576524531696025650),(785,136904298963163),(787,1089990971020664967),(793,1675403390463221812),(794,112443752355270242096021554),(799,8486439136440018600103),(800,132506722082992),(802,1085484072322023622),(807,12415533088),(817,8486488680436113793171),(818,3539072),(819,544997684231667760),(821,3579082731498519478331),(822,62128917176352),(823,11806956639300933353504),(824,601711403165235841136890003606),(825,213856219643910),(826,8486466158039661658246),(827,216055242899462),(828,218254266155014),(829,213308745809960),(830,34456636623030742931537938),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,3449143),(835,4722852930459380867114),(836,3514655),(837,3547451),(838,3383424),(839,1288077327485755417),(842,544997681010171936),(844,3514649),(845,3547417),(846,96768164479022),(847,3383583),(848,65892212967520139009589262),(851,1117015865104793657),(852,3547423),(853,216057524879400),(854,32038452888361113923944458),(855,220455571390504),(856,216059672625224),(857,3187043),(858,436899745416740896),(859,3186983),(862,3186987),(864,14905446625006609326090),(865,3383599),(866,8597218666330316988586),(867,981868287690989591),(868,4722830383870988599310),(870,3547439),(871,9187564044322335940742),(872,3186995),(875,131956831363128),(876,3383607),(877,55617339787097661344317466),(878,936862535235518603),(879,1058466322848465038),(881,3547447),(882,8634112177563386011744),(883,576493741612089370),(884,1288072926284922897),(885,13872496542762679066649),(886,599232500034115663481835536518),(887,1288077325875019802),(889,3088705),(890,3416411),(891,3547457),(892,3187015),(893,3099395317538511470598),(894,3252597),(895,218258695880776),(896,3318091),(898,224306009833544),(899,64685206127272410331078795),(902,576514083919183889),(904,500916914189722934589693033385873897816104),(905,4722848418062922276878),(906,3514703),(908,9150639005139001606187),(912,932341341542989959),(913,2951834876848168452113),(914,3449175),(915,3357676757270472687630),(916,3514711),(918,554663030772336848386302378016),(919,70372502667296),(920,1562812298723778615),(921,3514715),(922,4722848418613416288282),(924,7564079388915934544008),(926,1751941487941246982),(928,599230686903766729116694609942),(929,3514721),(930,1288055334098911249),(932,38688983926947801589170246),(936,6125867125761287662362824324538382),(937,136904298430497),(938,3416427),(939,3758489632),(940,2147663886),(942,14462751814677760114728),(946,96218408665137),(947,96218677321870),(951,38689574294820702671994959),(953,3481969),(954,4722776353871411855374),(955,3416435),(956,3449203),(958,74962293200719307437859016),(962,74962293200719307437867208),(964,1585337444088807456),(965,3449191),(968,11806492700365767835677),(969,132505983885488),(970,576493741612023834),(971,12322888959833724805134),(972,1040445877024571527),(973,3408000),(974,188030649032774),(975,3473536),(976,4722884453457749270607),(977,11544100917),(979,10470162465),(980,131953073455153),(984,106393958637237965888815136),(1008,927827290380279867),(1010,119857237147681),(1015,4722884429266077171738),(1018,767595368392434672892147269682),(1019,8855491099955487432747),(1023,117659959230487),(1032,963872585039691799),(1038,554663635456612089288302166160),(1047,7505090787060779112545627602010162),(1050,59487983428382150590640564383324520527),(1051,8966158069548157690003),(1055,10552627598929632837658),(1059,1089998116705624230),(1068,599233709661082659456545456166),(1073,614091105900292572028834799814),(1085,1810641),(1086,113813011112078),(1087,1612416773058781282),(1089,2629919),(1090,123159932780577),(1091,9150621011627119288416),(1092,1396163716999209010),(1093,1288112512663248928),(1094,1058459725644046478),(1095,932357836364963985),(1096,4722618710839204691982),(1097,3449209),(1098,1008908577555570715),(1099,73450914556265487358607560),(1101,1035947773545725979),(1102,4722803376016112959510),(1103,3506304),(1104,128653330300961),(1105,576504185160417297),(1106,70370891841550),(1107,70376865202232),(1108,3088695),(1109,1414162721406165018),(1110,517964540790104090),(1111,70375254392864),(1112,3099395317540793450536),(1113,70376865300536),(1114,3481959),(1115,4722884455657577693222),(1116,8486326530506415587462),(1117,8671005660219421368459),(1118,70730683838633239379574991),(1119,9150666051479267770566),(1120,1040449725315334286),(1121,116562125701262),(1122,12618554831199376433222),(1123,1053962173196869770),(1124,4021867631414115401768),(1125,1058448728514674830),(1126,11142297321521979711530),(1127,1441214006924009504),(1128,576491542320398358),(1129,103367400792108542871592982),(1130,1080949679992578107),(1131,9187564043226314358990),(1132,1121528812326477993),(1133,100617260548135),(1134,1288079525166710798),(1135,11142315338119512449038),(1136,15033565217),(1137,1855549573440340000),(1138,8043712770668483002454),(1139,1013423728900579470),(1140,1121499123834757255),(1141,1396182408629731366),(1142,1288082823433101326),(1144,1044962122311065775),(1145,287),(1146,3579082725449796026397),(1147,3481935),(1148,4722632221637885435918),(1149,15033663521),(1150,3416379),(1151,8855491099951259574315),(1152,102814874558598),(1153,1040449725382910154),(1154,3481903),(1155,123709286916303),(1156,11437526324480443850790),(1157,12483526717),(1158,2629943),(1159,101713415897120),(1160,4026990624),(1161,2547999),(1162,463901001410535438),(1163,1040432131183337622),(1164,1121496924475826326),(1165,213310893555784),(1167,96722330548270654896406560),(1168,413),(1169,123709084794958),(1170,175925887434784),(1171,70372771168288),(1172,1013423729370775712),(1173,71333523232276441975726225),(1175,1044962120432017583),(1176,1040432130981970062),(1177,34456525915544701768908806),(1178,1121528813870080169),(1179,70372771102752),(1180,8892344067255361183910),(1181,13208413754460270542886),(1182,1008926173768187931),(1183,842269899086766219),(1184,932347939015483531),(1185,74962293200719305290121384),(1186,539804123670973337397513945110),(1187,16175046832),(1188,8855446075509857976462),(1189,1080987070167130256),(1190,70730204160228680669446282),(1191,8634058125027579117706),(1192,17833685210871661313736710),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,13872528070710057934904),(1196,11142315338119445266446),(1197,1117021357562339383),(1198,1630414672786972770),(1199,828762947891413043),(1200,936862532081139847),(1201,1040432681274703918),(1202,136349642858551),(1203,132505379938511),(1204,11585073224686030372890),(1205,13208332681418425950255),(1206,1013428127551553686),(1208,13355960682153647882282),(1209,1080987069898653840),(1210,69520909405721580577022087),(1211,131951059410991),(1212,1040449725315760270),(1213,114363102093451),(1214,123709890977992),(1215,118211594215559),(1216,14832722120),(1217,1835041),(1218,1085485721589465289),(1219,1080963428250878096),(1220,9150670557827942711496),(1221,15101255884),(1222,968389382498336903),(1223,954876934147858567),(1224,16711950540),(1225,136351858401432),(1226,1914056233065988110),(1227,1085491219147604166),(1228,1117010369091010712),(1229,5030617005654120920731282910216344),(1230,599232802376341099175820443793),(1231,1080957378722119729),(1232,1288077324331466777),(1233,100617461899411),(1234,15101165721),(1235,1085463728604979342),(1237,481935743771099215),(1238,2066283061724913541134),(1239,130307833176236),(1240,7505387856700126030729720984199195),(1241,113650834045464184061427737),(1242,12766200861180407545948),(1243,1085496168627806416),(1244,8486488679886492393677),(1245,1288061931168702486),(1246,1040449725517127830),(1247,1040445325926916231),(1248,1950089428668399638),(1249,70370891874326),(1250,3209985700644520198170),(1251,4243161012350191083534),(1252,1067481769178652810),(1253,61057026490673648194666635),(1254,1085494518957400233),(1255,13577348635934797389872),(1256,70729798237272470224715911),(1257,576493191252230170),(1258,576510784042172438),(1259,68008497545424204245057670),(1260,114363102478471),(1261,1085491219147604103),(1262,26391433527334),(1263,8486466158589753508040),(1264,8486331036855090659496),(1265,53332488618016),(1266,4317051569790144544820),(1267,13208413754460270772294),(1268,75264524655623515695136942),(1269,1121523315976364201),(1270,13208386729564038815782),(1271,8560329705974331457736),(1272,1040455772629491847),(1274,8486470650642897944723),(1275,1558296054712582203),(1276,614085967264501865862003212471),(1277,1085497266327126161),(1278,70730683825120790760251596),(1279,1121528814205984976),(1280,576522881690370096),(1282,8634058125577939419334),(1283,1441214007192444960),(1284,15090724729618744590346),(1285,26297235985448724523532298),(1286,66524144861216),(1287,1013430326641533073),(1288,123709487816849),(1290,186368428949510),(1291,9187564044875917402320),(1292,12175256455500821782571),(1293,69520134529876093897367686),(1294,1040449725516931207),(1295,9150521906047507890285),(1296,1504246261309030447),(1297,4888640139939974774716667598012592),(1298,12322934001327489499150),(1299,792729753094414482),(1300,33853797224871843798065196),(1301,1396182410777255974),(1302,75264524642109967228846280),(1303,188022327492633),(1304,4132561606655254822952),(1306,1085494518957547718),(1307,1085494518957662409),(1308,132506990485703),(1309,1504253408134668358),(1310,32438948806682),(1311,1630361895557636173),(1312,96218407903247),(1313,416),(1314,1085491220020101280),(1315,16106528815),(1316,930969599633459168233206153288),(1317,1085491220020125856),(1318,1085496168560591049),(1319,8966158060200966676649),(1320,13651113095329265180691),(1321,968390482009923719),(1322,8929061901822569136274),(1323,1540294300318351379),(1324,9187564032779745624237),(1325,16711868620),(1326,1121523315976560841),(1327,1044962122311319758),(1328,16711778457),(1329,38689205287875583437651993),(1330,347),(1331,101716906614956),(1332,824250001340702771),(1333,162179173138438),(1334,17531343052985563827470346),(1335,63779392733266),(1336,842273746773524627),(1337,1612416766616059942),(1338,132502963167313),(1339,132506856513737),(1340,53199119357155448965939336),(1341,9187564043773251289260),(1342,1044962122311327951),(1343,1035945575999725770),(1344,15680250435441118732358),(1345,569508639874179046496250413171),(1346,114363102224523),(1347,13208413748962376736809),(1348,1288077325875019790),(1349,34456489031063754745643026),(1350,819750800968704143),(1351,132506252353552),(1352,1085496168627699915),(1353,9187564043225576104141),(1354,1058460275534569670),(1355,9187564044874642219212),(1356,136354475983053),(1357,10551947485560669921312),(1358,133606837706953),(1359,17531416866987303042629638),(1360,1013430876330262673),(1361,1121528812594897041),(1362,544759813907237043329574289551),(1363,1040455772629557383),(1364,1044962121035997319),(1365,133055538421906),(1366,1040449725315375251),(1367,9150666051479267893455),(1368,100067437764751),(1369,1121530463137489065),(1370,968382784086392978),(1371,515045625559591137409573855375),(1372,842273747645841542),(1373,132506722214088),(1374,1121528813870399686),(1375,136904298864847),(1376,1121529363692978356),(1377,111611974123661),(1378,32038674276311596202786826),(1379,53330273763357),(1380,136351656902713),(1382,579421832554398342737652990090),(1383,968387729405624455),(1384,213308745850927),(1385,222657211752454),(1386,11806492700365566509081),(1387,222104838873135),(1388,72845898136035275971076235),(1389,1085463729074946190),(1390,932356186829086859),(1391,106390194929469433955590176),(1392,8486322025257252274310),(1393,32039412254177976394047494),(1394,8633913992245169733770),(1395,1040455770481967273),(1396,123705595469969),(1397,8117409665079062012051),(1398,3506273),(1399,62871485144761566481203340),(1400,1288061931168702478),(1401,1040428282691272873),(1402,1288079523354746894),(1403,1040448076048335047),(1404,1008924526245576761),(1405,7933036814230610911367),(1406,968388282986668167),(1407,111829881547431942942285874),(1408,118209782145162),(1409,12766200861180407021594),(1410,113811198722191),(1411,16242204891),(1412,1080961228623446157),(1413,576949579437753854169768378502),(1414,13824811023),(1415,581901641567992283501677453446),(1416,72846414644858892733243558),(1417,15975456854976208568334),(1418,1040432681274695830),(1419,8523413684433464967302),(1420,8929061901823307538601),(1421,968391031765778567),(1422,8892339564757392293904),(1423,8265082711149895884847),(1424,1040455773166624934),(1425,69823804979453883109982342),(1426,113259898847265),(1427,23575750664013640577925126),(1428,747788327911460538984306098190),(1429,164380478373928),(1430,72543814313632103021019278),(1431,576487143736950822),(1432,11437499272096421175334),(1433,118211661652110),(1434,936862535705018507),(1435,1044962121573064870),(1436,599232499111764944048062873743),(1437,127008760782983),(1438,1053967121804583059),(1439,9664323599),(1440,8486511180284925698087),(1441,1085496166949920910),(1442,1121528813870399654),(1443,8301967174510170022033),(1444,1053963823470960778),(1445,1049465171377447046),(1446,71333560143779537324466315),(1447,126458200121478),(1448,188022327492663),(1449,113259361722383),(1450,12322906976431257542726),(1451,1657386792259280913),(1452,130304208887976),(1453,371),(1454,708163969013839111175342243872),(1455,1080966175620202523),(1456,428),(1457,73146875099735434166681735),(1458,164378196393990),(1459,56826413423925238221193362),(1460,1008908581313396769),(1461,1085496168627437740),(1462,842269348727054478),(1463,8523328107792261324935),(1464,8523413693231168536710),(1465,1094503917571063974),(1466,101716571013289),(1467,6862977020473640075402),(1468,72844680538322124993282214),(1469,123159933321309),(1470,576510782230208526),(1472,9187564043223428407462),(1473,833266548525547670),(1474,1121523862846480534),(1475,968374537145409671),(1476,842273747109200022),(1477,123159127375905),(1478,56826413423925238221193367),(1479,8634112154473641828406),(1480,851283146326794409),(1481,995390085313699978),(1482,1040455770549117063),(1483,127558852501670),(1484,9187577558973266985127),(1485,75264561576132708304060583),(1486,1053944579802652841),(1487,128657893703713),(1489,1085496168560730313),(1490,1121528813870227632),(1491,126458870415393),(1492,132505379938449),(1493,136355549880488),(1494,16108036281),(1495,13355929156955920621615),(1496,133606435250377),(1497,1121523315976298665),(1498,65894353330339971014918343),(1499,981896331680506002),(1500,2596413366571885129873384928395282),(1501,1013423729169260689),(1502,30790016974870),(1503,1117024664621293736),(1504,74962293200719306162569384),(1505,990912328840593562),(1506,981884784526180375),(1507,128648968003659),(1508,117657945956491),(1509,96768768655499),(1510,4722803376016112959502),(1511,2147696662),(1512,12766200861180407791708),(1513,128104850071694),(1514,8634058125027780444298),(1515,1121528814071316649),(1516,111611974221965),(1517,16711868440),(1518,123159665287320),(1519,128106460790951),(1520,1441222253462618141),(1521,1612345298024603689),(1522,8744810635517526139046),(1523,517946396499173398),(1524,126457662332999),(1525,8523382168583599734931),(1526,8523413690482456576143),(1527,75264635363083714307678358),(1528,4746653365566915461945481910894726),(1529,515045625596326953934933082138),(1530,96768768565387),(1531,136354877808745),(1532,16322417233370934451429382),(1533,1288149352677900302),(1534,554663029812921475432974958618),(1535,1116994972370288697),(1536,43433863675926),(1537,936862533691826311),(1538,981897980947316763),(1539,12765628834200420999227),(1541,13355924648408021327914),(1542,11807033199947459985440),(1543,7600851288121161212048),(1544,1058442681200779430),(1545,968375087236792473),(1546,842273747646120104),(1547,18438258805648117498970122),(1549,1058442131310518414),(1550,13872496542763753201720),(1551,1085463728873414798),(1552,1277985),(1553,109413756493959),(1554,1094477526137757831),(1555,6899911046515666509959),(1556,34155733450810477590773809),(1557,16242204859),(1558,6125540257300004097690147737665578),(1559,101167351849095),(1560,10552519497145680920590),(1561,6936818046012461760659),(1562,14757908699015465558034),(1563,1040432681274720431),(1564,11437499272096421175318),(1565,136901614297260),(1566,828762948898177171),(1567,119857236893723),(1568,113259563843727),(1569,8486484121854260568154),(1570,8265123242997524987979),(1571,1085495067438088337),(1572,8633913996085943459883),(1573,66526963695648),(1574,1072111387911986396603986739214),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1577,8486322008206566809616),(1578,128657490829387),(1579,1441222253529718809),(1580,1008919572671488015),(1581,16645005554),(1582,4543799557155107736773363735101585),(1583,10470228001),(1584,157236001456153),(1585,123709890470041),(1587,1950125162796302374),(1588,747805852612901954708832616486),(1589,1121496923670519943),(1590,6863017558368784269427),(1591,66498631664601462463430801),(1592,10847144907794660253719),(1593,74962256293718159898493070),(1594,1040445877024596103),(1595,1914089222441812010),(1596,932341891634380939),(1597,1085496168560328873),(1598,213858971246598),(1599,1121530463808970936),(1600,127008760971369),(1601,75264524655624065786445995),(1602,1085497267669303441),(1603,14362001441),(1604,1396207697397170198),(1605,136905372737745),(1606,1116994974383554617),(1607,8486515704233438339277),(1608,213858702778378),(1609,123709085573273),(1610,162181455118376),(1611,224307486441571),(1612,1121528813467697312),(1613,4722884429816101527578),(1614,827016490425324027076103684110),(1615,9187564045425673085073),(1616,1085491219214500000),(1617,2176950012070290743302),(1618,7504788693721075031186426613301288),(1619,8195009592078595304595239553302568),(1620,222654258888719),(1621,1085488470703603745),(1622,1121523314097250473),(1623,1085491220019675281),(1624,1117024661197946937),(1625,72845455256526777952116878),(1626,75264561576132708304052391),(1627,1085468127255666827),(1628,1080977167783157775),(1629,828762948696719399),(1630,1612416770911297606),(1631,1639371844329496620),(1632,62126433886240),(1633,936862535235256395),(1634,1040455773166362759),(1635,4722884455657577725994),(1636,1010267275345448851108805279782),(1637,103916131229862),(1638,10551947481162623344672),(1639,1121520016166199441),(1640,234214121812410383),(1641,8929061902373466005673),(1642,1819487788522111016),(1643,103916399558813),(1644,3288653839),(1645,842269349062525062),(1646,11806492698165737947153),(1647,146093548989188213653976989702),(1648,27203745788116975902408719),(1649,1121528813870096557),(1650,73751411801025943633666201),(1651,157235464585233),(1652,1824007880018452495),(1653,8855473083357954695207),(1654,75264635291046463315312792),(1655,1121528812259319953),(1656,1932092074401251350),(1657,842269349196734606),(1658,1288072927291637782),(1659,15201053949030168395808),(1660,824254950418817166),(1661,343),(1662,32039965665507386935296006),(1663,1085466478122467473),(1664,132503232192657),(1665,1842005786659029032),(1666,1540340481685938263),(1667,132503232192687),(1668,1116992772810154000),(1669,837748700830187535),(1670,157240564826126),(1671,981902378725490711),(1672,238046415110166),(1673,4722803382066446860314),(1674,55617266144289887205113992),(1675,3948013091778682159121),(1676,252556090431464459462022324230),(1677,8671005660219421614219),(1678,8634098644228005576842),(1679,1117005969499996217),(1680,136354475212833),(1681,123157516566561),(1682,111829881506892948957519927),(1683,927843781712404495),(1684,1540287703248683087),(1685,100949475365900790123339790),(1686,38690090853206458142302240),(1687,74962256293718160435437736),(1688,14631256091),(1689,9664061455),(1690,8117553796212875042955),(1691,128655343083563),(1692,7932924208295196278922),(1693,708171223601909577270332014624),(1694,596757829619378413292138127536),(1695,13826056343),(1696,932341341542989970),(1697,111228776039627134098743344),(1698,1040455771018895529),(1699,986402131471908998),(1700,96768432914478),(1701,517946396431958042),(1702,9187564042676491477199),(1703,15052930516600733884422),(1704,584378731421040985658298343599),(1705,1414163272303001629),(1706,576510784042172430),(1708,8633913992243559088167),(1709,968376736571383955),(1710,7674777880953391005831),(1711,424),(1713,70370489188366),(1714,91277847448039477437923375),(1715,1360149213027319846),(1716,10201538617),(1717,55616380669045303061651592),(1718,1504280895925338182),(1719,1008903635055517729),(1720,1950106471165780006),(1722,8855220860889174868000),(1723,4722848400468722704410),(1724,1292580925569687590),(1725,32038452901873012317683722),(1726,7505090788874315469965556129333298),(1727,579421832480570821403529765002),(1728,6899911046515867697290),(1729,1040455772025577647),(1730,9187564043226247192749),(1731,1932107468168159302),(1732,12765664862997775466522),(1733,9150638968851158327395),(1734,1121528814138876129),(1735,113260167282721),(1736,62126165450784),(1737,1288072927291588630),(1738,4026925088),(1739,335),(1740,1085497266461343889),(1741,6510313504),(1742,6368939076971017257972522568499240),(1743,8523382166934332252302),(1744,63228026216470),(1745,596757829656226861043491938471),(1746,59822521210098784730594229708680224808),(1747,70370891874318),(1748,432),(1749,886401642377635721902182555727),(1750,7018293144695921571928420030791706),(1751,15201202598604196544537),(1752,6510215200),(1753,62126433763345),(1754,56630687948822),(1755,420),(1756,131951865233441),(1757,355816809846669344),(1758,1441222253261226013),(1759,5839044663),(1760,26391433445390),(1761,792375319070627035314632597536),(1762,1504245711217672239),(1763,15033630753),(1764,8634004010904221769771),(1765,136904298438801),(1766,104576326629737570555781179),(1767,1121528813467205789),(1768,4722848401019082498074),(1769,100065222246433),(1770,119856431841313),(1771,15975961310915394396174),(1772,96723216235194864068059168),(1773,86444911419900391755874318),(1774,13577380161132188794927),(1775,53332421115933),(1776,8634112156672665083962),(1777,230281330858954635311359008774),(1778,1932087675817869326),(1779,6899906536868456743062),(1780,131951059927073),(1781,1085491215791685665),(1782,12765664862997775466555),(1783,103370795438902506085302294),(1785,1950129010549981201),(1786,9150666047623325679648),(1789,596757829139718026979221807239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276c27f873900e5 0x1423e846b0362 0xf841d2802f012e 0x6c405480bc80e7) (w 0x13444c7446b88f6 0x804018802d1532 0x47405e82af055a 0xab604b802f08d6)) (q (w 0x19742048c230835 0xe541928447000a 0x197c33286f7050a 0xab40c48097004a) (w 0xabe1d283e100e6 0x2762223cbd913b1 0x111c036865d0812 0xab40d582af0172))) (q (q (w 0xbc039865f000a 0xab61d283e1012e 0x199c50082e70675 0x37d41468cc1119e) (w 0x2d843a183050f62 0xabe01286650dee 0xa34500819b110d 0x377219dc3d9004a)) (q (w 0x37d41578cc10496 0x11ac156844f0676 0xbc039868d0ee2 0x25c01283a5025e) (w 0x1d02039c7f907c2 0x11ec5df8dc7149e 0x197c012844f08fa 0x83c07e8b6f1552)))) (q (q (q (w 0x1cc1e0809703d2 0x25c039879907c2 0x305418d407387c2 0x33cc6e3872f064a) (w 0x33e40128281050a 0xf8404b807303c6 0x11ec6018de6825f 0x25c67981e319f2)) (q (w 0x1cc1f0812f041f 0x305419e8318825f 0x33cc097811d0a36 0x78c3908cf90502) (w 0x1ce1f0809700e6 0x25c097c5011185 0x1cc1a28c2307c2 0x19746808dfa855b))) (q (q (w 0x309c1658cb508fa 0x197c612805f13c2 0xabe03988e907c2 0xc666e38dcb18bd) (w 0xa9c6cc85ed1bf5 0x404688433b88fa 0x2b4436882c50196 0x249c1828d7d05c6)) (q (w 0x20f43cd87770cca 0x1974012872f051a 0x1964397828d0faa 0xc9419f81c50676) (w 0x197c1a98025055e 0xab418c87f911d2 0x30aa065c3e100e6 0x26fc06541018cb2))))) (q (q (q (q (w 0xa146e3890e8197 0x78c140820f00be 0x25c03982ad0196 0x712039c02507c2) (w 0x78c002807316ee 0x1ad409440cb813a 0x1c2094cb7b1216 0x4a42698ac30b56)) (q (w 0xad436f838302ce 0x33e418d8c23036e 0x2ddc00380cb0412 0xa14002807315ca) (w 0x371c04e81e30502 0x2cc057816a8197 0x27414082b31806 0xbcc1908ccb0382))) (q (q (w 0x2be0f1833f0636 0x2bc4d38ced1039 0xbcc17a8ccb16ee 0x308c36f81670636) (w 0xcfc04e81e315ca 0x4a403980050196 0xad46e38281050a 0xcfc61186df0636)) (q (w 0x78c0398ae50196 0x78c635809d000a 0x2ce20e89d8815f 0x34dc428815713a5) (w 0x4a66f986648197 0x340447080cb0f5a 0x32e15a80250c1e 0x4ba059c4230165)))) (q (q (q (w 0x8e635802b0046 0x2b545688c7d18c1 0x1bdc14687d51036 0x2d84332872f0d12) (w 0x4be3fc800d004a 0x113c3d680971ab9 0x1f1c40a88af034a 0x1d0c01180251036)) (q (w 0x1f520d2c07316c2 0x2682107c1cf18c2 0xdd433d82ad98fa 0x215c56a83351982) (w 0xabe00680250f9e 0x94457844f1ab9 0x4bc1578c2f0633 0x1a240118843034a))) (q (q (w 0x1bdc05787f916c2 0x69603980250cca 0x210c0d28325025d 0x4be03980af0046) (w 0x2b420d2c5af1551 0xab61b987db055a 0x204445280810181 0xabe33286f70f8e)) (q (w 0xc94493872f055a 0x1a640118843001a 0x2bc3fc8b610d12 0xaba19dc073004a) (w 0xab440a8aed0d32 0x3401283950722 0x2bc3fc80731086 0x1dc18c42ad8046)))))) (q (q (q (q (q (w 0x1cc40a8811030a 0xab615683250046 0xabe42b8a630fa9 0xc665538657160d) (w 0x1458086710975 0x25c226439183d2 0xe742048a05091a 0xf0400280230a1a)) (q (w 0xc641c88aa90b6a 0xdc46ba43a5834a 0xc7c16780f902e6 0x1cc0b3802517de) (w 0x2cc27e83190722 0x2eb449481b30312 0x19342838007034a 0x2afc4ec842118ea))) (q (q (w 0x7a45b983a51322 0x1e640108aa90782 0x7a45b983a5157e 0x73c15740b38782) (w 0xa3450042af9086 0x371c3fc82af855e 0x113c55f80af0046 0x1cc5548599004a)) (q (w 0xe960d283190722 0x60431a80fd12bd 0x1bf46988643107e 0xdd420b85e70ed6) (w 0x1dc43bb82ad0bfe 0xcec17386890dee 0x1994346879b0e5e 0x15bc1468cc116c2)))) (q (q (q (w 0xabc553857f0b8e 0x8c6e380af0ff2 0xe4403981e90166 0x69455485990632) (w 0x41c30c42ad804a 0x212c3ea820f0932 0x8c156886f041f 0xe4403988430166)) (q (w 0x26420d2c1a50632 0x15fc1d281a5152a 0x2ce1e08aa70166 0x26820d2c00716c5) (w 0x1a24156c7db1a62 0xabe283884316c2 0xabc0c4854318bd 0x2642157c4f30a0e))) (q (q (w 0x2cc1578319991e 0x2582157c4f300e6 0x18fc19083918042 0x27642008a910b76) (w 0xcec15780af0166 0xcee15780231b8e 0xc8c32a89c90195 0xcfc1a1863f14aa)) (q (w 0x1cc00280070166 0xcec15780af0ff2 0xc82065c39113b2 0x2cc1c880cb12ea) (w 0x2082065c2af015e 0x3e40b68b7b0d42 0x15ec32c80db02ce 0x2a542108dc71556))))) (q (q (q (q (w 0x1dc0db83e707f2 0x296c27d84f70996 0x2c6c5678afd13b2 0x32c09283bf131a) (w 0x2ce15780b3000e 0x8c6e388af10b9 0xabc01280b3089e 0x71c699826c8167)) (q (w 0x9433283210d9a 0xabc09781250f52 0x9430480b304be 0x4ba065c0b304be) (w 0x294a097c0b3055e 0x32c09781251636 0xb4058844a8197 0x2bc09283bf1292))) (q (q (w 0xabc04e81e30502 0x32c3fc40af8166 0x8c6e340af815e 0x2bea011c2af015e) (w 0x25c27c84770e72 0x47458d8189005e 0x2c619e8d14815f 0x11dc07a84cd18dd)) (q (w 0x29e40348253016e 0x3d41dc850a80d3 0x7140ef8031005a 0x2bc47d80b100d2) (w 0x6244708097005e 0x218a018c11d0046 0x144e8406992ce 0xc60188dc6815f)))) (q (q (q (w 0x2ce002809b1435 0x78c115829f04f5 0x184542805a8197 0x186049897b07fa) (w 0x3d6240842b1349 0x261a097c2990e5d 0x79c63941678382 0x8442e2416d9676)) (q (w 0x324c2b641df8b22 0x9ee5d28a5a8423 0x2c8c5468027159d 0x106c1cf40279642) (w 0x22f45d88980855f 0x21ec2a283bd088a 0xabe1de82ae8677 0x1c0148b8914a9))) (q (q (w 0xe462ec884716e2 0xe9659083bd1afd 0xee642a8735104d 0x6140c0807b18f9) (w 0x940cb812e80f7 0xf6656a8ca2825f 0x32621f0c1971145 0x2a44a344018c46)) (q (w 0x32428f441d8902 0x227c39981511386 0x108e02e84088843 0x2322094c0250251) (w 0xd5c1864417882e 0x199437181051386 0x77415185928857 0x9c45b544478b66))))))) (q (q (q (q (q (q (w 0x12061a3830288d7 0x10da265c0250f29 0x245a21bc49b021a 0x68c1c6449b85de) (w 0x113402c894e8347 0x19d402c8bd4871b 0x16bc64144d18796 0x142e1e88a2889a7)) (q (w 0x14360f181e5011d 0x18441408bdf0895 0x16bc220858e8a2b 0x8042ca454387ba) (w 0x11b454a4201841a 0x11b66cb8b54841b 0x23422c9c4f31755 0x944e1892706ae))) (q (q (w 0x16ae01288a68b2b 0x30dc24382cf1a0d 0xaec24b861e8b77 0x1da43b586730dfe) (w 0x7f42fd85e91462 0xf3c01f80170492 0x1b344f6826f165e 0x1ddc3cf88b50cca)) (q (w 0x15c42e884130f36 0xaee32a88768493 0x21da24bc65710ed 0xa2c3d245d18cb2) (w 0x179e1ed89b68bb3 0x2cba2f6c2a5188d 0x246a304c7950712 0x2bba311c5290a56)))) (q (q (q (w 0x106e238841b00d6 0xd72238c19b0f9d 0x18fe15f8b3104c2 0x1f6a32ac6690f11) (w 0x1d6c2c44657820a 0x1dc2258b528cb3 0x19a623c84488ccb 0x170c1cd83db00d1)) (q (w 0x13cc2fe884280d3 0x170e03f8d2a87b7 0x17f618886e31b51 0x944358713109d) (w 0x113c22f8a1e8ce3 0x21ac42786710d0e 0x13fc32b4671804a 0x1a8619e81c48d1b))) (q (q (w 0x3b40b58b9315d5 0x1e9c0e1815b06fe 0x316c18146a58312 0x36e449b46b5827e) (w 0x1b7e012881b11aa 0x1bf6012808d1b4d 0x65c3db46ff9066 0xe3e012838e8e07)) (q (w 0x1e92389c0251401 0xf82390c1970326 0x9441987c11a62 0x5541f7851e87c3) (w 0x10de0a8843687df 0x7e415f83271b39 0x1cd614f8c108e5f 0x34d239cc0911395))))) (q (q (q (q (w 0xa523a7c4030a7a 0x943f782bf04ce 0xb7630982dc852b 0x21da167c2cf10ed) (w 0x18ac43b46398c72 0x15e62bc88768c57 0x15fa31ec6130c79 0x18a443b457f8c26)) (q (w 0x189631288768c53 0xe52310c62110ed 0x184c16d4395804a 0x1d6e012878885b7) (w 0x19222b1c0250ac5 0x943254649804a 0x191e01286468c97 0x21da253c4a710ed))) (q (q (w 0x184c25a44ab8956 0x12e630984b8896b 0x21da259c4b310ed 0x9430044b18962) (w 0x17fe01285fe8c03 0x21da330c6130cc1 0xb6443b46378c6e 0x180e012860285b3)) (q (w 0x255a3b1c0251121 0x94386476b804a 0x1e26012889c8e1b 0x1d222a5c0250a95) (w 0x944594749804a 0x1e6601287a08f2b 0x29523cdca9d10ed 0x94524479f8c26)))) (q (q (q (w 0x1ea63098b388f43 0x2e6a3d8c025116d 0x225c43b47bd8c26 0x1b9e01286e68f97) (w 0x1dd23ebc02518ad 0x184c65a4775804a 0x6e601281b88fb3 0xd3a3f7c025198d)) (q (w 0x94689434f804a 0x20fe0128cdc903b 0x326a1d1c0250745 0x946964841804a) (w 0x67e012819e908f 0x4da426c61319a5 0x184c3764137804a 0x21be01289d48ddb))) (q (q (w 0x17d2313c6130c4d 0x184c25d45f58c26 0xf2630983c88977 0x12b206ec02501b9) (w 0x151443b44ad8c26 0x1b2601286c88a8b 0x168243ac0251289 0x9456f45a18c26)) (q (w 0x221e0128b129103 0x2c62388c0250e21 0x9462648918c26 0x1d460128750912f) (w 0x3ea44cc6131339 0x945f040fb8c26 0x227e01288f8913b 0x1e42451c0251771)))))) (q (q (q (q (q (w 0x940604791804a 0x7ee01281fa8183 0x1a1a452c02516f9 0x943b74687804a) (w 0x229e0128d628edf 0x21da1f1c3e310ed 0x184c56042138426 0x1b6e01286da915f)) (q (w 0x2aaa417c613105d 0x184c42c48b38c26 0x9430e4859804a 0x101630984048c3b) (w 0x21da06dc0db10ed 0x945e64837906e 0x10f6012843c916f 0x36f210cc0250431))) (q (q (w 0x946ba48c9804a 0x536012814c91a3 0x3552477c0251aed 0x4f443b48f9804a) (w 0x243e0128d42827b 0x374219dc33b10ed 0x941dc491d804a 0x69630981a48773)) (q (w 0xf62493c0251be5 0x184c07043d9804a 0xe46309839081c3 0x1d0601286130e81) (w 0x1082215c0250855 0x940d14421804a 0x16ee2dd88768347 0x1822124c0250491)))) (q (q (q (w 0x184c35a4025804a 0x184e46a881a8c13 0x71235ac32d1221 0x1d5a43bc2a1053a) (w 0x7941c848d59592 0x357c2b88c768723 0x24b6414882b1253 0xcbc3438c430b99)) (q (w 0x15c443349379abe 0x17846af832f0b9a 0x25162ea886d042e 0x17cc292839d0971) (w 0x2412885d5135e 0x13943cf495780aa 0x242bf81e51b06 0x257e2ea82510472))) (q (q (w 0xe424b0c6cd1b51 0x5ca1c8c1e51a72 0x9c4269496f81da 0x11ac2c844d3968a) (w 0xafc6338da888d7 0x71c410880d10f2 0x134c23586051796 0x19842f8895712be)) (q (w 0x8e44a2857f0bae 0x164211cc5d504a2 0x2cc22ebcbe50c0a 0x7c5a94957865a) (w 0x2d8439989b492bf 0xd3407b497596f6 0x3de31e897509ea 0x16ac41886710f7d))))) (q (q (q (q (w 0x3cc00f895f1592 0x1fe432f80f702e6 0x16642d9860516b2 0x7ac58b859116e2) (w 0x25142bf821713d2 0x12c02a8009000a 0x8cc1b4836700a2 0x17cc212839d135e)) (q (w 0x9442ea82390be2 0x2e5c0e389dc803f 0x1fe405c82850c0a 0x14402582170366) (w 0x10941f28a450466 0x15fc00f89cd135e 0xe7400285f1128a 0x175412882390be6))) (q (q (w 0x141c09d860881ef 0xda41b38a4501ee 0x2d642f9839d135e 0x25142bf801f139a) (w 0x9442ea82390be2 0x3dc32f897481ef 0x199207bc5d50472 0x2dac05c826f0b1a)) (q (w 0x27746d482850d9a 0xdc18d87f9038e 0x3dc0b980f305f2 0x109400f89cd16b2) (w 0x26bc2f985f10732 0x8e41b383690466 0x1402a804b00a2 0x17542bf8251042e)))) (q (q (q (w 0x192c43c401f928a 0x1824522404b9592 0x224c02580e912ea 0x134c1ce865f1b6e) (w 0x25bc2cc83690722 0x2d643028b950016 0x15fc11d846b0b66 0x17cc21685f1128a)) (q (w 0x8f41b68367135e 0x7e12885d5003e 0x178443686871065 0x125c42885d5042e) (w 0x15ec06d401f803e 0x2a046af404b87c6 0x1461d0884911ca 0x1faa05ccaf50fd1))) (q (q (w 0x2e42c18571114a 0x36a46af86a9116a 0x2d644b786a50173 0xe8421689af11b2) (w 0xdb4005809900ee 0xf2c26a805106ce 0x2dac2cc839913b2 0x174411d844904e6)) (q (w 0x11bc542823d0cbe 0x17cc1ce841f0c8a 0x3de2ea801f04a2 0x5cc0738ac90b55) (w 0x3dc43c8cab0172 0xf2c26a8d3900a2 0xe842168399135e 0x26403b839d0c8a)))))))) (q (q (q (q (q (q (q (w 0xdb44ec800b04ee 0xda41b385d10cbe 0x9cc5b58599047a 0x2a1411d841f0892) (w 0x175400f85f308de 0x245c6ed405184a2 0x2bd40c287e301fa 0x1c942a688428173)) (q (w 0x21442e880b90d46 0x31ec5ac896f0d4a 0xda42bf8051074a 0xdb432f85d106ce) (w 0x1dc04c82730016 0x276411e823b0742 0x10b454286450892 0x17cc1ce846f083e))) (q (q (w 0x7c12885d5135e 0x1fac3d887e880a3 0x20643d888168173 0x94402885f081cf) (w 0xcb45de40518baa 0x166c4f640f7857e 0x180418a85fe8277 0x205c2b087fa8367)) (q (w 0x118c61441eb9032 0x8ee15f88ee8473 0x144211ec089030d 0xfc6c442518732) (w 0x188c33981550306 0x4446258d9b079a 0x1ccc3448da1021a 0x63c3ee431596c2)))) (q (q (q (w 0xe445748d228723 0xe0e12983828723 0x374a1d2c06b1349 0x64c3e243918722) (w 0x318c10843918722 0x28e451a41ad835a 0x107e24c861c87cb 0x31e2212c113179d)) (q (w 0xddc4204511845a 0x16ce0e889dc8b07 0x1dfc3b08da50c69 0xc9c19486af0d06) (w 0x6fc11580a48bab 0x191c3798924814b 0x31c418541bf865a 0xa5445345f1861a))) (q (q (w 0xe261c4863e852b 0x36c22f9c6190309 0x28642e545ff889e 0x201c4028b8f1252) (w 0x124c2618a6e8c0b 0xec624c83b08987 0x3292304c4c90969 0x3f444b461986ea)) (q (w 0x4b624c812c8c7f 0x2d82332c32d1249 0xe7431e467199e2 0x1a9619286da8d0f) (w 0x23a357c1c7189d 0xc9463646db815e 0x1dfe19685668de7 0x12ea3e2c1250349))))) (q (q (q (q (w 0xa6430044bb824a 0x3f4686460188ce 0x24c00547e380ee 0x33ec26d48e591c2) (w 0x257e6c8881a928b 0x123c07e89451085 0x14ec10844e389c6 0x25ee6988bce8423)) (q (w 0x261e4398d37051d 0x12de25b84b9092d 0x263627284ef1185 0x18ae15d857b0c55) (w 0xa3e6758261051d 0x24aa4c7c0f302d5 0x378c099492b853a 0x17a4cec4150262))) (q (q (w 0x26860e1833f184e 0x296a4d4c4e1169d 0x5740b749af9526 0x90c562416f8a7a) (w 0x836106898a936b 0x240a4dfc3771aa5 0x29040c249c390f6 0x272637b86a9072a)) (q (w 0x230a4e5c0770ec5 0x240a4e8c3bd09d6 0x23a40e2417f82fe 0x13845da48e99342) (w 0x20c0aa81829343 0x27565d4860e93a7 0x276e0c088831249 0x27864148ce70f6d)))) (q (q (q (w 0x220e0c188830729 0x3aa4f9c2530565 0x33426d40eb8952 0x14ac29489e4819b) (w 0x28060918bea93cb 0x280e49086f11bb1 0x28164168d1f1b21 0x284e6d4808d110d)) (q (w 0x286e5028a19851a 0x21604580850ce5 0x22e37e80411921 0xb8c568808504de) (w 0xc3c1858a0d018e 0x202467588711962 0x36dc3428a051436 0x2165018d5f120a))) (q (q (w 0x32a413780410305 0xb8c5688ad71922 0x1a243fa830f018e 0x280c5068685120a) (w 0x33ac6db8d5f16c2 0x32c4438880904be 0x2c54a8b3c8feb 0x13e4049809708ee)) (q (w 0x1f5446083bd0992 0x41442189bd155e 0x20243ac8a8901fa 0x19ea50dcb610d12) (w 0xc3c1858c9105c6 0xa2450d82650102 0x2834342828712ee 0x21c44048db71406)))))) (q (q (q (q (q (w 0x23023fac7f51962 0x286e4218a0381fa 0x287e0c28ce90301 0x107e17182ed083d) (w 0x2442519c1131b41 0xce448f46a58d4a 0x28d60a486a4923f 0x274c51ccc910c45)) (q (w 0x36c46cd868908aa 0x30f46364a4196c2 0xc3448981809493 0x24c4c589729227) (w 0x25e24b9c44d088a 0x2ba442b494d929a 0x2aba527cde90336 0x98c5784a5389f6))) (q (q (w 0x2d8436f84cb0d12 0x36e430987ed1036 0x19c21a8db08c27 0x1b7e0c987d4886b) (w 0x360c0f2844315c9 0x25864b088de8887 0x24144ac8cd113b9 0x293c36f4a559abe)) (q (w 0x293e2b888688dbf 0x1d62531c65b0afd 0xe2c1c44a6f886a 0x2a41d280ba8713) (w 0x3bc12c43a588f6 0x73c15f891281df 0xb944f242599036 0x224c39f86490ac6)))) (q (q (q (w 0x2714351869f079a 0x44c377855b0f12 0x21c44048cb10336 0xb941e889e494f3) (w 0x1cfc324864b0ac6 0x244c351869f1126 0x366a540c1810f12 0x1d943fc4a8d8a4e)) (q (w 0x1fd43fc4765941a 0x26f4258800b0136 0x62c39644b19182 0x6460c88dde8317) (w 0xe52396c35310e9 0x22cc4de4875864a 0x2a761ac826a9527 0x1b340c18aa98726))) (q (q (w 0x2d846d486890dee 0x65c09487f89557 0x2f2c3038448957f 0x2b060f2809b11e2) (w 0x2b0417d8abf0f59 0x2afe20184970afe 0x210c1d0879d0e9d 0x1dc2028597042a)) (q (w 0x277446f87f3038e 0x1ca4366828b0342 0x125c10f8b611b52 0x21b42018ac10ff2) (w 0x1f0455f84970afe 0x6120d0c65f05f6 0x1dc4cb840591ca 0xf2a4cbcb610d12))))) (q (q (q (q (w 0x14944cb84410bce 0x26c54180fd09c6 0x1426a855d0cea 0x157624b84030012) (w 0x179e4708deb0f4d 0x179c0c280fd0f51 0x1dc04d8b610d12 0x68417d84970012)) (q (w 0x216c48f87ce932f 0x1bdc52d84ef0eb6 0x6345b08da90e86 0x259c23784a50e9e) (w 0xbec3348449089e 0x6842ae8843130a 0x196c32f89970806 0x15761428d948343))) (q (q (w 0x3304309491f97ea 0x247c3fc81430342 0x2a405d491f9216 0x23ec3d38c5f08f6) (w 0x13c024891f0312 0x1fb444f87ba8093 0x1fe44bb8cc11036 0x68403b80930136)) (q (w 0x2f2a3ddc90b1842 0x31cc4f5822d0566 0xaca3f6c93103ca 0x13945c248919122) (w 0x132e0a484ca89cb 0x2f2c0e380b901ce 0xe8410b822d1122 0x1d9c5848c788173)))) (q (q (q (w 0x2b743f680b900b6 0x125c32d857f0806 0x242c61081a111a2 0x21ca05cc0490f76) (w 0x1fe44858c211982 0x1433a47ed8342 0x1334292489f8806 0xe7c201889f094a)) (q (w 0x7942ae8bca899b 0x1fb4447887d099a 0x12461087bb0172 0x26a2024c4031216) (w 0x1d3c27185f503ca 0x1404d8add10fa 0x2e602484970806 0x1d3c1cc83b512e5))) (q (q (w 0x138c37643b58806 0x133624b8005076a 0x2f2407e81ad0809 0x2d8403b87a90d12) (w 0x2400284cd113e 0x2efc2c74405892e 0x13361db8a5d088a 0x157603b80931651)) (q (w 0x13343a784c90971 0x2432d857f095a 0x2e420284970806 0xb7225cc1a10092) (w 0x6dc18e817105e2 0x15fc53e8a53175a 0x132432d890709c6 0x240c1da8093008e))))))) (q (q (q (q (q (q (w 0x101425c89791386 0x2402481610172 0x197c0d084970806 0x1e9c5a38c5e808f) (w 0x2b82024c18911f6 0x100c4bc800500aa 0x365205cc0470136 0x14f40d0c0491216)) (q (w 0x26c142840310fa 0x149216ec0470166 0x2b7400282dd1352 0x26c20180b912f2) (w 0x20344ab88788173 0x1ef46d486e301ce 0x2f7c10181c116d6 0x2e45e581c703de))) (q (q (w 0x125c32d8ae1045a 0x2cc56e83a1000a 0x11c04d840312f2 0x44c1e286ee8173) (w 0x80e089867083df 0xa140b281610341 0x12dc29241a197ea 0x1124004894b165a)) (q (w 0x2e4201809b05bb 0x2f7c5b542f18342 0x13243a743b59796 0xed4303846b00ea) (w 0x125c2bf804715ba 0x19d422489670cb6 0xbec002887d0172 0x1d604d84030342)))) (q (q (q (w 0x1d603a829f0a21 0x16e116825500b5 0x11dc1dac87b1785 0x100c0d083c58892) (w 0x80c40644058136 0x25f4292848f0407 0x68403a840505e2 0x21f41d080b91086)) (q (w 0x11c201809b15ba 0x11341d0820280eb 0x149424784a51086 0x2e620180470a6e) (w 0x100c05c89070891 0x135420182dc8173 0x2ccc29241a18172 0x100c0d08843165a))) (q (q (w 0xed44b340b98172 0x2e620180b90892 0x2e605c84030789 0x2e4004800511c9) (w 0x24c10887208343 0x1e9c0d081890172 0x217a0d0c0b90126 0xfcc0e882038b9e)) (q (w 0x64340870f0c0a 0x161c42f421184c2 0x60c062821112b2 0x2d8434481eb0eb2) (w 0x290c3aa8db70f16 0x8466d486cd0ea2 0x24c2ae828f18a5 0x16642068210851f))))) (q (q (q (q (w 0x18441d0839f0bc2 0x259c32289850c1e 0x1b343a88285051e 0x197c2bf8b231b52) (w 0x144c21884a50cb6 0x1fe40238039000a 0x68405c807700ea 0x612108c403092e)) (q (w 0x251c14742dd81fa 0x36a43668751050a 0x197c32d85251386 0x1fe402384030422) (w 0x84605c807700ea 0x1a24147ca891019 0x2e4178c07716c2 0x11c10888430342))) (q (q (w 0x314c3d887b68173 0x2d8434487450f72 0x19a40c683a1092e 0x11c20182fb089a) (w 0x2e402781610286 0x63603a87f90cb6 0x124438785e307e5 0x31243fd8681175e)) (q (w 0x4345c788071012 0x68652187550226 0x31243ee88ab0ff5 0x36a434581610286) (w 0x196c02380b902ca 0x1ec2108c0750ff2 0x744340859d1a9e 0x8ec40d881703d6)))) (q (q (q (w 0x20642c187ea83d7 0x684108810b03d6 0x1a243c581830026 0x125c5b08db7179e) (w 0x50c01c85130862 0x63403a87f902c2 0x11c05c81650cb6 0x5860b08c2080eb)) (q (w 0xc4203ac0b900ea 0x58405c41658582 0x636212880c82c3 0x25e442181610286) (w 0x2e4027840300ea 0x228c4364047808e 0x1d603b82dc809f 0x115417682471451))) (q (q (w 0x1e542d585510eae 0x21ca05cc19b1b62 0xb0437d41618cda 0x1f6a0d0c30d0ed6) (w 0x7ae4c1819309ea 0x892108c1930fb5 0xfb460585cb048a 0x15ec3148a1c848b)) (q (w 0xed6247872685f7 0x357a1e2c1e51701 0x1e5a1f9c9ed116a 0x11740518b3f1b2e) (w 0xdcc38844039086 0x1d5c6ca877103fe 0xc32202c9210e26 0x109619686490c2a)))))) (q (q (q (q (q (w 0x22463e814719c1 0x246c47981850302 0x10340cd83a30e0a 0x124c2838a6110ba) (w 0x282a0a3c499093a 0x10343ac80670106 0xe8e419849d0926 0x11ae0c98a6f1065)) (q (w 0x21744c883a31289 0xe8e3ed819308d6 0x21740cd84350be5 0x20cc1d18507028e) (w 0x10c449182ea828f 0x10d647c88508747 0x11ae42888f91041 0x10743ed81930ba2))) (q (q (w 0x7e41208a8a894b 0x2444210814d0dce 0x6bc3f9890b1b2a 0x1dc33483a307ce) (w 0x17dc4108305094a 0x64c2e88d3110a2 0x269a0a6c41d0fb6 0xf2a1d1c1e50132)) (q (w 0x19a4225877d09e6 0x248c03b80af0f36 0x65c67381831066 0x1a242fb85d11a62) (w 0x33dc43c44a596c2 0x15ac27a84f30312 0x12de2fb85451496 0x210a252c2bb0949)))) (q (q (q (w 0x161c0a684b717d2 0x2c4430881c70b32 0x357c24582a5116a 0x174425287c11242) (w 0x210a252c2bb10ce 0x149c0c48a4b09ae 0x23453289f7086a 0x2144410883318aa)) (q (w 0xaec25287f910da 0x1f0225bc5d11a62 0x12dc0a685e71a2e 0x21b442885d11042) (w 0x53625287f90576 0x1296407868f0f8d 0x20cc3ed88f30d1d 0x12e604a89a6896f))) (q (q (w 0x234a264c1070f49 0x204c40788171022 0x8432e81a4899b 0x29a41af40218576) (w 0x299c190435f924a 0x145bb8b830502 0x84465832103c6 0xcd41ec44e383c6)) (q (w 0x20841ba87db0302 0x1bc43548d950eae 0xa1400689211b52 0x138c08e80fd0502) (w 0x8440f180211196 0x2b3a010c4e3023a 0x2d7c3094211824a 0x138e36f8db8866b))))) (q (q (q (q (w 0xc263738309179d 0x286a29bc8c11085 0x206c15f8259138a 0xf43564259839e) (w 0x3c29584c48abb 0x4c42b1875b07a6 0x1b8434c87430266 0x26b418689130076)) (q (w 0x26721e9c105032a 0x158c3ad800f02aa 0x1d0c099818111da 0x4140ca86990d12) (w 0x14ac30a854a801f 0x19cc1cb82c902aa 0x39434886930da2 0xf5400880c3098e))) (q (q (w 0xb940ca81330262 0xf440d089328023 0x1d6c0aa80150a56 0x1d1c0c088ed0ac6) (w 0x4434b869b0d3e 0x1bac325830f05ca 0xf4c007878d0dc2 0x24a2007c195020a)) (q (w 0x37945b040118492 0x14fc40440c3874e 0x4c639f856481cb 0x4ce2d785a114f5) (w 0x28e20cac49b1629 0x1a243a189d30a9e 0x10ec20889e28343 0x9265b0871508a2)))) (q (q (q (w 0xb1419882e31249 0xb2649787f8858b 0xb9604483ab087d 0xa6a08bc677022d) (w 0x23ac1b9837503e6 0x1fe2198c665141a 0xf0c2cb43978dfa 0x2dec0cf41e983d2)) (q (w 0xf0e65481bc833f 0x23021e9c6770e11 0x258440a43d5931a 0x22cc274443f90aa) (w 0x126e57287f888a3 0x146a262c19b1029 0x82614082830412 0x2dc05d820b006d))) (q (q (w 0x131e61f8840816f 0x2f9a29fc18f0fbd 0x18aa2a5c841070e 0x6b43d345658c6e) (w 0x2643fc45838e42 0x168615287f88b3b 0x3ce079837f02d5 0x37022e7c1971a11)) (q (w 0x2ccc27445f3851a 0x31d41e08acc8c0b 0x29044374005800a 0x1dc6ac83108783) (w 0x184e6d487590dc6 0x18566d88a750b55 0x1ec2314c151179d 0x1242315c015002e))))))))) (q (q (q (q (q (q (q (q (w 0xc42322c0410086 0xafc188468f8226 0x7e60fc82688d23 0x1fe2134c29f0ff1) (w 0x32c3fc422b8456 0x1a4e65687f88197 0x1fe234bc3751859 0x55c540416d82da)) (q (w 0x1c9421284da8d37 0x361a212c8930d0a 0x60a18acaed062a 0x105406644db8c8a) (w 0x1ca41e680170076 0x19c5e787591b36 0x36843a0884516c2 0xec437c86228077))) (q (q (w 0x36c4394854d079a 0x8c2066cb611b36 0x2b6c3fc42319b42 0x153646c87f88763) (w 0x20c0c180430185 0x28ec22a8d290272 0x444354872511ee 0x36dc6af8d9b1b62)) (q (w 0x4e61d38db51b52 0x21120ebca6b03ad 0x2b8c0c14455912a 0x1ccc344881d1b12) (w 0xe1439746ad96c2 0x12b469746d19872 0x192c4548b308dbf 0x16bc2f646eb8b32)))) (q (q (q (w 0x1a4608986908bdb 0x292376c11310dd 0x19b443040a5853e 0x118c6d8429f9052) (w 0x203454d88208df3 0x33440146fb90a2 0x36b2387c8431466 0x82458a47118dde)) (q (w 0x44c1968a808e5f 0x4640ae811e8e83 0x17c208fc4b305b2 0x35e454444b3992a) (w 0x9bc47f826c8e8b 0x7940ca872e8e9f 0x278c219851c8e5f 0xc9448589108867))) (q (q (w 0x3f403b872e8a3b 0x2d843448bcf0306 0x1d440ab88208ea3 0xafc198475b90a2) (w 0x21e40d0880c8663 0x1a240c18bcf0866 0x34c442e81a196c2 0x10ce3ad8a430dea)) (q (w 0x11aa3b5c01b0ee9 0x762235c7f9011a 0x16a43178373037e 0x1d843828ad10d72) (w 0x6434086730cee 0x6c6e241bf8512 0x329c380867f07ee 0x11aa1adc26f06b6))))) (q (q (q (q (w 0xfde42889830866 0x2032219c68d1019 0x21bc219890b098e 0x3f403b87f90e5e) (w 0x55c43788f90dfa 0x103a219c3f71042 0x15b437a87290a4e 0x179c2458a4316c2)) (q (w 0x10cc0c481eb190e 0x1bec251443387ee 0x108425f80030e3a 0x21b41f68c070aaa) (w 0x1dc04487f90e5e 0x21bc47c8ccd01fa 0x1a244e9882102ae 0xaec5218b610dea))) (q (q (w 0x29dc2a0446b8866 0x179c610848b0ada 0x10cc15d846b0312 0x6bc65043f787ee) (w 0xfdc42844338916 0x11ae620879e87ef 0xcc24388990d41 0x280a019c2a503ca)) (q (w 0x33f46c445a980ee 0x230442188ad021a 0x3f403b8081010e 0x2d8443788f90e66) (w 0x2c74224468d82ae 0x210c6c483e7019a 0x3f403b807d1182 0x290c43788f90dea)))) (q (q (q (w 0x34f2350c1570b02 0x274459083bd156e 0x1bfc3fc470188f2 0x1c761fb8c050ea2) (w 0x1d6c3fc86a11041 0x5fa3c6c71d07ee 0x10743e3417f88f2 0x1ca40948a2f0f5a)) (q (w 0x1d6c3fc868d16c2 0x1e340bf88430932 0x5fe38e83f70b8e 0x13ac38088bd1489) (w 0x5fc33044eb88f2 0x21bc2d488f882ff 0x210a380c8210b53 0x1a2441987010df6))) (q (q (w 0x5fe1fb817f16c2 0x113c3928d050889 0x1c9c45b86a307ce 0x1a8e24c815711ba) (w 0x3352380cbf30895 0x19fc0fd83ad06ea 0x259c54a41fb8ce6 0xeb63ed84ef09f2)) (q (w 0xb1e1638ca90da9 0xfdc41946d585c6 0x26c1c6893087ef 0x2f2c16c800a8e3b) (w 0xe5407e8285122e 0x1c960f286f71392 0x1c1c14289cb15c9 0x1c74005475b9622)))))) (q (q (q (q (q (w 0xed44fc471d815e 0xe641ce83e700ee 0xef44fe89030896 0x1e2458f82d28733) (w 0x259c25389bd01fa 0x55c1cc844f08fa 0x264c17d831e85a7 0x2ac155809f1602)) (q (w 0x34f436e8d1d0402 0x274427584f51496 0x20dc1de82bb08f2 0x1c743fc82d30676) (w 0xfdc15d83bd106e 0x1d72100c82102fe 0x11944f286b10376 0x158c32a85290a56))) (q (q (w 0x21e442e86490c96 0x65607e81948377 0x2e8c49c875b038a 0x1d1c3c781bb08f2) (w 0xc945ce87250f82 0xe8c0f280af0b76 0x24720ddc5f70b02 0x55c47784210daa)) (q (w 0x1f0423e844907ce 0xc1409a80771a2e 0x6ec3fc886d0b02 0xfdc15d88210402) (w 0x46c4de413582fe 0xf9c03b8727091e 0x240c225825107fa 0x21720ddc3bd13fa)))) (q (q (q (w 0x129c4de80fd0f12 0xaec0dd844f12ce 0xa1444141bb82ae 0x13d469e80771592) (w 0xaec0dd847913a2 0xfdc0bf882102ae 0x242c4ed41bb826a 0x1d044064201815a)) (q (w 0x9460ab887910ba 0x804169c4ff0fb5 0x1a7c19681131b5e 0x94443c86fb101a) (w 0x6ec41081351086 0x11e4128420182fe 0x6ec42188210402 0x4d609a83f702fe))) (q (q (w 0x112c0e3807712b1 0x20dc38e417f8b2e 0x4d442841bb877a 0x29f40e386ea826b) (w 0x13fc6c742019642 0x260a128cb251716 0x4d4610819305a6 0xe5c0ab8750826b)) (q (w 0x1d443fc42d382ae 0x19ea18fc6fd05f7 0xf414b833b9922 0x23e4437837506e6) (w 0xafc3738a3d1b76 0xe5e0ab880b10e2 0x55c5b087330341 0xe6614b8cde8343))))) (q (q (q (q (w 0xb4e41082d31065 0x28321d1c13510e5 0xe661ba880d0732 0x2241cc88411019) (w 0xe5c1d188f90106 0x4d4169882102ae 0x238a1cbc8511066 0x2ffc060439988ce)) (q (w 0x1dc42183d50f8e 0x1a2434c87591b42 0x3066d486f716c2 0x17cc3fc80990e5d) (w 0x55406080fd02fa 0x207c49083990f5a 0x230406688428183 0x2f3c0c180fd00ee))) (q (q (w 0x16045b086890182 0x30640d88150862 0x794243816718d9 0x4a409787f9064a) (w 0x24c21dac81b0f5a 0x1b7c04c857f0bb6 0xe9448543f79776 0x364403b8bff0362)) (q (w 0xed41fb87f90be6 0x206c6d486f70cde 0xe5c09a88130182 0x1a7c445872e8183) (w 0xe5444186f100ee 0x87c61643f782ae 0x1a34199837508cb 0x1fe44678a07051a)))) (q (q (q (w 0x36a43a886f70d9a 0x55c18284310b02 0x6be0d78aa0891f 0x304439848f10f1) (w 0x3064288135072e 0x32c412c807711f1 0xe5c09a88091036 0x159c40a42598182)) (q (w 0x16a4247c81f191a 0xe5c21885810e1e 0x2002253c2590182 0x213c42588450efe) (w 0x129e0608135094e 0x6ba106c3bd0419 0x7bc28c80ad0a4e 0xe8442184990226))) (q (q (w 0x2eec22589d107ce 0x4bc3d6847b0132 0x1fec64686950ff2 0x304253825910f2) (w 0x2a6c40641af872e 0x1aa403b89d11086 0x6bc0f7cda911f2 0x214425380c1072e)) (q (w 0x30409a84e28183 0x9b407e8cba835f 0x30dc3fc8c591b26 0xe1c1c586e7056a) (w 0x1aa4366819b064a 0x282c33842599b52 0x15bc2be84c301fa 0xe5e0f58c870dbe))))))) (q (q (q (q (q (q (w 0xd543408c970c3d 0x364c1c7826b0222 0xe5c3fc8c59051a 0x66c643858104b2) (w 0x36a435486cd0dee 0x44c2a5425983d6 0xfa412c8391072f 0x10dc28f8c0707de)) (q (w 0x1aa439487330eee 0x36a45b08a43115a 0x131444284550932 0x66c64381351716) (w 0x9660d780c103d6 0x1d342b984c30a69 0xfa633986810e6e 0x61c39b80170e79))) (q (q (w 0x3f429a82c30ce2 0x15bc2be84c30c3e 0x10446d486a90dbe 0x12645b087330a3e) (w 0xfa200bc157115a 0x43413588df008a 0xa346d0817b0222 0x147c20880170ff2)) (q (w 0x22b436687330eee 0x4d46d48b611486 0x55c24c818f0336 0x7ac64381af1042) (w 0x1f320d7c5810182 0x1f941f4cdd515d2 0x9640608193035e 0x20840ab854a84b3)))) (q (q (q (w 0xfbe0f58c870226 0xfbc40980f7109d 0x321c12c83910226 0xfd207bc0c103d6) (w 0x43446f826b008a 0xa346d0817b0222 0x147c00b84110ff2 0x22b436687330eee)) (q (w 0x66c6d48b611486 0x7ac6438499031e 0x66c42b84c50862 0x1ca404c8dee802f) (w 0x147c37087f907ce 0x44c3988c39052a 0x126400b83910d4e 0x131444288e108aa))) (q (q (w 0x7ac0cd8c87026a 0x1c0200bc0f70182 0x1fe43e0847b0132 0x44c4108157052a) (w 0x321c24c81af0722 0x3dc06081eb032e 0xf5200bc851002e 0x1fe2022c8f900ee)) (q (w 0xb4c42840c18e5e 0x17c40878a6a81ef 0xa5c210867d177a 0x199434a83ed0526) (w 0x1fec6468819141a 0x274c37186f7103e 0x20320bdcda90d52 0x1a0438f84a30226))))) (q (q (q (q (w 0x301c2aa8421097e 0x21bc044886d07da 0x274c0bd815711f2 0x2d843998da90d52) (w 0xaec07b88511066 0x5ee00b85810746 0x17e42ba82430b99 0x1e8433786b30d06)) (q (w 0x1e1c3aa891b0e0a 0x118423185290dee 0x24845218333066e 0x159c6d88d9b1b52) (w 0x160440f88151032 0x210c0868952835f 0xdd403b80fd1182 0x2044378333066e))) (q (q (w 0x33041468aab010e 0x21e43a887f91b22 0x21cc15d81af02ae 0x6be0bd8017026a) (w 0x2744421810d0785 0xccc19b837500ee 0x33041468aab10de 0x21e43a887f91b22)) (q (w 0x6bc439882102ae 0x6be428817b026a 0xf544a68009024d 0x1604c80051182) (w 0xaea12cc48f1035 0x159c4014295802e 0x210c33e888885a7 0x2641f389d10842)))) (q (q (q (w 0xa4c14b87ad1776 0x244409787f90dc6 0x1a542478da9141a 0x207c3fd8c8d1036) (w 0x6bc0bd8017026a 0x3f404e84b08747 0xef4002869b1292 0x1fe4404885710e2)) (q (w 0x29e442143ef8fea 0x4d442b8cb107de 0xa540d7817b002e 0x14da1f7c3a302ae) (w 0x21bc03b80fd0226 0x2b221fac80b11f2 0x4bc3da4045808a 0x36442b387f9000a))) (q (q (w 0x228a002c3bd008a 0x118c08687051a06 0x36c4437881d0a52 0xccc19b88071b36) (w 0x1160ab832d0d4e 0x210c02286ed05a5 0x5ec1f783f5000a 0x7bc1d18295035e)) (q (w 0x160d7817b0746 0x343c3d980991181 0x165409787f901fa 0x212c400832d0d2a) (w 0x6bc0028813109e 0x1f1a002c13502f6 0x1314022c7ad15d2 0x5ee0c981971842)))))) (q (q (q (q (q (w 0x332c4c741af800a 0x21dc02a805d1792 0xa0457289310e5e 0xb64191405583ca) (w 0x2540c3800b01fa 0xf8402a80770122 0x1aa40f5818903ca 0x6bc0ab82bb1b52)) (q (w 0x24600280171842 0x1fe443684d71065 0x6bc0ab82bb0122 0x1400b81eb190e) (w 0x2561f488848123 0x140c98c210122 0x14d42ba8a3e8123 0x1a0425f874b0e76))) (q (q (w 0x8f460380830cfe 0x2e7c1dc8437114e 0x5a45c584c508aa 0x321c1c881131842) (w 0x1ccc3948da90d52 0x7ac521875516c2 0x65c0228c20830f 0x2ba43ed40458326)) (q (w 0x7be142827c835f 0x16040c381af07c1 0xa540c980171842 0x254002819b0122) (w 0x24600281931842 0x16aa02ac09900a9 0xdd41b980010b4e 0x23bc48e8025070e)))) (q (q (q (w 0x2e7c02a87f9043e 0x3484470885708aa 0x62409a8581098a 0x66c00b8c2103d6) (w 0xa540488305000a 0x46446d826c8003 0x1b34005828d05b2 0x36a403b80930ff2)) (q (w 0x1f1c1d2805516de 0x6b439040958f5a 0x2dc0268408830f 0xe9420d8449076e) (w 0x21b446f807711ce 0x31d41468da90d9a 0x160c02a847b0ff2 0xa540008873012a))) (q (q (w 0x30840f58189026a 0x140c98197002e 0xe457240018122 0x5e03b825f164e) (w 0x2040e4837512a1 0x5400b87f9071e 0x1b8c15e8c4f038e 0x229c6d48bbd0dee)) (q (w 0x131442b84550d4e 0xe4408981970336 0x2da00bc1eb190e 0xe9420d83b70846) (w 0x2eec04c8c750896 0x30840c485bf08f6 0x10c40008295002e 0x5e09a80050122))))) (q (q (q (q (w 0x7241ba83c311bd 0xe3c43682bd056e 0x21e41968bbd189e 0x5c3fc828d1042) (w 0x36a437b86cd0dc6 0x7ac64383910226 0x14000829509c6 0x11ac3974001826a)) (q (w 0x6fc1ad400583ca 0x2d8438a8153029e 0xa246d486cd0eb2 0x153c12486fd050e) (w 0x2aa4490873f1066 0x21746d486cd0dee 0x28344064017961a 0x2565b282268123))) (q (q (w 0x1bf45218777002d 0x3243178a50802f 0x31f43398705179e 0xdd43bb867b0d06) (w 0x118423180870102 0x33045218333066e 0x2de6c88c4b0be6 0x12ca09ac45b1895)) (q (w 0x6be1ba8373052e 0x33820e4c1130849 0x196c00042278582 0x1a9c0898be6847b) (w 0x32bc2f342958722 0x2f9c3d642b78312 0x2d215ec3910b9e 0x121c3fc8833011a)))) (q (q (q (w 0x24443448285064a 0xd6e4858b611b2a 0x248439f856310b9 0xe3e6c187f8870f) (w 0xe8e4c18527070d 0x2b921d2c4e70be9 0x27ea02cc93100b2 0x14c0508407054a)) (q (w 0xe9429285d700b2 0x1d446c1850d0286 0x762029c57f03d2 0x237c0f9801914d6) (w 0x30044ac8153029e 0x160400b831f011a 0x20cc6d486cd060a 0xf9c6b68058802f))) (q (q (w 0xe841d288270a4a 0x360c0f280530286 0x21e400b87f90ea2 0xe8c2bf85f70a26) (w 0x8f45b087150002 0x360c61183c68033 0x5c32587f9064a 0x644f7859910f2)) (q (w 0x17dc28989210f0e 0x411e88210afe 0x16c41eb8a4c802f 0x8f42bf8017146e) (w 0x1fc415f89be802f 0x203200cc81f1016 0x11746d840538cca 0x286198880c80b3)))))))) (q (q (q (q (q (q (w 0x9240a9814f037d 0x23460089590dfa 0x1bc42a780590142 0x36dc34289210e7e) (w 0x21740488da90d9a 0x20cc43688791042 0x8f400b85f70b02 0x4c4361826a802f)) (q (w 0x21c438c808d051a 0x2863fc883110b6 0x203c40a81351035 0x21a40df89588263) (w 0x9240a9814f051a 0xc7c600854f1556 0x36a43668581011a 0x20b209ac9210e7e))) (q (q (w 0x17ca05bc135016e 0x4c405b885718b2 0x15fc36f87f90142 0x17c2050c017047a) (w 0x19ec35b8c7d0dfa 0xdd41b9810f03e6 0x283433285951662 0x20b44048cb101ca)) (q (w 0x36dc34289210de2 0x3962c0866d016f 0x15441ca82bf035d 0x39468f87fd140a) (w 0x36dc34289210de2 0x1992072c581016e 0x1a5450682bf035e 0x2dc07288030d4e)))) (q (q (q (w 0x1bc434288791042 0x5c05089211b6e 0x320432540178b02 0x10fc4ac838b038e) (w 0x15fc01987f9011a 0x1b3449087870336 0x321a019c1eb1b52 0x2860f584c5052a)) (q (w 0x1fe4046828d087d 0x28401988570dbe 0x23845cf8b8b0336 0x5c6e384c51a42) (w 0xd7200bc23d0afe 0x1aec0ec4033843a 0x2860438ca918a2 0x2a9c0238a010015))) (q (q (w 0x2aac0508d94816f 0x50c3ce85248143 0x360c3a884430742 0x3965b08729008e) (w 0xccc0508d1914a9 0x14ca050c21f066e 0x10543c8864b07a2 0x136408884930142)) (q (w 0x5fc1d08a5700ce 0x149c43680e50ff2 0x16046d88563089e 0x36a436686f70a26) (w 0x1ca449087870e7e 0x21e4410830516c2 0x15fc00b80b71086 0x19e42e8001047a))))) (q (q (q (q (w 0x16ac12386310a15 0x36c450686650f2a 0x160440a87fb191a 0x203419682008143) (w 0x36dc0e4880c81cb 0x2842bf80e51086 0x21e46d486f700ce 0x28600b823d0bee)) (q (w 0x14cc1d0849309b1 0x106422784630896 0x248439f8db10ac6 0x2b1c072cb610e52) (w 0x144c6cf84bd0472 0x17cc3fc41319b62 0x1eac09880770132 0x202416983990666))) (q (q (w 0x4c64908db70392 0x200c35382bf1111 0x19c12c88790262 0x2abc4218db70d0a) (w 0x8f42bf80010142 0x29240054017802e 0x260c00b406783ca 0xddc184889c802f)) (q (w 0x28649086f10292 0x5e0008017092d 0x2a098c10f0309 0x14ec1ad411f823e) (w 0x26ca09ac001002e 0x13d43ed8a4b0ad6 0x5fe49087870de2 0xc7c27f81490fe5)))) (q (q (q (w 0xce441988210fb6 0x5fc4f785990b56 0x15fc43c8ba3026a 0x17ca09ac23d002e) (w 0x2aa20bfc81b1a4e 0x5fc5868183148e 0x1b3409a86df0ff2 0x2d846d486f10d12)) (q (w 0x125c11e857f1242 0x2e8c4be41358002 0x349c2ab41af856e 0x372401241bf9036) (w 0x6fc3a78179011a 0x1712012cda90d9a 0x1fe401281c7095a 0x40d7857f0dbe))) (q (q (w 0x125c09a8017047a 0x6543ad40258002 0x19c192813f06a2 0x2734553804703ca) (w 0x25f42b6857f016e 0x11e4000823d1746 0x33da09ac025002e 0x19a20cac5f7134a)) (q (w 0xe741fc850f13ae 0x65443c41af808e 0x15b409a81af1242 0x2e8c05b897d08f2) (w 0x9411e857f154e 0x1f0209ac001002e 0x6566d486cd130e 0x242c0ca847b141d)))))) (q (q (q (q (q (w 0x443980171982 0x942bf86df0ff2 0x1f0209ac135047a 0x14ec0cb856d08f6) (w 0x5c09a81891842 0x424b80250002 0x2f3c113880e804b 0x5a45f38bbd0eb2)) (q (w 0x242c0298018826b 0x195c27a88428033 0xcb409a8113032b 0x1a2c00c880d10f2) (w 0x144c4908da90de2 0x125c01280170002 0x243449240198002 0x4d65648657061a))) (q (q (w 0x1fcc1d081490ab5 0x13d41fc8843088a 0x11e44858135134a 0x44068821057e) (w 0x4d601280170032 0x1b6443c8daf0fb5 0x13fc5648657061a 0x203441082bf026a)) (q (w 0x9400c801708f2 0x6be012880c826b 0x16540dfc32d10f1 0x210c0d781131042) (w 0x642bf8135155e 0x660008497047a 0xaf45f385050f8d 0x65c0c98391037e)))) (q (q (q (w 0xe440f58c870226 0x400b8019004a 0x6b45508720802f 0x5c24b40198312) (w 0xee442240018002 0x963e2808e802f 0x132a09ac9371259 0x9f43fc41af86ee)) (q (w 0x23e41b18d4b00ee 0x36a434582bf02ae 0x7a6108808e8393 0xc82100c2790ff1) (w 0x24ec0e38cd90c9e 0x36dc3c586050742 0x1044571422780ee 0x4c4568ded021a))) (q (q (w 0xf9c2108b268473 0x97c4a7844d0072 0x217a124c0770862 0x1434140425988ca) (w 0x1dc59f87f9054a 0x2d8434488f9199a 0x208443c883310a2 0x20cc0d0885084d7)) (q (w 0x68642e882104d6 0x9425c84030f81 0x682012c08f0a1a 0x370c19d41a18cb6) (w 0x25a41b98375007a 0x7a4048880d0cca 0x21bc18a80771086 0x1bc44288d3117f6))))) (q (q (q (w 0x1a145b086891242 0x196c6d4868b1b6e 0x443c882104d7 0x20ca0d0c1a110ba) (w 0x21e4439866d04d6 0x21740d080011042 0x1b6c01288328343 0xa1c2f4402590ce)) (q (w 0x23463e8aab0ed2 0x11f44ec426b8dfa 0x104c1f3826b1066 0x4a45d784910f82) (w 0x3401287f91a6e 0x21b42b885f7011e 0x96521875510ce 0x1a0c0e4871f0941))) (q (w 0xdd40e3810b0982 0x222430f861b06e6 0x2cc45438285177a 0x24415f832d0cca) (w 0x1e2c3bc8025101a 0x15c46db86f70dc6 0x219c43c886d1b52 0x9600081a11042)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644890810),(1,220453289410566),(2,571990564692568890774989701235),(7,299610809315756342266617364505),(8,34760565381062160053256230),(11,70730425570698803507068954),(12,1013430876330237985),(15,15906488491),(16,129204898619527),(17,136903090692231),(18,74962293155659115666350112),(19,69823804979453883109982376),(24,1008920128266493985),(25,11585037196439035723821),(29,67707889642668919162667030),(34,123707540848673),(35,14698537099),(36,113811198804001),(37,75264524655616365983866994),(39,579374074449802197961141338130),(40,1941675),(41,1441251944437350432),(42,38884604643228138406625153414631497873),(43,7896138809287613046923),(44,53331615809553),(45,61057284826165919385501835),(47,1121499123901980838),(48,936862535705043083),(49,1008889885857865751),(51,571984519989683841333472575603),(52,614091105900306089425457766568),(57,963884132261617799),(58,157240297381920),(61,14352854951277199802385),(66,74962256289203565623631904),(69,117570950790810154263904279),(71,1035928528602734689),(72,100063678693408),(74,32038231518424478720802822),(80,32439284269085),(82,8892366574258851537069),(83,109412029908202684592807978),(84,1013423727491358865),(86,119859250954267),(87,8634008573885799587975),(88,55315034689386229911437448),(89,8486434621845811880075),(90,1288131758478589966),(91,8523413695980551921847),(92,4464616525077580210232),(96,1040432129304018990),(97,463918595677175822),(101,8892172917275247042606),(102,34760380886610822994444320),(104,544757697290793403921059741836),(109,9187496482082192269426),(110,1117019163707097185),(112,950359589014364275),(114,34396654777858781517701506793514205212),(115,70730646787462470421659686),(117,64987621918987124745617555),(119,4462657536921223530864991035064458),(121,56523960509000859153277068),(122,123705326968973),(123,8523377660034761023520),(125,296761785104262134830914751935056557793395),(128,1859771),(139,25993897478173524536410118),(141,118207768879242),(143,66195440839381188409868402),(148,3154378769),(149,117659959230615),(150,103367400765086945107173401),(151,7583760401),(152,1288059732145324039),(153,9187564043223495475315),(154,579425459663894030720105799722),(155,9150666050926625734753),(156,4243215061046969098272),(157,108203325485551235583762470),(158,8634044614227690414194),(163,1121509564631146518),(166,8892366595151988449394),(172,27202970889757340920266758),(176,131947905540128),(177,1085481319381712967),(178,11437499269896189689875),(179,131953543487632),(182,9150666051479267237934),(183,66196068168295132548989075),(189,12482723873),(191,8855364999162297180192),(192,157232310468630),(193,157232310468622),(194,157232310435854),(195,1013423726149107745),(197,67707889498576275437781052),(198,100061396860954),(200,6510305309),(202,123700829937687),(204,193521630584849),(206,33853944681715447718035462),(207,72543814300120751296151649),(208,9150643529630155169824),(209,53332421509149),(210,6863013050369096867955),(214,123708950945945),(215,3959767069),(217,7464223873909382567510261274902572),(218,554660008236408864685138469000),(220,111234457600773039487164461),(221,4746655841447030926187035054432370),(222,222104838832168),(223,16643465271),(229,31131758528153741401669642),(231,1080983769819512859),(235,30829305680793252013359110),(239,9150666051479267647654),(244,69521167660138610362884193),(245,1761313),(247,788221203784802347),(251,891425031574052344718489616454),(252,1360118426701742121),(253,792318197325546644250522894342),(256,792727002435403815),(257,109416420787237731149889578),(260,833264898855452814),(262,1058472921126330575),(263,72543592795046989139935319),(264,968387731620216967),(265,616566985978867816384903127154),(266,127008761258150),(268,8043708243432174264352),(274,17531121683048928624328710),(275,4361230627275264104171549103489039),(277,102815948431406),(280,103371644061222677013782550),(284,57491443557272826046170042417096613903),(285,4243233054552609906714),(286,136355214319802),(290,60149737269758787654810196241998233606),(292,38884340954569409895577405924059504646),(295,103915594293390),(296,132504976212001),(299,1121528813870252205),(300,411099983824577139094696388581190034382892),(301,1085496168627544240),(302,1121528813870391469),(308,132503030833198),(317,1121528813870309552),(327,1288129554824822798),(333,33851841631294956146851856),(335,8855473096551423549472),(340,12987016787981905428497),(342,10552519497145412935712),(343,8523364152535823220878),(344,8892389088408227872910),(349,1925234),(354,792374110107909430037184716818),(355,34456378341592113434738703),(356,1044962120432017454),(358,968375087236817043),(359,100617462112370),(363,12322933991431280402446),(364,100617327632498),(365,819754100241612915),(366,157240296472590),(370,1504258905692782599),(372,1085481322938507406),(373,1013424279260496014),(376,100065155407904),(379,136904768463029),(381,1040432122323795994),(394,4464630033127280664608),(396,9187514500331408638159),(407,3481963),(410,1080966175620202543),(413,2029376059480614297610),(416,9187564045425672847533),(420,136901614207129),(421,93469628833838),(422,136351858475160),(423,1441182670238515217),(431,6491148554827686996450446789574682),(446,2250764014361208225820),(449,103916332548273),(451,15033139232),(452,777520040665255825968759955489),(454,8634058125027579355278),(455,1040455772025577518),(456,12214255649),(457,175925887369248),(458,175925618933792),(459,4243142982560062382106),(460,15200662114420499152913),(468,9187564045424532250829),(470,8892389107651829088280),(472,1085462629361762350),(474,594281041186078310110736105504),(476,70730425516595134570651674),(477,1121523315976626377),(480,3579078221300412899360),(482,9187564043223428407471),(484,569518312461471699435135221875),(489,179771359182854),(490,1040449725315358862),(492,792299458421976331781299970054),(493,12618694466427324948502),(494,1121528813870252208),(497,9187564043223428407410),(498,1085497268072366281),(505,517972787999858726),(507,571983612962863342091923488800),(512,1121528813467689120),(514,297139765346391497843291848736),(519,104584701487576381735493665),(523,4021867634162894471208),(524,15200626076826045120544),(526,1085491219147202705),(527,517963990765641781),(528,50032745381907),(533,2250768520160596983833),(537,1085491217066860689),(538,119850727112718),(540,1504246261309063238),(541,1504246261309063182),(542,70730646931632084994351118),(547,8892371099300633370793),(552,8043748798918967836787),(555,279801955150999487070983520271),(566,481935193277063238),(568,123155503128600),(570,1121528814205788361),(571,116562259992721),(575,96768433111086),(576,75264635128894884081246356),(578,132506252378321),(580,1085494517279613073),(584,58830449360938),(587,1794162),(589,8633913987295756763182),(594,86445796998757453740326959),(597,117112149532786),(601,6287799533827022899667315317899304),(602,981902380739747955),(603,113259898921007),(604,1085463728604979335),(605,8043748803868984664179),(610,123157785034785),(611,8043483040905179914295),(612,684626314036174864),(614,56829162313820535711506753681273577530),(616,4746653365566915461945483857084550),(617,75264524655623515695079595),(621,10552019549200209526795),(622,188022327394326),(623,1540278906820018198),(625,16107044897),(626,9187523502031762809013),(636,14430077081),(639,132506251927705),(642,123709756219537),(646,824254950284402785),(648,932341891634405515),(650,72845455409661261185933454),(653,98967926169768),(654,102266997800992),(655,1558295504352788506),(662,117276946601783268303298598),(664,1837521980522823709),(668,544750442739634438176733528204),(670,121510733349021),(671,102265050841121),(672,123709890822301),(673,75264524642109966758838415),(674,995415378846400626),(675,8597025012095827361942),(676,1585329197751205905),(678,1121528812326428718),(679,12987052816778052313120),(680,6510051384),(681,886437913989574825051809439842),(682,12765628834750780792858),(684,10551929466763308433433),(686,32038452888361113923944463),(688,108203104088588605979025455),(689,193520556802080),(690,9187514493733734596722),(700,129208120270962),(703,15705333875),(705,123708950839329),(708,891425031574052344718489354278),(709,9187528014429362249878),(713,1080992018774810792),(714,265743168031686678),(718,113809185431598),(720,132503030603822),(722,481918149437308975),(725,8121024568),(726,15053083657681976754216),(729,463901001410535466),(731,15436669079),(733,8892371076209278574706),(734,70729023460508926341406892),(737,12322934004626561294353),(738,9150666051479267508390),(744,1532018),(746,61484056204830836598152633370943086636),(748,684626311486234648),(751,8855495627750747005067),(755,16174415905),(758,9187564043225038971025),(761,62125561348110),(762,7785363769252576936051),(766,30239925518358),(767,14026547232),(768,1657386792527863825),(769,1657386792259289136),(772,119861130453107),(773,1121520016166199329),(774,1085468127255675049),(777,579412159893152001696259637270),(778,8892123343589384585248),(780,61479228978963046655519744161149763624),(782,63779392602162),(784,16443531378),(785,1747449987975569480),(786,15235178610),(787,981902925864427635),(788,50029926727699),(789,517972787932028935),(793,1675403390463221812),(794,112443752355270242096021554),(795,136905641074802),(796,136905640812658),(798,136355885252723),(799,130872971697813208642543630),(800,132506722082992),(802,58830448975883),(803,1693419988130267192),(805,206716307046456),(810,1585333595798110240),(811,10200997911),(812,960749673774033640112840310822),(816,128657491705971),(817,8486488680436113793171),(818,1441218405239021600),(819,544997684231667760),(820,1085491219147604110),(821,3579082731498519478331),(822,62128917176352),(823,11806956639300933353504),(824,47834259308566),(825,213856219643910),(826,8486466158039661658246),(827,216055242899462),(828,218254266155014),(829,213308745809960),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,3449143),(835,136355885195379),(836,3514655),(837,3547451),(839,1396163716932059174),(840,11437499287489785290790),(841,1121523314097201198),(842,544997681010171936),(843,50180425797706665224329715836525076522),(846,96768164479022),(847,3383583),(848,40047679164298737961271547124792025120),(849,512541936460539580095469453326),(850,824191721117319194),(851,1117015865104793657),(852,3547423),(853,216057524879400),(854,19109802615014026643901938234648838150),(855,1396207699544703031),(858,66524480462880),(859,3186983),(862,3186987),(864,14905446625006609326090),(866,8597218666330316988586),(867,981868287690989591),(868,463901001343385614),(870,3547439),(871,9187564044322335940742),(872,6369444173131509738296707431907350),(875,131956831363128),(881,3547447),(882,8634112177563386011744),(883,32989308665882),(884,1288072926284922897),(887,1288077325875019802),(889,6863013053118949515321),(890,3416411),(891,3547457),(892,62128917127200),(893,10552519497147426201632),(894,43433863675930),(895,113252852039706),(897,126453501706273),(898,224306009833544),(899,64685206127272410331078795),(902,53331615760401),(904,57494912166266088324436146942078353434),(905,62129386946608),(906,3514703),(912,10201727009),(913,2951834876848168452113),(916,3514711),(918,8043708236829399711766),(921,3514715),(922,1085496714558021798),(924,61057211016662830317445259),(929,3514721),(930,3209985700643714891790),(932,3357699279667998572614),(937,136904298430497),(938,3416427),(939,3758489632),(940,2147663886),(945,252227969559478286),(946,6124958610142802591776),(947,96218677321870),(949,3357663246469174509575),(951,3948067152569081397327),(953,3481969),(954,409871001766641678),(955,3416435),(956,3449203),(958,74962293200719307437859016),(959,544997683828809760),(962,74962293200719307437867208),(965,3449191),(969,132505983885488),(971,12322888959833724805134),(972,517970588104056911),(975,6863013045421294633075),(977,11544100917),(984,517972787932479526),(990,75264487744095128156168307),(994,7932937721842857205875),(997,71032952232058840738758770),(1003,175925887426585),(1004,75264487744095128089059443),(1008,927827290380279867),(1009,157240565883023),(1010,119857237147681),(1015,517972787932512298),(1018,74962256185607575356956704),(1019,8855491099955487432747),(1023,117659959230487),(1032,963872585039691799),(1047,7505070978810781986970028349177906),(1050,59487983428382150590640564383324520527),(1055,1441182120080048145),(1056,517946946456313882),(1059,4464625538324551704608),(1062,6863017558368448749683),(1068,70730646958599258543751206),(1073,614091105900292572028834799814),(1079,50031738748950),(1082,175934275977248),(1083,98967926202513),(1086,113813011112078),(1087,1612416773058781282),(1088,12986944727088460570656),(1090,123159932780577),(1091,1950085030084870158),(1092,1396163716999209010),(1094,1058459725644046478),(1096,594267440659900176538755268723),(1099,130872972157180921396854798),(1101,1035947773545725979),(1104,128653330300961),(1106,50029926785038),(1111,1121523862913581171),(1112,3099395317540793450536),(1113,119860928594035),(1114,3481959),(1116,8486326530506415587462),(1117,8671005660219421368459),(1119,9150666051479267770566),(1121,116562125701262),(1122,12618554831199376433222),(1123,1053962173196869770),(1124,175925618933789),(1126,11142297321521979711530),(1127,1441214006924009504),(1129,103367400792108542871592982),(1130,1116992773346951200),(1131,9187564043226314358990),(1132,1121528812326477993),(1134,1288079525166710798),(1136,15033565217),(1140,1121499123834781831),(1141,1396182408629731366),(1142,1288082823433101326),(1143,481917599077490714),(1144,1044962122311065775),(1146,3579082725449796026397),(1147,3481935),(1148,50031738748942),(1149,15033663521),(1150,3416379),(1152,102814874558598),(1154,3481903),(1156,11437526324480443850790),(1157,12483526717),(1159,13577731441902855397424),(1160,4026990624),(1162,463901001410535438),(1163,1040432131183337622),(1164,1121496924475826326),(1166,481918149437284378),(1168,413),(1170,175925887434784),(1171,238047421792273),(1172,517973337956999210),(1173,8707705472140105195665),(1176,1040432130981970062),(1178,1121528813870080169),(1181,13208413754460270542886),(1182,1008926173768187931),(1183,842269899086766219),(1184,932347939015483531),(1185,74962293200719305290121384),(1189,1080987070167130256),(1191,8634058125027579117706),(1194,32340684347767820887670790),(1197,1117021357562339383),(1198,1630414672786972770),(1199,8855274856800871374880),(1201,1040432681274703918),(1202,136349642858551),(1203,132505379938511),(1205,13208332681418425950255),(1206,1013428127551553686),(1207,66497856869814173953056908),(1208,13355960682153647882282),(1210,1053965472738427036),(1211,131951059410991),(1213,119859249938454),(1215,118211594215559),(1216,14832722120),(1217,1835041),(1219,11142914413086481178641),(1220,9150670557827942711496),(1221,15101255884),(1224,16711950540),(1226,1914056233065988110),(1228,1117010369091010712),(1229,5030617005654120920731282910216344),(1231,1080957378722119729),(1232,8043735295270669844679),(1233,100617461899411),(1237,481935743771099215),(1239,1121528813870309583),(1240,7505387856700126030729720984199195),(1242,32038784983802034270830602),(1243,1085496168627806416),(1244,8486488679886492393677),(1245,1288061931168702486),(1246,1040449725517127830),(1247,172627285393437),(1248,1950089428668399638),(1251,4243161012350191083534),(1252,15975668589030485000214),(1254,1085494518957400233),(1255,13577348635934797389872),(1257,1288079526508888075),(1258,1085497266796888209),(1262,26391433527334),(1263,8486466158589753508040),(1264,10552573551335520911386),(1267,13208413754460270772294),(1268,75264524655623515695136942),(1269,1121523315976364201),(1270,13208386729564038815782),(1272,1040455772629491847),(1273,1080967826297389200),(1274,8486470650642897944723),(1279,1121528814205984976),(1283,1441214007192444960),(1284,15090724729618744590346),(1286,66524144861216),(1288,123709487816849),(1289,43433930907680),(1290,186368428949510),(1291,9187564044875917402320),(1292,62127708954656),(1293,1040445322906222615),(1295,14943150779229098213398),(1296,1504246261309030447),(1297,4888640139939974774716667598012592),(1298,12322934001327489499150),(1299,792729753094414482),(1301,1396182410777255974),(1302,75264524642109967228846280),(1304,4132561606655254822952),(1305,63228026216503),(1306,824191721117319197),(1310,32438948806682),(1312,3579078221300144275479),(1313,416),(1314,1085491220020101280),(1315,16106528815),(1317,1085491220020125856),(1319,8855491060922825105507),(1321,8855477611153751400601),(1324,9187564032779745624237),(1325,16711868620),(1326,1121523315976560841),(1327,1044962122311319758),(1328,16711778457),(1329,15235506291),(1334,17531343052985563827470346),(1335,436896997912608790),(1336,842273746773524627),(1337,1612416766616059942),(1339,132506856513737),(1342,1044962122311327951),(1343,1035945575999725770),(1345,569508639874179046496250413171),(1346,114363102224523),(1347,13208413748962376736809),(1348,1288077325875019790),(1350,14831853600),(1351,132506252353552),(1352,1085496168627699915),(1353,69823509831548701609443443),(1354,1058460275534569670),(1355,9187564044874642219212),(1356,136354475983053),(1358,91276150149420264703877134),(1359,17531416866987303042629638),(1360,1013430876330262673),(1361,1121528812594897041),(1362,544759813907237043329574289551),(1363,1040455772629557383),(1365,265738769448304654),(1366,1040449725315375251),(1367,9150666051479267893455),(1368,100067437764751),(1369,1121530463137489065),(1370,968382784086392978),(1372,842273747645841542),(1373,132506722214088),(1374,1121528813870399686),(1380,136351656902713),(1384,213308745850927),(1385,222657211752454),(1388,72845898136035275971076235),(1392,8486322025257252274310),(1394,8633913992245169733770),(1395,1040455770481967273),(1396,123705595469969),(1400,1288061931168702478),(1401,1040428282691272873),(1403,1040448076048335047),(1404,1008924526245576761),(1407,111829881547431942942285874),(1409,12766200861180407021594),(1410,113811198722191),(1413,576949579437753854169768378502),(1414,13824811023),(1415,581901641567992283501677453446),(1416,72846414644858892733243558),(1424,1040455773166624934),(1425,69823804979453883109982342),(1427,23575750664013640577925126),(1429,164380478373928),(1430,72543814313632103021019278),(1432,11437499272096421175334),(1433,118211661652110),(1434,936862535705018507),(1435,1044962121573064870),(1437,127008760782983),(1439,9664323599),(1440,8486511180284925698087),(1441,1085496166949920910),(1442,1121528813870399654),(1444,1053963823470960778),(1445,1049465171377447046),(1446,71333560143779537324466315),(1447,126458200121478),(1448,188022327492663),(1449,113259361722383),(1451,1657386792259280913),(1453,371),(1454,708163969013839111175342243872),(1455,1080966175620202523),(1456,428),(1459,56826413423925238221193362),(1460,1008908581313396769),(1461,1085496168627437740),(1462,842269348727054478),(1464,8523413693231168536710),(1466,101716571013289),(1468,72844680538322124993282214),(1469,123159933321309),(1474,1121523862846480534),(1475,968374537145409671),(1477,123159127375905),(1478,56826413423925238221193367),(1479,8634112154473641828406),(1480,851283146326794409),(1483,127558852501670),(1484,9187577558973266985127),(1487,128657893703713),(1490,1121528813870227632),(1491,126458870415393),(1492,132505379938449),(1494,16108036281),(1495,13355929156955920621615),(1497,1121523315976298665),(1499,981896331680506002),(1504,74962293200719306162569384),(1506,981884784526180375),(1507,128648968003659),(1508,117657945956491),(1511,2147696662),(1512,12766200861180407791708),(1513,128104850071694),(1515,1121528814071316649),(1517,16711868440),(1518,123159665287320),(1521,1612345298024603689),(1524,126457662332999),(1526,8523413690482456576143),(1528,4746653365566915461945481910894726),(1531,136354877808745),(1532,16322417233370934451429382),(1533,1288149352677900302),(1534,554663029812921475432974958618),(1536,43433863675926),(1539,12765628834200420999227),(1542,11807033199947459985440),(1543,7600851288121161212048),(1545,968375087236792473),(1546,842273747646120104),(1547,18438258805648117498970122),(1549,1058442131310518414),(1550,13872496542763753201720),(1551,1085463728873414798),(1552,1277985),(1560,10552519497145680920590),(1561,6936818046012461760659),(1562,14757908699015465558034),(1563,1040432681274720431),(1564,11437499272096421175318),(1565,136901614297260),(1567,119857236893723),(1568,113259563843727),(1570,8265123242997524987979),(1571,1085495067438088337),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1577,8486322008206566809616),(1578,128657490829387),(1582,4543799557155107736773363735101585),(1588,747805852612901954708832616486),(1597,1085496168560328873),(1598,213858971246598),(1599,1121530463808970936),(1602,1085497267669303441),(1603,14362001441),(1604,1396207697397170198),(1605,136905372737745),(1608,213858702778378),(1612,1121528813467697312),(1614,827016490425324027076103684110),(1615,9187564045425673085073),(1616,1085491219214500000),(1618,7504788693721075031186426613301288),(1620,222654258888719),(1624,1117024661197946937),(1625,72845455256526777952116878),(1627,1085468127255666827),(1628,1080977167783157775),(1630,1612416770911297606),(1631,1639371844329496620),(1632,62126433886240),(1633,936862535235256395),(1634,1040455773166362759),(1636,1010267275345448851108805279782),(1639,1121520016166199441),(1640,234214121812410383),(1643,103916399558813),(1644,3288653839),(1645,842269349062525062),(1647,146093548989188213653976989702),(1649,1121528813870096557),(1650,73751411801025943633666201),(1651,157235464585233),(1653,8855473083357954695207),(1655,1121528812259319953),(1657,842269349196734606),(1658,1288072927291637782),(1660,824254950418817166),(1661,343),(1663,1085466478122467473),(1664,132503232192657),(1666,1540340481685938263),(1667,132503232192687),(1669,837748700830187535),(1677,8671005660219421614219),(1679,1117005969499996217),(1680,136354475212833),(1682,111829881506892948957519927),(1683,927843781712404495),(1687,74962256293718160435437736),(1688,14631256091),(1691,128655343083563),(1692,7932924208295196278922),(1693,708171223601909577270332014624),(1695,13826056343),(1696,932341341542989970),(1698,1040455771018895529),(1699,986402131471908998),(1700,96768432914478),(1701,517946396431958042),(1702,9187564042676491477199),(1704,584378731421040985658298343599),(1709,968376736571383955),(1711,424),(1714,91277847448039477437923375),(1715,1360149213027319846),(1716,10201538617),(1717,55616380669045303061651592),(1719,1008903635055517729),(1720,1950106471165780006),(1725,32038452901873012317683722),(1728,6899911046515867697290),(1730,9187564043226247192749),(1732,12765664862997775466522),(1733,9150638968851158327395),(1734,1121528814138876129),(1736,62126165450784),(1738,4026925088),(1740,1085497266461343889),(1741,6510313504),(1745,596757829656226861043491938471),(1748,432),(1749,886401642377635721902182555727),(1751,15201202598604196544537),(1752,6510215200),(1753,62126433763345),(1754,56630687948822),(1755,420),(1757,355816809846669344),(1759,5839044663),(1760,26391433445390),(1762,1504245711217672239),(1763,15033630753),(1765,136904298438801),(1766,104576326629737570555781179),(1767,1121528813467205789),(1771,15975961310915394396174),(1776,8634112156672665083962),(1782,12765664862997775466555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c017811d0059 0x19b419c88330fb6 0x2fdc43c808f0c96 0xb43bf880c805b) (w 0x279c3e081c70742 0x21cc2b883990276 0x1e1c433887910da 0x946db878b1242)) (q (w 0x9642e81a10002 0xd542e68cbf0921 0x1a0c3b687830c6a 0x36dc3bc837306ea) (w 0x7f40f983f2805b 0x15c44888757005a 0x4c01f867e812f 0xd545e781830922))) (q (q (w 0x1e0c31a82c306ae 0xdcc1ba8683037a 0x36dc3bc8b610d12 0x1fa427f87d0807f) (w 0x19fc03c81828343 0x1ec08180ff07b2 0x1ee0de867b0536 0x1f02081c5a30b55)) (q (w 0x40c03d81290866 0x1f6c19c8757050a 0x242c1b9837509fe 0x248437888210bee) (w 0x35ea03dcb610d12 0x2d40d78263007a 0xcdc3ed84ff0fe6 0x24446ca83330672)))) (q (q (q (w 0x20845b0868900f6 0x21e400085c710ce 0xb0c02740b5804a 0x13fc3f98149137e) (w 0xccc19c83370fb6 0x36a4345807b1222 0x405a882110ce 0x105a027c879004a)) (q (w 0xe144e786030496 0x1ee2cd8333066e 0x1a240d7855d15e1 0xb0c04a40b596c2) (w 0x98c120803d0026 0x6bc4dd8af1137e 0x36a43458b610d12 0x1dc403d86d68207))) (q (q (w 0x171c43988671242 0x1f0457487f280f7 0xce414c81030fb6 0x171c03d89111b2a) (w 0x20840008879004a 0x11a203dc04f10e6 0xf340ea86fd130e 0x1c6c35c8c7d0bc6)) (q (w 0x1aac33d89cf0c06 0xcb419b83850d06 0x36a436689210ee2 0xdcc00e886d10e6) (w 0x4ec36b882106ea 0x219c436857113ce 0x40e4398db70f16 0xccc19b829317f1))))) (q (q (q (q (w 0x24446ca86651982 0x4ec4f3801d0206 0x2fdc03d886d0ae2 0x1bc43c5886710e6) (w 0x157c00089211b6e 0x760278879004a 0x112a012c2830ff1 0x684429404f92ce)) (q (w 0x40e089859480f7 0x34c20d0c50d0641 0x23a0e4c01d092e 0xa4c66f426b824a) (w 0x9e66dd8083052e 0x28f20fdc07903f5 0xc9415a875703de 0x23c0d0850d170e))) (q (q (w 0xcdc0ea893a8343 0x231a0eacc1d074e 0x2c9c33a83cb0072 0x10c412f80af0492) (w 0x7a437f41ef80ee 0x2f3c07e81a10ff2 0x2f40588cfe8343 0x113c0d5802f1966)) (q (w 0x43432a81fb0f82 0x1fcc0d08843055a 0x53442e808f0322 0x214447c801300ee) (w 0x1a24490873f0de2 0xbe5e780fd16c2 0x108425f8a150945 0x21b45e88c55180e)))) (q (q (q (w 0x4c41980830576 0x2d84399885111f2 0x23e411384d5179e 0x219c5e780fd10a2) (w 0x208443c802f10e6 0x2c6000801d0392 0x7541b986330aa9 0x1e0c35c835f0aee)) (q (w 0x1a0433b81c70e9a 0x2fa4041893b13ce 0x219c42886ff1066 0x3d405d4191860a) (w 0x6c40c8847b0152 0x211c0fd885d0f82 0x2c442182ad021a 0x1dc00e802f10e6))) (q (q (w 0x208442888f90026 0x1a2449087870de2 0x36dc3c58b610e66 0x2f3c07e8da90d16) (w 0x72443c800110ce 0x21745258872805f 0x20cc2a283c104f2 0xe7a054c85111f2)) (q (w 0x2ec05e806b006a 0x13bc0d580a908ee 0x1fcc0fd87db0f82 0x42c08282851086) (w 0x203404886fb0142 0x4c3788689005e 0x24845b08bcf00ee 0x7443c885111f2)))))) (q (q (q (q (q (w 0x7424b88210392 0xbe05787f8803b 0x19a2050c6890305 0x2a623c8b430efa) (w 0x10e2057c9830039 0xe9c28f80c308ae 0x1f6c5748c208163 0x740c981970f82)) (q (w 0x34c4386401d815e 0x2be42e88330f82 0xa943fc8d310dfd 0x13b45d440bb87ba) (w 0x126442840bd803a 0x25ec6d880628187 0x120c05e884314c2 0x7405780bb089e))) (q (q (w 0x18e41a3865280c7 0x23e40098278815f 0x2f614b83948177 0x2f3a07ac0890309) (w 0x21444068d310176 0x3dc43988331042 0xca405e406380c6 0x2f604481308177)) (q (w 0xf2407bc33f0599 0x210c67c86610562 0x2cfc3fc8799034a 0x23e437e80fd00ee) (w 0x55c419886710de 0x28f2098c01d1042 0xdcc10b8003186a 0x3154352827f0842)))) (q (q (q (w 0x2cfc3fc82bb054a 0x1bfc00980770106 0xc14419886f11f2 0x18c098882102ae) (w 0x584419413190a2 0x712098c1310323 0x21720d0cc1b19f2 0x14430741318262)) (q (w 0x20345208832834b 0x6ae428882110de 0x221a098c85d0262 0x288438b827b050a) (w 0x13940e28257089e 0xe8447887f913d6 0x2342d7857f0b1e 0x196c2bf88f10ff2))) (q (q (w 0x298c46b41c98b5e 0x20cc00e81310392 0x4c424b883302c2 0x7562cc83f28393) (w 0x2e142cc83f310d9 0x36c42278ad9038a 0x2c0e381db07fe 0x1f143ac80fd0f3e)) (q (w 0xa940da41e98cb6 0x32dc01b87c11752 0x1640f480770016 0x1f1427d8a8d10ce) (w 0x13dc276839f0cc6 0xde00e81310392 0x2a0c00683d9022d 0x53c07e8289050e))))) (q (q (q (q (w 0x300455586f102a6 0x1fe404689210dfa 0xc1426a8663006e 0xde09881c91042) (w 0xdc421813910cd 0xd0c42640378392 0x20cc01b8160836b 0x72658685f2806f)) (q (w 0x21740988037092d 0x1f04152827a806f 0x27a20f4c83300b2 0x740f4865b0afe) (w 0x36ec67a86d083d3 0x203441985c70226 0x1a1434588d70afe 0x2d846db8da90d12))) (q (q (w 0x7441081e91086 0x7ee0898a6e83d3 0x305c53682411b29 0x172c1f983f1039a) (w 0x17842cc82df1252 0x27545518611038a 0x2ea412f82a511b2 0xa240458658839b)) (q (w 0x7443648a131802 0x37840e687f91a4e 0x16432d87ad1032 0x190c40b880f0ff6) (w 0x13b46db878b0bee 0x25c10e85d48117 0x1e2c43389290ae2 0x17844368db70ef2)))) (q (q (q (w 0x20343e082a513aa 0x7362fb86430cb6 0x21b410f86c910cd 0x7343fc808d101a) (w 0x13b432d808b00b2 0x7ec406408b9066 0x1d5404588431066 0x4c400e81e91486)) (q (w 0xdd466f408b806e 0x17cc6608153010e 0x248437880bb0476 0x7a62968b30839b) (w 0x22e419808b02c1 0xa9424487cb0425 0x125c09841618b5e 0x75a113c08b03f7))) (q (q (w 0x30e40a7831103ea 0x13b415741d7857e 0x5e60bc8a9c83eb 0x19ec5ed8a8710f1) (w 0x88c30d8c9105da 0xafc6a585710486 0x36dc3bc878b1082 0x252111cbcf020a)) (q (w 0x352c085803d0486 0x145204ac0131082 0x60a04cc47d0132 0x1a2406382e3058e) (w 0x2d84477891d179e 0xaa41e7853084f3 0x1a040ac80e713da 0x2b9416081c7164e))))))) (q (q (q (q (q (q (w 0x1cfc28980470c26 0x97c6db878b1242 0x18ac03b8de10c8a 0x10c440b88190eb2) (w 0x42c1e983ae81cf 0x25520acc113021e 0xc4404382c10572 0x9f66db86850eb2)) (q (w 0x104120867f0d81 0x43c0be86c9122a 0x10c51240418216 0x203a021c0830306) (w 0x20e40b881311a6 0x214213fc4f703e9 0x11b2096c7db025a 0x20cc5f4885108be))) (q (q (w 0x2642140c8730f82 0x6b43f942838752 0x76e0ed87f88527 0x1fe211bc2370ff1) (w 0x8d43fc422f845e 0x78e0f187f8846b 0x1fe204ec09d0ff1 0x97c04f41e783ce)) (q (w 0xa5615187f8813f 0x1fe214dc25f0555 0x7943fc42338466 0x9de13b87f883cb) (w 0x1fe213ac2750ff1 0x9cc3fc409b8136 0x7760ee87f884e7 0x1fe2150c2a10ff1)))) (q (q (q (w 0x9c43fc429d853a 0x8b611687f884e3 0x7b2151c9410ff1 0x1c1c3fc41ed84be) (w 0x93e12787f8854b 0x1fe2155c7670ff1 0x97c45c42af95c2 0xaf612f8b22856f)) (q (w 0x1fe2163caf30ff1 0x289c3fc42cd96da 0xb8e5ba87f885a7 0x1fe2184cb870ff1) (w 0x97c367430d9722 0xcc660f87f8863f 0x1fe21a3c9310ff1 0x2c2c3fc435597a6))) (q (q (w 0xd6e47887f886af 0x1fe21aeccf90ff1 0x34bc3fc435f99e6 0xe8e6a887f886c7) (w 0x1fe21d2c25f13e9 0x177c3fc43b78c1a 0xf0e68d87f88783 0x27a21e3ccb70ff1)) (q (w 0x2c443fc43d184be 0xf665d987f887af 0x1fe21f0ccc50ff1 0xac43fc43e99a72) (w 0xfbe36287f88563 0x1fe21f8cd810ff1 0x15c3fc43f5922e 0xffe2de87f880af))))) (q (q (q (q (w 0x1fe2201cc370ff1 0x24fc3fc440796f2 0x105658787f88823 0x1fe220bcd410ff1) (w 0x2b9c3fc441b9a0e 0x9e12f80268847 0x1fe212fc4470ff1 0x1ce43fc40b38166)) (q (w 0x10ce2dd87f8884b 0x1fe221bc7350ff1 0x336c3fc44398a1a 0x110e4f887f8887f) (w 0x1fe2222c8770ff1 0x14443fc40a5814a 0x113626987f8888f 0x1fe222ac92b0ff1))) (q (q (w 0x22443fc44579392 0x12602487f888bb 0x1fe21e2c3c50ff1 0x17b43fc405b80b6) (w 0x82610487f888c3 0x1fe2231c6130ff1 0x12e43fc44659ade 0x8601087f888d3)) (q (w 0x1fe2073c0e70ff1 0x143fc40998132 0x11ae58287f8800b 0x1fe20d0c1a10ff1) (w 0x7bc3fc41b5836a 0x92612487f883df 0x1fe2243cc0f0ff1 0x5843fc406780ce)))) (q (q (q (w 0x6ee0dd87f882c3 0x1fe202ac0550ff1 0x7ac64343f787ee 0x15bc69285788913) (w 0x124e04a8182891f 0x210c089865b0075 0x233401e89b48943 0x2ec1938817122a)) (q (w 0x206c4af828d1982 0x36a436689210de2 0x19ec63e84928947 0x16541238373021e) (w 0x36a435485510eae 0x1f6c27d84a08927 0x21cc05d84930656 0x171c49086f110ba))) (q (q (w 0x337a249c821003a 0xdd45fd8081010e 0x24843788a070176 0x196c4398da90d52) (w 0x124c250c5c70946 0x2545e744939306 0x36a43548bfb1a62 0x128e2e3865b012b)) (q (w 0x372c3d644a79042 0xe5a256c53f032e 0x12b432d84891a62 0x124e00e8493072f) (w 0xaec24984a1094e 0x20464881e88927 0x2fec428886f03a2 0x2084251865b10ce)))))) (q (q (q (q (q (w 0x36a437186a90d9a 0xe8c30741e98576 0xe8e2f5846f07f6 0x1cac19581091381) (w 0x262084c12d0fb6 0x260c0f440998b42 0xa0e0f58282825b 0x1f6c195842b0fad)) (q (w 0x4b21fdc9210de2 0x131a022c1e9008a 0x62420080451216 0x74249812d03d2) (w 0x4b40f481891b9e 0x11615d8493003a 0x7cc259412d847a 0x1d5c598837506e6))) (q (q (w 0xafc6d486e31222 0x21145ad848e83d3 0x2562e3809483e7 0x2082084c10910b9) (w 0x260c2534095812a 0x2ec1938618847b 0xafc4398d911982 0x1142c085c71042)) (q (w 0x1de449086f10c86 0x260c215c12d1b6e 0x2984084423d847a 0xea44108843057e) (w 0x4b411e865b135e 0x18c0224109808a 0x371a031c1090cb6 0x4260f583a914c2)))) (q (q (q (w 0x6a45308c9f0f59 0x7ca1d4c81516d2 0x42446b83a90336 0x8f403181eb0912) (w 0x18e09680450cb6 0x25632d842b0129 0x18a084c60b0091 0x11404a812d1b1a)) (q (w 0x4b41cb8062808b 0x1bba022c2bb008a 0x206c40a811301ce 0x210c0228da90d52) (w 0x208427d83fa80c7 0x18e0318095803a 0x75c1f3821d12e1 0x54c00a867519be))) (q (q (w 0x2a24377869100ee 0x36a437186a90226 0x39e4218a430eaa 0xc9c3bd85710c69) (w 0x222463e815303ae 0x1b8c35481130dde 0x36dc3bc82bf1b52 0x454231412d90da)) (q (w 0x210c03182bf025a 0x190c0228047012a 0x64442e4063803a 0x34c4111406380c6) (w 0x34096411590ce 0x2ec08a884301ce 0x2484378886d10e6 0x18c00e8643008a))))) (q (q (q (q (w 0x260c03181311042 0x39e527886080c7 0x45600e850707f5 0x72096c82100c6) (w 0x42400e413189e6 0x65c6e587b883e7 0x44c0a3421d9142 0x18c0f9801d0912)) (q (w 0xe145984063825a 0xafc2d281d11aca 0x4b6410886d10ce 0x36a436686e300c6) (w 0x540eb4063808a 0x44c54486ef02a6 0x15243d240158d22 0x7d457c87d50b3a))) (q (q (w 0x21720a3c3bb14a6 0x5442141d7844e 0x15fc18281d7028e 0x1b8c35489210e7e) (w 0x7a419580451b52 0x18c41080010b02 0xcac28387da802b 0x2084000801503d2)) (q (w 0x260c00ac0630b02 0x60008062828f 0x30840cb8dcb0f81 0x540a3800100c7) (w 0x21cc0e6886c8003 0x5602280011042 0x16920a3c04510d9 0x540a3823b02f2)))) (q (q (q (w 0x208415f8da90d9a 0x5441083890002 0x46d486e30d16 0x210c24b86fa8003) (w 0x1aa40008305012a 0x564c180019b52 0x20cc3e08c550e45 0x51e031801c812b)) (q (w 0x1752000c001002a 0x1a2c2b8802d0066 0x290c3aa878b1b52 0xca46db8779057e) (w 0x1aa403c84da802b 0x54433402d9b52 0x1d5404b81e8802b 0x208443680151486))) (q (q (w 0x190c02280010bee 0x1b8c0968015803a 0x260c0228da90d9a 0x4b200ac015028e) (w 0x1146d486e30d9a 0x9a452c4015802a 0x26e4089897a8067 0x14044b384fb1086)) (q (w 0x125c0d5407994c2 0x51e55181c4825b 0x11241d08a731521 0x2027c967009e) (w 0x21741fd812d00f2 0x208400e8015060a 0x1e608a8820802b 0x26e454b4015802a)))))))) (q (q (q (q (q (q (q (w 0x260c00a411592ce 0x30846e7801c825b 0x409680150312 0x122c2d08ca0802b) (w 0xa2c5478ca0825b 0x11840b04179850a 0x6ae1fc844882c3 0x36c446b844f0cc2)) (q (w 0x1f6c55884fb14c2 0x2174192832b0266 0x1604182882103d2 0x4022857f168a) (w 0x23820e6c01d002a 0x7340f588d708c2 0x7400a80450afe 0x40c42141cd8002))) (q (q (w 0x43ab828504f6 0x40e410801d002a 0x18e41cf841b1749 0xc9463f8a770c6e) (w 0x400e80450206 0x2382081c1cd002a 0x73408181eb02c2 0x740008015060a)) (q (w 0xa1410987c08207 0xf442bf8757069e 0x2eba0b0c9210de2 0x365443683751462) (w 0xe7c2068ba5050a 0xca463f8a770c6e 0x20840b08325064e 0x15bc2fb8a430eaa)))) (q (q (q (w 0x408183d10afe 0x11400e8305002a 0x1eb4680821282c3 0x20545b481a9015e) (w 0x40c1e8857f0b5e 0x7418280150002 0x11c2057c161008a 0x23840d3848314c2)) (q (w 0x2ebc2f089ff10ba 0x2e7c5218755015e 0x40c1e8856f02c2 0x540228001060a) (w 0x1e603c80af803a 0x62464c8c8b142d 0x11400e80af00f2 0xf72000c001002a))) (q (q (w 0x235a00ac5af1b46 0x2032022c57f09e6 0x267c3ab40798002 0x6840e28325045e) (w 0x2c0918b85115e 0x1dc21a40af8046 0x13dc2e080ae8207 0x37b442840af8782)) (q (w 0x2bc421867507ce 0x290c37a88210206 0x7432d81b50046 0xfc6ca40af80f2) (w 0x5862e5859f0bf6 0x2d8439989b11b11 0x290c3aa8db70ef2 0x17fc42e41a78932))))) (q (q (q (q (w 0x7452d83f90892 0x7365f1803e8353 0x6a605781a90cc1 0x75e2578a8d1549) (w 0x3f40a1800b0206 0x26c3ac818310ba 0x1aa401181a900ee 0x7403c88211b52)) (q (w 0x27b42b881608353 0x126c0e3886d10ce 0x1e2c321804710e6 0x198452187551b6e) (w 0x2084011867507ce 0x6a400e80af00f2 0x1cfc0cc87c082c3 0x167442e88731242))) (q (q (w 0x6a615d816182c2 0x1fca0f4c44707fd 0x6da0facb7b11ea 0x19ac293817109f2) (w 0xf9c5db804d07fa 0x13ec0db80d0809b 0x2cb44a5848d084e 0x7d4026887d0892)) (q (w 0x21cc42887c108ce 0xe0c222882110ba 0x4f400581e9050a 0x15ec011849701b6) (w 0x1e400e81610352 0x4c0cc81ee809b 0x21445fd8bcf0842 0x1aa4490873f1a62)))) (q (q (q (w 0xf9c42e88731b52 0x6a424b804d0cea 0x740b080790046 0x125c08188208027) (w 0x19a009c1610026 0x1a7411b851b067e 0x1360f281b5068e 0x3f440885f51379)) (q (w 0x206c3d682990ec6 0x2cdc091858a81a3 0x7940118b210016 0x1d8c1fb86c682c3) (w 0x714117847f050a 0x210c32d807703ca 0xd1419f80d102c2 0x167404d8067064a))) (q (q (w 0x6d4011804d00ee 0x74009807903ca 0x1174280847681a3 0x1a741168a851792) (w 0x2c8406083470936 0x1f020b0c1e50afe 0xc944398171825e 0x5842ce809b00ce)) (q (w 0x1e401180d102c3 0xf62068c01d0026 0x100c16781c50c4a 0x126c1168bc9068a) (w 0x125c0dd80c1068e 0x4c03c81e50576 0x36a20ccc01d01a2 0xfd419280fd08ae)))))) (q (q (q (q (q (w 0x66423582d90806 0x4c03c81e501a2 0x16744d181a08027 0xc44708dc70016) (w 0xe440f580d18786 0x7120ccc0010026 0x351c6a489a308ca 0x69c3f78885042e)) (q (w 0x16742b8867507ce 0x7ac4708dc7174e 0x253a0d3c4890062 0x11942238d4909a2) (w 0x69c24b80db038a 0x15ec470859d06ba 0x7ac0cc8b9f003a 0x4c1c88031098a))) (q (q (w 0xcf420a40db8002 0x23846e3859d0342 0x15447d40318062 0xc40f5818911c2) (w 0x36c018c0010722 0xb8405a40138026 0x1b9c4888241052e 0x5241bb81af1b2a)) (q (w 0x7cc05782ba80ab 0x26c00540af8026 0x36e08387da816b 0x7433084f30631) (w 0x4a0a4c0af0026 0x2fc44a741318262 0x6641fe89908333 0x125c01781310cea)))) (q (q (q (w 0x52400e80af0026 0x4f4005413180f2 0x204209ec09b005e 0x1aa43ac8c31035a) (w 0x1dc09e81031b52 0x52405784970262 0x4c0f9801300f2 0x61446e86c6815f)) (q (w 0x1f0414c820e8207 0x1a7c5fd4131872a 0xc941a281310de2 0x1dc2ce809b00ce) (w 0x7432d82bb009a 0x4c10688430042 0x582010c0af00f2 0x7403c8021005e))) (q (q (w 0x141c5e4404d815e 0x19e0f280c10936 0xb641fb83250805 0x21443e0800b0532) (w 0x19c2ce809b10e6 0x13cc02684971042 0xbc0578013003a 0x4a010c0790042)) (q (w 0xe7a009c02103e6 0xd5c23a8653099e 0x296c33a85dd0ba6 0xe8c01182b1067e) (w 0x210c35188508043 0x1dc32d83a314b6 0x1e400e81b50042 0x1f3a026c8210026))))) (q (q (q (q (w 0x296c5308843138e 0x196c1d1804d108a 0x740da802100ee 0xe8c4c8801300f2) (w 0x2052010c013003a 0x28d43f3404d9b62 0x134077890b1b62 0x113c23e8a61036e)) (q (w 0xf2c29085230896 0x2d0c54b8a5b0cea 0x7433080470016 0x1e4010802f0026) (w 0x13423781aa809b 0x13600980210cc2 0x1984023802f0015 0x3ba017c0790042))) (q (q (w 0x19e1cd815d0a7a 0x1f0a057c8110eb1 0x1a2408380c195e2 0x19c0578b610eb2) (w 0x298452d81b71086 0x712033c047152e 0x11bc08a803301ee 0x16740178067073a)) (q (w 0x19840da804d00ee 0x1e4009801d0042 0x8400e86611a9a 0x9a40f440218026) (w 0xbe00983c7038a 0x712026c4ab0ac9 0x1344b380330a9a 0xaec24b804b05b2)))) (q (q (q (w 0x12c017804d8016 0x7401182bb092e 0x8603c80130042 0x7142bf82690681) (w 0xf140da8067968a 0x840f28013003a 0x110412b40ef80f2 0xf1461d82c90412)) (q (w 0x3bc219801d0b5e 0x4c03c802103ca 0x3be23c82ea8043 0x3460f5828301a1) (w 0x5ec08481a7173d 0x740da801301a2 0x34600080210722 0x3440f283c500cd))) (q (q (w 0xe44009801d036a 0x132033c0010042 0x12c01781090062 0x7401182bb092e) (w 0x4c010839100ce 0xdcc34b40138002 0x36a46608d910d9a 0x11cc2254021851a)) (q (w 0x296c421402f917e 0x1f0411c888d0063 0x214403b807d179e 0x1bd43448bfb1a62) (w 0x742188a4316c2 0x2084009865b0b8e 0x242a033c2bb009b 0x36543d680d1999e))))))) (q (q (q (q (q (q (w 0x206c1468da9124e 0xed208ac013003a 0x4c40d8cc101a2 0xe7a068c01d00f2) (w 0xd45a78477152a 0x2c08c8d6b0a02 0x23ec0f580231176 0xd66e3834511c2)) (q (w 0x1d4a098c98300cd 0x19c098813d8c16 0x1e0431a4131803a 0x21c0408ca9153e) (w 0x34dc0e589dc8293 0xdd412c80bf0102 0xb9c410800b1556 0x36a46608d910d9a))) (q (q (w 0x4c4009828d0002 0x1e400e802310e6 0x31c30f415d808e 0xb9c0a48629093e) (w 0x290c66085f30eee 0x206c6f0895f1026 0x4c400e86430002 0xf341d741618026)) (q (w 0x161c38988490d5a 0x167c10f835910b2 0x1e2c0e581bd13ba 0x32a433b87091b6e) (w 0x1f4a0bdc081010e 0x43407f884309f6 0xb0c0a788ef179e 0x96207fc013003a)))) (q (q (q (w 0x2aac173837502f6 0x41468cc11b22 0x36a436680130862 0x7e401f8360829f) (w 0x21a407381cf012e 0x3fc0a788610fee 0x36a447e87550d9a 0x4c400e86431486)) (q (w 0x3fe0ae81610026 0x53e698827910d9 0x4c00084971042 0x8207fc0ff0262) (w 0x443980219a6e 0x3fc41080130b02 0x18457b40ff8262 0xfa030c4770896))) (q (q (w 0x1b3410f857103f2 0x21b4433803f9b52 0x743218cc11b22 0x21cc08a80130262) (w 0x84068415d81fe 0x4439815d0b02 0x8607f80130262 0x34c413c40d1892e)) (q (w 0x40a7811482bb 0x4c407f80210026 0x3464c1802181a2 0x3fe6e38047023d) (w 0x74610860b01a1 0xfc48e40218042 0x25744ef403f812e 0x36640eb85b90bc2))))) (q (q (q (q (w 0x3f41428143188e 0x1dc3ac88870306 0x4a43d6847d0aa6 0x205c40a8de10016) (w 0x8403c80231032 0x290c3aa8da9008e 0x36dc3c58b610d12 0x25e009804d003a)) (q (w 0x11bc04f8a5b0ce9 0x219a04fc02308fa 0x87c04f83e70fde 0x183c1428aaa813f) (w 0x24a42a985e100ee 0x87c6db878b0ae2 0x25c436809f10ce 0x13400e802100f2))) (q (q (w 0x219a04bc0470026 0x190c0098d31007e 0x208401fc86d003a 0x842fb8a430eaa) (w 0x311a04bc04d012e 0x4a44ee87c1050a 0x2d140e380131a6e 0x196c00e85af0afe)) (q (w 0x214204fc021012e 0x27c41084310d42 0x25e01080970026 0x21b4009800102b9) (w 0x208404b8067092e 0x25e548844880cf 0x19a404fc0ab0535 0xf74548857f1a8a)))) (q (q (q (w 0x35342d78d851b1a 0xfa055c4790802 0x2ac2fb8a430eaa 0x7403c802100ce) (w 0xfe4108013009a 0x3514334809f1931 0xf7454889b70afe 0xfc2d78d851b1a)) (q (w 0x11e400e801300f2 0x53201fc02100ce 0x19c00e80791a9a 0x2aca026c03f0042) (w 0xf8c0e289cd0c42 0x1e401f804d1b0a 0xfe0108067003a 0x17841f3847513bd))) (q (q (w 0x51a026c9290fde 0x13407f85010096 0x2e9c01a8b9f043e 0x371c47d81eb0046) (w 0xd64708cef08fa 0xc0403582f702e9 0x31fc55d8a61038a 0xd42d782570a12)) (q (w 0x13141a2847d19de 0x1e46e388fb11c2 0x62400e80210026 0x7401f813d007e) (w 0x404588028027 0x4c01b40218026 0x4c0fd40218042 0x36ac41940218042)))))) (q (q (q (q (q (w 0x20ca01acd5f116a 0x1543f540378026 0x12e2798020807f 0x14145ae4055803a) (w 0x147419040678026 0x1ac07e8db480d7 0x19c1d387b1038e 0x36a43548dcb007e)) (q (w 0x365201fc0790cb6 0xa640978571039a 0x357c45a87af1056 0x19c2e187c080cf) (w 0x190c6af88f70026 0x1544218821007e 0xfe010801d0cb6 0x1ae6e585051a75))) (q (q (w 0x2d5c16b83cf0809 0x1edc14c807f08be 0xfc40b882900d6 0x23dc3b986430042) (w 0x1546d486a91abe 0xc8201fc013003a 0x20441a289190fb2 0x1ca4421808301fa)) (q (w 0x1a92041c01316c2 0x846e58c3f1216 0xfc00e80790117 0x55c59f8238813f) (w 0x1aa42e3885111ba 0x1cb45b087331b52 0x37343dc40ab8026 0x2ac03385c30f66)))) (q (q (q (w 0x357c47b86430026 0x20c04f8b610e66 0x7402a884300f2 0x22c4f04067807e) (w 0xfc03388171136 0x4c03c8da90d52 0x125c01fc873003a 0x2b422980b080cf)) (q (w 0x20646e583ed0ede 0x23dc009880f1026 0x20e5b087331abe 0x20c03c80670115) (w 0x7415d804b1086 0x20e010803f00ce 0x210c041828110d9 0xaec03380130096))) (q (q (w 0x219c439803f003a 0x12e009817e807f 0x372c4bb8b531556 0x4c00e803f0042) (w 0x330450c87e080cf 0x4c03383350096 0x372c485403f807e 0x1bcc3ab404b8042)) (q (w 0x14243828502ce 0xfc03c81e50026 0x20cc59f8bfa800b 0x19bc0258005092e) (w 0x2d8449086890de2 0xfc00e80790026 0x125c6e580048097 0xfc17d81cf16be))))) (q (q (q (q (w 0x12c00e80790042 0xfe00981c9000b 0x32e419a8dcb1bad 0x7401f80131b52) (w 0x302002c021000a 0xc8201fc559011a 0x12025c11d03c6 0x372c3a940679306)) (q (w 0x19e002801d00ce 0x7447085070e41 0x11a2002c067000a 0x82033c08f0872) (w 0x2ba041c01d0a0e 0x11640fb408b9a16 0x1e5c1d387610ae2 0x41c3e88a090fa6))) (q (q (w 0x1fc67386e902a6 0x142fb808b0f82 0x22d447b8da90d52 0xf5a045c8431abe) (w 0x122c30883a7197a 0x196c04585a100d6 0x1aa401b8d5f116a 0x190c00288431b52)) (q (w 0x210c00984cc80d7 0x27e264872c8117 0xcc42d0801f1909 0x40c03b807f013e) (w 0x4c01b806b0116 0x36a43548b610e52 0xab200fc0051086 0x36a4354801f092e)))) (q (q (q (w 0x210c0108083003a 0x372c2ec401f80aa 0x23401f85591556 0x1eba01bcb610d12) (w 0xdc5ae81291b96 0x4c5b08689094a 0x1544218013803a 0x20c00f8021006f)) (q (w 0x15fc21b81c4803f 0xd6c1e281e5036a 0xfe00285af00f2 0x7401f8507006d) (w 0x203201bc021003e 0x42a681c507c6 0x1427e848504ba 0x141c4218013003a))) (q (q (w 0x74010803709e6 0x4b44c14001803e 0x260a009c5e70312 0x40c48c211b9e) (w 0x1ee2000c005003a 0x1ec2002c82b00b2 0x76433886d17d2 0x200fc3530001)) (q (w 0x197c00040218cba 0xfe1658000806f 0x202ac2d10001 0x8d4000406b86fe) (w 0x20e1b5800080f3 0x2045c15f0001 0x56c000409f86da 0x2b61b780008157))))))))) (q (q (q (q (q (q (q (q (w 0x2057c01f0451 0xd9c00040b18ba2 0x34611580008183 0x207fc2330001) (w 0xb54000410386d2 0x4561b28000820f 0x208ec3810001 0x7c112411f8546)) (q (w 0x4f653880008263 0x20a3c2cd0001 0x2e34000414d956a 0x54e5b38000829f) (w 0x20abcb970001 0x3054000415b861a 0x57e00f8a6c82bb 0x31a20b0c01f182d))) (q (q (w 0x30cc0004167803e 0x406080800082eb 0x20bdc01f06f9 0xe94000417f86be) (w 0x69e6ad80008343 0x20d4c9010001 0x24d400041ab87e2 0x6d666b8000835f)) (q (w 0x202fc05f0001 0x104400041bb880e 0x72e2a380008393 0x2059c0b30001) (w 0x32c000407380e6 0x73621f80008197 0x2052c0a50001 0x2ae400041cf88aa)))) (q (q (q (w 0x7a6474800083af 0x20f7c01f0489 0x7c162400181e6 0x3e00f800e81e7) (w 0x522020c01f0081 0xaac0e2401f803e 0x20246d987aa8293 0x9041218d9483e7)) (q (w 0x3245c7861e83eb 0x4c20fbc10b018e 0x1dc100413183ea 0x1aa40898a890622) (w 0x27410841f58dc6 0x1dc0c1409d80e6 0x17a0fccda90d52 0x21920fdc34303b6))) (q (q (w 0x22cc4bf42019b16 0x83600386270d3a 0x83e09d88eb1009 0x71c108c13b10cd) (w 0xe643e0859d0d3a 0x87e14280908427 0x21b443c88730426 0x21746af88b51242)) (q (w 0x29c43342138042 0x84e10980b08447 0xe442448a331109 0x84e01b82130162) (w 0x642112c2430725 0xe9c6df41918426 0x89e2448ba71716 0x8a641288351095))))) (q (q (q (q (w 0x84c0c882270721 0x44c0f9419190ba 0x44c01d41f38eb2 0x1aa44768bda8427) (w 0x145c15442279b52 0x15c43158491164e 0x85c490873f10da 0x1dc4a783bf055e)) (q (w 0x840598431044e 0x2034428815502a2 0x2f6a0a8c87310ce 0x5440c0880d020a) (w 0x20320a8cda90d52 0xdc0a888430426 0x7ba0a8c0b10322 0x10c05e81558842))) (q (q (w 0x21b44198c550ae2 0x84439885110ce 0x2d8438a8da90d52 0x2c44068d5f065e) (w 0x21740cd803702a2 0x6061488d9482a3 0xbb40c8c8a502f5 0xd540f8864700ee)) (q (w 0x91c5b589430b32 0xcb45068665050a 0x24843c38da90dee 0x89e43c80a510a2) (w 0x8ae05283ef16d5 0xdc010822702a1 0x2f5c3d14227901a 0x1d5c12582851462)))) (q (q (q (w 0x602116c5f70aa2 0xfac11685d50496 0x190c2fb89290922 0x36dc3bc8d5f116a) (w 0x1bdc41f886d0ae2 0xc9c0b041819b52 0x8ac1428d950eae 0x20fc0168181042e)) (q (w 0x219c43687c10ae2 0x2646d486f7014a 0x84113803710a2 0x2174058880d02a2) (w 0xb60a8809911c2 0x21b462a857102a9 0x274c6af832f10ce 0x2f404ccda90d52))) (q (q (w 0x2c46d486a91066 0xb401b880d10a2 0x234c05840a58042 0x2e2c5b081130e52) (w 0x12241c88ba7110a 0xb601b802d014a 0xb442e809d01b9 0x21cc3368824814b)) (q (w 0x546135845081bb 0x4c20b0c3151045 0xfb405380430842 0x279c1d0815102c2) (w 0x1c546d486a90ae2 0x357c19788b516c2 0x4dc006800710e6 0x10c0aa40a7853e)))))) (q (q (q (q (q (w 0x29c418820107da 0x2d8438a8da90d52 0x344398d5f065e 0x10e43680dd026e) (w 0x2e9c5c58dab1a41 0x21cc0218489173e 0x1eca021cd5f116a 0x26aa053c82500b2)) (q (w 0x19cc3828623092a 0x274c2a784210d02 0x29c0b083ed1102 0x1cfc6d486a9000a) (w 0xa540ae40059242 0x29e0658309041a 0x23c033800d000a 0x10c43c806711c2))) (q (q (w 0x294010802d006e 0x2241d58774800b 0x122421089d303de 0x1b9462288270f32) (w 0x14429884510aa 0x36a46af86a9065e 0x2c401b8021014a 0x10e010886c800b)) (q (w 0x1d641d0862b0491 0xc740e380fd0f62 0x7140ae833f00be 0x7ec051859d02fe) (w 0x2f8c173817a80cf 0x4bc6ca81a30bca 0x1f0414c84670c02 0x357c45a89210ee2)))) (q (q (q (w 0xbda033c0670ae2 0x3fc02b80ad06ae 0x5fc0e2819902ba 0x15e01181fb0b3a) (w 0x84439806710a1 0x5fa033c8670086 0x15c47040a38b3a 0x11bc01940a583d6)) (q (w 0x11bc59a4033873a 0x17a065c09b14b6 0x34413b81c5067e 0x21fc22540dd83f6) (w 0x32c0054131812e 0xcc0e240cb8046 0x7ec06580f714b6 0x32e2b881308067))) (q (q (w 0x96a019c03300cd 0x2b40e3827503aa 0x60c07e81430646 0x1dc6d486a90eb2) (w 0x32c10b809b03ae 0x846d8844f009a 0x357c45a80670046 0x29402188670066)) (q (w 0xdc01680050042 0x7a40e6403390ba 0xeac04c404381a2 0x2144419845b08da) (w 0xdc439886710da 0x10ba026c0210066 0x120c2f7806d0f26 0x2c07b8a5b038a))))) (q (q (q (q (w 0x1ecc2d081c90816 0x29c0fd882500b2 0x15c417281ee80cf 0x296433806d87da) (w 0x21b4065c3ed0842 0x1aa4033883313a6 0xcbc5b087151b52 0x20ea033c0211abe)) (q (w 0x274c065885f0272 0xcbc03388511066 0x2d846af86a90e2a 0xdc02680211b52) (w 0x16019802d000a 0xe9c24c83ed0e91 0x2e7c5d388851716 0x274c036402d8912))) (q (q (w 0x1a2438a832f009b 0x209c5b084211abe 0x214c4228855188a 0x84019802d000a) (w 0x842002c0b1006e 0x1d92016cd5f116a 0x203443c802d038e 0xa4c32b402d90da)) (q (w 0xb403b8185114a 0x21445b08689101a 0x2292016c00510e6 0x84016403380ee) (w 0x24443c402d806e 0x9cc0d24067850a 0x8401684790152 0x88c436402d800a)))) (q (q (q (w 0xcbc10b883310a2 0xdc010802d1abe 0x250c103869c805b 0x3ac31e409196d6) (w 0xc941b880550606 0x36540e2811b01d2 0xa1414a8c0d072a 0x248437880ff01a2)) (q (w 0x71c10f847e8197 0x2b415a8873041e 0x21e4436805306e2 0x36a437189210de2) (w 0x840168d5f116a 0x14c10f822a80a7 0xb6010802d10f2 0x2d84344828f1085))) (q (q (w 0xb601680b080a7 0xac01240eb813e 0xae05982af129e 0xb40a1802103f2) (w 0x2f3a075c03701d6 0x14388880d032a 0x1ccc344802d0286 0xdc075802116c2)) (q (w 0x82c102847e805b 0x46e0c6884281d7 0x253a016c02d0161 0x5c2098c4df0742) (w 0x1c0c57f813b060e 0xe841c6859d10e6 0x1ca445a877909be 0x36dc43c81130932))))))) (q (q (q (q (q (q (w 0x21b44288b611abe 0x3ba09bc3910912 0x4dc23c8ca104e6 0xb401080370312) (w 0x16742c140ef800a 0xb401b80ef0056 0x266a015c021000a 0x62400c81ad0ad2)) (q (w 0xac058401983d6 0x62409685e68057 0x138c01a886681df 0xac010848910da) (w 0x1401680ef10f2 0x1dc098402b8162 0x203424c80530226 0xb65b0872910a2))) (q (q (w 0x8427988430166 0xd6002802b006e 0x1ca440681130461 0xd4279884316c2) (w 0xd601b80050056 0x2c2059c4f30009 0x140158063006a 0xd65e38d888057)) (q (w 0x47c0ed81d70635 0x36541928285038a 0xdc4035811d1222 0x3b4071412d813a) (w 0x76c13b83511666 0x6b41f481a70246 0x2740e680ff000a 0x3f409e41238056)))) (q (q (q (w 0x66403b8277030a 0x3fc08181cd0246 0x845b08689006e 0xe52091c02b013a) (w 0x75c08f82851ad2 0x6b40918879015a 0x1bdc04e8005025a 0x712091c02b1b52)) (q (w 0x2ccc0ed80e305f2 0x66407e83e9034e 0x22940a58077179e 0x3fc08181cd10a2) (w 0xdc010809d01a2 0x48e01581230fe6 0xc9419c8c130fb5 0x4b605683711222))) (q (q (w 0x52402d83fd12d9 0x105c08f809b062e 0x4b401f810703ae 0x21e4015809d000a) (w 0xc7403a8d4880b7 0x24446ca8325050a 0x2d8434480ad06e2 0xcdc0af87ee80eb)) (q (w 0xf9c173886d10ce 0x19d46ca8395047e 0x47c04d82850292 0x1d401f81d70072) (w 0x1bdc091887900b6 0xac058809d1b52 0x13cc0cc40398042 0x27400280ff01ba))))) (q (q (q (q (w 0x13f407d405b8056 0x24640d5800b067e 0x66403b818501fa 0x2c45b08689013a) (w 0x13cc02d80ad036a 0x7ec0108037000a 0x47a06ec02b0072 0x7ec05680dd13e6)) (q (w 0x14279805700b6 0xac01c8021006e 0x105c18987d880af 0xe402d8057020e) (w 0xdc01580b10042 0x42400c8c208073 0x8400280370072 0xfa413b80a88033))) (q (q (w 0x27407f81d7000a 0x9cc30840398056 0x3fc01c81991696 0x11e4431802b013a) (w 0x16dc1914039800a 0x9a40ae80a904ea 0xe41db80690c22 0x11e4015803710c6)) (q (w 0x194402f4039800a 0x29fc5118a9104ea 0x11e404e81990a06 0x15e01580051a9a) (w 0x15c04d8b430549 0x6423c80390166 0x66010802b000a 0x49401f82090355)))) (q (q (q (w 0xac0f186270612 0x2fc052886c8073 0xcbc4e98039039a 0x2d846af86890e2a) (w 0x8400c88511066 0x2c40f580ff006e 0x5dc62a851e8073 0x1ca424482310932)) (q (w 0x21444198b610e66 0x1fc22f843c80af 0x8404c80b080b7 0x6ac07e80f500d3) (w 0x2d843448911064a 0x3f422b407f8056 0x26618d8323064a 0xa5c03480890321))) (q (q (w 0x1b441c4089848e 0x6ac07e82311076 0x1fc0448395064a 0x1bdc3948715017e) (w 0x274c6af832f1b52 0xac0588b610d12 0x2a036c2df0042 0x714036807f83c6)) (q (w 0x3fc068809903b6 0x15c6d4883310a2 0x21cc01b80390162 0xe6010802b0032) (w 0xe40eb800d00d1 0x2c4428883300ae 0xac010801901fe 0x4841e4400d806e)))))) (q (q (q (q (q (w 0xc9419c87db0096 0x78c18b83c88073 0xe43ab828508fe 0x21e40f5812d020e) (w 0xcc3f940398162 0x76c14281b51a92 0xce1b880991b2a 0x7140ed815b0635)) (q (w 0x63c3f9806b023a 0xce6d480ad0066 0x572025c01d1085 0x75a02bc2a1053a) (w 0x15c0e4847f03c6 0xad4417805b0f82 0x1de401c82290066 0x2c46af8db7116a))) (q (q (w 0x8400c8037001a 0x20e2006c02b10e6 0x2144244883b009a 0x1c54394832f0462) (w 0x357c07e80370d12 0x3dc18e883316c2 0x57405f80b1067e 0x840688043038a)) (q (w 0x1ef2019c02b03f6 0x2641928b9905fe 0xe61b88da91222 0x2b2026c0630009) (w 0x17a01cc0b10072 0xd2c3ab40578fb2 0xe402b83250626 0x3401980b1009a)))) (q (q (q (w 0x250a006c0190056 0xce06881db04e2 0x20ea01cc0991b51 0x4d442f88490f32) (w 0x10f4227860f0bc2 0x2440538077105e 0xad401f841b03ae 0x3fc01b80330072)) (q (w 0x1de4077821701a2 0x1400680b11b6e 0xce01080190056 0xdc46ca82851781) (w 0xc5c1e4804a8073 0x41c0dd81c703c6 0xedc01b8039015a 0x3bc01080190066))) (q (q (w 0xac002800d0162 0xc0c31d84848033 0xc7413880cf0c1e 0x40c060833f00be) (w 0x34402181c500a2 0xce01581fb000a 0xac00280ef00e9 0xe600680190066)) (q (w 0x2c5a685ef1321 0x57408a81e31a92 0xfc08381bb0836 0x640fd80330072) (w 0x160158005001a 0x12006c28510e9 0x1f8c0a34019813e 0x346a440338646))))) (q (q (q (q (w 0x60c07e8077063a 0x640028143179e 0x36a437b8b610d12 0x1fc019400d8056) (w 0x63c3f980ab0116 0x2d843448005001a 0x1600280830056 0x2d8439488c51085)) (q (w 0xe3413b8596801b 0x15fc557800d0742 0x2c400280370042 0x140b681cc8033) (w 0x21e2015c0210afe 0xce6d486f70cca 0x203443c877f10e5 0x274c33f403990ba))) (q (q (w 0xde405e8851037a 0x1f0450887f31066 0xcb4506812f048e 0x1bdc05d8b610d12) (w 0x1abc5b840439b52 0x21e419680431086 0x21cc01b880d0066 0x1b8c2bf80050072)) (q (w 0x1c01080191b52 0x28aa01cc02b017e 0xe445b88879038e 0x1c01c81eb0912) (w 0x15fc6d486e30056 0x2c40108019000a 0xcc0da8c20800f 0x4041b88423101a)))) (q (q (q (w 0x660028007015a 0x17f2015c1410e41 0x15fc55788430226 0x108c2e281c7101a) (w 0x1c00c82b5000a 0x1a9a019c0210afe 0x2b2468f84f50cda 0xad440688730616)) (q (w 0x17140e38da90dc6 0x203201cc57f000a 0xe442180438d1e 0xad400285c5038e) (w 0x36a4371857f0032 0x310201cc0210066 0xb1c16d80250542 0xcc01c81c103ba))) (q (q (w 0xce0038019000a 0x1b8c2e281c70d1d 0x14010857f1b52 0xe442448019056a) (w 0x36401540398066 0x3ac16d82a101a6 0xe40e082c705c6 0x6400280330312)) (q (w 0xe32003c0b1000e 0x1e41de8b2104ee 0x1a742c6838c8033 0x9dc5f6402b80f2) (w 0x1e45b5860f0056 0x4fc672402b81a2 0x18f454c82eb0a1e 0x181c2248409073a)))))))) (q (q (q (q (q (q (w 0xac139827102ae 0x14406083e50032 0x97c0e280ff006e 0x1c03c857f01a2) (w 0x110c0e68055000a 0x1c002825f038a 0xce03c857f01a2 0x1c201cc29518f5)) (q (w 0xd344b783030d0e 0x3b450884ff0a82 0x13635a880c8097 0x1f0430784ef1751) (w 0x3c02c80cb0fb6 0x734419885110ba 0x1e42bf800507c2 0xf940258169065a))) (q (q (w 0x71407f80c100a2 0xf840e680d10072 0x14003857f006e 0x203443c80790066) (w 0xcc01b8975001f 0x52c428403980f2 0x32143f9844f012a 0x73402880cb0c1e)) (q (w 0x15fc01b800f07c2 0x1e40198005000e 0xc5442e400f8072 0x3364029403390a2) (w 0x36a450686e3189e 0x210c43c880d065a 0x1c0098103001e 0x21e41b8804c801f)))) (q (q (q (w 0x11fa01cc00f015a 0x1b8c142830b038e 0x21e41968da9141a 0x3c01c82b5101a) (w 0xe61968744801f 0x2c40038013001d 0x21e2007c09f000f 0x37c27440138066)) (q (w 0x2abc08d403381ae 0x15fc0038143000a 0x6fc464404b8042 0xa140d4880d0fe6) (w 0x210c03b83e11a92 0x50c00287110306 0xdc2bf800f000e 0x1bdc5b087330d12))) (q (q (w 0x12e010804b1b52 0x190430a898b10b9 0x11fc019858d065a 0x210a019c00505a6) (w 0x21e440680330072 0x11fc6a481c700ee 0x19c025800f000e 0x5b40d48c208067)) (q (w 0x1c00280210afe 0x3bc47040398066 0x168405582d28097 0xe4077804b11f6) (w 0x2c400780070066 0x77c6a28962800f 0x1c08081e506c6 0x2664204400f800a))))) (q (q (q (q (w 0xac13986070892 0x2dc408c803700a2 0x72c014800b07d2 0x16441c7821502ba) (w 0x34407f857f139a 0x1c00781e500f2 0xc943b14029800a 0xfd4201804b01fa)) (q (w 0x6ec03b82850b42 0x794014834708fe 0x2c40028007001e 0x3e67d88c4800f) (w 0x253c014c3a10019 0x1401b801901fe 0x12d2015c0790afe 0x15418180e30c76))) (q (q (w 0x1ffc1a480e90067 0xac03b875901fa 0x71406080370032 0x1403c857f07b2) (w 0xc0a00cc00701a2 0x154274864d01aa 0x2f741ed88508057 0x2d841cf87ff0e52)) (q (w 0xac01980f101d2 0xf640e2858f0b6a 0xdc06880790afe 0xae00280070182) (w 0xc0452f84e101c5 0x154015858d0ca6 0x1e42bf83d9038a 0xae0688005000e)))) (q (q (q (w 0x1e42bf864d0b1d 0xc0c69f8007000a 0x30402a802b019e 0x142bf83d9038a) (w 0x1e400c800701a2 0x36a46b8880c8057 0xe65d6858e8067 0x13dc07184a91342)) (q (w 0x12c69f80388097 0xc9417c80331086 0xdc02a81c70056 0x1e42bf83d9038a) (w 0x6400380d1000a 0x2f1464e87c88057 0x1a2438a880d11da 0x1e45b0885d0eb2))) (q (q (w 0xe8403b84fb0b26 0x16442cb869d16e2 0x73401b80190056 0x1c03c857f07b2) (w 0xdc0074019800a 0x15fc13885970742 0x1c13f884300f2 0x3e002801904e6)) (q (w 0x21743b8890f10e5 0x2dc427982851242 0x9c42c88599001e 0x1c03c857f0032) (w 0xdc014400f800a 0x140f383e10b2e 0x120200cc0790afe 0x1ac0b78c5d0c76)))))) (q (w 0x23ec6e388e101da 0x14003810914ba 0x2172014c18900aa 0x64007819b00c6) (w 0x7c09f000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6678442016945235763340),(1,220453289410566),(2,1884206),(3,2031662),(6,981902378725695558),(7,1080963977603604526),(8,34760565381062160053256230),(9,9150593986730954252320),(10,616566985978867830680634966183),(11,70730425570698803507068954),(14,8634112167667781263398),(15,7504788693720779667108464945152015),(16,235),(17,136903090692231),(18,93469629595694),(19,69823804979453883109933103),(20,68311946575509268940046369),(22,4746623653796788426163695622217760),(23,614090803558139193378997846158),(24,16711778390),(26,104580716990855910448029722),(27,219),(29,67707889642668919162667030),(31,12282405043),(32,3911173644627768205335),(33,1396215945881862182),(34,75264524655623515628224627),(35,14698537099),(36,113809922834465),(39,886437914542995161661605470246),(41,117659958247438),(42,12148170899),(47,136901547188390),(48,8523350638984000815243),(53,12685058205),(57,117661637206151),(61,8892366527523834789912),(66,74962256289203565623631904),(71,1035928528602734689),(75,8892384613398117736590),(77,113809051181102),(80,235847391854606),(81,113811064496174),(84,74962293200719308578742414),(86,103366039781530),(87,1342130966025822218),(88,114),(90,932325396812185646),(91,8523413695980551921847),(92,4464616525077580210232),(93,1441214006856851488),(97,119854485659731),(102,34760380886610822994444320),(109,10201260055),(112,950359589014364275),(114,34396654777858781517701506793514205212),(115,8855491124144945102947),(121,96725355219765863794286610),(128,227),(132,1121520016165290017),(138,1548467),(139,25993897478173524536410118),(141,117659958247450),(142,12684992669),(143,113811265773614),(148,3154378769),(149,117659959230615),(153,9187564043223495475315),(157,108203325485551235583762470),(164,810742502336348206),(166,118210788769938),(167,6936795525814429106327),(169,6936795525814429106322),(171,15571148966),(172,2878016373708214689802),(177,1085481319381712967),(178,11437499269896189689875),(179,91284894117780385517895718),(186,846777897297723539),(188,1085491215992234031),(189,274748167525040156),(193,157232310468622),(195,1013423726149107745),(197,67707889498576275437781052),(206,33853944681715447718035462),(207,72543814300120751296151649),(208,1035946124077326383),(211,118209849516179),(212,10537361542),(214,123708950945945),(215,136905372786857),(217,7464223873909382567510261274902572),(218,12684951709),(220,111234457600773039487164461),(222,222104838832168),(231,1062944630352519214),(235,100617327558790),(242,127005875298350),(243,127004801294382),(245,1761313),(246,1035920284480225327),(249,72542264440286759883112462),(250,1072109273029487190215083016224),(251,111834272426507672301527059),(256,9150639029324633497699),(257,109416420787237731149889578),(265,67707889642668919162855456),(268,8043708243432174264352),(270,1121524965176066081),(274,1441178272057876512),(295,103915459821614),(296,132504976212001),(299,1121528813870252205),(301,1085496168627544240),(308,132503030833198),(317,1121528813870309552),(318,2332742040212813377453618920423446),(319,1121523315238363278),(347,8486326530504804843567),(350,69823804979453883109654575),(366,157240296472590),(372,1085481322938507406),(373,1013424279260496014),(376,100065155407904),(379,136904768463029),(399,9187564044321865908271),(413,2029376059480614297610),(429,1044962122311065646),(451,15033139232),(456,12214255649),(470,8892389107651829088280),(472,1085462629361762350),(476,70730425516595134570651674),(488,75264524655623515695136815),(489,179771359182854),(490,1040449725315358862),(505,517972787999858726),(519,104584701487576381735493665),(524,15200626076826045120544),(526,1085491219147202705),(527,517963990765641781),(529,1040455770146414638),(530,61057026490673648194641966),(541,1504246261309063182),(550,75264524655623515695046702),(575,96768433111086),(580,704545),(584,58830449360938),(603,113259898921007),(605,8043748803868984664179),(622,188022327394326),(623,1540278906820018198),(625,16107044897),(626,9187523502031762809013),(668,544750442739634438176733528204),(672,123709890822301),(673,75264524642109966758838415),(688,108203104088588605979025455),(689,193520556802080),(703,15705333875),(708,891425031574052344718489354278),(718,113809185431598),(720,132503030603822),(725,8121024568),(726,15053083657681976754216),(729,463901001410535466),(731,15436669079),(761,62125561348110),(766,30239925518358),(772,119861130453107),(782,63779392602162),(788,50029926727699),(799,130872971697813208642543630),(802,58830448975883),(819,544997684231667760),(824,47834259308566),(828,218254266155014),(829,213308745809960),(832,224851335921670),(834,3449143),(836,3514655),(841,1121523314097201198),(842,544997681010171936),(852,3547423),(859,3186983),(862,3186987),(868,463901001343385614),(870,3547439),(881,3547447),(887,1288077325875019802),(891,3547457),(892,62128917127200),(894,43433863675930),(906,3514703),(916,3514711),(921,3514715),(929,3514721),(937,136904298430497),(938,3416427),(939,3758489632),(940,2147663886),(949,3357663246469174509575),(956,3449203),(962,74962293200719307437867208),(965,3449191),(984,517972787932479526),(1010,119857237147681),(1018,74962256185607575356956704),(1023,117659959230487),(1073,614091105900292572028834799814),(1091,1950085030084870158),(1099,130872972157180921396854798),(1111,1121523862913581171),(1112,3099395317540793450536),(1114,3481959),(1119,9150666051479267770566),(1121,116562125701262),(1126,11142297321521979711530),(1127,1441214006924009504),(1130,1116992773346951200),(1131,9187564043226314358990),(1136,15033565217),(1149,15033663521),(1154,3481903),(1156,11437526324480443850790),(1160,4026990624),(1162,463901001410535438),(1168,413),(1170,175925887434784),(1172,517973337956999210),(1182,1008926173768187931),(1194,32340684347767820887670790),(1197,1117021357562339383),(1202,136349642858551),(1205,13208332681418425950255),(1216,14832722120),(1217,1835041),(1220,9150670557827942711496),(1224,16711950540),(1226,1914056233065988110),(1239,1121528813870309583),(1246,1040449725517127830),(1257,1288079526508888075),(1267,13208413754460270772294),(1283,1441214007192444960),(1286,66524144861216),(1292,62127708954656),(1293,1040445322906222615),(1295,14943150779229098213398),(1302,75264524642109967228846280),(1313,416),(1314,1085491220020101280),(1315,16106528815),(1321,8855477611153751400601),(1325,16711868620),(1326,1121523315976560841),(1328,16711778457),(1342,1044962122311327951),(1347,13208413748962376736809),(1348,1288077325875019790),(1353,69823509831548701609443443),(1360,1013430876330262673),(1363,1040455772629557383),(1366,1040449725315375251),(1367,9150666051479267893455),(1374,1121528813870399686),(1384,213308745850927),(1385,222657211752454),(1396,123705595469969),(1404,1008924526245576761),(1409,12766200861180407021594),(1414,13824811023),(1424,1040455773166624934),(1429,164380478373928),(1430,72543814313632103021019278),(1437,127008760782983),(1440,8486511180284925698087),(1442,1121528813870399654),(1444,1053963823470960778),(1447,126458200121478),(1448,188022327492663),(1449,113259361722383),(1456,428),(1461,1085496168627437740),(1464,8523413693231168536710),(1469,123159933321309),(1484,9187577558973266985127),(1487,128657893703713),(1511,2147696662),(1521,1612345298024603689),(1531,136354877808745),(1534,554663029812921475432974958618),(1536,43433863675926),(1552,1277985),(1575,1396163716999208998),(1576,6125438744705404038538038238920710),(1577,8486322008206566809616),(1578,128657490829387),(1599,1121530463808970936),(1604,1396207697397170198),(1608,213858702778378),(1618,7504788693721075031186426613301288),(1620,222654258888719),(1624,1117024661197946937),(1632,62126433886240),(1633,936862535235256395),(1636,1010267275345448851108805279782),(1640,234214121812410383),(1649,1121528813870096557),(1653,8855473083357954695207),(1666,1540340481685938263),(1679,1117005969499996217),(1700,96768432914478),(1711,424),(1715,1360149213027319846),(1736,62126165450784),(1738,4026925088),(1741,6510313504),(1748,432),(1751,15201202598604196544537),(1755,420),(1760,26391433445390),(1762,1504245711217672239),(1763,15033630753),(1765,136904298438801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x665498a53024d 0x54c0e280b5049d 0x1400781010846 0x1ffc01d88428057) (w 0x1841ce8a611322 0x2c08f809b0566 0x108c00c802b0386 0x3c00280070202)) (q (w 0x3844de402b806e 0x71408e80ad029e 0x2032019c3bd0d26 0x2cb201ccda903ea) (w 0x9540b98b4905e2 0x2b415a80a30072 0x842bf8423036a 0x71c2fe40399086))) (q (q (w 0x1ffc0b9825508fe 0xe40d6880d0a82 0x6d405682b501a6 0x15fc2118a5d038a) (w 0x1400380330042 0xac0048037001e 0x13cc5bd83868067 0xdc40f94039800e)) (q (w 0x352403b80528097 0xe40168842809b 0x2401b80330042 0x366c0c540098056) (w 0x1c27984fb16f6 0x1dc2ce804a805b 0x140400683a11186 0x210c30480e30256)))) (q (q (q (w 0xdc403582fd005a 0xac0048055015a 0x2601b800f000e 0x6da006c1b502a5) (w 0x5ac0b98429039e 0x13ec52d84f300de 0x10a015c11d000e 0x2dc40e38da90dc6)) (q (w 0xad4069802b1086 0x340e2811d015a 0x14010857f0846 0x5a006c009001e) (w 0x2dec2b18017927a 0x845b08743001a 0x1c27980370012 0x2b4129804c801b))) (q (q (w 0x15fc211800d038a 0xae00780050042 0xac016c2b50085 0x1b8c4218b71038e) (w 0x842bf8da9001a 0xaca006c009000a 0x16344c0847f084a 0x49c032814d02e6)) (q (w 0x16d400584fb14b6 0xae00280070ca6 0x210c5b881c70085 0xbbc6d486e30056) (w 0xad402a82f305ea 0x704002806b015a 0x3c00681010386 0x67c57c400d8012))))) (q (q (q (q (w 0x210a015c4fb09e6 0x352403b802b1512 0xdc46ca8925050a 0x1bdc5b08689101a) (w 0x366c00b402b9b52 0x1ffc644401796f6 0x5c279850716e2 0x1b8c01580ad056a)) (q (w 0x84080880d1b52 0x1c01b8009001a 0x62004c00f000a 0x15fc01b811b155a) (w 0x240a180050042 0x1ccc5bd8b02801b 0x210c0a184f316c2 0x20345b086890dde))) (q (q (w 0xdc0d480210286 0x260038009001a 0x79c01281011675 0x28c2ce8148801b) (w 0x5c08488e0802f 0xb40564017800e 0x1b8c0e381b50033 0x2dc461084891b52)) (q (w 0x842bf8423002e 0x3c006800903d6 0xd43f24025800a 0x2d8439981a91066) (w 0x50c01b8021002e 0x340048489004a 0x200bc005001e 0x2c6e388e100ba)))) (q (q (q (w 0x62401481090092 0x1ac00c4001800e 0x45b881c70912 0x3084002857f03d6) (w 0x2400b8da90dc6 0x84002800f001a 0x6a43a988fa8003 0x3c00680090002)) (q (w 0x60588005000e 0xf7c2a1827b1459 0x71412b82690762 0x2c42bf844d035e) (w 0x31fa004c0050042 0x2142006c2f505de 0x5423c884317fa 0x8641dc400f935e))) (q (q (w 0x11442888e116f6 0x2b40a181a9001e 0xbdc5b585a1001a 0xe840f380090386) (w 0xdc55e8157089a 0x2c42d780210afe 0x600280070002 0x842bf865106b5)) (q (w 0x1c0f2805f0162 0x1582000c001000a 0x2034433886d17ee 0x33ac6588c4e800b) (w 0x21434a87f4800f 0x60a004c879101a 0x2006c7590082 0x8400240098012)))))) (q (q (q (q (q (w 0x242448391000e 0x357c6db88b50d0a 0x2cac0b340058002 0x1af405740078486) (w 0x85c05f81528013 0x219c0e888cd18a2 0x221c1b88327010e 0xa346608d910176)) (q (w 0x241449086f11b52 0xc2a007c80d1abe 0x21ca00ac2b9064e 0x1fa2007c001001e) (w 0x7446298b411b96 0x8745cf40178002 0xca4160808712aa 0x546b3831104da))) (q (q (w 0x63c0cb8017189e 0x4089828d0336 0x357c48283910912 0x138c0108db70d0a) (w 0x2552002c005001e 0x340fb810f0512 0x2d843448759122a 0x36dc34280150ef2)) (q (w 0x1b4c079861a801f 0x255400181170c62 0x74c209819c8007 0x241413789290922) (w 0x1a2400640179abe 0x3244187400d96c2 0x347c00a8a0d15a2 0x2040468db70d0a)))) (q (q (q (w 0x86c19d827c8033 0x1ec454380110442 0x357c45a886d0ae2 0x36dc34281d11212) (w 0x8843408cc88023 0x1b240fb810f03fa 0x36dc3bc8759122a 0x357c45a81d10b0a)) (q (w 0x2341748830804b 0x943df83a100ee 0x804435812912d6 0x357c45a85f70022) (w 0xa600088670023 0x2032015c25b0159 0xb600280210052 0xc44019c1130061))) (q (q (w 0x46db868503a2 0xebc0ff8c4e806b 0x25ac2c28589079e 0x11f43e0403983a2) (w 0xc633880308083 0x10e03b80410895 0x3600685710049 0x185c3dc81630061)) (q (w 0x1d7c38580390ae2 0xd41608ca90d02 0x17dc027839d0066 0x1a146af88b50c86) (w 0x21c03b81d11b6e 0x403e8081011a 0x340468833004b 0xc600086430bee))))) (q (q (q (q (w 0x14016802110ce 0x7f434085ac805b 0xfcc136801b079e 0xb4406401b8f62) (w 0xce1c58914805b 0x66c0c7819300f5 0xcb45f18588806b 0x942fb895b0ae2)) (q (w 0x234654875f04a2 0xc3c18882c10066 0x12241c8811303a2 0x36dc3428d5f116a) (w 0x1401080350002 0x2433d4005805a 0xca40038d668013 0x1e1468cc1119e))) (q (q (w 0x9f2012c3cf02b1 0x8842cf8a1902b2 0x357c45a8561079e 0x22016c1d10f62) (w 0x3c121802d0102 0x330446783291ace 0x357c48289210de2 0xb7c439800983a2)) (q (w 0x330c248400f90ce 0x199c13383a1089e 0x357c45a813b13ce 0x3c406402d80ee) (w 0x3e00280010042 0x592019c9951abd 0x89405740358216 0x1c2c3b080390ae2)))) (q (q (q (w 0x23433c86810d7e 0x7442fb8035010e 0x16cc48a803d0c86 0x357c45a89210de2) (w 0x44338db70d0a 0xe600780210052 0xb7c01a8cd10019 0x7446db86850bee)) (q (w 0x1401486430072 0x44338021001e 0xe2c627400d901a 0xca44aa886c801f) (w 0xb7c6278035010e 0x142448db70d0a 0x219c48a85b303a2 0x4010800d0722))) (q (q (w 0xe440078488800b 0x7440028db70d0a 0x4006839110ce 0x25ac0128584800b) (w 0x7446af88b501ce 0x219c0188010801b 0x22007c0010042 0x744007800d002a)) (q (w 0x2f3c0c1808110ce 0x1a2400281430dfa 0x846db868516c2 0x2aba002c80d0002) (w 0x6e40de400984fe 0x1bbc50d400d8ebe 0x3e6d486a9179e 0x20c400c82651419))))))) (q (q (q (q (q (q (w 0x9941874011811a 0x2459d82bc802b 0xc1c65240098002 0x1b343bc8243000e) (w 0xcc19483270de2 0x24846d48cc11b6e 0x1e1468a0d0eae 0x34654849d16a1)) (q (w 0xca419387290ee2 0x36446608b611242 0x1b8c00a400d8d2a 0x564b28da911aa) (w 0x2c3400085f310e5 0xf4c1d940198002 0x371421d89d3079a 0xdc012cc5510a2))) (q (q (w 0x454487150b02 0x1a243ac810f0216 0x2554137402996c2 0x4401488328063) (w 0x15fc002801907a2 0x1a008c0210002 0x171c00088730b02 0x6e4193817a800f)) (q (w 0x1a5405d8a071b22 0x24843b88da90dee 0x21440a58a1f0ebe 0x1dc007817d0cb6) (w 0x2d843448581000e 0x2a22003c00110e6 0x21cc5b08689001a 0x1c2bf80091086)))) (q (q (q (w 0x52003c5810002 0x44000827f07aa 0x42004c077000a 0xeb2003c005000e) (w 0x4140898843077a 0x1400880070eb2 0x210c06184de801b 0x10c32d80090742)) (q (w 0x2d84007872902fa 0x1dc0028011000e 0x26000800d00fa 0x43e0841d0029) (w 0x29f41038026801b 0x84c421400f9642 0x1d6403e8037001a 0x210c089800707a2))) (q (q (w 0x44004857f001e 0x164068001000a 0x1e1a181e100bd 0x2346d4863f1801) (w 0x14419828d0013 0x225a006c8730002 0x1b2a007c6a905ba 0x2b413681430142)) (q (w 0xa14153824d16a6 0x22bc671831304f6 0x235c0e384e5038a 0x16bc5a28007157a) (w 0x3400280210afe 0x98400d40078002 0x3142b88645002e 0x21b4008cda90d9a))))) (q (q (q (q (w 0x1bf46008643050e 0x17dc433808d0012 0x76401840158042 0x661448ad10d6e) (w 0x400380151065 0x92003c00d000a 0x23462a88510ed6 0x1a242c08037002b)) (q (w 0x1bf40628b610e2a 0x8426a80011802 0x44419980188037 0x21e443688430172) (w 0x2346d486cd10ba 0x1bf406280090036 0x17dc18280211802 0x140068581000e))) (q (q (w 0x6c425b40198002 0x16043e08179002a 0x3145b087150d12 0x241458c010dfa) (w 0x400c8021006e 0x1872004c005001a 0x20ca00ac0c70192 0xa1c00840098012)) (q (w 0x30044358865110e 0x666d4808d0dfa 0x1ec400e83ab0005 0xa24322801704c2) (w 0x21b44438571050e 0x1bf4062801910ce 0x17dc182808d1802 0x36dc3bc8da90dee)))) (q (q (q (w 0x1401088330002 0xe0038009001a 0x1e42b80cd1095 0xa34430801110d1) (w 0x1d640c1800f050e 0x2d843448da90c86 0x51400a8bce8013 0x7c41218c5102f6)) (q (w 0x2e640f68d670c5a 0xc94173805f038e 0x1b346c88cc1051a 0x291c007400d9b52) (w 0x18a200ac0011b52 0x11c00f8851021a 0x5d40d9800b0b92 0x71c6b382170436))) (q (q (w 0xc94173837100be 0x291c4218d911982 0x190c182887310da 0x1de449087710046) (w 0x9fc6d486cd1b6e 0x1604000801500ee 0x4cc189802a802b 0x9bc0a18285042e)) (q (w 0x16bc3668183001e 0x5e2bf8b45038e 0x1dc03e8041012d 0x400a85af002e) (w 0x2d843448da90042 0x21ca00ac0050006 0x8c0048087001a 0x4443340098002)))))) (q (q (q (q (q (w 0x60c007828710da 0x1a2432180010eb2 0x362fb8da916c2 0x183c2c385e10405) (w 0x1d5c142826504c6 0xe841f3805f064a 0x112c2248599063e 0x1dc03e8041012e)) (q (w 0x1d5400a8009001a 0x46db8a430f16 0x8400280030046 0xdec29788b08013) (w 0xcdc37c84190ac6 0x2484427884501ca 0x361738b610e86 0x6f4199841f1221))) (q (q (w 0xa1c144811115a6 0x3704438883d1096 0x1d640c180370be6 0x3e0008b610d12) (w 0x75c18e80fd0075 0x33040068d908023 0x341445f400d851a 0x1ca43e080610736)) (q (w 0x44006807716c2 0x10c40038d91064a 0xdc03e884300ee 0x2abc2c08aa7001e) (w 0x1372003c0010afe 0x11ec17581b101b6 0x1c01783a10f82 0x210c5b0872900ee)))) (q (q (q (w 0x15fc557800f00fa 0x1400180210002 0x15c401640078012 0xa34433887910da) (w 0x21cc01080010be6 0x1e0018009000e 0x69c3ed81211525 0x21e42d583250672)) (q (w 0x15fc05b8a7d0b32 0x4c421400d8042 0x36bc20e87da801f 0x4a400784790f82) (w 0x2484006803710f2 0x1c00480050002 0x23c42e400d8006 0x3e429c401190f2))) (q (q (w 0x2c01f81150126 0x16dc27a8143056e 0x10a42168183148a 0x218c4c48077073a) (w 0x11e405484f10f0a 0x68401b84bb0022 0x2d8434480070002 0x140018009001a)) (q (w 0x2d3c431400b8042 0x1cc01b800f08f2 0x1c00680210016 0xe0048003000a) (w 0x2ba43e040059842 0x140cb8489096e 0x600180011306 0x2a82003c9830005))))) (w 0x1ca40c4840f0a4e 0x61c2448b610e66 0x4003800510a2 0x5880370006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z997 82),Z1892,(R Z2883 u55 55)⟩,⟨(R u15 Z314 15),(R (R Z1180 u95 95) u119 119),Z2052,Z3327⟩,⟨Z516,(R u82 Z1334 82),(R u108 Z2265 108),Z3637⟩,⟨(R (R u15 Z747 15) u31 31),Z1534,Z2594,Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4064 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,(R u98 Z1938 98),(R u125 Z2943 125)⟩,⟨(R Z348 u79 79),Z1214,(R Z2086 u33 33),Z3462⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),(R u125 Z2310 125),Z3716⟩,⟨(R u32 Z791 32),Z1746,Z2655,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4122,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z1991,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u1 Z411 1),Z1251,(R u34 Z2125 34),Z3524⟩,⟨Z612,Z1428,Z2368,Z3760⟩,⟨(R u82 Z907 82),Z1791,(R Z2696 u114 114),(R (R Z3917 u62 62) u126 126)⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1130,Z2025,(R (R u125 Z3175 125) u126 126)⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u108 Z2198 108),Z3578⟩,⟨Z653,(R (R Z1471 u31 31) u61 61),(R Z2456 u44 44),Z3800⟩,⟨Z952,(R u98 Z1837 98),Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u15 Z318 15),(R u32 Z1187 32),Z2056,Z3337⟩,⟨Z522,Z1344,(R u108 Z2269 108),Z3644⟩,⟨Z777,(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1048 u17 17),(R u98 Z1948 98),Z2958⟩,⟨Z385,Z1227,Z2094,Z3467⟩,⟨(R Z560 u79 79),(R u32 Z1399 32),Z2330,Z3722⟩,⟨(R u32 Z797 32),Z1764,(R Z2670 u50 50),Z3900⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R (R Z2008 u111 111) u119 119),(R (R Z3094 u44 44) u59 59)⟩,⟨(R u1 Z421 1),(R Z1260 u17 17),(R u108 (R u98 Z2145 98) 108),Z3540⟩,⟨(R u15 Z621 15),Z1440,(R Z2379 u126 126),Z3765⟩,⟨Z922,(R Z1795 u97 97),Z2707,Z3928⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),Z2033,(R u63 Z3270 63)⟩,⟨Z488,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z671,(R u125 Z1491 125),(R u108 Z2472 108),Z3810⟩,⟨Z963,Z1854,(R (R Z2779 u50 50) u62 62),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128)⟩,⟨Z329,(R u32 Z1196 32),Z2065,Z3412⟩,⟨(R u15 Z530 15),(R (R Z1367 u31 31) u59 59),(R u108 Z2275 108),Z3683⟩,⟨(R u15 Z781 15),(R u32 (R Z1629 u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z175,Z4112,Z175,Z175⟩,Z1057,Z1958,Z2969⟩,⟨Z398,(R Z1233 u96 96),Z2106,Z3493⟩,⟨(R Z588 u44 44),(R u32 Z1406 32),Z2344,Z3737⟩,⟨Z821,(R Z1769 u33 33),Z2679,Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4132 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z2013,(R u108 Z3117 108)⟩,⟨(R u65 Z437 65),Z1267,(R u108 (R u98 Z2158 98) 108),Z3553⟩,⟨(R u15 Z631 15),(R Z1446 u96 96),(R u63 (R u15 Z2392 15) 63),Z3786⟩,⟨Z935,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2041,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z495,(R u82 Z1319 82),(R u108 Z2254 108),Z3614⟩,⟨Z721,Z1500,Z2499,Z3826⟩,⟨Z970,Z1868,(R (R Z2801 u114 114) u126 126),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61)⟩,⟨Z336,(R u32 Z1202 32),Z2076,Z3437⟩,⟨Z541,(R Z1388 u95 95),(R Z2297 u61 61),Z3691⟩,⟨(R u15 Z786 15),(R u98 Z1735 98),Z2647,Z3881⟩⟩,⟨⟨⟨Z194,Z4118,Z194,Z194⟩,(R Z1071 u81 81),(R Z1979 u55 55),Z2995⟩,⟨Z402,Z1239,(R Z2114 u97 97),Z3500⟩,⟨(R u108 Z600 108),(R u32 Z1413 32),Z2357,Z3745⟩,⟨(R u18 Z890 18),Z1779,Z2690,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4138,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2018,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z446 65),Z1277,(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨Z643,Z1455,(R u63 Z2399 63),Z3792⟩,⟨(R Z941 u17 17),(R u108 (R u98 Z1827 98) 108),(R u125 Z2744 125),Z3938⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z4167 u62 62) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1176 u95 95),Z2045,Z3321⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),(R u108 Z2258 108),Z3620⟩,⟨(R u15 Z726 15),(R u32 Z1512 32),Z2525,Z3837⟩,⟨(R u18 Z981 18),Z1880,Z2871,(R (R Z4033 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4041,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z998 82),Z1893,(R Z2884 u55 55)⟩,⟨(R u15 Z315 15),(R (R Z1181 u95 95) u119 119),Z2053,Z3328⟩,⟨(R u15 Z517 15),Z1337,(R u108 Z2266 108),Z3639⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z1548 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1043,(R u98 Z1942 98),(R u125 Z2945 125)⟩,⟨Z353,Z1215,(R Z2088 u33 33),Z3463⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),(R u125 Z2322 125),Z3718⟩,⟨(R u32 Z793 32),Z1751,Z2656,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4123 u62 62) u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z1997,Z3071⟩,⟨(R u1 Z414 1),Z1254,(R u34 Z2134 34),Z3536⟩,⟨Z618,Z1429,Z2370,Z3762⟩,⟨(R u82 Z910 82),Z1792,(R Z2697 u114 114),Z3918⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,Z1132,Z2028,(R u63 Z3235 63)⟩,⟨Z455,(R u18 Z1293 18),(R u108 Z2200 108),Z3579⟩,⟨Z663,(R (R Z1473 u31 31) u61 61),(R Z2458 u44 44),Z3801⟩,⟨Z960,(R u108 (R u98 Z1839 98) 108),Z2756,Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4048,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1008 82),(R Z1904 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨Z319,(R u32 Z1190 32),Z2057,Z3339⟩,⟨(R u15 Z524 15),(R (R Z1363 u31 31) u59 59),(R u108 Z2270 108),Z3651⟩,⟨(R u15 Z778 15),(R u32 Z1623 32),Z2624,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1949 98),(R Z2962 u123 123)⟩,⟨Z387,(R Z1229 u96 96),Z2100,Z3488⟩,⟨(R Z561 u79 79),(R u32 Z1400 32),Z2331,Z3724⟩,⟨Z814,Z1765,(R Z2671 u50 50),Z3901⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u44 44) u59 59)⟩,⟨(R u1 Z423 1),Z1262,(R u98 Z2148 98),Z3542⟩,⟨(R u15 Z622 15),(R Z1441 u96 96),(R u63 Z2385 63),Z3773⟩,⟨Z924,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),Z2034,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z489,(R u18 Z1305 18),(R u108 Z2250 108),Z3596⟩,⟨Z718,(R u125 Z1492 125),(R u108 Z2479 108),Z3813⟩,⟨(R Z964 u81 81),Z1860,Z2782,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u34 Z1911 34),Z2912⟩,⟨Z330,(R u32 Z1197 32),Z2067,Z3417⟩,⟨(R u15 Z531 15),Z1369,Z2276,Z3684⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 (R Z1630 u31 31) 32),(R Z2643 u119 119),Z3868⟩⟩,⟨⟨⟨Z184,(R (R Z4113 u62 62) u126 126),Z184,Z184⟩,Z1063,Z1962,(R (R Z2990 u50 50) u62 62)⟩,⟨Z399,(R Z1234 u96 96),Z2109,Z3495⟩,⟨(R Z590 u44 44),(R u32 Z1407 32),(R Z2354 u62 62),Z3739⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1770 u33 33),Z2680,Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4135,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z2014,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1271,(R u98 Z2161 98),Z3559⟩,⟨(R u15 Z632 15),Z1447,(R u63 Z2394 63),Z3787⟩,⟨Z936,(R u34 Z1812 34),(R u125 Z2734 125),Z3935⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4164 u62 62) u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1158,Z2042,Z3317⟩,⟨Z497,(R u82 Z1322 82),(R u108 Z2255 108),Z3616⟩,⟨Z722,(R u32 Z1501 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u18 Z971 18),(R Z1874 u33 33),(R (R Z2804 u114 114) u126 126),(R (R Z3960 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61)⟩,⟨Z342,Z1205,Z2077,Z3439⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3696⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1736 98),Z2652,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u81 81),(R Z1982 u55 55),Z3007⟩,⟨Z403,Z1245,(R Z2115 u97 97),Z3505⟩,⟨(R u108 Z604 108),Z1418,Z2359,Z3749⟩,⟨(R u18 Z891 18),Z1780,Z2691,Z3914⟩⟩,⟨⟨⟨Z244,Z4139,Z244,Z244⟩,(R u82 Z1120 82),Z2019,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),(R (R Z2193 u44 44) u59 59),Z3574⟩,⟨Z650,Z1464,(R u63 (R u15 Z2401 15) 63),Z3793⟩,⟨Z948,(R u98 Z1828 98),Z2745,(R (R Z3939 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1177 u95 95) u119 119),Z2046,Z3323⟩,⟨(R Z511 u66 66),(R u82 Z1329 82),(R u108 Z2259 108),Z3632⟩,⟨(R u15 Z729 15),(R u32 Z1514 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3842⟩,⟨(R u18 Z982 18),Z1881,Z2872,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z999 82),Z1894,Z2898⟩,⟨Z316,Z1182,Z2054,Z3333⟩,⟨(R u15 Z518 15),Z1341,(R u108 Z2267 108),Z3641⟩,⟨(R (R u15 Z749 15) u31 31),(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1044 u17 17),(R u98 Z1943 98),(R u125 Z2956 125)⟩,⟨Z360,Z1218,Z2091,Z3464⟩,⟨Z558,Z1394,(R Z2324 u111 111),Z3719⟩,⟨Z795,Z1754,Z2664,Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4124,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R (R Z3092 u44 44) u59 59)⟩,⟨(R u1 Z417 1),(R Z1256 u17 17),(R u34 Z2135 34),Z3538⟩,⟨(R u15 Z619 15),Z1430,(R Z2376 u126 126),Z3763⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1793 u97 97),(R Z2699 u114 114),Z3923⟩⟩,⟨⟨⟨Z282,Z4156,Z282,Z282⟩,Z1135,Z2029,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),(R u108 Z2205 108),Z3582⟩,⟨Z664,(R u125 Z1480 125),Z2459,Z3803⟩,⟨Z961,(R u108 (R u98 Z1840 98) 108),Z2757,Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4049 u62 62) u126 126),Z88,Z88⟩,(R u82 Z1009 82),Z1905,(R Z2908 u119 119)⟩,⟨(R u15 Z320 15),(R u32 Z1191 32),Z2063,Z3341⟩,⟨(R u15 Z525 15),(R (R Z1364 u31 31) u59 59),(R u108 Z2271 108),Z3668⟩,⟨(R u15 Z779 15),(R u32 (R Z1627 u31 31) 32),Z2630,Z3863⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,Z1052,(R u98 Z1950 98),Z2965⟩,⟨Z393,(R Z1230 u96 96),Z2102,Z3489⟩,⟨(R Z563 u79 79),(R u32 Z1401 32),Z2333,Z3733⟩,⟨Z816,Z1766,(R Z2673 u50 50),Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4130,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R u108 Z3111 108)⟩,⟨(R u1 Z424 1),Z1264,(R u108 (R u98 Z2154 98) 108),Z3543⟩,⟨Z628,(R Z1443 u96 96),(R u63 Z2388 63),Z3774⟩,⟨Z926,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨Z289,(R (R Z4161 u62 62) u126 126),Z289,Z289⟩,(R (R Z1154 u31 31) u55 55),Z2039,(R u63 Z3272 63)⟩,⟨Z491,(R u18 Z1306 18),(R u108 Z2252 108),Z3602⟩,⟨Z719,(R u125 Z1493 125),(R (R Z2485 u111 111) u128 128),Z3817⟩,⟨(R Z966 u81 81),Z1866,Z2783,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u34 Z1916 34),Z2922⟩,⟨Z332,(R u32 Z1199 32),Z2070,Z3424⟩,⟨Z532,Z1370,Z2283,Z3686⟩,⟨(R u15 Z784 15),(R u32 (R Z1631 u31 31) 32),(R (R Z2645 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,Z1064,Z1965,(R (R Z2991 u50 50) u62 62)⟩,⟨Z400,Z1235,(R Z2111 u97 97),Z3496⟩,⟨(R u108 Z595 108),(R u32 Z1411 32),(R Z2355 u62 62),Z3741⟩,⟨(R (R Z826 u79 79) u96 96),Z1777,Z2681,Z3909⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4136,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z2016,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u65 Z441 65),Z1273,Z2170,Z3560⟩,⟨(R u15 Z633 15),Z1452,(R u63 Z2396 63),Z3789⟩,⟨(R Z938 u17 17),(R u34 Z1815 34),(R u125 Z2735 125),Z3936⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4165,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1161,Z2043,Z3318⟩,⟨Z498,(R u82 Z1323 82),(R u108 Z2256 108),Z3618⟩,⟨Z723,(R u32 Z1502 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3830⟩,⟨(R u18 Z972 18),(R Z1875 u33 33),(R (R Z2805 u114 114) u126 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61)⟩,⟨Z345,Z1211,Z2080,Z3445⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3703⟩,⟨(R u32 Z789 32),(R u98 Z1739 98),Z2653,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u81 81),(R Z1983 u55 55),(R (R Z3012 u114 114) u126 126)⟩,⟨Z404,Z1247,Z2117,Z3517⟩,⟨Z605,Z1423,Z2362,Z3756⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1789,Z2693,Z3915⟩⟩,⟨⟨⟨Z275,(R (R Z4140 u62 62) u126 126),Z275,Z275⟩,Z1126,Z2020,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R (R Z2195 u44 44) u59 59),Z3575⟩,⟨Z651,(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3794⟩,⟨Z950,(R u98 Z1829 98),(R u125 Z2746 125),Z3944⟩⟩,⟨⟨(R u15 Z308 15),(R Z1178 u119 119),Z2047,Z3324⟩,⟨Z512,(R u82 Z1331 82),(R u108 Z2261 108),Z3633⟩,⟨(R u15 Z735 15),(R Z1525 u62 62),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3845⟩,⟨(R u18 Z983 18),Z1882,Z2878,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1000 82),(R Z1901 u97 97),Z2904⟩,⟨(R u15 Z317 15),(R u32 Z1184 32),Z2055,Z3335⟩,⟨(R u15 Z519 15),Z1343,(R u108 Z2268 108),Z3642⟩,⟨(R (R u15 Z750 15) u31 31),(R u32 Z1618 32),(R (R Z2619 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1046 u17 17),(R u98 Z1944 98),(R u125 Z2957 125)⟩,⟨Z363,Z1224,Z2093,Z3465⟩,⟨(R Z559 u79 79),(R u32 Z1395 32),Z2329,Z3721⟩,⟨(R u32 Z796 32),Z1763,Z2665,Z3896⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),(R Z2006 u111 111),(R Z3093 u59 59)⟩,⟨(R u1 Z420 1),(R Z1259 u17 17),(R u34 Z2137 34),Z3539⟩,⟨(R u15 Z620 15),Z1436,(R Z2378 u126 126),Z3764⟩,⟨Z917,(R Z1794 u97 97),Z2700,Z3924⟩⟩,⟨⟨⟨Z283,(R (R Z4157 u62 62) u126 126),Z283,Z283⟩,Z1141,Z2031,(R u63 Z3269 63)⟩,⟨Z486,(R u18 Z1299 18),Z2211,Z3591⟩,⟨(R Z670 u79 79),(R u125 Z1482 125),(R Z2460 u44 44),Z3806⟩,⟨Z962,Z1852,(R (R Z2778 u50 50) u62 62),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4053,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128)⟩,⟨Z323,Z1192,Z2064,Z3385⟩,⟨(R u15 Z529 15),(R (R Z1366 u31 31) u59 59),(R u108 Z2273 108),Z3670⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 (R Z1628 u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨Z172,Z4111,Z172,Z172⟩,Z1053,Z1955,Z2968⟩,⟨Z395,(R Z1232 u96 96),Z2103,Z3491⟩,⟨Z565,Z1404,Z2342,Z3735⟩,⟨Z818,(R Z1768 u33 33),Z2678,Z3906⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2011,(R u108 Z3113 108)⟩,⟨(R u65 Z434 65),Z1265,(R u108 (R u98 Z2157 98) 108),Z3546⟩,⟨(R u15 Z630 15),(R Z1445 u96 96),(R u63 Z2390 63),Z3784⟩,⟨Z934,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨Z293,Z4162,Z293,Z293⟩,(R (R Z1155 u31 31) u55 55),Z2040,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z492,(R u82 Z1316 82),(R u108 Z2253 108),Z3613⟩,⟨Z720,(R Z1494 u95 95),Z2488,Z3823⟩,⟨(R Z967 u81 81),Z1867,Z2795,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1917 34),Z2932⟩,⟨Z333,(R u32 Z1200 32),Z2074,Z3432⟩,⟨Z536,Z1381,Z2285,Z3688⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2646 u119 119) u123 123),Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4115,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,Z1971,Z2994⟩,⟨Z401,Z1236,(R Z2112 u97 97),Z3498⟩,⟨(R u108 Z598 108),(R u32 Z1412 32),Z2356,Z3742⟩,⟨(R (R Z828 u79 79) u96 96),Z1778,Z2682,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4137,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z2017,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z443 65),Z1274,Z2185,Z3561⟩,⟨(R u15 Z634 15),Z1453,(R u63 (R u15 Z2398 15) 63),Z3791⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),Z2736,Z3937⟩⟩,⟨⟨⟨Z300,(R (R Z4166 u62 62) u126 126),Z300,Z300⟩,Z1167,Z2044,Z3319⟩,⟨(R Z507 u66 66),(R u82 Z1325 82),(R u108 Z2257 108),Z3619⟩,⟨(R u15 Z725 15),(R u32 Z1503 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3835⟩,⟨(R u18 Z974 18),(R Z1877 u33 33),Z2859,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z347 u79 79),Z1212,Z2083,Z3460⟩,⟨Z547,(R Z1391 u123 123),(R Z2302 u61 61),Z3706⟩,⟨Z790,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4121,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R Z1984 u55 55),(R (R Z3016 u114 114) u126 126)⟩,⟨Z406,Z1248,(R u34 Z2122 34),Z3521⟩,⟨(R u108 Z610 108),Z1424,Z2364,Z3758⟩,⟨(R u82 Z906 82),Z1790,(R Z2694 u114 114),Z3916⟩⟩,⟨⟨⟨Z276,Z4153,Z276,Z276⟩,Z1129,Z2021,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z450 65),Z1288,(R Z2196 u59 59),Z3577⟩,⟨Z652,(R (R Z1470 u31 31) u61 61),Z2435,Z3799⟩,⟨Z951,(R u108 (R u98 Z1836 98) 108),(R Z2749 u119 119),Z3945⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1179 u95 95) u119 119),Z2051,Z3325⟩,⟨(R u15 Z513 15),(R u82 Z1332 82),(R u108 Z2262 108),Z3635⟩,⟨(R (R u15 Z745 15) u31 31),Z1532,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3847⟩,⟨(R u18 Z985 18),Z1887,(R Z2881 u55 55),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
