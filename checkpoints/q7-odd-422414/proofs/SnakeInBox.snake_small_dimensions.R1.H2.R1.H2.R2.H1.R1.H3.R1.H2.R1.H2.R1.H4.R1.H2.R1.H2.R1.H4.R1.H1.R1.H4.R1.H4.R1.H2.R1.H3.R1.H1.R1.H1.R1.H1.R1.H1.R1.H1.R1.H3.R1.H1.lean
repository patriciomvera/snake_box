import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (lf 53328528777233) (lf 13893181639) (lf 1892455)) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 3959791659) (lf 12322785372643846045710) (lf 13577380161132188794928)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 5973385299) (lf 1121530463204868280)) (node (lf 50029859659787) (lf 101717107974297) (lf 990912328639266970) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (lf 1008894837687255184) (lf 14027399367) (lf 127008761233574)) (node (node (lf 25840603750407) (lf 113259361976336) (lf 25840603750407) (lf 25840603750407)) (lf 4094009387) (lf 53331750412361) (lf 1666395641519816754)) (node (node (lf 46731190542357) (lf 1687630) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 9003002018649834406036) (lf 14020102025498287898684)) (node (lf 120407194820755) (lf 32439015923739) (lf 123709890977997) (lf 3408175))) (node (node (node (lf 900803498022609030) (lf 3539307) (lf 900803498022609030) (lf 900803498022609030)) (lf 100617059377319) (lf 50033081278475) (lf 136905372803241)) (node (node (lf 113811198697611) (lf 131951596797976) (lf 113811198697611) (lf 113811198697611)) (lf 1433647) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 30238247673863) (lf 126458467762266) (lf 30238247673863) (lf 30238247673863)) (lf 12416622771) (lf 16711885013) (lf 8658034801)) (node (lf 121506572230805) (lf 68723570860085) (lf 9298167940976811344028) (lf 3277113))) (node (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 7315529805) (lf 8389501005)) (node (node (lf 97316511015053) (lf 102265185058846) (lf 97316511015053) (lf 97316511015053)) (lf 96218677297294) (lf 63228026200147) (lf 66528306077753)) (node (node (lf 119309428007049) (lf 138554572243056) (lf 119309428007049) (lf 119309428007049)) (lf 11437260579116744491030) (lf 1794139) (lf 3547567)) (node (lf 86441664369572064459407374) (lf 4228341815) (lf 106390194929471084095471648) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 15503843527) (lf 1612345848116297798)) (node (node (lf 918828892453732493) (lf 3408255) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959775243) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 1080961228892078224) (lf 7852466261) (lf 1990875)) (node (lf 85231410240267290920763402) (lf 136901614297241) (lf 68725987057755) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 14564335817) (lf 62129454243881)) (node (node (lf 81605370723237347941498886) (lf 131951059927056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 53331750412305) (lf 134706483716307)) (node (node (lf 99516339626131) (lf 1966192) (lf 99516339626131) (lf 99516339626131)) (lf 133602810945683) (lf 1769682) (lf 16980484317)) (node (lf 120409073868947) (lf 11584834533905444192282) (lf 121510733455517) (lf 3522863))) (node (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (lf 100617059360903) (lf 113813212455051) (lf 1117020816129196200)) (node (node (lf 113811198828687) (lf 100066027552796) (lf 113811198828687) (lf 113811198828687)) (lf 11142112670088899674150) (lf 132506252353741) (lf 139104933028083)) (node (node (lf 1253401) (lf 138553095848026) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 15101272217) (lf 3187075)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 6510338127) (lf 3506491))) (node (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 97317584773263) (lf 123155906297886) (lf 97317584773263) (lf 97317584773263)) (lf 62125695688745) (lf 1522279351851835410) (lf 13872528070710125068344)) (node (lf 972878684850651272) (lf 12349530290) (lf 50033349713947) (lf 3375377)) (node (lf 87971601793166) (lf 4228309023) (lf 123709890896033) (lf 3408207)))) (node (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (lf 88521223381137) (lf 1035941177416278150) (lf 128108608643271)) (node (node (lf 25839664226311) (lf 3539327) (lf 25839664226311) (lf 25839664226311)) (lf 102815948431499) (lf 114363102478534) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 1523770) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 16443416787) (lf 2072701)) (node (lf 87421711769739) (lf 1116994424628740264) (lf 53332555767837) (lf 3326245))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 14564270217) (lf 13282160193960348811304)) (node (node (lf 87420906365063) (lf 85772107743256) (lf 87420906365063) (lf 87420906365063)) (lf 11611234445) (lf 62127843418129) (lf 133605898215603)) (node (node (lf 954848893111279762) (lf 119860592590926) (lf 954848893111279762) (lf 954848893111279762)) (lf 1089971177462849682) (lf 1777753) (lf 1139544861982818492)) (node (lf 8043618171440365453450) (lf 12685107355) (lf 123709890928797) (lf 3277107))) (node (node (node (lf 2885902347) (lf 3457393) (lf 2885902347) (lf 2885902347)) (lf 819750800968704134) (lf 113263389532298) (lf 199018853187658)) (node (node (lf 7600842271574514024582) (lf 119857237147676) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524510375) (lf 123709085524113) (lf 139104933028021)) (node (node (lf 84628054252200188107194376) (lf 136354475212896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16443220149) (lf 136904298930389) (lf 3260675)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 6375989279) (lf 3547567))) (node (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (lf 15637815465) (lf 14027432077) (lf 138554573168812)) (node (node (lf 114910844559497) (lf 136350046027806) (lf 114910844559497) (lf 114910844559497)) (lf 11216124826914795126824) (lf 120410819158163) (lf 136905641238713)) (node (lf 32437673631771) (lf 1515577) (lf 12765570287405265141786) (lf 3211543)) (node (lf 18144022470681) (lf 1745097) (lf 123709823778976) (lf 3539279)))) (node (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (lf 725166411895472272) (lf 5973352521) (lf 127558852821190)) (node (node (lf 43433863553039) (lf 95667175669776) (lf 43433863553039) (lf 43433863553039)) (lf 102266125508746) (lf 113813011087502) (lf 1990771)) (node (node (lf 14161240211) (lf 126456320278586) (lf 14161240211) (lf 14161240211)) (lf 63225610002451) (lf 14564368533) (lf 68726792364093)) (node (lf 120407060603027) (lf 1531963) (lf 105180088500219139439820828) (lf 3244331))) (node (node (node (lf 92919001391241) (lf 3391851) (lf 92919001391241) (lf 92919001391241)) (lf 56628003266567) (lf 50033081294923) (lf 132506789404841)) (node (node (lf 113810124972175) (lf 1245208) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 132505178595533) (lf 66528306159669)) (node (node (lf 17044108140563) (lf 133054732320846) (lf 17044108140563) (lf 17044108140563)) (lf 7852171315) (lf 53332287234073) (lf 210015311609918)) (node (lf 51131384569877) (lf 12550758555) (lf 139103053717661) (lf 3424567))) (node (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 5436448843) (lf 1941613)) (node (node (lf 82208726765350394861289480) (lf 133051376877596) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 792729753094504590) (lf 8265082710607389065360) (lf 1135041812513849524)) (node (node (lf 119307280490633) (lf 136354877866086) (lf 119307280490633) (lf 119307280490633)) (lf 31339772698647) (lf 123709622395033) (lf 3416479)) (node (lf 86440483642843358226989070) (lf 139100905906333) (lf 53332555735073) (lf 3260741))) (node (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 7674638247921714299016) (lf 133052584837166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 16309182611) (lf 136905574121656)) (node (lf 50031738724379) (lf 66524279136297) (lf 14698569931) (lf 3522845)) (node (lf 53328528793625) (lf 56630151028807) (lf 7718363235) (lf 3342675))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (lf 53328528744465) (lf 127007486189767) (lf 57731273482279)) (node (node (lf 774704907479523466) (lf 3473789) (lf 774704907479523466) (lf 774704907479523466)) (lf 32438747488267) (lf 12322848423588720623630) (lf 13577380161131920359472)) (node (node (lf 1812127763) (lf 119858981978166) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328744) (lf 6241820755) (lf 2072819)) (node (lf 50031738740763) (lf 136901614297269) (lf 1810525) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 160532187676712) (lf 14564270279) (lf 1908841)) (node (node (lf 43432789794823) (lf 119856431841296) (lf 43432789794823) (lf 43432789794823)) (lf 7315234859) (lf 62127843434569) (lf 1666395641519685682)) (node (node (lf 86321931657363) (lf 1785946) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 14564352199) (lf 16980549869)) (node (lf 102815008776331) (lf 11584834534455804051498) (lf 139103322218715) (lf 3440943))) (node (node (node (lf 900812294115631238) (lf 3178861) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 5302214667) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 138548666662936) (lf 96217938911367) (lf 96217938911367)) (lf 26941189349415) (lf 132506252353743) (lf 13724918087124272185396)) (node (node (lf 30238650327059) (lf 131956025983066) (lf 30238650327059) (lf 30238650327059)) (lf 12685058227) (lf 14564368537) (lf 8658034785)) (node (lf 121506572181645) (lf 33539064438813) (lf 9298167940976811278492) (lf 3359035))) (node (node (node (lf 13624270987) (lf 3228021) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 7315628109) (lf 8389500973)) (node (node (lf 88520417992841) (lf 1294366) (lf 88520417992841) (lf 88520417992841)) (lf 1450033) (lf 63227623530515) (lf 66528305946681)) (node (node (lf 828750302635262088) (lf 136355683172466) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107957927) (lf 51133398278219) (lf 3383707)) (node (lf 88521357615247) (lf 4228341807) (lf 106390194929471083827036192) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 13893165191) (lf 1612345848116297766)) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (lf 10994520702001000833034) (lf 114912858300559) (lf 132506789224625)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 7852499029) (lf 1990843)) (node (lf 85232590831888008332066826) (lf 136901614280857) (lf 53332555816989) (lf 3227941))) (node (node (node (lf 891803995215036551) (lf 3506535) (lf 891803995215036551) (lf 891803995215036551)) (lf 12081004712) (lf 15638077641) (lf 66527500755017)) (node (node (lf 87420906365067) (lf 133050571571216) (lf 87420906365067) (lf 87420906365067)) (lf 90673421238059478307651596) (lf 62127843434513) (lf 134706483585203)) (node (node (lf 99516339658901) (lf 1982578) (lf 99516339658901) (lf 99516339658901)) (lf 102816619585683) (lf 14497235142) (lf 16980484285)) (node (lf 120409073868939) (lf 103916399648923) (lf 139103053766861) (lf 3211569))) (node (node (node (lf 1812062219) (lf 3285391) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 120410282221707) (lf 1117024664621220008)) (node (node (lf 6420178585566483398790) (lf 102265050841116) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11142112670088899674126) (lf 123709085556881) (lf 136905641320661)) (node (node (lf 48932092846103) (lf 126458870415456) (lf 48932092846103) (lf 48932092846103)) (lf 12416622741) (lf 16711885001) (lf 3195139)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 6510338079) (lf 3522875))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749927) (lf 13758980237) (lf 139104396091597)) (node (node (lf 114909770817679) (lf 126454441230366) (lf 114909770817679) (lf 114909770817679)) (lf 62125695688721) (lf 14698586323) (lf 13872496542763149099064)) (node (lf 972878685320454280) (lf 101167352135846) (lf 12765570287955625001034) (lf 3490065)) (node (lf 10738720910) (lf 4228243487) (lf 123709622460577) (lf 3440975)))) (node (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (lf 123705863938201) (lf 5436416071) (lf 128108608643239)) (node (node (lf 43431850270727) (lf 83572547584016) (lf 43431850270727) (lf 43431850270727)) (lf 102816082649227) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 63225475784723) (lf 14295916693) (lf 68727329366109)) (node (lf 102815008792731) (lf 1116994424628740248) (lf 68725987057741) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3309929) (lf 84122371432583) (lf 84122371432583)) (lf 56628540153895) (lf 15638012041) (lf 13282196226605859799080)) (node (node (lf 96216999387271) (lf 86871619387416) (lf 96216999387271) (lf 96216999387271)) (lf 15906218155) (lf 62128917192777) (lf 1099011914909499570)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 1089973376486105234) (lf 66526963769429) (lf 1056863)) (node (lf 8043618172539877081226) (lf 102816351084699) (lf 139103322218701) (lf 3309875))) (node (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (lf 1035923583082487942) (lf 119860459298954) (lf 199018853187626)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 97318524510351) (lf 132505178546321) (lf 136905641074869)) (node (node (lf 101715631349909) (lf 138553498501216) (lf 101715631349909) (lf 101715631349909)) (lf 16443154581) (lf 123709622493337) (lf 3293443)) (node (lf 1302559) (lf 139100906021037) (lf 1843297) (lf 3178821))) (node (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (lf 12416524425) (lf 15906611405) (lf 131957301805228)) (node (node (lf 114910844690577) (lf 138549069316126) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 133604958691475) (lf 136905641107641)) (node (lf 50029859676187) (lf 31339772813337) (lf 121510733439179) (lf 3522841)) (node (lf 18144022470673) (lf 1745101) (lf 123709555343520) (lf 3162451)))) (node (node (node (node (lf 4764917767) (lf 3539297) (lf 4764917767) (lf 4764917767)) (lf 1008894837821505688) (lf 7047094345) (lf 127558852821158)) (node (node (lf 25840603750411) (lf 100065222246416) (lf 25840603750411) (lf 25840603750411)) (lf 102266259726474) (lf 1712209) (lf 64329148424243)) (node (node (lf 14161436819) (lf 131953878499386) (lf 14161436819) (lf 14161436819)) (lf 63225878437907) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 102814874558603) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3441003) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137479) (lf 5302231115) (lf 136904835915977)) (node (node (lf 113811198713999) (lf 113259898847256) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 114912858316945) (lf 68727329415253)) (node (node (lf 30238247673875) (lf 136353267253326) (lf 30238247673875) (lf 30238247673875)) (lf 4094107701) (lf 66526963769369) (lf 8658067577)) (node (lf 51131384569869) (lf 846779546229620890) (lf 139103053652125) (lf 3473719))) (node (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (lf 3825541159) (lf 6241755211) (lf 8389533805)) (node (node (lf 82209907429036952849072140) (lf 136349911810076) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688294) (lf 8855378520966094717072) (lf 1135043461982617780)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 30239992635415) (lf 136904298930329) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 1135011022429913260) (lf 53332287299617) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 1695823) (lf 62129454063665)) (node (node (lf 7674638256168252850316) (lf 138550143057966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 133605361344659) (lf 136905573990584)) (node (lf 32437673615379) (lf 66524279136281) (lf 120410684874907) (lf 3359007)) (node (lf 53328528793617) (lf 56630151012359) (lf 194621209362531) (lf 3211609))))) (node (node (node (node (node (lf 141838208024582) (lf 3490139) (lf 141838208024582) (lf 141838208024582)) (lf 88521357631641) (lf 15503794375) (lf 57731273252903)) (node (node (lf 918820095555379338) (lf 3359103) (lf 918820095555379338) (lf 918820095555379338)) (lf 3959808043) (lf 12322848423588720590862) (lf 132507057856721)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328720) (lf 7852433491) (lf 2072795)) (node (lf 50031738707987) (lf 101717107875993) (lf 53332555817045) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 1417385) (lf 15638012103) (lf 66528037642343)) (node (node (lf 43433863536647) (lf 123154966773776) (lf 43433863536647) (lf 43433863536647)) (lf 4094042157) (lf 44535523123217) (lf 1666395090623021106)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 133602945179827) (lf 14497235142) (lf 16980549853)) (node (lf 120407194820747) (lf 11584834534455804051482) (lf 123709890977949) (lf 3457327))) (node (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005875314855) (lf 12175256455500821782538) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 86871887822876) (lf 113810124955783) (lf 113810124955783)) (lf 26941189349391) (lf 123709085573265) (lf 13724936101522781667380)) (node (node (lf 30238650327047) (lf 133055537627226) (lf 30238650327047) (lf 30238650327047)) (lf 12148170901) (lf 15101272265) (lf 8657969249)) (node (lf 121508719730837) (lf 68723570860077) (lf 9298154428528259072156) (lf 3391803))) (node (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (lf 11879653543) (lf 14027432139) (lf 68727060930637)) (node (node (lf 97316511015049) (lf 113260301500446) (lf 97316511015049) (lf 97316511015049)) (lf 26941189365777) (lf 63228026183699) (lf 13872528070710125199448)) (node (node (lf 972865490711117960) (lf 138555109113976) (lf 972865490711117960) (lf 972865490711117960)) (lf 101167352135846) (lf 51133398278171) (lf 3162383)) (node (lf 87971601793166) (lf 4228341791) (lf 123709890961617) (lf 3342667)))) (node (node (node (node (lf 9799024774) (lf 3342685) (lf 9799024774) (lf 9799024774)) (lf 123705863954585) (lf 127007486173319) (lf 1612345848116068390)) (node (node (lf 17043571204107) (lf 3473791) (lf 17043571204107) (lf 17043571204107)) (lf 102816082665643) (lf 114912858267791) (lf 132506990739664)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 14564368595) (lf 1794235)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 68725718605853) (lf 3260709))) (node (node (node (lf 13745036271623) (lf 3539303) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 14027399305) (lf 66527500754985)) (node (node (lf 96216999387275) (lf 136349106503696) (lf 96216999387275) (lf 96216999387275)) (lf 11879686315) (lf 62128917192781) (lf 16309313715)) (node (node (lf 117108525703317) (lf 2031736) (lf 117108525703317) (lf 117108525703317)) (lf 133603213631667) (lf 1769670) (lf 139104664527069)) (node (lf 8043618172539944263826) (lf 12685107379) (lf 121510733389981) (lf 3244337))) (node (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 120410416439435) (lf 7315677259)) (node (node (lf 7600770206283894702214) (lf 1277980) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11142112670088899641358) (lf 132505178579089) (lf 136905641320629)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443187381) (lf 14564270233) (lf 3219847)) (node (lf 8117414157133615939724) (lf 11658900734476825231388) (lf 6376087631) (lf 3178813))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (lf 12416589993) (lf 14832771277) (lf 139104396091565)) (node (node (lf 97316510998665) (lf 131951999451166) (lf 97316510998665) (lf 97316510998665)) (lf 62125695639569) (lf 16309199059) (lf 13872528070709319761976)) (node (lf 7969822190145161560200) (lf 12349530278) (lf 12765570287955625000986) (lf 3522833)) (node (lf 10671571086) (lf 178126521466952) (lf 123709823844560) (lf 3457359)))) (node (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (lf 123705863938193) (lf 5973286983) (lf 128108608413863)) (node (node (lf 25840603766799) (lf 85771570872336) (lf 25840603766799) (lf 25840603766799)) (lf 102266259734699) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 14832836821) (lf 68727329366077)) (node (lf 120407194837147) (lf 1116994424628641944) (lf 68725987057693) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (lf 30239724199943) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 113809185431687) (lf 100065759117336) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 62128917192721) (lf 2007157)) (node (node (lf 954862087519248530) (lf 126457662455886) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 53332287332377) (lf 1056831)) (node (lf 1286173) (lf 12550824107) (lf 123709890863261) (lf 3359031))) (node (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (lf 1035927981128999046) (lf 119860593516682) (lf 199018852991018)) (node (node (lf 44531361898509) (lf 126454307012636) (lf 44531361898509) (lf 44531361898509)) (lf 97318524477583) (lf 132506252353681) (lf 1135043461982863572)) (node (node (lf 119307817394325) (lf 131956831289446) (lf 119307817394325) (lf 119307817394325)) (lf 9002857885867424759956) (lf 136903762026649) (lf 3326211)) (node (lf 18144022421519) (lf 139100906021021) (lf 53332555800657) (lf 3195205))) (node (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (lf 15637881001) (lf 14832738445) (lf 138554371571884)) (node (node (lf 6493974569610265067656) (lf 1425454) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 16309248211) (lf 136904835801273)) (node (lf 32437539397651) (lf 66524279136309) (lf 14832853203) (lf 3162395)) (node (lf 53328528793629) (lf 14228750536) (lf 1013430876934635680) (lf 3277139)))) (node (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (lf 1008894837821505680) (lf 7047159881) (lf 1044962122311188646)) (node (node (lf 43432789794827) (lf 102264245534736) (lf 43432789794827) (lf 43432789794827)) (lf 1417261) (lf 53331750412365) (lf 63228563054643)) (node (node (lf 945853788618653843) (lf 133053390143546) (lf 945853788618653843) (lf 945853788618653843)) (lf 11289668611578937106450) (lf 14832803989) (lf 14020102025498824900668)) (node (lf 120407060603019) (lf 33539064487963) (lf 105181121531399715324264476) (lf 3457325))) (node (node (node (lf 110512261177481) (lf 3457387) (lf 110512261177481) (lf 110512261177481)) (lf 10847144907794660253702) (lf 6107537483) (lf 136904835915945)) (node (node (lf 96217938911371) (lf 119856968712216) (lf 96217938911371) (lf 96217938911371)) (lf 15906349229) (lf 123709085573321) (lf 68727329415221)) (node (node (lf 17044108140551) (lf 138552290541646) (lf 17044108140551) (lf 17044108140551)) (lf 7852204085) (lf 12691900403601361141784) (lf 8658067569)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 9298167940976811344076) (lf 3522871))) (node (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (lf 7046766631) (lf 7315497035) (lf 7584194637)) (node (node (lf 82209907429036952849072136) (lf 138548935098396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768688270) (lf 8855446076609772716176) (lf 2039929)) (node (node (lf 101715631349897) (lf 133057014022256) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835947558) (lf 136903761928345) (lf 3482023)) (node (lf 86441664369572614550798350) (lf 1135011022429913244) (lf 106390194929471084095537232) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 52232104534087) (lf 13577380161132188991568)) (node (node (lf 7674638256168252850312) (lf 102266795671606) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 1089990970819895442) (lf 1121530463204868280)) (node (lf 50029859659795) (lf 11511025036863824265240) (lf 14698569883) (lf 3408159)) (node (lf 18143888220177) (lf 1468216364308684806) (lf 1884387) (lf 3359067))))) (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 13490512007) (lf 56631493189671)) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154468875) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 1080961229026295952) (lf 6241853525) (lf 2072763)) (node (lf 50031738707979) (lf 136901614297257) (lf 53332555817037) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3424615) (lf 13355835527) (lf 13355835527)) (lf 1482921) (lf 13490512009) (lf 62129454243913)) (node (node (lf 43433863667727) (lf 126453501706256) (lf 43433863667727) (lf 43433863667727)) (lf 7315267629) (lf 62128917192783) (lf 16443662547)) (node (node (lf 117108257235091) (lf 1884262) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 14497235142) (lf 16980549821)) (node (lf 120409073901723) (lf 11584834534455803985946) (lf 139103053766869) (lf 3506479))) (node (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (lf 127004935774343) (lf 120410416455883) (lf 1080992019110232232)) (node (node (lf 113811198697607) (lf 95667980976156) (lf 113811198697607) (lf 113811198697607)) (lf 25841409253391) (lf 132505178595473) (lf 13724936103172250435636)) (node (node (lf 10256632912558071889926) (lf 136354072559706) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443154611) (lf 16711950553) (lf 3162371)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 6510338139) (lf 3473723))) (node (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 14832738507) (lf 68727060930605)) (node (node (lf 114908697059465) (lf 119857371365406) (lf 114908697059465) (lf 114908697059465)) (lf 62125695688749) (lf 1522266157712302098) (lf 13872528070710125199416)) (node (lf 972878685320454292) (lf 101167352135846) (lf 51133398212635) (lf 3244303)) (node (lf 10738720922) (lf 4228309039) (lf 123709890961569) (lf 3359055)))) (node (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 15503777927) (lf 1612345298024710182)) (node (node (lf 43431850270731) (lf 3506559) (lf 43431850270731) (lf 43431850270731)) (lf 96218878664843) (lf 113813078204559) (lf 132506990739632)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225610018867) (lf 14832804051) (lf 138554707230906)) (node (lf 87421711769747) (lf 833265998702641304) (lf 68725987057749) (lf 3309861))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 15638143177) (lf 66528037642281)) (node (node (lf 113809185431691) (lf 138548129792016) (lf 113809185431691) (lf 113809185431691)) (lf 12684992683) (lf 53331750395921) (lf 16309182643)) (node (node (lf 117110136316053) (lf 2064508) (lf 117110136316053) (lf 117110136316053)) (lf 133602945163411) (lf 1720518) (lf 139104664395965)) (node (lf 8043618172539944263818) (lf 12685107371) (lf 139103322218709) (lf 3162419))) (node (node (node (lf 5033287691) (lf 3441009) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 119860593524939) (lf 7315480619)) (node (node (lf 7600842263877932630150) (lf 113260167282716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11142112669538808283150) (lf 132506252353737) (lf 139104933028053)) (node (node (lf 84628054252200188107210760) (lf 133055940280416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685058197) (lf 16711884953) (lf 3227907)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 6376087583) (lf 3350935))) (node (node (node (lf 86321394720907) (lf 3408249) (lf 86321394720907) (lf 86321394720907)) (lf 11879653513) (lf 15906513101) (lf 132507057627309)) (node (node (lf 114908697043081) (lf 133051511095326) (lf 114908697043081) (lf 114908697043081)) (lf 11215841098488869093392) (lf 14295916691) (lf 136905641238745)) (node (lf 1269787) (lf 12282380454) (lf 12765570287955624935450) (lf 3522835)) (node (lf 1318945) (lf 1679561) (lf 123709823844512) (lf 3490127)))) (node (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (lf 123705863905425) (lf 7047028807) (lf 127008828350631)) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (lf 95669055742090) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (lf 63225878470707) (lf 16443449557) (lf 68727329235005)) (node (lf 102814874558611) (lf 1116994424494424216) (lf 68725718556701) (lf 3162411))) (node (node (node (lf 110511187370119) (lf 3359083) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 1663051) (lf 132506789404873)) (node (node (lf 96217938927759) (lf 102264782405656) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 954862087519273109) (lf 131955220676686) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094074931) (lf 66526963769417) (lf 778303)) (node (lf 51131384569883) (lf 12550824091) (lf 139103322218653) (lf 3408183))) (node (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (lf 1035927981531652230) (lf 1679437) (lf 199018181902378)) (node (node (lf 44533509398543) (lf 131951865233436) (lf 44533509398543) (lf 44533509398543)) (lf 96218744414351) (lf 8855446076609906966728) (lf 1117027414004367540)) (node (node (lf 101715094446217) (lf 133056342933606) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 136904298930377) (lf 3350935)) (node (lf 17044242358287) (lf 139100905971869) (lf 70925010313297) (lf 3227973))) (node (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (lf 15637749897) (lf 15906480269) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 131953073193006) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 14698569875) (lf 136905574121688)) (node (lf 32437539397643) (lf 31339772715033) (lf 121510733439131) (lf 3244315)) (node (lf 18144022437905) (lf 1630279) (lf 1859683) (lf 3293523)))) (node (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (lf 1008894837821472912) (lf 5973286921) (lf 127558852591782)) (node (node (lf 43433863536651) (lf 1179664) (lf 43433863536651) (lf 43433863536651)) (lf 3288703019) (lf 62127843434573) (lf 1666395641519816786)) (node (node (lf 15944596496403) (lf 138550948364346) (lf 15944596496403) (lf 15944596496403)) (lf 11289920813158069854226) (lf 16443416725) (lf 14020102025498824769596)) (node (lf 102815008776339) (lf 33539064422427) (lf 123709890978005) (lf 3359023))) (node (node (node (lf 756688309946753158) (lf 3506539) (lf 756688309946753158) (lf 756688309946753158)) (lf 10847144912192706764806) (lf 6107553867) (lf 136905372803273)) (node (node (lf 113810124955787) (lf 123155503644696) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 7852236853) (lf 15101272277) (lf 8658067553)) (node (lf 121506840682651) (lf 33539064504349) (lf 8265136760400524181660) (lf 3211577))) (node (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (lf 3825606697) (lf 6241787981) (lf 7584194605)) (node (node (lf 88520417992845) (lf 100066161770526) (lf 88520417992845) (lf 88520417992845)) (lf 96768768655502) (lf 1728595) (lf 66528306077785)) (node (node (lf 119309428072601) (lf 136355548954736) (lf 119309428072601) (lf 119309428072601)) (lf 11437260579666835947542) (lf 9150593986187708924056) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 1135011022027194524) (lf 106390194929471084095537184) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (lf 3154485291) (lf 12322848423588720623686) (lf 13577380161132188991536)) (node (node (lf 7674638256168252833928) (lf 1490998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 1744981) (lf 136904768684216)) (node (lf 32437673615371) (lf 11511308765289616048152) (lf 14698504347) (lf 3440927)) (node (lf 53328528777241) (lf 1468229558448218118) (lf 1982691) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d24b3c4f50a49 0xfd24b4c89f05d6 0x108424a496b8852 0x25a4341496d8932) (w 0x25c604a82ca92df 0x1dea4b9c8871045 0x21cc3d1477b910e 0x25424bbc82712eb)) (q (w 0x23024bcc94b0c4a 0x25ee4af894d0a76 0x25f605d84bb0929 0x213a4bfc87310e1) (w 0xfd24c0c87110e6 0x221c3cf49838a9a 0x21c44398814930b 0x1b924c3c5e310e3))) (q (q (w 0x1dec40849898c4a 0x1d8c44287389317 0x263e443886c931b 0x22124c8c8871021) (w 0x1ce44088993910e 0x21b24cbc5e3132b 0x2624304899992e6 0x221c3e1499b8c4a)) (q (w 0x1f6c407878e933b 0x20a24cfc3ed0446 0x268630788298eba 0x229a4d1c26706d1) (w 0x264c43649a5812a 0x1ed24d3c7391327 0x9ac32549a9931e 0x26b6232896a9357)))) (q (q (q (w 0x112400649af892e 0x26c6200840b07ea 0x22144d9c8871099 0x12ec26083f4936b) (w 0x26e622483f4936f 0x1daa3c2c7610f09 0x26ee42a876b9032 0x21324dec2370591)) (q (w 0x223c39c4985930a 0x26fe3c1875f111f 0x27063d288530f01 0x238a4e1c3e311e9) (w 0x271e47f89c587d2 0x12624e4c18303b9 0x18944b749af935e 0x272e14282ca92df))) (q (q (w 0x7aa4e6c4091281 0x21dc3d749cf841e 0x1ebe111831f0f0e 0x274621286150c91) (w 0x1c7236dc34d0db5 0x274e39d86c10782 0x275634a846f0d1d 0x18be174862f0cfd)) (q (w 0x275e21084290a59 0x2766014840504a5 0x19fa4edc9b31045 0x196c31286ed1302) (w 0x12e41fa49dd8e76 0x2786210841113bf 0x77a4f1c9c103b9 0x27961f481f9027e))))) (q (q (q (q (w 0x24ba4f3c2131249 0x27a649189250b46 0x1f5a4f5c50d1359 0x16641f6880b10d6) (w 0x27be125861a93db 0x1bfa4f8c54f0dfd 0x15642f949f38ab6 0x21f443f881293eb)) (q (w 0x27e631f86f693ef 0x14f63a687fb0a79 0x323a6c20d03cd 0x1d8c43d47fb817a) (w 0x27f640c881693f7 0x22343f6c8530fd9 0x280626785f293ff 0x1e9c3f7c8190fdd))) (q (q (w 0x28163ad87b89407 0x32503c3e111c1 0x1ff2504c199033a 0x282e40887fd910e) (w 0x1f123e4c75f0f91 0x1f244024a0d90fe 0x65c0cd800c8f93 0x28463fe887a941f)) (q (w 0x1242509c1910019 0x15242f74a158812 0x222e4458738942f 0x16bc1fa4a198eb6) (w 0x11344904a1b8b66 0x260e2a18982943b 0x6b250fc75d0f49 0xfd20d6c1af0016)))) (q (q (q (w 0x288649081af896e 0x288e0d081a50019 0x238a512ca050efd 0x214c4464a2787ca) (w 0xb343d2c7390f4a 0x1ea63b087a89453 0xfd2515c24b06dd 0x21fc43e45ab8b56)) (q (w 0x1d7e3af8782945b 0x8aa3c1c54f0df5 0x6944914a2f84d6 0x137c08c856d001a) (w 0x1efc43c87889463 0x167c1fa4a338446 0x28de3e983ec946b 0x1d5e11187570f21))) (q (q (w 0x23d43c8c0bd03d1 0x23fc00683e70346 0x67c0f34a399222 0x28e64888a391477) (w 0x3251ec6c90df5 0x1b345174a3f9476 0x14a2517c6fb0dfe 0x2fc0064a4189ee)) (q (w 0x248c49084f71487 0x68c0cf800c948b 0x292605e81ec948f 0x290c4904a4b8346) (w 0x29361f388f49487 0x293e49088ff0192 0x1eda528c0c903d9 0x6840f34a53941a)))))) (q (q (q (q (q (w 0x295e44387e694ab 0x296e2428a599022 0x1ffa52ec4cf1435 0x28940ec4a5f90fe) (w 0x298639d892c83b3 0x286c1fa84c90bd9 0x1bec37f86cf0c7e 0x1b2636486f694c7)) (q (w 0x17c2532c7411259 0x24a41fa8a1b0992 0x29a63f6878094cf 0x1d0c4964a6b890a) (w 0x25d43dc4a6d924a 0xfb429e87d492eb 0x14740e281348a7b 0x119c1fa41c5869e))) (q (q (w 0xd3e25b85f10922 0x119c2d081ad00d5 0x29c643987ea94df 0x30422484b70929) (w 0x187a539c00d07ea 0x92c1704a758496 0x238c1f588f494ef 0x29ee312860c94f3)) (q (w 0x44428e81c10269 0x14761a281348383 0xb7253ec5ad0391 0x2a060608a7f8526) (w 0xfac16689c103bd 0x2a1617a89d49507 0x2a1e2dd83d9039d 0x150c544c4ef0a51)))) (q (q (q (w 0x1a3c21586489517 0x26fc0ef4a8d8d26 0x2a461958368951f 0x2a4e214842f0d29) (w 0x24fa428c75d10a1 0x2a5646989530b1a 0x2a5e1f883f309b9 0x20da54cc6b70dd1)) (q (w 0x2a6e4368837910e 0x125a4c0c9810dd9 0xa141d34a9d881a 0x89c1c94a9f878e) (w 0x261433f4393872a 0x2a86439885a872b 0x2a8e02d806101e9 0x1a3a443c88710ad))) (q (q (w 0x102c24b4aa58cb2 0x2aa610281e6954f 0x2aae11282290721 0xaa556c26d0601) (w 0x3140064aaf8816 0x2ace443884c9563 0x215a55ac4eb07e9 0xf1c350871f13f6)) (q (w 0x10d24fdc733062e 0x21b43764ab784ea 0x2aee516886e9573 0xa14167897506b9) (w 0x1d1a55ec737062e 0x143c38abf90ee 0x9fc1438ac18446 0x2b1635b88f09587))))) (q (q (q (q (w 0x21b2563c87f10b1 0xa141674ac9910e 0x2b36116860e9597 0x216642c887f1049) (w 0xd92562cac511e5 0x1d1c0024acf8616 0x1adc35147478e92 0x2b4e156829895a3)) (q (w 0xfd256ac87f0f41 0xc5c1d44ad7897e 0x8dc1674ad98e6e 0x1d863b087ca95b7) (w 0x21ea3e5c2370c1d 0x3140f5499d933a 0x12d4175868295bb 0x2b8631286ec95bf))) (q (q (w 0x1a0a4d9c9b30fcd 0x294c1ae49819302 0x169e2d385aa94a7 0x2b6a2d5c3950595) (w 0x145c36b4adb8e6e 0x4fc0ec835e95c7 0x8dc55e41d986f6 0x76618b81d895cb)) (q (w 0x1f1c573c8531079 0x2b6656c865715d3 0x2bae15782b505b9 0xe92576c26505b9) (w 0xa1432a4aef862e 0x195457483a695e3 0x2bce43f883895d3 0x131c1104af58f6e)))) (q (q (q (w 0x1a26344867295ef 0x20ea57cc5f90cad 0x194442dc85b10e6 0x1e8456d4afb8d3e) (w 0x1d841d14adb8eb2 0x2bfe31b868c95fb 0x20e24c2c9850595 0x21dc3f94ad595aa)) (q (w 0x24f2581c7d31603 0x130c2f64b058d6e 0x2b863998ae0960f 0x1bda584c65b0e41) (w 0x25bc341892d0c46 0x2c2e346892892df 0x7b2586c37b1259 0x146409b4b0f818a))) (q (q (w 0xa5a09bc11d0696 0xd2438783bb05ae 0xe5c08c84f90452 0xda4297844704ce) (w 0x151c29f854507ea 0x18c2f6800d0a92 0xfd2588c48b091e 0x14bc29484010a7e)) (q (w 0x111c00684f71627 0x238c2e78923089a 0x291c3874b1583da 0x17f42e786b311c6) (w 0x14fc36d857f1246 0x14bc29484090a8e 0x2c54033800d0232 0x1042588cb1106d2))))))) (q (q (q (q (q (q (w 0x2c662948b178846 0x13dc1258b1b8a5e 0x18c107800d019e 0x248c51181ed03ce) (w 0x24842e885cd11c6 0x2c7e247852e963b 0x45c27b8b21962a 0x2c82591c44d001a)) (q (w 0x2c52590c1170236 0x2c840068a4300ce 0x2c8c49185cf11c6 0x2c4658e847b1622) (w 0x340f684f7163d 0x2484471844d1446 0x171c2e485cb1246 0x2c8e200852c963f))) (q (q (w 0x12242964b258a8a 0xfd4286850f0bda 0x1cc2593cb251626 0x99c1cb8349069a) (w 0x15242a38b2106d2 0x11242f68b11001a 0x2c9c25b846708d2 0x2c4658f8925163a)) (q (w 0x14344d68025092d 0x2c44014852d0a5e 0x2c7e2bd81ec963b 0x17442e688e31246) (w 0x2ca458e89209653 0x2c4401280290a5e 0xa401284991623 0x195c23e860e963b)))) (q (q (q (w 0x1d643ad8839104e 0xa1416787a10f46 0x7b223ec7370bf2 0x173447189230afa) (w 0x14bc58e89210ba2 0x1a0241cc0250052 0x24a44b48b1d8cb6 0x17b41fa849b0992)) (q (w 0x14b4275857513b2 0x1c1449787330a52 0x151c54c892c93b3 0xda41b889d90a62) (w 0x24bc1e383a30616 0x11f449382450e0a 0x1d64426886d0f8a 0xb3c3cf87a10ec6))) (q (q (w 0x1cdc39988f5050a 0x83c0f6808b045a 0x24940f38209119a 0x288c384892b0b92) (w 0x248c41c85d111c6 0x179c294447d8b9a 0x2442594c58113b3 0x2f423e8b2b8e1a)) (q (w 0x79c59484f7001a 0x24944918a2303da 0x17442e485cd11c6 0x209a23ec8391622) (w 0x25dc307487390e6 0x249c14285f9059e 0x1c341fb84091222 0x291449588f50a5e))))) (q (q (q (q (w 0x7b4384808b0192 0x8b439b85611446 0x25de23e89211072 0x189432c83950599) (w 0x20c494847912d2 0x894132826b13aa 0x8242f388f504a6 0x22c05f80c90172)) (q (w 0x1cdc39981ed03ce 0x12dc41c8b11045a 0x14bc20489271626 0x151c496847d1242) (w 0x248c2e389250a52 0x268c129439592ee 0x290c06481171347 0x12dc1ca84951242))) (q (q (w 0x2c442978b130812 0x249423e89211072 0xe564bb89230b8e 0xccc2768a210929) (w 0x94c113826706d2 0x291c4908b251622 0x20e41ca81191486 0x248c2e3892508fa)) (q (w 0xccc1b44a4592ee 0x1bdc11483971653 0x144426186470612 0xb7424a853f09da) (w 0x2c44522824114e6 0x1945238921164a 0x7ac106820f001a 0x20e41ca81191486)))) (q (q (q (w 0x248c2e3892508fa 0x102424c4a4592ee 0x4645218a4514e7 0x11f449088391622) (w 0x28541294a45872a 0x46c510836904ce 0x7b452180c909de 0x24945928395148a)) (q (w 0x2c444bb89230b8e 0xe5623e89211072 0x25de49084bd1441 0x148c1fa85a10bd9) (w 0x288624884eb0802 0x2882522c5230bd9 0x24842758a2192ee 0x2cbe20083f4965b))) (q (q (w 0x1604598c5a107e9 0x1254248805f0802 0x14fc2cf85ec9667 0x99c05d8252966b) (w 0x17c424a83690432 0x16842c08a09022e 0x14a458984090a92 0x2cd4599800d0a5e)) (q (w 0x2cde25b8b129667 0x24944918b2d1666 0xe5447185cb0b9e 0x2c4441c847d1242) (w 0x11f61e388cc872b 0x2bb241cc06503d1 0xa42974b1180ca 0x2cce28a83f4965b)))))) (q (q (q (q (q (w 0x2ce623689d70a52 0x238c5968a230b02 0x24942e385cb1246 0x102412b4b37966e) (w 0x238c24a84910192 0xe544928b2d0b96 0x2cbc2484b3b966e 0x2cbe59a85810b42)) (q (w 0x19c259ec0c90929 0x20c23c870513aa 0x2cbc1fa8a090b42 0x10042e78923166a) (w 0x124447180c10176 0x894132826b092a 0xe5412b8255167a 0x2cbe59b8a151676))) (q (q (w 0x2cbc01280290925 0x15142944b2f966e 0x288c2c085a1146a 0x238c4928923165a) (w 0x24842e885c90b9a 0x2c944904a35965e 0x17b2597c9230b9a 0x1514597857513ae)) (q (w 0x2cd62008490965f 0x23d2597cb2f1469 0xdec0068abd017a 0x22e4496808b004a) (w 0x8b42a4854703da 0x24b259bc39511fe 0x2af4133837b0dfe 0x185405e88f504a2)))) (q (q (q (w 0x22c0138411001a 0x23fc11681ed0a5a 0x17bc10688b9072a 0x11ec2e888e3166e) (w 0x15d42be84f7165e 0x13d4495870d1222 0x28844904abd946a 0x95a510ca35157a)) (q (w 0x125450a8b3d018a 0x173c490897711c6 0xe5451089230b9a 0x24840628a429443) (w 0x95458881ec9487 0xa4204800d04ae 0x24844718a430932 0x13bc49185cd0b9e))) (q (q (w 0x28d41ca8a2109d6 0x2af6014852c9443 0x290c49080290931 0x172c47185c909ee) (w 0x288449285c71246 0x288c0f64b11946a 0x13dc5218b11165f 0x17242e5892311c6)) (q (w 0x28d451089250b8e 0x171c58a89249443 0xa641dc870d1246 0x99451082dd00d2) (w 0x102412b8255044a 0x2cba51ac029072a 0x173447189230052 0x28d651a89210ba2))))) (q (q (q (q (w 0x2c62588c4230a51 0x18c00684f7091e 0x263c3f34b158052 0x12ac35b84810dd2) (w 0x24a4495892f113e 0x1a343848705041e 0xdec23384690be2 0x22e449689ad07ea)) (q (w 0x14c42a485470a7e 0x2c5420286150a52 0x238c492892309ee 0x342e885c90b9a) (w 0x22c24780631242 0x1ccc1fb8029146a 0x288421b839511fe 0x263c27b852e931f))) (q (q (w 0x13e42ff8618935b 0x324128852f04d6 0x17342e7892111c6 0x263c1ca89ad1246) (w 0x28d65108063001a 0x173c4d6c9ad1245 0x24842e689ac962b 0x95c58a88e30192)) (q (w 0xe54031800d146a 0x6840f643959442 0x28d629f8526935b 0x249424b897709de) (w 0x248c2e685c71242 0x341ca898f135a 0x2cdc58a88e2966f 0x15e42924b15801a)))) (q (q (q (w 0x173449289230a8a 0x2cde510898f0b92 0x12f449185c71249 0x2cdc4908497089a) (w 0x2c541ca898f1442 0x172450e8922966f 0x8a41844a1d8b8e 0x2cfe0f688e29677)) (q (w 0x11345a0c9230b9e 0x288458a8067072a 0xfd42758a34872b 0x263c2e689230896) (w 0x2c5450e8925166e 0xe544904a1d9442 0x14fc2964395943a 0x27ae4f5852c943b))) (q (q (w 0xe544c78a21165a 0xe54012898f092e 0x288458f8b2c931f 0x17444718395004a) (w 0x263c49085cd1246 0x2b843118b0a872b 0xb8447a498f8dda 0x1a4c13886489443)) (q (w 0x196c4948a358d1a 0x1d7441e86550cb2 0x1cdc1e383a70f8e 0x2c2e28b83f48ebb) (w 0x14ba58ac57f08a5 0x14ba58fc1b10232 0x2cde0338b1f0af6 0x2b625a1c0671629)))))))) (q (q (q (q (q (q (q (w 0x1c0c47f892b0bf2 0x45c204892706de 0x10dc1ca84470362 0x2b66488806702de) (w 0x2b645a2c57f08a9 0x2b660338b371686 0x2cde29f854507e9 0x2d0e13d82851441)) (q (w 0x2b66488839515b2 0xdc41bd836d11fd 0x2d160338b44968f 0x10242a38b430eb9) (w 0x171c08c89250a52 0x111c49181b1163e 0xe541f78465168a 0x2444033816f086e))) (q (q (w 0x1d7656c892f119a 0x102c2e58a2311c5 0x15ec58989250a5e 0x19c3ae845108a6) (w 0x2b66205852e8ebb 0x17c258fc57b1412 0x24944718b458412 0x171c2e7846708ca)) (q (w 0x24825a4c92308a6 0x65458f88e30ba2 0x238a58fc0671692 0x248422a85d1034e) (w 0x2b640064b4980ce 0x15ee033857b0352 0x238c0cf89b1092d 0x114c2e783f308ca)))) (q (q (q (w 0x1d745a4857b1246 0x6c22bdc067163e 0x174459f475d8232 0x10c45574b1f8af6) (w 0x26c41fa800d0a5a 0x111c22684eb09ee 0x24942e58b3e9363 0x15ec1ca89b11626)) (q (w 0x26c658f8921088e 0x2d0258fc55707e9 0x1ba22bdc57b1362 0x1adc4d8c69f1592) (w 0x2b944888707125e 0x23fc31089270bf2 0x13e41b7892b0bfe 0x14bc5908b4709be))) (q (q (w 0x14c42a388b9125a 0x119c1a785ed041a 0xe5439983ef07e6 0x314245848f0116) (w 0x32447a847b1486 0x2c9c2bd85cf11c6 0x2cdc293434f9246 0x111c2bd848f0ae6)) (q (w 0xc2c1b74ac9869e 0x2b2459b85ec9643 0x15ec245834f088e 0x238c27b8a42869f) (w 0x122e2e385cb1246 0x123c1a789250a5e 0xe5a1a7c57b08f6 0x15e42974ac9844a))))) (q (q (q (q (w 0xd3c49085cd1246 0xc5c1b788fe8af3 0x139c3518b3f8616 0xfb43e987490fe6) (w 0x120438f84a50b2e 0x1d643f3885710fa 0x1ba4436886f0ec6 0x24bc48886b7078e)) (q (w 0x23345a3889f1256 0x83c38487050e1a 0x22e449685f10412 0x151c22b846708ca) (w 0x14a42988b370a92 0x9c006810109ee 0xe54399857907ee 0x15ec031808b086e))) (q (q (w 0x172449285d111c6 0xd3c49085cd1246 0x120659b852c869f 0x17e43b188570d3d) (w 0x1884374892710da 0x1c1449785ff0d6e 0x24ac1ca8733168e 0x15ee14289108af3)) (q (w 0x22e429884df0af1 0x14b42a48547125a 0x12622bcc52f09ea 0x13dc49088e31486) (w 0x249429785c90b96 0x12022bcc34f0af2 0x1242240c493096e 0x120452184ef12ee)))) (q (q (q (w 0x24841a785c7124a 0x248c2e788e30b9a 0xfd2240c52f0af2 0xd3436c45798a1e) (w 0x23fa3a4c6f70dfe 0x1c241b7892b03b2 0x151c45c892d03e2 0x45c29489110a92)) (q (w 0x238c46681190352 0x17c5118a09001a 0x1cdc24a808b004e 0x248c240834f072a) (w 0x2cfc1d241d982de 0x1ba443687630f86 0x24ac49786b7078e 0x1c1445c892d168e))) (q (q (w 0x14c42a485470e12 0xe5439b87330a52 0x24440b78a450fcf 0x238c0ca88cd034e) (w 0x248424089230ba2 0x167c59847f383b2 0x288c20387f310af 0x76449085d111c6)) (q (w 0x14a20ecc9230902 0xfd424084230aea 0x1fce491859f0b42 0x7643f98a450b01) (w 0x766240834f1246 0x196c324868f1251 0x11e40418225056e 0x1d6443e871b0cb2)))))) (q (q (q (q (q (w 0x24b439986e910de 0x1f1456d88fe8107 0xa1435983a7065e 0x24442fe8179078e) (w 0x1ad435b892b0e16 0x23d439b858d0106 0x249c2e788e3167a 0x23342e68921142a)) (q (w 0x21b45704083925a 0x1f0c34a87631252 0xe5c1d4826d04ea 0xdbc1b683230616) (w 0x5e41428ae511fe 0x1c1c38189111256 0x2fc5218083125e 0x2cf447a87370116))) (q (q (w 0x285449385cf11c6 0x23341a785cd1242 0xe5445c892d168e 0x148c59b8547092a) (w 0x824106820f0a62 0x120459285f10bda 0x173449085cf11c6 0x263a041c34f03b2)) (q (w 0x1e7c56547598e66 0x2d1c3ac886d0ec6 0x11cc45c892d1222 0x2cdc2a48547148e) (w 0x1cdc2f981e70a62 0x2cf447a840b072a 0x22c1a78a15124e 0x20c2e684811242)))) (q (q (q (w 0x1d660ec85cf11c6 0xb8c17586931251 0x1f0e2fc860e8f3f 0xb343d1875b104e) (w 0xfd449584730f3e 0x179c294850f09f2 0x23d41fb87370eb2 0xd3c50a8927167a)) (q (w 0x2e444f808b164a 0x173c47180831486 0x12040ec85cd1242 0x46c4ec81e68eb3) (w 0x8dc47f836f022e 0x23d41ca8a430eb2 0x249c2e788e3167a 0x7642e68921142a))) (q (q (w 0x248424a8083069e 0x20e1a781d90b9a 0x76618382250609 0xc164b4873312dd) (w 0x18341b8862304f1 0x23fc18b823706ba 0x1cdc113833306de 0x24ac24083f7072a)) (q (w 0x17e430442799222 0x1bdc4968625060f 0x1ed441182790c8e 0x104182884d0ec6) (w 0x126c1fb81eb041a 0x24ac49389290842 0xb840ec88f5148e 0x1204246800d00ca))))) (q (q (q (q (w 0x20c26184c5072a 0x13bc276851103da 0x1024205853f1626 0x12dc240848d12ee) (w 0x1f9a020c0831242 0x65448888cd0afa 0x1734491816f034e 0xa142d542798082)) (q (w 0x23d44b486230cb6 0x132405e861b1252 0xfd4006841101d6 0x17bc49785ff1222) (w 0x13ac27b808b004e 0x1c24382870d0a46 0x248c13c858103da 0x1ccc020847b0b9a))) (q (q (w 0x10841a783950e6e 0x2c4a020c4810106 0x24844bb84b709d6 0x238c2e785d11246) (w 0x7aa020c0830082 0x173c49088e3091a 0xfd42cf89230b9a 0x1084020846d0bd2)) (q (w 0x27ea020c4810106 0xdb449688ff0d6e 0x2334110815f0a9e 0x24bc28a83f50b5a) (w 0x10041ca85830b4e 0x24440f385290172 0x7b424585f90e1a 0x102c51187091256)))) (q (q (q (w 0x171c49185cb11c6 0x17244908409124e 0x16040208481124a 0x102c51181ed0916) (w 0x172c491892111c6 0x10449285c70b92 0x249a020c34f0902 0x1c2c49540838bf2)) (q (w 0xc1635a86f684f3 0x1bdc37d82750c8d 0x9b413886fe869f 0xb7c170828f0612) (w 0x12065738654872b 0x12620d7c4bd035d 0x99c129448b8192 0x167e4d1836e897b))) (q (q (w 0xfb40028abf0fa5 0x47c018802d0b57 0x7f40a6814f0242 0xc3418a8ac0805b) (w 0x14a428785ee8063 0x53626783f48243 0xdba0a7c0ab03d1 0x11b42f74733865a)) (q (w 0x10a42f747598be6 0x83c0f4475b8be2 0xf41fa47638156 0x1e7e39f892e807b) (w 0x17062e083f30b85 0x21522e1c4b50bc5 0x13d429447b59032 0x1f4e4c1852c8f8b))))))) (q (q (q (q (q (q (w 0x1bea3f3c20d1475 0x14ba3f9c6f704ea 0x262c2ef48239622 0x21be191836890ab) (w 0x1ba24b7c87f0ef9 0x25de35b87391326 0x22224c5c9950bbd 0x1ce42b5898f94be)) (q (w 0x171c39f85891327 0x10e422085aa93b3 0x11062a385288873 0x17b42f7821509b5) (w 0x19d24fdc3f307e2 0xe843524a4588e6 0x196c3284abf8cae 0x8c213804495b7))) (q (q (w 0x1a52572c27315c3 0xf940ed4b118c6a 0x25bc3ff4b318306 0x15642a983f48fff) (w 0x2cfe311869492df 0x53258fc551163d 0x5cc2b7414d8992 0xae45224b41887e)) (q (w 0x200a5a3c6950d1a 0x195c2b5883d10a6 0xa3c115483d887e 0x9341218b49801a) (w 0x1a3c33783f49697 0x261c3764b4d9526 0x22c24c3c6250a76 0x14ba5a7c89303e6)))) (q (q (q (w 0x16242b74b518812 0x2bb657682e096a7 0x2d56033805f0929 0x2d5e2b68a0b0bbd) (w 0x201434f881910bd 0x2d6e10581ea96b3 0x19f23dac7b5102d 0x7a240bc6270966)) (q (w 0x28643dc4b5d832a 0x82c0f247b986be 0x26fc0ed41e58156 0x2896512835e9433) (w 0x1aa5afc4a70cf9 0x18e430d4b6180de 0x12842f14b63848a 0x2d9e29d85de96cb))) (q (q (w 0x1ce25b4c26504a5 0x16244c54b6b9112 0x21f443f888896db 0x21fe38d887d8e72) (w 0x58a3eec7dd07d9 0x21ec38e48898066 0x2dc605f81ec96df 0x17725b9c6850ded)) (q (w 0x2242442c8851322 0x1ce41d489918ec2 0x2dde43d871a96eb 0x12423dec7d10f79) (w 0x9c2484b798936 0xf1c1d24b7b892a 0x2dfe3de836096fb 0xdb25c0c5310a51))))) (q (q (q (q (w 0xe1c37f4b838052 0x2e1e2a3834e970b 0x26225c4c5470bd9 0x282c2f049a7934e) (w 0x11cc23785ec9717 0x2e3e288834e971b 0x18224dac9b50e71 0x9b41b64b918c4a)) (q (w 0x186c13386fe9727 0x91430d4b958c7a 0x1f5e3eb83ec972f 0x18825ccc40d0c41) (w 0x1bda4d5c6191356 0x60c1d44b9b8c6a 0x2e7e01980f6973b 0x15ba5d0c26b0c8d))) (q (q (w 0x1f6c1f64ba38306 0x21c643886e48fb7 0x1824307825d0c65 0x22164428738974b) (w 0x29662418a590bc1 0x2c0c1f64ba7812e 0x296e52d85e29607 0x1ce2402c8191009)) (q (w 0x188c30448199322 0x2ea604381ce9323 0x209a40cc8190749 0x26542f0482794e2) (w 0x1ce44c7856c932b 0x29c631a868c931f 0x79c5d5c05f03d5 0x27fe4ff8738975b)))) (q (q (q (w 0x7725d7c4bd06dd 0xfdc2424bb1812e 0x25c53581dc9767 0x1476089851c94d7) (w 0x27924c4c7411311 0x20454345cb8b96 0x2a1e2e78b3093cb 0x18ba598c5c716a5)) (q (w 0x1d044cd462f8e82 0x170e3a285c29337 0x271a4fdc5b113f5 0x16d45374a399472) (w 0x2d4e2e38b6c94df 0x29aa5abc5c716ad 0x1045184a6b8ba2 0x261e3a189869463))) (q (q (w 0x121cac0bd0729 0x1d5400247538ea6 0x1d2e3a580048eab 0x123a7c74f0009) (w 0x1dbc08740058ea2 0x1d463c38222821f 0x88a3b7c7890445 0x1e3411147878f16)) (q (w 0x88e3c782228f13 0xfb2155c79d0555 0x1f641f6478b8faa 0x1e36448873887db) (w 0xaaa39cc88d0e71 0x1f443b642ab90a6 0x1dce3e887728edb 0x43a3bcc7d10ef1)))))) (q (q (q (q (q (w 0x21dc40e410f8fa2 0x1e7643b87de8f1f 0x1dd23b2c8770ec9 0x21dc3cb477590ee) (w 0x1d2e43c874a8f2f 0x1e2a3b7c8790edd 0x21ac431478b90f2 0x1d3e435874e8fa3)) (q (w 0x1f5a3c3c86b0f0d 0x212c00247d590d6 0x1e264258788800b 0x1fda1f6c84b07d9) (w 0x203c3a947d7901e 0x1f6640787da8ea7 0x1d523cac7cf0f29 0x9ac4e847558f9e))) (q (q (w 0x1a2623786888f9f 0x29ba3edc3e3153d 0x1cfc5a947df88ea 0x203e0b78a308fef) (w 0xae411286490d29 0x212e51a881d8cea 0x94a429c17916f9 0x297c5b540218042)) (q (w 0x21ae21f899290c7 0x267a43bc4730d25 0x18b44cf48798832 0x242cf488d8c56) (w 0x264e1fb84929123 0x19524e8c9b50d01 0x19ac51a4a31873e 0x2a7e53481dc94df)))) (q (q (q (w 0x18c2294b53890e 0x2df624b849116db 0x1a3434a82b90ce9 0x1c84508856e976b) (w 0x28461e3858d02f2 0x2d025dbc6cb1735 0x137c5a84bb98b1a 0x27fe4ff84829777)) (q (w 0x16d426582150be1 0x2a7e54f8482977b 0x2a7a5dfc0090361 0x15ba54fc0970956) (w 0xcbc1b44bc190c6 0x2f1631a8b469787 0x27425e3caf30ca1 0x103c29749d18cb6))) (q (q (w 0x2f2e2a88bb69793 0x29aa5e6ca2d0e3d 0xfec2424bcf83e6 0x139421c4bd18126) (w 0x217c402856c8873 0x2f5632c869297a7 0x121a5e6cbcd16d5 0x1a6c2b64bd78fda)) (q (w 0x11fa429c71f10a6 0x1c7a5ecc67d1366 0x940064bdb8d36 0x2f7e3ec883297bb) (w 0x7aa423c7d9108d 0x2a6c56d4be18162 0x2a6e35b85f91312 0x1a825f1c20d03d5))))) (q (q (q (q (w 0x14fc2f74be58616 0x2fa64da867c97cf 0x8aa5f5c65b0cf9 0x137c2944bed8692) (w 0x16340bc885297df 0x5cc2c6856c90a7 0x2fce08d889097e3 0x2a844004bf589fa)) (q (w 0x2d665ac856a97ef 0x7440e681110265 0x2fee1fb852e97f3 0x29e25fec0270a5d) (w 0x137c2924bff8412 0x2c0c2744c0187ee 0x300e00b83fe9607 0x18c2442c4a71109))) (q (q (w 0x1d543f14c0584c6 0x16e42dd83f4980f 0x21263ab88488b73 0xbfc604c2fd0455) (w 0x303632d871a9817 0x1862607c4050a59 0x304e2028c118c6e 0x14b260ac0a30ea9)) (q (w 0x101430c4c17884a 0x306e3fa84e89833 0x307621284210d19 0x307e349842b0d1d) (w 0x17ec27487d7103d 0x120c601847e9843 0x308e207852c9807 0x1b94376833d0d89)))) (q (q (q (w 0x117c22d847e8d8b 0x309e2348450984b 0x30163728c050dd1 0x166a614c3d70455) (w 0x14b2615c7d51016 0x116c3284c2d87ee 0x1d5c41a4c2f88c6 0x30ce4fb85de9863)) (q (w 0x79a606c6b71819 0x14740b44c35834e 0x1884212861a986f 0x30ee091811c9873) (w 0x17c261ec11706d1 0x199433e4c3f829a 0x2f9e5f38c3e8ccb 0x2ed2620c4210a59))) (q (q (w 0x1a8a31bc3ef0c6e 0x21a2621c30b09be 0x16a41fa4c458eae 0x27dc3904c478b5a) (w 0x16541e385e113ef 0x312e04581e89893 0x186c30c802904a1 0xdb41a08332989b)) (q (w 0x31461278c4f86de 0x14b2629cabd06dd 0x2eca62ac4050a96 0x2ece0f6852d0116) (w 0xfd262bc63f07e9 0x186262cc54b0a82 0x18ec60c4c5b8c76 0x15742aa83f49833))))))))) (q (q (q (q (q (q (q (q (w 0x157628d87488aab 0x25aa62ec6351736 0x1d224b5c51508da 0x8aa62fc3f10c7e) (w 0xdc45674c6184da 0x1b441c186f8959f 0x1d443cb828a98c7 0x222c550869e98cb)) (q (w 0x1862634c5f918cf 0xcac1b74c6b8c46 0x31be1a886d898db 0x5aa638c6cf0ded) (w 0x1b441154c738072 0x31de156830098eb 0x31e623284671711 0x31ee32382270db1))) (q (q (w 0xf5c63ec3d90455 0x10e6270843898ff 0x32309c61306d9 0x282c2b74c818656) (w 0x1bd43094c838bbe 0x321624d86928c27 0x76a643c2fd0d2d 0x129c5f54c89827e)) (q (w 0x214e1e3885297d7 0x7a2645c4090c31 0xfdc1834c8d8172 0x324636986fa991f) (w 0xd3a649c40b0a59 0x325e1fa8c958d9e 0xfd264ac3f11929 0x2bc0064c998a22)))) (q (q (q (w 0x190431a82529937 0x1a9419c86c6993b 0x1b3c1fa4c9f8d3e 0x12d410085e09943) (w 0x1af418786a09947 0x329e204852c994b 0x472654c0610929 0x1adc38f4127824e)) (q (w 0x743f083fc9957 0x14ba3c5c60b0f16 0xfc42df47e189be 0x18b4119860a8b7f) (w 0x32be21b8494995b 0x942658c3f70c11 0x119c5994cb3804a 0x32de0458494996b))) (q (q (w 0x1cca65cc4f90a51 0x1a324d1c32d1346 0x18d450a8cbb88d2 0x12e456b4cbd8972) (w 0x12fc31f8bb495af 0x12fc59a4cbf87ea 0x33061368694966b 0x102450a8b6d092d)) (q (w 0x330e2008b7c96db 0x2ed240ec4691039 0x207451a4cbb9976 0x2df42128bb4903b) (w 0x331625f83ef0e12 0xc722bcc4670af1 0x1f64433431d8f62 0x19f43da85e28f63))))) (q (q (q (q (w 0x18243118bb4998f 0x125c24a83f7088e 0x14bc24785809993 0x333620d86089997) (w 0x2e62667c2890cad 0x143427e4cd1849e 0x335608c8b5099a7 0x26ae30c842f1355)) (q (w 0x1bfa438c8710bc5 0x316a66bc63d071a 0x99412844038806 0x336623783f498b7) (w 0x12d42e187b50d05 0x3376312868299b7 0xe9a66fcb370be5 0x15cc2924ce18f92))) (q (q (w 0xfbc2118b7c8ae7 0x33963358c5899c7 0x17cc2f885571435 0x33a63f7883e99cf) (w 0xe9a675c5451435 0x11cc3464ced8ec2 0x18d430c4cef87ea 0x33ce25b8b1e99e3)) (q (w 0x312267ac6ef0d19 0x27dc2ef4cf7896a 0x145c36c49f78b2a 0x33ee1a886f899f3) (w 0x204c51687351819 0x33fe0bc856c99fb 0x32680c5951955 0x1940064d03831e)))) (q (q (q (w 0x341e1e387209a0b 0x102c296850d135d 0x131c24a4d0995b2 0x30424a4d0b815e) (w 0x5ec0bf87549a1b 0x5f40c087529a1f 0x16d42d883f49a23 0x19a268ac5ed1a27)) (q (w 0xb5462d4d1788c2 0x162c5ab4c5b804a 0x346e2fb8c6a9a33 0xb7268ec0b305bd) (w 0x1a2c16f4d1f85f6 0x348e17a82dc9a43 0xb82692c0c10931 0xb82693caed04aa))) (q (q (w 0x2b4c1704d298052 0xca43594d2b85be 0x34b6121861a8653 0x34be0c9820903d1) (w 0x114a698c0c9092d 0x1ec43624d3388ca 0x4a40cb81ca8d8b 0x1bb44cc860c8f63)) (q (w 0x74269ac6251333 0x95269bc1cd0222 0x10ec32a4d3984d6 0x34f6013852c9a77) (w 0x1a4a69fc24305b5 0x5e43ed4d41856a 0x5cc2e781dc9a87 0x351e02f800c9a8b)))))) (q (q (q (q (q (w 0x23126a4c22d05c1 0x26745844d4b8402 0x124a3edc3c70fb6 0x125a4cec40b016a) (w 0x182a6a6c40b016a 0x354641d8d4f90e6 0x12644b5805f0b01 0x1bda6a9c44d0922)) (q (w 0x31ec1a7455d8aba 0x31c0064c7b8e92 0x216434f4d558182 0x355e17a8a8c90b3) (w 0x6a40064d59844a 0x8b46a84d5b8356 0x124459a89de9aa3 0x2c74142898493bf))) (q (q (w 0x3576669852c930b 0xa626afc40b15b2 0x34ac6938255044a 0xda26b0cd2700ca) (w 0x34cc24b4d638712 0x5a26b2c48b1a67 0x34aa097c12f0702 0x125a6b3c2e100ca)) (q (w 0x2b6424589eb93d6 0x198c38e4d698816 0x35b627b8b1a9ad7 0xdb26b7c97f0dcd) (w 0x26b40064d718496 0x35a60648d689ae7 0x349a6bac15f0441 0x125c24a840900d2)))) (q (q (q (w 0x188413582509aef 0x11a424a4d798c32 0x167a6bdc9e1146a 0x13e461d4d7d822e) (w 0x2b64286852c9877 0x17dc32b4d7f8816 0x294e52983a49b03 0x188256acad50ca9)) (q (w 0xfdc3074d838812 0x361e0d281e89b0b 0x35e26c4c40507e9 0x99c5944d8b8812) (w 0x2ca66278253044e 0x2b026c6cd5d0a5d 0x2272118c2390462 0x2b1c3514d8f85d6))) (q (q (w 0x364e3d482c89b23 0x2d426cac31706b9 0x27ae2048a7313d6 0x365e2868523135d) (w 0x187a6ccc4490929 0x10bc60b4d9b8812 0x1cbe3978c6e9b3b 0x14bc2948027162d)) (q (w 0x2ca40128c4e962f 0x36862988c2c9b3f 0x368e01280270c41 0x14a26d2c11b0a51) (w 0x36a62778da78a2a 0x330e1f789d71985 0x252a55dcabb0e39 0x109424b4dab846e))))) (q (q (q (q (w 0x186a6d6c4bf176a 0x126c59f4daf8c6a 0xc341e083a2967f 0x16c40d74db187c2) (w 0x31454e4db38be6 0x2c861168b20953b 0x8fa6dac2bf0455 0x1a826dbc74b0f26)) (q (w 0x18fc3464db98bf2 0x26405388969b77 0x239404a88a09b7b 0x12ac3414dbd9b7a) (w 0x1e963d282ce9b7f 0x331a526ca4d11fd 0x2a3a663c745094e 0x8dc5144dc1814e))) (q (q (w 0x370e3fb89229453 0x227a6d5cdab1209 0x371649288e303f6 0x17b42f981bf0b89) (w 0x371e2538482837f 0x372633e84a71241 0x1e325afc74516bd 0x29c4714afd95fa)) (q (w 0x2e2c2b74dcb9242 0x2e2e39b87350b16 0x1e6e14587530f35 0x237a6e6c0c303d5) (w 0x17c5ee4a07940e 0x14a25eec2dd05b6 0xf9447e4dcf8232 0x1c2c1984dd187d2)))) (q (q (q (w 0x2e043744dd38776 0x281e6e88a069bab 0x15de2bb850f09f9 0x10fc58e89b30905) (w 0x46458b4dd18956 0x1cd455d86e69baf 0x3766146822a9577 0x24426edc2f517b9)) (q (w 0x377e5138ddd8e0e 0x35ba6f0c24906dd 0x1c6c49388810c4a 0x2334170858d0496) (w 0x3784006819b00be 0x1c344918735076e 0x196c385892b0d6e 0x1cdc39a8dd09103))) (q (q (w 0x35bc6aa89209adf 0xb8c179808b113e 0xeec1b182db05c2 0xe2449683711102) (w 0xe141158a791bb2 0x377c49789c70702 0x289c488870d1246 0xb6c1b183ba9103)) (q (w 0x220449482f51bb6 0x29e451389111bb2 0x271c1c083850456 0x37465fd860e9103) (w 0x19646ab4de392e6 0x21ec606871b1252 0x163449385f91bc6 0x2334116824b0d6e))))))) (q (q (q (q (q (q (w 0x65c1b7892b1246 0xeec385870d0232 0x24b439a88810656 0x289c4888dd90712) (w 0xe041c2822b14f2 0x22066ef892f138e 0x2aee32d86251575 0x1adc4938a8d1252)) (q (w 0x1c2c16d892b0496 0xef415a82bd125a 0x8ac6ef892f1102 0xe241c289111bb2) (w 0x289c53c89c70702 0x30c006488186e2 0x23d416c8bad1aaf 0xf7419783e3040a))) (q (q (w 0x377e399836f1222 0x83443d8d011249 0xeac35081e7110e 0xef439a836f0616) (w 0x24441e888cd0d6e 0x17e416d88f507c6 0x249c3888ddf1256 0x8ac15a82af125a)) (q (w 0x79c0c78bdc8757 0xf741f1820511ea 0x11bc33a43dd9222 0xb6a680c68f0d2a) (w 0x2aac13683db075e 0x2aae1a48a4d0722 0x220455583850755 0xf721d5c3490e22)))) (q (q (q (w 0x2aec35b892b0e16 0xad415e8a8d1252 0xeac133822b055e 0x1c444408371125a) (w 0xeae1a483bd124e 0xb6a1eec0c315d5 0xabc15a83dd04aa 0xe241c68a4d0456)) (q (w 0xeae44083490756 0x35bc1eec70d1245 0x22c527889f1252 0xb8417182f305ea) (w 0x29341158dd905b6 0x2aae47f83e11222 0x110c1fc86bf0b55 0x12145e886e70876))) (q (q (w 0x213c52b897f1b8e 0x196c3128b5f109a 0x213e25487370e6a 0x24944278d011251) (w 0x3444f81010fce 0x22c06180b7149e 0xdc416d82df0526 0x244452687111102)) (q (w 0x9b411288ff07c2 0x213e1c6892d04ea 0x249a5e8c43f1245 0x14c40b2484f909e) (w 0xc244ee820b0066 0x22024eec2e31252 0x12a45c54ddf83d6 0x2abc4904de3887e))))) (q (q (q (q (w 0x8340ae89251bc6 0x248c4668ddf03de 0x227c0b781a70326 0xd2c49689dd05f6) (w 0xb7c1b889270452 0x22044278aab0716 0x293447f83e11222 0xb84149800d03da)) (q (w 0x23fc1f089111102 0x2f46ab49dd949a 0x220452689dd155f 0x17e42c4883c93bb) (w 0x7b44958923149e 0x137c13d870b0e1a 0x67c08e89250776 0xd041a589dd0fce))) (q (q (w 0xf84488884f1556 0x249c440873711fe 0x21b46ea43ab8756 0x1adc2fc86a1110e) (w 0xc2c197811b1256 0x24b449383710e6a 0xeac1b783ab0712 0xb7c1478d568fcf)) (q (w 0x7b2427c2f505b6 0x12a42f049dd955e 0x233444f89250b2a 0x7bc102820b041a) (w 0x27f40f68a4303ce 0x1adc2fc86a110be 0xf8c48887331256 0x1cdc39a89dd11ea)))) (q (q (q (w 0x1a8c2c68bd290bf 0x64c4958923119a 0x5bc39b8733034e 0x1ff432d8b769557) (w 0x213c2c4856d1252 0xf8c27a88f51246 0x137c5558911189e 0x1cdc39a85310a52)) (q (w 0x81423e4aab82de 0x2abc49481eb1576 0x2aee1f188f5109e 0x24443998db91255) (w 0x1ba443688871576 0x2aae42f87351556 0x82c4668cf7113d 0x7ac32d81ef040a))) (q (q (w 0x23d44278aaf1252 0x24ac399891107c6 0x1cdc39a8aab0d6e 0x1a845fb856e909f) (w 0x1adc2fc843f0b1a 0x64c4958923119a 0xf8c4888733034e 0x1cdc5218aaf11ea)) (q (w 0x8344924aab82de 0x217c555884f03d6 0x24b43f3836f0616 0xe041c483850456) (w 0x249c44083710756 0x7ac08c8aae8757 0x30b430647e783ce 0x200c36f8829109f)))))) (q (q (q (q (q (w 0x16340bc856d16ae 0x8340af88cd124a 0x23d43f381ef040a 0x137c488892307c6) (w 0xd8c359870b0e12 0x8b444087370e6a 0x1b7e35b892b0d6a 0xf8442fc70b1221)) (q (w 0x1adc49586df11fe 0x1b7e1d585fd124e 0x248c6b28de31241 0x69c466889f124a) (w 0x814105820d02de 0x1c6e681ed03de 0xf8401489110186 0x2aae52688ff04aa))) (q (q (w 0x2aee1d582671102 0x8345f38adb1251 0x162442e892515ce 0x1cdc5ac869f0b06) (w 0x14bc5968b1896b3 0x249c2fc8b5909be 0x378a58cc43f08f6 0x233444f892502f2)) (q (w 0x7bc102820b041a 0x145c021816496b3 0x1acc08886db07e2 0x7ac3f38aaf016e) (w 0x23d41248b5903ce 0x24ac385891107c6 0x220436e82671632 0x1b7c1d58abb06c6)))) (q (q (q (w 0x14a258cc7110bfa 0x3241294b7782be 0x33de0f58add17a7 0x267a5e9c02517a5) (w 0x1c7c31684af0792 0x204443d86e70bc2 0x1ff429b853312fe 0x5bc2b68b571002)) (q (w 0x137c2c68bd303da 0x2ddc466889f124a 0x7bc102820b041a 0x1cd458c892119ee) (w 0xa7444083710e6e 0x2aec13383810456 0xf2649386df0756 0xf8c257c24911e9))) (q (q (w 0x69c0d28911001a 0x47236fc9ad03da 0x68452a815309ee 0x1b7c0128253155e) (w 0x2aec1b183c91246 0x54e1d582671102 0x2aaa1e4c2011bc5 0x99c0a9892d0712)) (q (w 0xe420a9c8810756 0xeae133834106c6 0x23fc12683e11471 0xf8c48846df949a) (w 0x92c12788f5148e 0xf8452389109557 0x2aac52688ff049a 0x120c21f83dc9557))))) (q (q (q (q (w 0x12a42f0881114ae 0x7b42ca808b149e 0x2444466889f124a 0x7bc102820b041a) (w 0x1cd447f86df07c2 0x22040a98aab0e6e 0x12a421f8a588dbf 0x248252cc7370e6a)) (q (w 0x1c344918a59194e 0x227c49289110b2a 0x8340af83e3119a 0x22c0f782050416) (w 0x92c0f681e711ea 0x54c4408aab0dbe 0xf8c19589108dbf 0x32452188f506de))) (q (q (w 0x15b255dc921149e 0x1cdc40887fd1776 0x2aec0f6816f0b2a 0x270c4884b199242) (w 0x291c5ddcd2b16ef 0xaa54eca9d16aa 0x6840d2800d081a 0x126c2f08b191246)) (q (w 0x248455d81ed153a 0x10362ca87370e6a 0x2eea54ecd2b11e9 0x378c49181a7034a) (w 0x227c20681ed02de 0x81446681ef0416 0x2eca55dc20d124a 0x204452b8abb03c6)))) (q (q (q (w 0x165420684a90bc2 0x574466889f124a 0x814105820d02be 0x220439b873503de) (w 0x79a0aec6df02a6 0x1884013840d948e 0x1b7c0ae87330bfe 0x28e20a9c88102a6)) (q (w 0x24440a98a4d0186 0x79a0a9c88102ba 0x2abc51cc36f022e 0xf841f188ff11ea) (w 0x220436f815d02a6 0x1b7e5578a4c82a7 0x7aa55dc6b71255 0x54e440815d02a6))) (q (q (w 0x2c5a0aecaa91199 0x2aac4934b198c02 0x99c16d4b199632 0x82c5f04bbb84da) (w 0x2abc6b389dc99ef 0x355e4d0880293bb 0x14a4296880f07ee 0x57c46689250b16)) (q (w 0x7ac0f68205041a 0x2c6a407c5f91102 0x3244908b590fce 0x92c1248927101e) (w 0xf8c47a8881045a 0x3245ac8920901f 0x2c08b8d2b03ce 0x23d440789dd06de)))))))) (q (q (q (q (q (q (q (w 0x2444495892307c6 0x220438387030e0a 0x3762407c153125e 0x220617082df04da) (w 0x203c47f83e11bb9 0x5920a9c153125e 0x162c52c4037806e 0x27763368d58901f)) (q (w 0x2d66136826705b1 0x375625484b5126d 0x377e2c4858b11b9 0x22744658de31229) (w 0x68c0d28de39226 0x6846f14de582de 0x3794006816f033e 0x2f265e48b169bc7))) (q (q (w 0x167a6f2c4f50361 0xdbc16b8aab9556 0xdba6f3c00d022e 0x37a600681171556) (w 0x37ae1108547072d 0x8a41b781eb04ce 0xe5c25d8c589bdb 0x8a41588ded01f2)) (q (w 0x10441688ae504ce 0xa64211836f0496 0x14bc294818f1bd2 0x3408b8de70232) (w 0x14fc6bd4de782a6 0x104417d8d751626 0x35d629785290846 0x24b46ba8d351251)))) (q (q (q (w 0x1cd4493822b0706 0x99c116818f06e2 0x14bc1fb85290a62 0x45c1b7824b0232) (w 0xbcc6f54d3583d6 0x54c16e8d350452 0x45c1b78267031e 0x379c00681190a52)) (q (w 0x45c1b78aab03d6 0x92c0674d35801a 0x2d445e94d75962e 0x99c69a8b1917a7) (w 0x3408b811906de 0x284621f8a109633 0x11e432c8703125e 0x1cdc39a85eb0bce))) (q (q (w 0x1cd468c4d35919a 0x249469a8b369a33 0x14c428684fd1a32 0x248c46684df03de) (w 0x6fe38181be9a6b 0xbcc49683830455 0x88468c80f90a76 0x108427e81bf124a)) (q (w 0x2b9420883ef07e2 0x23344918d350a5a 0x54c49088b91222 0x644033800b02de) (w 0x7ac0f781a500b2 0x137c1338b1900be 0xd8c555824b1636 0xe5c5c781ae837f))))) (q (q (q (q (w 0x130c29483090452 0x2f7407982210bd6 0x92c0df8b5512da 0x19400581531556) (w 0x17c0f5819100ce 0x6fe1b182671632 0x2aae4a3853b1179 0x1940df82e116ed)) (q (w 0x1d220dfcb1900be 0x36742f686f70e4a 0x37ac29684111882 0x261a572c3970442) (w 0x367432449878956 0x2e3e0a686949633 0x1cdc39a84a914b5 0x24ac3e1892694b7))) (q (q (w 0x12a45d987eb10e6 0x14b41fb8cb90e6e 0x14a408d836f045a 0x92c44f8921124a) (w 0x2dc294811b06de 0x7b405e800d0192 0x7b405b889e8f87 0x248269ac1bf1a33)) (q (w 0x46c29783f714b6 0x14c40f7824b06de 0x261c54989289af7 0x22e44908927125a) (w 0x54c1b887370abe 0x2c5c27781e703de 0x2794387498783da 0x152c110822b07ea)))) (q (q (q (w 0x99c16a89870706 0x13bc08d811506de 0x35ec58b84f709f2 0x2dc0f3808b02a6) (w 0x34d449281ed0192 0x7b405e800d0f86 0xa6469f47c3837e 0xd041cb822504da)) (q (w 0x120a4c3c24b06de 0x1bb44368a57087e 0x2e3c49484ab0c4a 0xdbc13382d51632) (w 0x249c27b811b1246 0x151c4968987162e 0x1cdc39a85310a7e 0x2f4045815306e2))) (q (q (w 0x2dc44f80c91242 0x20a4306498783da 0x24a42b686251006 0x1cdc2f68b8f0b06) (w 0xe0c5724d3582f2 0x31046ce8d35125a 0x92c16a89270822 0x248c1b7822d04ce)) (q (w 0x13dc277811b07ee 0x14a42968cb909be 0x1f0c10488cd130e 0x32405e800d1222) (w 0x79c0f68153016e 0xdba0dfcb77037e 0xe5c12487c38682 0xb7a4c3c15316ee)))))) (q (q (q (q (q (w 0x9b41338b770186 0x30c6954987930e 0x6fc0038b770492 0xf861f088fe837f) (w 0x162c4654c419222 0xfdc52d4d35922e 0x296e294852f0a62 0xb26bdca570905)) (q (w 0x20842fd402d8282 0x10fc23f41418eae 0x379e0c781e69043 0x31026f4c4f91635) (w 0x2abc0f54ded837e 0x37b46f8ca3b1bdf 0x2cb40148d5c9be7 0x69c38582e11beb))) (q (q (w 0x68c00683b903da 0x37de6f68aaf03da 0xd2457283d10455 0x35d41dd84ef09f2) (w 0xdbc133824b05ae 0x2b9600580090656 0x346209bc1370a51 0x34666f68df7033e)) (q (w 0x4da6fcc0c303d9 0x37e40068153076a 0xe4a6fdcded0526 0x1fcc1c74dfd82a6) (w 0x1b646fe82210a8e 0x37b438380d302a6 0x12ac32d8bd89bfb 0x248c4978929087e)))) (q (q (q (w 0x10445cd87370e6a 0x14b43118d9d07ee 0x293c11085470dee 0x2f661a680d302a6) (w 0x15ac1fb8bd71005 0x37f45ec839297af 0x1c3468c81530e0e 0xb5c1b780c91bda)) (q (w 0x13e4277811b03da 0xa4c6fc800d1bf6 0x2f666f683b91bda 0x24bc52cc58914b1) (w 0x31b44928a4f1246 0xb5c006808b0e0e 0x8240c98df903da 0xa4c68c81ef17b2))) (q (q (w 0x37b46f88ded0e1a 0x293c52d892497b3 0x35d46364a5b8116 0x151c52d4df98012) (w 0x34c2948df90726 0x37cc52581ef1a32 0x37b40cf81ed0192 0xe3a525c1531bee)) (q (w 0xeec1a48bbb15ca 0x7b40648a4b0236 0x2f646f98df7033e 0x37b40a98d1901a6) (w 0x329c37a8c8a81a7 0x296e27783f49497 0x170415e8479026e 0x83c06f80eb07be))))) (q (q (q (q (w 0x292c0678455040e 0x94c0f683bb1832 0x24005819f1476 0x1c2c2ff870d0e0e) (w 0x1bda06fc267072e 0x1444286852d0c2a 0x37ac29443df89fa 0x94c00683df0156)) (q (w 0xf440f381ed004a 0xe5c385870d0762 0x37d400643b184ce 0xec41dd81a307bf) (w 0x99c0a980df0456 0x1c340698a4d06c6 0xf7a06fcded0e16 0xd241dd81a3033e))) (q (q (w 0x37b4386870b01be 0x37e0698a4d06c6 0xec605580b10019 0x29341b783ad1bd9) (w 0x9d430d43df81a6 0x2b962948b171bd6 0x186c5cd8275072d 0x14b42f6841109b6)) (q (w 0xfcc288850d0a1e 0x2fc57284fd07e2 0x35745e44ae5800e 0x2eee00680c5004e) (w 0x2ffc38685ff15ca 0xec41b783410e66 0x37b40a980df18da 0x2eea572c0d3149a)))) (q (q (q (w 0x2b940f381a3034e 0x293406f8c6d0e66 0x7b2572cded01a6 0x37b45728bbb876e) (w 0x37c0698a4d06de 0xdbc5dd8dec95cb 0x2f260698a4d01be 0x15c0f381cf0441)) (q (w 0x14b4013800d0346 0xec428685130a1e 0x1bd41cb4bd989fa 0x2c5c2ff861b04ea) (w 0x14bc013800d017e 0x2f243868bd90a52 0x31b41a083df15ca 0x37b406f873306de))) (q (q (w 0x37e0698a4d02a6 0x1841efc0270019 0x34596836e95cb 0x2b940f681a30766) (w 0x81c6ba43b38a5e 0x4dc0f6826717a6 0x67c51d832b18da 0x4de1d980090016)) (q (w 0x83c07585c108f1 0x292c0678455040e 0xe5c60c83f50562 0x17fc14b82290566) (w 0x22440f682670e0e 0x31b427b84ef09f2 0x2c0cf8a3b0656 0x293406f81370012))))))) (q (q (q (q (q (q (w 0x4de0a98ded01a6 0x3401283b506dd 0x293406f81ed00c2 0xee409b8ded01a6) (w 0x7b2069cded01be 0x33c0f640df804e 0x23442ca8948826f 0x2c1449c42b19bbe)) (q (w 0x17063858d8c8767 0x1d662f787590b89 0xb82448c5f9120d 0x80440749398772) (w 0x11d623a8086901f 0x1712572cdf11499 0x2a52582c3ef07e2 0x93416f4a958562))) (q (q (w 0x2b944e34bc99b46 0x1c2c2ff861a95cb 0x132c26883f497a7 0x2ffe17a822a97b3) (w 0x10bc5d04d1985f2 0x1bfa6bac6f90df6 0x1b6428b83f11742 0x117c43c4ba19aea)) (q (w 0x19f4152825f0676 0x1cf433f871d0e36 0x1c6e1f984d888bf 0xa6243cc4a70bc1) (w 0x19fa6c6c2df00c2 0xec0b24ddf8c4a 0xfc40a686369bd7 0x37b631a868e8c6f)))) (q (q (q (w 0x27fe2e6843f13fd 0x1bda6f8c14d0bd9 0xd2437c4df38da2 0x239a6fbc6d10e62) (w 0x10fc2b74df9887e 0x37f626983f49bf7 0x104242cc8590c11 0x37fe27e852d0012)) (q (w 0x2fa639e865b17d1 0x9d4700c42f0c95 0xa143294e038dea 0x381e2c488e69c0b) (w 0x6ca704c63d0c35 0x1e7c4924e0b80ce 0x16e41ec87309c1b 0x17e44d087389c1f))) (q (q (w 0xf8c0bc8bc09c23 0x2f060a9816687c7 0x14a2709c42b0c95 0x1f9e2988a270fce) (w 0xd1c355811b0665 0x191c34582dc8d57 0xfcc26d4e158856 0x2c1c2084e1787e2)) (q (w 0x13f411483f10612 0x2f7435785770666 0x19429d8925041e 0x3449681ed034a) (w 0x92c12486fb155e 0xdb4355811b0482 0x6fc296852906d2 0xe642988a271172))))) (q (q (q (q (w 0x14a20dfc7e707c2 0xd1c1b347e78d56 0x386e426867c9c33 0x1cc270ec06105b5) (w 0x387e1f985af0ce6 0x6fe1cc81bf16ed 0x2f040f581130ff5 0xfbc21387d28ff7)) (q (w 0xdb412082490086 0x388628985289783 0x8145e081690a3a 0x1fec1b485310416) (w 0x31041b683690492 0xe645bb81530a62 0x35da0dfca27037e 0x387416f451d8182))) (q (q (w 0xfbc4b78a008ff7 0x130c26a8dbc9783 0x9c413582de9aef 0x388e52381ec9c3b) (w 0x1c3a6d6c3ef1b59 0x882712c0c91c46 0x3892713c0f31306 0x13b457582b90e62)) (q (w 0x6bc58985110612 0x3cc26184b70bd2 0x25b2712c0c903d6 0x3402714c3ef08a6) (w 0x7c46444e2b8c82 0x17e46ab85709913 0x24026abc737087e 0x1d52716c909094e)))) (q (q (q (w 0x1a22717c7dd0136 0x146c39746898572 0x15de08c85768e5f 0x2e8a527ca4f138d) (w 0x1cf458e4ba38b9e 0x1ec61e787b0963b 0x32aa718c4bf1b75 0x1cf45844cab8e76)) (q (w 0x2d062e68b409613 0x2ec25f8c5cf17e1 0x17345dc4bb18ba2 0x27262e789c89773) (w 0x331a671c42919c5 0x1d1443c4cc78b92 0x31460048c5090f3 0x14725f5c74517d5))) (q (q (w 0x1cf43ed451d800e 0x38ae1128e2a8fb7 0x25da4d3c741134d 0x173441e49778e76) (w 0x22163a28884907b 0x372254fc5d1153d 0x1d0c4384dc98e8a 0x1b7e36f89c690e3)) (q (w 0x272240bc745102d 0x152c59143e587ca 0x371e2e48dc69393 0x21e22e0c70d0b81) (w 0x1d0460648798b92 0x22162e48884981b 0x3122435c5cd10d5 0x3246b24c498e7e)))))) (q (q (q (q (w 0x261639e89849acb 0x2a2339c2b30ce5 0x313a3b3c74f0ece 0xbec5c74e338492) (w 0x38de2fc860a9c6b 0x2b4a5dfc007177d 0x125416f82e100d2 0xa430a8d3895a7)) (q (w 0x1cdc39a89f69c73 0x24f425488ae93ef 0x225425488ce9c77 0x38fe15982989c7b) (w 0x1940f64e4180d2 0xb6c3fd8e3e9c87 0x39161f786749c7f 0xb7a723c0d306d1))) (q (q (w 0x1ba2724c08b045a 0x34c51346e99576 0x7b40648b1a9577 0xdb408d81170496) (w 0xf8400480d306d2 0x392e1cc8b77144e 0xb741248e430019 0x2ddc7258aaf05be)) (q (w 0x392e1f08399144e 0xda4006811b1635 0x137c58d4e4d81a6 0xccc00482529c9f) (w 0x394e208852c9ca3 0x395612582411519 0x35d2722ce450c91 0xcbc1b74e578496)))) (q (q (q (w 0x2d2272dcaaf1cb3 0x194a5a4c325065e 0xdb272ec92f0cb6 0x6840068249130e) (w 0x2ddc51383e1034a 0x34145ee49878732 0x397e0ff88cc9a0b 0xf82730c06517b9)) (q (w 0x30e43254e639c9a 0x1efc1be4c398c36 0x18944b247bf8ede 0x30f40f34e6592b6) (w 0x2f40c881e89ccf 0x39ae0058e4c9cd3 0x143405e8b2f09f9 0x92458d852d1c9a))) (q (q (w 0x136c2f64e4d8496 0x39b61f883f30a1e 0x32737c6350df1 0x320a738c36d0492) (w 0x248c0bc8c838b16 0x81c4668e71089a 0x1cd443781eb03de 0x2dc1f081bf0e6e)) (q (w 0xbcc1158a271242 0x10dc72589c305ee 0x227c4908b3d1576 0x12d425389c3144e) (w 0xe738936 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(16,1035923583082487945),(22,46524764892700989860755427303318700039),(24,17833685210871661313736710),(27,7969898751338826858631),(30,954875282531164297),(32,95),(65,15435980899),(105,12416442431),(111,109412078534791),(135,130869245464505973024653331),(144,123709555384480),(147,7859258829188887683219),(151,7969952807180618113160),(155,62266099893248066233385094),(160,4206317070397085155368),(166,132506252378321),(167,720663361889640587),(169,12416393279),(174,87421510426652),(214,981886983952629915),(215,123709286916303),(223,5973205051),(224,121508115734677),(226,121508719665298),(236,131953275027600),(242,716157013416091787),(273,222104838832168),(280,31131758528153741401669642),(316,1532018),(341,128452353101016640017219596),(344,1135026963334570077),(386,136904768684149),(387,1612351895497400390),(398,14757656497436332810258),(404,9003105606938620502163),(423,9187577558973267247304),(457,136351858475160),(458,616566683083077915697698963595),(469,136351858450599),(472,87420973490319),(473,9298248997517256466510),(484,29319808788895179749933073),(494,1531994),(495,109411206029450),(496,12214329403),(497,316941063208429071974319644701),(498,10551947470165694996494),(502,220457719136328),(513,1121523315976560841),(518,102815075917958),(540,34759974995184208725999622),(544,16711950546),(559,63145794036037720617211347521329856569),(570,995390085313699978),(574,85770296074299),(576,233653469265962),(581,932356186829086879),(599,100616522227758),(606,1035929630799093894),(654,936862534161784971),(670,4427619444241717592088),(682,136903761952921),(686,9298280542513307295960),(697,995415928669298886),(699,133055739748507),(700,121510196502728),(701,12482633771),(719,1035928531555958918),(723,139103053766856),(725,3099395317538511470598),(732,139103053611165),(735,8265136760399987286172),(736,13289087122),(737,106389641527148872540094481),(741,10551974489564368805902),(777,9187528014429362528439),(791,13577348635934796931113),(795,1135039612752502985),(818,111225898334040836526440525),(825,131957301805227),(836,15906513073),(853,134704335896755),(866,62476312257366017395436919340032163912),(868,1139547611231748312),(877,1135043461982617785),(879,100065357193279),(884,113647955844436297746415672),(909,8265100726655300206736),(919,134706416558269),(921,133603213631654),(924,233105055793214),(931,213856219643910),(932,9298280542513307254996),(933,216055242899462),(934,123705729695897),(935,218254266155014),(936,213308745809960),(937,222652312666118),(938,224851335921670),(939,224853617901608),(940,76170628652458287555674268),(941,123709823721632),(942,8043730777923791315082),(943,3514655),(944,3547451),(945,1013397337668722827),(946,3186959),(947,23575750664013640577925126),(949,3514641),(950,3547409),(951,216057524879400),(953,3547417),(954,3186971),(956,3547421),(957,3383583),(961,136905573728409),(962,3547423),(963,218256548134952),(964,220455571390504),(965,7261360160768925166130698052501575),(966,237503102304318),(967,3187043),(968,788217906391629963),(970,3350823),(971,3186987),(973,17531121683048928624328710),(974,3187015),(975,16912490593),(978,38689094494803009225408526),(980,3547439),(983,34456378341592113233592338),(984,8117409665079062012051),(986,3023201),(988,38689094494807957900247062),(990,3547447),(991,2103172047373022330904),(993,101717107974310),(994,16309248216),(996,2842939),(997,13208332681418425950255),(999,136355079839911),(1000,3252597),(1001,13691830425),(1002,218258695880776),(1003,3318099),(1004,222656742391880),(1005,37783101241481424533692442),(1006,224306009833544),(1007,557139818393957665187208216715),(1008,1622099),(1011,134704671441075),(1014,3481935),(1015,3514703),(1017,136905573990569),(1019,4612122917624927993888),(1021,96768768655499),(1022,3383643),(1023,2842911),(1026,3514715),(1031,29319808788895179749859342),(1035,13577312604388663763017),(1036,38689094494810157191938074),(1038,76171477306276165937881288),(1040,12322848429636101726278),(1041,1720521),(1043,2941263),(1044,3481959),(1051,3383659),(1052,770203507882049675),(1054,3615976219646072840234),(1059,200666509836360),(1060,200664362090536),(1061,76171477306276165937889480),(1063,1612407420834603046),(1064,3481969),(1065,517286693199637728055689100903967705489437),(1066,86745150360733360006561824),(1067,123709890977992),(1068,35063091988392191936053318),(1069,3039595),(1071,1990714),(1073,190773858123838),(1077,4722780864068645937214),(1079,101167352160403),(1080,299616552193190518950048956448),(1081,3449191),(1083,1085489020191482032),(1084,12987016787981905813536),(1086,209465555796030),(1087,38690238436163497690366014),(1088,6899915548466227757198),(1090,4169401060405654708286),(1091,3383667),(1092,6789122479188067098759),(1093,230906032537662),(1094,36573880323514957748928556),(1095,235304079048766),(1096,1035927977571672118),(1180,842269348727054478),(1203,133605361385670),(1204,95667176218673),(1205,14832836817),(1206,113813011112078),(1207,123709622419609),(1208,91276186993368266130579473),(1209,3383655),(1210,2548015),(1211,37783396492988639521259576),(1212,9150621011627119288416),(1213,9150666047626010296409),(1214,932357836364963985),(1215,3449209),(1216,316949224232533276310196650032),(1217,14564294809),(1218,309519164927507489408206364686),(1219,1117013114513514555),(1220,13872496542763753201752),(1221,38689205319407381657403424),(1222,227057741840446),(1223,38689094629935189986885658),(1224,1612416766616289350),(1225,936862535503691847),(1226,38689205319407381120532512),(1227,38689205319405182097276960),(1228,316949223900487379383126261798),(1229,36574286196931022469922886),(1230,936862535503716487),(1231,3099395317540793450536),(1232,1914086473058533414),(1233,8966153550553756844166),(1234,8486150848330982481935),(1235,36574286196931022201487422),(1236,3088695),(1237,9150666051479267909830),(1238,120407194755214),(1239,977397681265098894),(1240,316949224343263285846450257976),(1241,3023183),(1242,202868486029374),(1243,116562259992721),(1244,954876934080757899),(1245,3023121),(1246,91277699689437103546294314),(1247,157788509290558),(1248,2482463),(1249,11677458491),(1250,10603716663),(1251,12215107647),(1252,16711803081),(1253,11142112676136280776718),(1254,981898531575742554),(1255,123705729622158),(1256,38690238422645001287090224),(1257,14020088512500382261301),(1258,132506722082992),(1259,1712329),(1260,4612122917624525439038),(1261,3023207),(1262,9335169526511208620205),(1263,1085484072322023622),(1264,8892366588004559020166),(1265,91579599102934788543299598),(1266,9334975834338937225364),(1267,88521223381088),(1268,121504357154906),(1269,15503843470),(1270,29017651170518961222123548),(1271,1044962122311065775),(1272,136904768422041),(1273,1121523865665077401),(1274,1013424278857842841),(1275,309517654397539365418002808861),(1276,1121530463808848073),(1277,8855450584058294812829),(1278,3514721),(1279,4722776354421503148046),(1280,1085491219751575712),(1281,2744623),(1282,3449143),(1283,102266796490815),(1284,120407060603014),(1285,2892123),(1286,3416379),(1287,102814874558598),(1288,316950432973840415855202492445),(1289,716158662817759366),(1290,127007553347786),(1291,123709823385753),(1292,38689094494794762149904406),(1293,139103322218696),(1294,15101239494),(1295,3481903),(1296,93469629595694),(1297,120407194820742),(1298,10588710352276196573206),(1299,10603716667),(1300,316943783365179566349508534286),(1301,127005875388591),(1302,3416445),(1303,9187573042176412975271),(1304,13355929138811495735323),(1305,172077059768360),(1306,9150670557827942711496),(1307,213310893555784),(1308,824250002012627091),(1309,102815075917971),(1310,1139547611231617208),(1311,842261101919944838),(1312,14698610835),(1313,87420973473870),(1314,138554371711148),(1315,102815008776326),(1316,96217939001483),(1317,1121523315976560825),(1318,12215238719),(1319,100065155334207),(1320,113811198828698),(1321,153522700935649406041897353242),(1322,120407261962387),(1323,3383631),(1324,309514329630133963904732241934),(1325,116012168577171),(1326,1139543211977187537),(1327,3416411),(1328,16644055165),(1329,9335174030110500782264),(1330,16644055153),(1331,9335065927774847107184),(1332,2744607),(1333,198094285153421644000561152017),(1334,16644833409),(1335,76473708761179823231574216),(1336,1121528814205984976),(1337,127007486197902),(1338,1044962120432017583),(1339,1040432130981970062),(1340,11678236735),(1341,13208413754460270542886),(1342,66196252509633430609363084),(1343,842269899086741643),(1344,932347939015483531),(1345,232747236229651964539936358414),(1346,1085495067303862445),(1347,10551947470165694996502),(1348,14497259667),(1349,14295441555),(1350,9150670557827942449320),(1351,38689094494794762149871630),(1352,102816686727315),(1353,132505715417264),(1354,1135030266030686301),(1355,1080987070167130256),(1356,113643749973274493660627000),(1357,37783396492999085888569418),(1358,837760799686606894),(1359,279798327893830694733579763729),(1360,3449203),(1361,6494024117452704669832),(1362,132506721845357),(1363,114363101986951),(1364,87421711761561),(1365,9150566928848098377817),(1366,833263249520951440),(1367,96217938935951),(1368,932332543839166602),(1369,3039601),(1370,120410684883144),(1371,65289669010057027776749704),(1372,15200693644016407478328),(1373,12415655995),(1374,14496882823),(1375,916185041101049062167285293083),(1376,1918659564040838266886),(1377,1918673076490464280582),(1378,9298275992726473170974),(1379,3416435),(1380,1116994424494465176),(1381,11142112676136213594126),(1382,1612380482732572742),(1383,100616454479923),(1384,13651153631026661179442),(1385,7674777882052365959310),(1386,166583259971626),(1387,132505379938511),(1388,14094557319),(1389,1630371792168960074),(1390,113810192195719),(1391,111225898279992692725637137),(1392,109412682498185),(1393,1117027414004408500),(1394,102816552321087),(1395,3481963),(1396,32643727526974062936277018),(1397,103915594293390),(1398,96218677321870),(1399,94904919870141509616984090),(1400,1630362443702558767),(1401,3416427),(1402,2974007),(1403,72846045714492562034884760),(1404,1630366293939535914),(1405,4280162598437968822346),(1406,38689094494810157191938090),(1407,1085497268072218825),(1408,3187027),(1409,4206235996809310306322),(1410,1135028616763613340),(1411,1085491220020134095),(1412,1711436585461579836),(1413,134704738697416),(1414,136343267500057),(1415,113810125045895),(1416,1121528813870252208),(1417,123709152682188),(1418,112163810402442),(1419,126457931743375),(1420,136355080093864),(1421,126457931743366),(1422,1657393389933035568),(1423,136904298930380),(1424,12281339943),(1425,14497210569),(1426,15101190345),(1427,123708951331019),(1428,73148498426729119146459270),(1429,1794106),(1430,14094229639),(1431,120407194714246),(1432,12765709902292852490266),(1433,121510599164104),(1434,132505044336841),(1435,15101272268),(1436,14832779473),(1437,1080963428250878096),(1438,936862535503962271),(1439,132502963167313),(1440,12765561280205808721949),(1441,91268995047467),(1442,1013430876397363357),(1443,1135039612819579088),(1444,73448995856160252103032966),(1445,8523206506205483950226),(1446,8892375597952793968813),(1447,5756068777307792465944),(1448,15503868111),(1449,1906742119637174596216205915406350),(1450,114363102093451),(1451,316941969902793790644325449754),(1452,833262149740863630),(1453,87421443252366),(1454,986376289995956366),(1455,13577312604388730871887),(1456,61057026490673648194666635),(1457,1085494518957400233),(1458,871548476862227118711013711904),(1459,871548477747684348347361263641),(1460,1035925232752582790),(1461,228707009282110),(1462,1040451374650351820),(1463,15200693646216236204092),(1464,113810125045899),(1465,9187577559523492823249),(1466,38689094494809606832078874),(1467,12483674175),(1468,113813011087441),(1469,114363102478471),(1470,981899081869263046),(1471,15975159621249294188566),(1472,1720409),(1473,109413756493959),(1474,1121523865061089449),(1475,9187577558973267321032),(1476,136904298954960),(1477,240187873635572358946872336410),(1478,130307229155533),(1479,1085495068646342832),(1480,13208413754460270772294),(1481,100617193595046),(1482,1121523315976634537),(1483,1044962122311065769),(1484,1040455772629418119),(1485,1121530463808970968),(1486,94904034426425421198606367),(1487,62870046267194771252543623),(1488,623997044361407791257462669479),(1489,12765561280205473407007),(1490,891425031574052344718489616454),(1491,21269615559050743809829540848082346001),(1492,4462635249165255837419295248351370),(1493,87971601801355),(1494,10738720907),(1495,8486335540454718029958),(1496,86441110967250403264249873),(1497,100953275647418388070400079),(1498,1135039612819472588),(1499,9187573055923462799573),(1500,12765709898993511948317),(1501,102816350986382),(1502,123708816728209),(1503,981886983818403975),(1504,1085491218744606873),(1505,133603012305043),(1506,9298280541963484373200),(1507,229255422951498),(1508,1040455770549117063),(1509,9187573055923462873301),(1510,38690238436155800974508092),(1511,198094285153421643450671120401),(1512,14630379595),(1513,127558852501670),(1514,132505111232621),(1515,492728548786953075409384194062),(1516,123709286916241),(1517,940873120095320660024565923891),(1518,792729753094414482),(1519,198467486580808),(1520,87971601719431),(1521,123705729687694),(1522,1666430276203339874),(1523,132506252443808),(1524,4612194982366194303038),(1525,13577366650333038387279),(1526,103916265373864),(1527,1769555),(1528,12765709898993713274909),(1529,1035943925054292115),(1530,73148498570860252624249006),(1531,3039579),(1532,544757697290793403921059741836),(1533,1720391),(1534,14094033031),(1535,1085466478122492072),(1536,14496194631),(1537,827042477460491789297842208840),(1538,7627077366491404415415201427030088),(1539,179771359182854),(1540,1085466478122434705),(1541,132503232192657),(1542,14020088512500852465756),(1543,15503917257),(1544,1085494518957547718),(1545,132506655146185),(1546,15089792453708613804042),(1547,15638134985),(1548,136904701657289),(1549,1801502528748806162),(1550,132506990485703),(1551,132506990485680),(1552,4206317070399232958482),(1553,15503917191),(1554,12322848430735546228806),(1555,130305953980554),(1556,1139514621117661341),(1557,37480131907821365445066780),(1558,1769543),(1559,199018182058061),(1560,198465338834984),(1561,115154907121677145612156960),(1562,120409073909919),(1563,65289816507437976481112200),(1564,9150666051479267508390),(1565,8965919346878512832659),(1566,101167351947411),(1567,1085491220020101280),(1568,12483739711),(1569,1666447872617250931),(1570,205062408601640),(1571,121510733349021),(1572,309517654397566396361548759069),(1573,87971601793039),(1574,8560329705972183711912),(1575,1089973376687325330),(1576,1089998115900416135),(1577,118759538180231),(1578,16711999689),(1579,1121528814004502732),(1580,16711885004),(1581,100067437764751),(1582,76171514204273961841959128),(1583,9298280542513911234761),(1584,101716906614956),(1585,1139547610493149365),(1586,17531343052985563827470346),(1587,38689906390261073732845630),(1588,38689906390263822511915070),(1589,127008761233513),(1590,102816619479187),(1591,1135041812513849533),(1592,1139547610493419733),(1593,7969822195093433688209),(1594,1139547611365474472),(1595,797232803033186448),(1596,136904298832075),(1597,623997044361407791259610415304),(1598,1139514621654532253),(1599,139100905865373),(1600,842273747645841542),(1601,2596388618048149642761230625251354),(1602,132506990280785),(1603,8892393620597372199057),(1604,708130114515642441191771029529),(1605,127558852821199),(1606,932333094467485841),(1607,1612398075723972711),(1608,1121515068766748853),(1609,14497210503),(1610,9335174029561080512725),(1611,76473745650164371560169672),(1612,134704336044232),(1613,932325396946477190),(1614,9187564044322335940742),(1615,921139219441970303187357958226),(1616,1139547611365736648),(1617,871548477452536443168008413201),(1618,13651153627726985224245),(1619,15503917263),(1620,936862535503929483),(1621,14020088512500852293692),(1622,13208413748962376736809),(1623,114363101986891),(1624,1612398074985767010),(1625,819750800968704143),(1626,121510599155912),(1627,114363102478351),(1628,16309223571),(1629,1135039612819472587),(1630,1121528813870244045),(1631,9298280541962209190092),(1632,1085495067505270953),(1633,14631428297),(1634,1135040712935071945),(1635,34156139369260888915304480),(1636,7261726632732959085979889155498082),(1637,8117553796213210562703),(1638,13208332681419164295238),(1639,1630356946144419851),(1640,1040455772629557383),(1641,1089990971155439762),(1642,127007485812883),(1643,1121523315305160857),(1644,130306356682952),(1645,2596428235151942711924780267995153),(1646,111225898316026437949849648),(1647,123709018439840),(1648,12802319643320634392602),(1649,119861331747017),(1650,1139547611097571545),(1651,1139547610023592096),(1652,2974031),(1653,139103322218713),(1654,15975159623998677270554),(1655,8892375600151817486536),(1656,1121528813870399686),(1657,1121520016837714127),(1658,9187582063123053093072),(1659,87421443252359),(1660,1135041812513890484),(1661,1121523863249158325),(1662,106692315812008236470206527),(1663,104575551798932480008347677),(1664,1135039612819210412),(1665,716158662817693830),(1666,792729752087707782),(1667,114852675792881974466011165),(1668,13892698247),(1669,1085481323206942859),(1670,936862535503962251),(1671,1842004685268148230),(1672,1824007878944710662),(1673,123709890822301),(1674,1013428677374443677),(1675,13429788193594314203180),(1676,132503232192687),(1677,127006881423459),(1678,792729752825897095),(1679,1085463728873414798),(1680,8892380097151891718286),(1681,1085463729074946190),(1682,932356186829086859),(1683,8486322025257252274310),(1684,896312544523829383),(1685,837765749099577482),(1686,1044962122311000233),(1687,1013412731167154318),(1688,936862535235526815),(1689,8043712772873949134986),(1690,8264979100320718872634),(1691,8117414157133615882380),(1692,1049465169229701254),(1693,1630362444038250538),(1694,14496686215),(1695,1040428282691272873),(1696,1085497266528559277),(1697,11585118278274758598685),(1698,86441553689108172293513230),(1699,85221950218374),(1700,96218677100583),(1701,5829873742162616893457),(1702,114363102011527),(1703,1896072624640639014),(1704,1634898480936575074),(1705,8080651300866537078923),(1706,113811198722191),(1707,2332732147574122905174322905923610),(1708,9150670557827942441133),(1709,120409073868934),(1710,1089990970752680082),(1711,1089990970483818631),(1712,69520097636387947350704262),(1713,136901480038553),(1714,8043712770123626700938),(1715,837765749099683982),(1716,113811198828679),(1717,14020102025498824507437),(1718,1035948324644085894),(1719,309519165333412422422504808462),(1720,127005942538415),(1721,986375739099136134),(1722,9187577558973266985127),(1723,8892344068353730928655),(1724,8523413684433464967302),(1725,15237433987234829778958),(1726,8486326528306117238918),(1727,14295883911),(1728,199026838945834),(1729,127008761307302),(1730,1612398074918617126),(1731,986376289995833483),(1732,127007821758663),(1733,8523413689381267292294),(1734,6862981525173181964454),(1735,6862837375892594237487),(1736,1878064824006098994),(1737,15975159617400802197542),(1738,93695994050526330485137446),(1739,119311173279886),(1740,936862535705018507),(1741,127558852665510),(1742,1908937),(1743,73148498426729119146459279),(1744,729159),(1745,127008760782983),(1746,14496981139),(1747,14832804050),(1748,14832803987),(1749,8486511180284925698087),(1750,1135039611141693582),(1751,1121528813870399654),(1752,11585118260682304167978),(1753,8302030247448095752349),(1754,71333560143779537458888844),(1755,30829600828698431366184966),(1756,1666395641519857714),(1757,1121528814205796553),(1758,927828394320977935),(1759,111225898279992691517685777),(1760,316941062728683106823458512918),(1761,8043343419423005851680),(1762,123155906691105),(1763,12322934001327489499150),(1764,13577731441903123890273),(1765,113260301246479),(1766,96218006151303),(1767,14496784531),(1768,1612404122232569894),(1769,56826413423925238221193362),(1770,1080977166776803345),(1771,1035941174395953295),(1772,842272098110234792),(1773,8892118868581959295122),(1774,2072634),(1775,111225898316026438285582384),(1776,100617260753031),(1777,34230846180872707788684980973180764192),(1778,73450028905343130795131018),(1779,87971601817747),(1780,1094501167113855110),(1781,7969898751338826858641),(1782,1121528814205984944),(1783,96218006151314),(1784,1085491220020134100),(1785,1139547610493419701),(1786,1089990967799464071),(1787,9335174027362191507637),(1788,981871585487577118),(1789,12765570287955624976410),(1790,1085484072456257681),(1791,599232500292505204447992463560),(1792,1117024664621359272),(1793,131957033476281),(1794,1630362445313171503),(1795,8043492053604476100638),(1796,1121523315976249510),(1797,8043694749126906568850),(1798,16913268865),(1799,9335151509361906786461),(1800,38689869442727530151264294),(1801,1117024664621293736),(1802,70428415436174596618125454),(1803,1080981022584717456),(1804,1103483076057931942),(1805,15200693639618629533776),(1806,128104850071694),(1807,76473561182720885484126380),(1808,14497259669),(1809,102815008669830),(1810,4564081965852766095332230277881990),(1811,67707852726711707915002012),(1812,981898531710288010),(1813,1135044011469701289),(1814,8855364996965891448886),(1815,207996898847059396977672445958),(1816,1121528814205788361),(1817,8929061901823173083271),(1818,8892375602350840471697),(1819,1612351895497400358),(1820,128106460790951),(1821,9298086833846011830353),(1822,7600761199081552486428),(1823,1067455378080784550),(1824,130305752514731),(1825,94018915647627),(1826,76171477288263418171981992),(1827,100617260621887),(1828,96768767614991),(1829,11811676219),(1830,4908853215228470186745369776504895),(1831,126457662718035),(1832,599232499111751435999570624679),(1833,1035946675377078406),(1834,74962293209700666021634215),(1835,75264635363083714307678375),(1836,133602945056915),(1837,8965941874773059690639),(1838,1630441611157323818),(1839,85768416796697),(1840,792729752087707787),(1841,69520835402547761928200251),(1842,9298276032309361516649),(1843,828762947488833683),(1844,788217906391654539),(1845,69520835510645698730180671),(1846,72543851184605551442641040),(1847,1121530463808970936),(1848,828762948495360138),(1849,508960089643147323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39d600682491a55 0x294473a81171c8d 0x227c25589210192 0x39d64e183e10732) (w 0x39d405b89cf1249 0x17ca73ace731386 0x2f40f54e778862 0x24845aa81ec9cf3)) (q (w 0x39e4107889f0956 0x2f4739849b124a 0x24ca739ce751386 0x289a73ac8a50956) (w 0xd1c1b44e739ce6 0xf1c6554e798df2 0x255c31289629cf7 0x6fc39a898092c7))) (q (q (w 0x6fe7398e4b05c6 0x26067388c3d14a1 0x2a5c021854f186d 0x64471280f30442) (w 0x7b466181eb16aa 0x1c7218aed06d2 0xf8449089810192 0x289c33b89c31c96)) (q (w 0x2c6c3558e56952f 0xe641b4836d0492 0x11ec33b89c307c2 0x249a355c601152e) (w 0x270c1f086ab1ae2 0xdb416a8b2e8d57 0x2a5c0048e70952f 0x2f40d281ec952f)))) (q (q (q (w 0xf8472586ab152e 0x2aec4968a271386 0x2a5e21f85708d57 0x122c490852f09be) (w 0x30f44918e7100ce 0xfdc0f6816f130e 0x21343fe897314f6 0x8b416a86250d06)) (q (w 0x1cd46b8836d124e 0x392c17183e10e6e 0x1b745138e731386 0x92c49349878d56) (w 0x6fc1a0862506de 0xdc40a9826d072e 0x270c72583e1130e 0xb820dfc6ab0dba))) (q (q (w 0x1f0c1b646ab9c86 0xbe417a822b07c2 0x392c4e181bf1252 0x261e21f86568f87) (w 0x270c1f0824b0f85 0x23340f78b8a9577 0x6840c781eb1246 0x126c261800d124a)) (q (w 0x122c698843700ce 0x5bc0df89291386 0x389c0b44b2f83da 0x7ac1a281910442) (w 0x10c06983691302 0xf8426184210972 0xbe417a822b05f6 0x392c4e181bf1252))))) (q (q (q (q (w 0x320a597cb2f03da 0x391a61bc7370e6a 0x2cbc5aa800d0646 0xbd411583e11242) (w 0x270c0df892905f2 0x398a191c1ed1c96 0x2cbe191847b1576 0x8ac1f083251c8d)) (q (w 0x6fc49482f905ea 0x10420dfce4b1386 0xf8427e8e4d07e2 0xb840df8b1b1386) (w 0x2cbc0058065034a 0x11ec0f68abb1386 0x32473541bf8646 0x2aec1f081bf155e))) (q (q (w 0x162449741bf9386 0x6fc12487c28647 0x6fe51389c307c2 0x1121f0c5110a51) (w 0x2ec07c47c38866 0x2412983649387 0x289e2da8b3686cb 0x372042c085057d)) (q (w 0xc8411549bb9376 0x2cbe28886d89577 0x30f64b086b712b9 0x18943508ab30cfd) (w 0xd52559c7350bf2 0x146c63d41318262 0x320e31286e68a37 0x328a712c13d0ea9)))) (q (q (q (w 0xeea651c7370e6a 0x177a713c3cf0642 0xcb41b44e4399fa 0x1cdc39a8b669c97) (w 0x14bc2118b328e6f 0x12ac58e4b338a52 0x3936012836c96cf 0x32713c19b1c4d)) (q (w 0xbac44b4e579c9a 0x39167228d009cc7 0xda41b682451575 0x1cec43e8caa9cd7) (w 0x33e667c86fe90fb 0xc5c1af4e738df2 0x223c3f784869cfb 0x16862d08cde9cff))) (q (q (w 0x3a0604b89bf07c9 0xf94741c17111a1 0x2b544e54e8583ba 0x1a8256ac1bf050a) (w 0xc5c2fc8e0510b6 0x6fc1428ae890b7 0x24cc21f893e95d3 0x6fc1f388fc9d0f)) (q (w 0x3a2e26683f49d13 0x17ba741c1831d05 0x2bd41ae4e8d9436 0xf9c2fc82371c0a) (w 0x14145ef4af5862e 0x105c130863308ba 0x183c32b86a50d42 0xa1457a82c90c16)))))) (q (q (q (q (q (w 0x2b9c4148a1f0bf2 0xd743db8ac70f76 0x1ede1f38237062e 0x2123ddc6351899) (w 0x1d0c4ca40858536 0x8040ff889295eb 0x72c02c808697bf 0x1d0c4cb4e8f83a2)) (q (w 0x36560df8d949d23 0x3a4e0bc81831189 0x3a560fb81f91149 0x6fc16589c107c9) (w 0xb244ba8d949d2f 0x245c4a58285046e 0x25d6744894f120a 0x1a846ca86e10c15))) (q (q (w 0x1e8c5638a0510e6 0x17e411b82c90f42 0x251c4a08285062e 0x3a244a289151206) (w 0x25411b8a828dc3 0x227448c88e1027e 0x280c24147a3916e 0x25474b4a038596)) (q (w 0x364e6c9878c9507 0x1ce25a9c5d116a5 0x2062744c1bf0e7a 0x145c36d4819837e) (w 0x38343688a6c8db7 0x3a6605389329d2f 0x1b525f8c7ff17e1 0x1f42de4e9b8a2e)))) (q (q (q (w 0x238a74ec1cb038e 0x39c0214e9f87d6 0x79c0888165085a 0x15c6da40e783d6) (w 0x25a44944db580c2 0x3a8e32d8e049d43 0x3ec07b826f0605 0x3a9605b8d1e8607)) (q (w 0x2b224fac20d13e9 0x12ac4e84ac98452 0x33842b74ea78e7a 0x3aa62c181cc99c3) (w 0x3aae0c1809503b9 0x1f62541c2851505 0x12b433247d98b1e 0x164c2c787dc8ccb))) (q (q (w 0x2d9629b8b649d5b 0x17ea3ecc5930fb1 0x9345cc481f903e 0x8f600c823c9733) (w 0x387630d8e1d1871 0x3abe1bc83750ead 0x32ba758c06f038d 0x2dc0f44eb38116)) (q (w 0x29fe0568a7e9d6b 0x178275bcae70ca5 0x30416e4eb98b12 0xffe3f183fe9d77) (w 0x6440a74ebd8eaa 0x2bc22684949d7f 0x7fe0ff89f69d83 0x38224fbc17f0e8d))))) (q (q (q (q (w 0x188c30d4e098486 0x37b41598d009d87 0x196c75b8e889d8b 0x33b6676878c9d8f) (w 0x17ca552c6231549 0x16c45ec4ec9898a 0x17ca765c5f30bde 0x15ba766c4c3041a)) (q (w 0x2c0a767c7210c9e 0x532768c5010832 0x8b416c4ed39796 0x1cf425a8eb89dab) (w 0x3b5e0a287469d73 0x2d024b7c4b712dd 0x9469c4ed98ffe 0x3b760df898c9db7))) (q (q (w 0x33fa76fc1af0bd9 0x14143634ee18b16 0x2e3e31f8b8e9dc7 0x3b9661f85510bdd) (w 0x2bba28cc51903a1 0x154c5ec4aef837e 0x1d42773c5ef0be2 0x1d845774ee98786)) (q (w 0x1d04641481b9036 0x6fc2c589949907 0x183c20b86329dd7 0x11cc1fa4eed8c16) (w 0xd72777c6931526 0xd82778c379045e 0x27da779c2cf03ae 0x8bc3a889f782f6)))) (q (q (q (w 0x36c477983c5046a 0x1ef43d48b750746 0x3bce0df878d0ec2 0x177276bc1431dad) (w 0x162438f45dd8a6e 0x6fc1428afc8e3f 0x294e0df8a5295fb 0x17c42f985b5163d)) (q (w 0x3bde33583f49deb 0x1a9277cc6cf15ad 0x1d4a771c6a11dc6 0x17c277dc0a10136) (w 0x3bba77ec20f09aa 0x130c34a4eef8a2a 0x1a543378c569dff 0x13346fe4c578d26))) (q (q (w 0xe8a780cc571bfb 0x1ec07d4f03850a 0x35d41a38ba09e0b 0x160c1de87309743) (w 0x3c1e2c1898a9aeb 0x1b44323842f0df5 0x9d45cb4f0998c6 0x21264248668972f)) (q (w 0xd9a785c8351dd9 0xf92786c3430692 0x10fc5784f0f814e 0x3c46120836c95e3) (w 0x3b9a789cb1f0bdd 0x21547554ee7842e 0x215639f81bf0b12 0x251a78acdc3125d))))))) (q (q (q (q (q (q (w 0x257a78bc9650b12 0x1ddc0c64bd597aa 0xb7c47a418d8e9e 0x3c6e0608aec9e33) (w 0x3c7615e82b51bd9 0x238c47a8dcb151d 0x10ce21980429e3f 0x375445084a71151)) (q (w 0x165467e8ca29143 0x33f631e861e9947 0x24c26eac73d1299 0x178c2c48f218952) (w 0x16245e64f238bbe 0x190417f8694979b 0xbcc16e4f25898e 0x2c3445c4f27851a))) (q (q (w 0xbdc12082de961b 0x1b441c586fa9e53 0x11640508e2e9e57 0x15bc6a284e50a02) (w 0x297c20c87850ada 0x2dac4ca878d1316 0x1dc2717c1730b16 0x309a0a3c1470e96)) (q (w 0x26444f474b80d2 0x162445147719242 0x11b426c48af915e 0x381e70388f2984f) (w 0x3512796c7471085 0xdc41b44ed99db2 0x3cc63c28d449e5f 0x1bfa799c1831431)))) (q (q (q (w 0x1d7c6a24f358c6a 0x3c1617e8f049e6f 0x265452f84590add 0x73279cc58716d6) (w 0x126c07f4f3b80f6 0x1c00481b29e7b 0x3c162638f049e7f 0x3cea7a0c07d0391)) (q (w 0x34dc7054f3b87b2 0x4b40e44f4388f2 0x4ac0b145a98b52 0xe3432089f09e8b) (w 0x3d2600384109e8f 0xda2639c38518e5 0x3d361c08f4b864a 0x7327a7c06f01ed))) (q (q (w 0xc5c40c4f439e86 0x1d3c3bb81889ea3 0x12842ee41898216 0x15bc21c856c8bbb) (w 0xe2c36686fa8873 0x1dde1c5822a8e9f 0x3ea7a9c65b126d 0x1f727aac2e30116)) (q (w 0x9a40104f578b0a 0xf6c15d81c88043 0x6140c387528577 0xfdc6358b5e9eb3) (w 0x3d6e35b8c6698d7 0x1f721bfca3306fd 0x7540eb87551e72 0x23320eac09b0142))))) (q (q (q (q (w 0xa145ce41d783ea 0x2e762c588cc9467 0x8aa7aec66b14e1 0x8dc71b4f5f855a) (w 0x3d8e2b486a49ec3 0x201a7b2c22d1b29 0x5cc54f4f319e62 0x7ec44a4f67887e)) (q (w 0x398c4764f6983ea 0x3c407684789cc7 0x1d1439f896081db 0x247c1f288f281e3) (w 0x3cc67988bb89ed7 0x352e7b48d4b112d 0x3a126c7cd8f1235 0x7cc46949bf937e))) (q (q (w 0x21560fd88549ed3 0x24ea7b6c1f91171 0x265a7b7c8bb0a76 0x14ec4494f71894e) (w 0x17847b784a9115a 0x80c44a4f738bbe 0x25925efcbdf1162 0x38ea7bac8c30a76)) (q (w 0x38ee2f185df0b12 0x38ec7b985891ee9 0x3dde0538d449c77 0x17847b784a712f5) (w 0x22ca4bdc5d30bbe 0x224a7b7c1fb0406 0x7e67b7889703f2 0x1c82449cf531279)))) (q (q (q (w 0x37ea7a9c93d1ea6 0x1b127b7c1dd0ffe 0x2aac79146c58a16 0x3dcc71d88af1292) (w 0x38ee233806a9557 0x14b27b5cf6b1291 0x5bc0e74f739356 0x3dee1f9855e9ef3)) (q (w 0x16027bec19d0b01 0x25dc4ae44898912 0x10247b94f7f92c2 0x313c0148b289ee7) (w 0xfdc3f04f8197e6 0x3dfe7bf895e9f07 0x35ee40884a91af5 0x157a55cc98d1571))) (q (q (w 0x3e16294852f0846 0x26ba7c3c6251571 0x34d448a4f898812 0x2b8c1f086d69a6b) (w 0x26343898e1a9f17 0x129c31289a7110a 0x3e3631c8d009c37 0x2854349846916f9)) (q (w 0x12cc3624f8f8812 0x262c4d3886d095a 0x1b16312898d1d22 0x36fa7c8c2630f7d) (w 0x2b7a4dac2eb136a 0x199c40b4adf8c4a 0xdf43e0878907da 0x262455c86bf0d82)))))) (q (q (q (q (q (w 0x2134312866510da 0x39441b6437d931a 0xbac66d43ed86d2 0x1afe2988f068ccf) (w 0x21fa360c28515f1 0x9c430d47c18cb6 0x278c1654af9848a 0x336e289816893c7)) (q (w 0x79c0f581911cad 0x196c0ff4e519786 0x361e0558d8683ff 0x3c1e006824f06d9) (w 0x7aa4d3c6b7134d 0x2fc4f54f938762 0x33c66a800c9f2b 0x3e5e0f381eb00be))) (q (q (w 0x33123e1c2770f85 0xb047504cc58e06 0xe960df83a49d43 0xea21d3c1bf074d) (w 0x6fc1d143a9837e 0x272e0df89ca8747 0x3b82410c5cd1041 0x81c75f4ee18b8e)) (q (w 0x39e61c18e789d7f 0x19921f4c3e91911 0x17245b246658e7a 0x32263a08dde96cb) (w 0x17726efc5c71d71 0x1d0456f45dd8e86 0x39b62868e6c95bf 0xd924c2c1bf1309)))) (q (q (q (w 0x6fc7424365822e 0x33860df8ce09d0b 0x3aaa073c00901cd 0x171c42a4eab87d6) (w 0x2e3e1f88b8e90ab 0x3d9a514c3e71451 0x6fc5ba4eb983e6 0x2f3639f8bcc96eb)) (q (w 0x33b22e8c5d11b81 0x6fc4294ced837e 0x37060df8de290a7 0x38ba6f1c5cd1cfd) (w 0x6fc73e4e2f8b8e 0x2d963a18b649cfb 0x177273fc3e71de1 0x1cfc38f45c98b92))) (q (q (w 0x1c7e2e68dfa8bbb 0x3aaa6fdc1bf1e05 0x6fc51945cf8b9e 0x274639e89d09467) (w 0x2f32755c2fd1e01 0xfac2e845c78b8e 0x10e62e6843887d7 0x38ba2e6c5cd1d01)) (q (w 0x12a424145d183ea 0x1c6e1f8871a979b 0x78c0d38df51c45 0x2ff40138d5c9beb) (w 0x38be159822a9abb 0x199a625cc4b1395 0xab414b46678c4a 0x3bc64318ee09d03))))) (q (q (q (q (w 0x7ac02f8e671cad 0x399c7834e5783ce 0x3c0e75f800c9e03 0x3992783c8511911) (w 0x17ba732cab912ee 0x225228cc5b10a32 0x2a5443e489583ee 0x3d9e4a8894f12a6)) (q (w 0x236404a81f31a89 0x3a7c47788ab128a 0x22ce5a788b29157 0x23be47681f111ad) (w 0x225645981f11129 0x17bc2a9c553187d 0x18bc4e98140928b 0x26120a0c65b1d46))) (q (q (w 0x5e43ed462f8956 0x23540bc8940930b 0xc76002831c969f 0x258e55c8e6512c5) (w 0x2a3222fc45f0dcd 0x3da44744e459c8a 0x3dfa6a5cd4b114a 0x1b144ad496392c6)) (q (w 0x230647788c09ccb 0x39c412480bd1c45 0x391c069832b06da 0x2c744ed860e91df) (w 0x125424c849b07ee 0x1f8e3f183fc93b7 0x18ba7b4c43700d5 0x5c41d2462f85d6)))) (q (q (q (w 0x2cdc0904f7f878e 0x2ff2090c4cb17b2 0x379602f80091bca 0x14bc30b86db0d65) (w 0x13e451c8cb9065e 0x7ac02f8de5001a 0x14c45f7461783ce 0x39ee2c68e7a9bcb)) (q (w 0x35127ccc06114e5 0x2454465889d012a 0x1e4c001823e9f37 0xcdc12c876f0f5e) (w 0x28cc1d382cf054a 0x283450f82851396 0xe0c1877d0f02 0x2dd211fc4f916a1))) (q (q (w 0xc2c51942a5850a 0x1e603c84788f27 0x22cc46281fd112d 0x363416d47af912a) (w 0xfdc1168a7a912b 0x1a94590860e9167 0x14a429684df07ee 0x36361168e368c1f)) (q (w 0x239a7cec22d1a55 0x23827cfce931d06 0x2644e54f9b9f36 0x6fc0018f0e9f43) (w 0x16547214fa3814e 0x3e960698e569c87 0x183a7d3c3f71721 0x9043fd4fa98bf2)))))))) (q (q (q (q (q (q (q (w 0x3db67b688e29f57 0x249c4948667113d 0x23327d6c8f50ccf 0x24a4497892b1c86) (w 0x390e53c8fad1d7e 0x80c0f480ab113d 0x29e40d18e4303de 0x86a721c00d1172)) (q (w 0x86e07e80f900de 0x24aa129c26904a5 0x227a134c92f134e 0x9a449449a78406) (w 0xf441dd4269924e 0x2abc52381e89d7f 0x3db451d8f6d03de 0x6fc4884fad83de))) (q (q (w 0x370e6e18e649f5f 0x264a732c20703cd 0x12f451c49938936 0xcac7214a399cce) (w 0x22e453c853b1c8e 0x21c45bc89209c87 0xfdc7d68871998e 0x2a6c2fc899b086e)) (q (w 0x14ec312865b0d6e 0x249c494892f1256 0x167a5bcce431172 0x14ec45c4cc78656) (w 0x2de47d6c2691c87 0x2eb65d6800c96f3 0x171a5bcc70b16f1 0x3ebc7d645c78d6e)))) (q (q (q (w 0x24a43848dc29f5b 0x3eb47d78dc38d32 0x28e45d64fb196f2 0x2eb67d881ef1eda) (w 0x79c0648dd7155d 0x370c0f78f6d03d6 0x2de47d68faf175a 0x328c47c4b799c86)) (q (w 0x226446388fb11ee 0x79c0f282050cce 0x320f2ca790346 0x54c0f286679522) (w 0x7940f7840c83cb 0xfdc43841e594f2 0x17e432d899b086e 0x24ac31286b71536))) (q (q (w 0x10364948927125e 0x3da2438c1ef1bdd 0x66c0568a9b00de 0x24ac00688cd0526) (w 0x37140fa8927125e 0x174c548887111c6 0x794494840d02a6 0x137c42c41e596f2)) (q (w 0x189435b85f907ee 0x24bc495852d0a52 0x7942988929124e 0x167a206c26903cb) (w 0x24ac35b85291886 0x117a438c531125e 0x24ac31286b70cb6 0x21342998927125e))))) (q (q (q (q (w 0x117e4c6887b10da 0x257429484df18d1 0x14c422f8955187a 0x79638581e5081a) (w 0x1a8c373822d159d 0x24ac3128a7b0d6e 0x2d6a206c927125e 0x3ebc134445f816e)) (q (w 0x30cc2ee426983ca 0x46c62745dd8b12 0x21cc206489986de 0x2dac445886d158e) (w 0x14b41fb84df131a 0x9a47d785310a52 0x3c1a134c92903ca 0x3e1c744865b04be))) (q (q (w 0x249c497891106fa 0x7947d7814906ae 0x1d1a12fc92916f2 0x15b451b8239030a) (w 0x20a4402866514f6 0x11c2c4888f10a2 0x3449186251d12 0x23d4493892f1222)) (q (w 0x137c65c85370a66 0x14a427a852d07ee 0x9a412f85311f5e 0x126c686437d83ca) (w 0x21ac5f484371242 0x248c312858913b2 0xdf40068927125e 0x14a427a84df1972)))) (q (q (q (w 0x9a412f85311f5e 0x8820f2c92903ca 0x54c1b4425f816e 0x792134c53b1172) (w 0x6fc488837d8e0e 0x199605581ec881b 0x23544a085d112ad 0x1c1449145d191d6)) (q (w 0x1d542598f56918f 0x14ec09c85e30bbe 0x23e634c8b2891ef 0x3cea47dc7031651) (w 0x23ec0f249578b72 0x22e24aec00b06fa 0x7bc0f34acf934e 0x2e45ce897a96f3))) (q (q (w 0x2b7c44f820b1cca 0x79c4c68811109a 0x25ee47a88c703da 0x28404d88f7028d) (w 0x3ce4408875f07ca 0x60c799898d111e 0x51e2988a408137 0x25ec471809b118d)) (q (w 0x40448888f506ae 0x30a40e548f7801a 0xe401d85b91e76 0x1ec1ec81c692f7) (w 0x58c1c083850456 0x23341c2c12312f6 0x3db46e288e303ea 0x3447b81ef03ce)))))) (q (q (q (q (q (w 0x10340f285d3124e 0x58a47bc95d06fa 0x124a4aec1230422 0x3dc424d8921191e) (w 0x21cc3128e910d8a 0x193433e46c59116 0x18942b8856d0baa 0x248c27a8b288c9b)) (q (w 0xfdc26f86090c9a 0x1b14298852d0a52 0x222c426880510e6 0x1894388898d111e) (w 0x19c02f800b124e 0x63c466497b82de 0x40404d858b11c6 0x4645c0898b118e))) (q (q (w 0x23d41ab897b001a 0x7bc0f5409b9222 0x2c47d497b80be 0x257401c836491f7) (w 0x7bc72b8f6d035a 0x75e0eb88e286cb 0x227a5d6c1a10332 0x21341b88adf06ca)) (q (w 0x2e045d6898d1572 0x26c47d800d0232 0x26e47a89270c4a 0xd965b4825301f1) (w 0x10341be809b11ed 0x292404dc92903ca 0x16143b28a3686fb 0x262c2e180a90966)))) (q (q (q (w 0x26344088f711d22 0x14b43268fa68153 0x2a42988b8109be 0xf940c180131e72) (w 0x263442689111e66 0x21cc44788050ebe 0x22cc62740a99116 0x2a4463464d8a5a)) (q (w 0xb04023892711c6 0x10340f2837d0e0e 0x1b14493437d8136 0x233477889228ecb) (w 0x1d945c084df1222 0x19c0d18191034a 0x2d54490476580be 0x162c57a849b094e))) (q (q (w 0x6ac0cd88cd1246 0x2e0427a864c91ef 0x248c43986c50a62 0x249c47180a91116) (w 0x1d9447b80470016 0xb0420681e50e22 0xdf402f80670136 0xfdc7ce8a7a8153)) (q (w 0x248444f80bb092e 0x3a447b885c30936 0x222c439898d1022 0x14b4459889886fb) (w 0xdf42988cb91702 0x249c4458873001a 0x26c20681e50e0e 0x2e7449140a98152))))) (q (q (q (q (w 0x53c75881d686fb 0xccc1a1834503de 0x18346d08f86829f 0x313c1b4822d06e2) (w 0x222c4398625029e 0x15344ab822a8c9b 0x90430683f70a5a 0x174c6e281ef045a)) (q (w 0x1fea362cf6d03ae 0x3e1c2ed868305c6 0x3d34362836d06e2 0x222c42688730c9a) (w 0x3db43838625131a 0x174c0f787911b8a 0xdb2326c00d124e 0x7bc0f3886f0d8a))) (q (q (w 0x2e0465c88988ecb 0xe047c386c50a62 0x222c439876506e2 0x7bc0f38f6d0c4a) (w 0x7943268707124e 0x796054809b081a 0x19364918a971241 0xfdc297849909be)) (q (w 0xdc41b6822d0c1a 0xb8c76a860c8d8b 0x176c296868307ee 0x21cc3628f870a62) (w 0x223c445884d100a 0x6744938625131a 0x17c032897b03ae 0x3e1a2edc16f00ce)))) (q (q (q (w 0x4645c089271e5e 0x7942ed800d022e 0x24a4054809b081a 0x2a60838b028137) (w 0x20144c58de50ad9 0x56c1cb41e5911e 0xdbc08e82410696 0xcbc27c8bc31972)) (q (w 0x1acc38186da82b7 0x26e04d892c881b 0x13f41f8850d1ca5 0x2fc4d18b170bb7) (w 0x238c00581ed1492 0x1b6e38382b08d8b 0x5cc3b2cfa911b1 0x1b6c4c581e50a62))) (q (q (w 0x222c2e888731542 0x17460e98a7911ea 0x347c17a84b90111 0x304540849500d6) (w 0xa4c21b843f1242 0x20a4550860e8113 0x30dc40188010a62 0x162c0b980890ade)) (q (w 0x249c49588cd0bf2 0x5cc3b288d48113 0x2e744c581e50a62 0x22444588731542) (w 0x226362809b0ba2 0x32a2307c707125d 0x1fdc30746db80d2 0x1e460e98a790ecb))))))) (q (q (q (q (q (q (w 0x1e44307871110e1 0x74c53c888b1542 0x2f941dd46c58d8a 0x177440883bd110e) (w 0x26822eec5890bbe 0xdb442e83f7045a 0xc2c0a986a10a5a 0x14c429d82691172)) (q (w 0x17e449786b70bba 0x1776493892b0e0e 0x24aa3c8c0ad1a3d 0x2ffa438c9271f52) (w 0xfc42088a811e36 0x14c4294852d09fa 0x2c04d85dd0eca 0x22436282931c4e))) (q (q (w 0x32044c9230e16 0x1b1604485dd998e 0xd241dd82d11c89 0x54c564822b0e0e) (w 0x31b41958a910482 0x26c3628089001a 0x24ac4bb892e8d8b 0x249c708892a8ecb)) (q (w 0x14b4459c3f7110f 0x31b411687650a62 0x343838a9106e2 0x22638580890d8a) (w 0x233c4728aa91175 0x1d963fb892e8d8b 0xf9432b8eb31241 0x238c14285f91e1e)))) (q (q (q (w 0x2c59448cf9222 0x173c263889e91b3 0x244449588e3119e 0x233e04488d88b9f) (w 0x125a2edc5db1635 0x313c060822d1166 0x2c748849b0bb6 0x22cc29888709167)) (q (w 0x3ebc44588731542 0x8aa438c8cf0112 0x10c17a81690702 0x23ca459c79105ba) (w 0x1c0c49748cf9466 0x23ee5bb87f711ef 0x290c0f649578112 0x21ac36249a191c6))) (q (q (w 0x201477081e50306 0x1abc2cf46c5911e 0x21c44ab88711702 0x268e53783f492af) (w 0x3dac799810503a9 0x223c3af88cf11e6 0x1fda0eac78d0ec2 0x3432467c92f037e)) (q (w 0x137c4ec86c5086e 0x6fc4ca849b1702 0x233c49785890a76 0x2244ab87031222) (w 0xbe47d546c590e2 0x233e54589a290e3 0x28d4336872b1751 0x233c7c2822107e6))))) (q (q (q (q (w 0x233e0f681e70172 0x338c46785cf124d 0x167c2948b1b0226 0x1d7c2e9800d17e6) (w 0x1b145b58af3111e 0x177c2c1809b0eca 0x263440885e30936 0x173e04488f516ee)) (q (w 0x14c42968f811701 0x32e22e7c0890b9e 0x2f0c1978bf3081a 0x17f436288cf801a) (w 0x11a451a45cf8b9e 0x255e5be849107de 0xf94708808b1f39 0x29444ab88e307ee))) (q (q (w 0x2afc3264a97837e 0x2c6c49084df087e 0x20143af85f9152e 0x2bcc4458aa1111e) (w 0x249c49581bf16d6 0x24440df89970936 0x22436285cf0136 0xfcc25c89a2952f)) (q (w 0xfdc0df888696d3 0x8b448885310a5a 0x2a5c5cecb811132 0x56c00640898112) (w 0x22636285cf0112 0xccc1a383430e61 0xbe412082da82b7 0x22604489228b9f)))) (q (q (q (w 0x2b341b646c58e1a 0x319c42e81531052 0x217649385f90d3e 0x137c3118cbb0b01) (w 0x160c24d8c670dca 0x262c4cb85f910da 0x24440df8927131a 0x217254bc92f0d6e)) (q (w 0x2e0429684df07ee 0x2a5c298853b1172 0x2176495892f0d6e 0x217254bc11b06d1) (w 0x1b1604d80890d8a 0x22242ecbf31651 0x22438486c50e0a 0x190c01e84348113))) (q (q (w 0x238c2e88922807b 0x2242ee81a30336 0x3c5442e8b808ba3 0x22322e8c5d116ee) (w 0x1b941e584e1087a 0x32ac5ab856f066a 0x24bc11588cd0d6e 0x1ff4493892b1246)) (q (w 0x25fc4098a2d1022 0xf2e15885df102a 0x1940cd88711bb6 0x1744044816f0016) (w 0x2b241e5443d8136 0xac4120898b02a6 0x45c0cb8a9106de 0x2240b7843d001a)))))) (q (q (q (q (q (w 0x10f65c083cb8ba2 0x2aec13481e51245 0x66c4388ddb0562 0x10f408c800d00ca) (w 0x1744044816f0796 0x2332134c70f0136 0x262c158c92f0b2a 0x10f60ce8faf0797)) (q (w 0x3ebc00681990795 0x356c5ce8d5b087a 0x1c1c134c08904d2 0x34944b98d848797) (w 0x177c6e0822d1022 0x34d43c882e10bf2 0x6fc5bb8919123a 0x19402f80670ba6))) (q (q (w 0x126c5aa85da887b 0x2240d8843d132e 0x22450983cb0136 0x382c24a85da887b) (w 0x126c04481b300be 0xf2c21e8faf132e 0x144c4598220887b 0x9044b6879103d6)) (q (w 0x17c032819109fa 0x313c2ed8b2900ce 0x14c42e9800d1702 0x1a241eb87308ba3) (w 0x9044ee8bdd0456 0x14440328c4f1652 0x176c2bb84fd16aa 0x6cc0d682691702)))) (q (q (q (w 0x26c044843d0ba2 0x3c84451443d8796 0xdbc11688868ba3 0xf2c7d7811707ee) (w 0x22421e81190a5e 0x10f610f8e8e8797 0x9a613487050795 0xa9469a43cb8e16)) (q (w 0x233c2cf81910616 0xa9647a85fd02de 0x9a41e588fb1245 0x1c0c0ea891e8bbb) (w 0x5bc0f28589054a 0x248c5bb85d30112 0x14cc1e588f504d2 0x25220eac5dd0a6e))) (q (q (w 0x22bc3b28b551e46 0x265c4c588110936 0x3d347ba42a5931a 0x16240f245dd8456) (w 0x3ebc15285dd1246 0x19443887911bb6 0x1c0c044816f001a 0xf2c04d826903aa)) (q (w 0xa96206836883ab 0x75408b81191972 0x1c242fe82690112 0x2de453c408984d2) (w 0x9a638f88e483ab 0xf2e2e98c0b1b89 0x389c1c0814f06d5 0x2bc07d83650796))))) (q (q (q (q (w 0x176c03784c70db6 0x174c6e281ef001a 0xd965bc8f6d03ae 0x24ac49185c7125d) (w 0x37140f78e9d077a 0xe141e5c1d70ba6 0x75c1b281231516 0x7545bc8f6d1b8a)) (q (w 0x2240f7809b0ba6 0x25ec6be800c86cb 0x171e1b28089081b 0x342ed84c716a9) (w 0x171c6be85d31b8a 0xd96044809b06ca 0x10dc26f8d0b1635 0x23dc2c48b310ada))) (q (q (w 0x248c47181830b8f 0x345b58a5f1222 0x2de42e98dc50136 0xcbc61d45dd8112) (w 0x3db40eb870b0bba 0xd9404481d516f2 0x26c2e3892283ab 0x174c6e2816f001a)) (q (w 0x171e0448b6b14be 0x2ebc1b5825302c5 0x29e42e381170222 0xd940ea840d1eda) (w 0x32088c08903de 0x7bc52a8b7912f6 0xd96382892e83ab 0x34386814f0b3d)))) (q (q (q (w 0x174c08881d51b8a 0x94c1b6414f8112 0x24bc4bb837112ba 0x371449581470e0a) (w 0x75c7b68a790ba6 0x224088814f03aa 0x75c50481110e12 0x446044811103aa)) (q (w 0x24840a3c5f9130d 0x94e495814f9246 0x2bcc12987031a01 0x3ebc263864916d6) (w 0xa3c14980fb0076 0x1bc0568aa304f6 0x3db40f788710f22 0x371417d892703ae))) (q (q (w 0x54c548440d8ba6 0x24bc2fc8f5a8b8f 0x47426f85c71256 0x48c493832b0e0e) (w 0x171e0eb8f6d001a 0x11745c0888d0dc9 0x21fc1e083c509be 0x1adc43e8b310ada)) (q (w 0xf2c49784ff0b12 0x248c48881831256 0x297c4c6886d11c6 0xe121e5cfaf16d6) (w 0x342e98dc503de 0xf2c5bc81d71eda 0x75c7b6800d0246 0x2de4493840d0b8e))))))))) (q (q (q (q (q (q (q (q (w 0xe1604d80890222 0xfbc23686490d21 0x1ec15e81c90b7a 0x9041c08e9d07b6) (w 0x4741b7836909e6 0xe14381870b065e 0xbec206800d0246 0x2de47b68dc503ae)) (q (w 0x44404481ef0ba6 0x80444f43858136 0x7ac05b8201919a 0x7bc4bd800d031e) (w 0x58405d80fc8797 0x14a458d8a8b13c2 0x46417d83690a5e 0x371417d8d05022e))) (q (q (w 0x174c1c283cb1eda 0x26c088808903de 0x3ec01d8e8a82c3 0x1bc0568aa30b52) (w 0x171a1c2c2fb0f22 0x37140eb83850e16 0x5840ea8f6d0ba6 0x26c04481ef0222)) (q (w 0xc2c35b8db88797 0x13dc091811d06ca 0x3ebc495888b1542 0x75c0f78385001a) (w 0x4447b685d31b8a 0x75449383cb0136 0x4721e5c08902c2 0x48c1e584fb065e)))) (q (q (q (w 0x7bc04d8385001a 0x174c6e28f6d0222 0x2240b081d503ae 0x5840ea81d71412) (w 0x44649680898112 0x313a0b0c4c71d81 0xe1600487090e1a 0x7aa1e5c009189d)) (q (w 0x31c695440d8412 0x246af44fb8492 0x17760048d5c8b8f 0x125a321c1a516e1) (w 0x1b2c5c3469180c6 0x1d9650d85ec8d8b 0x2c4a409c133039d 0x205625b81af09da))) (q (q (w 0x22be5928a5b1625 0x23d2459c51302c9 0x15144d148cf85ba 0x130c2a3853f11ef) (w 0x24760e7821891f7 0x14b4357861506dd 0x13ac0d7497b8a52 0x296e7c98f969427)) (q (w 0x28d24cec99d0019 0x2b362338473142a 0xd3a589c4011435 0x264317451b8a36) (w 0x6000802c8c5f 0x149a016c1ef0be5 0x9bc01f4527880e 0x38aa01fc695086a))))) (q (q (q (q (w 0x18d430d826f84ca 0x151c2f944358f76 0x2d5e10685ee9653 0x1cc25cec4ed0881) (w 0x344c2f74ba996e6 0x2ebe1498d26975b 0x17ba5f2c4530931 0x2e740a64c0b8a8e)) (q (w 0x5ac1a581349853 0x1cec4354c3382ca 0x2484497892d037e 0x1c0c2c189111246) (w 0x30ee29484df0e16 0x233449787db1251 0x38e41ca88f51222 0x30ec5cd86f712f6))) (q (q (w 0x1a9c0d880070822 0x2c14294852d09f2 0x160c2f98209041e 0xe560b7870b0e06) (w 0x1f6e3ac8da90361 0x16c461dc9d707e9 0x1f6e23685e90fb6 0x23fa61ec0411319)) (q (w 0x1cec4b04b0d961a 0x2eac3ed4c438e82 0xe542f4870b0e06 0x7b427c83de872b) (w 0xf7e1ca85290a5a 0x1c7a227c467089d 0x1cec0bc87db90c6 0x248c4668921125e)))) (q (q (q (w 0x104620892d1222 0x248c67f88cc90c7 0xb343d08a5f1222 0xdbc5a3822d1d42) (w 0x23d45bb886312f6 0x137c35784110116 0x14a429681ed1492 0x1d8c003870b0b06)) (q (w 0x1042f48703160a 0x2dde15b830892f7 0x1de4035806d0379 0x1c7c670880704f6) (w 0x24bc0bc83c7087e 0x244449188cd1242 0x113c38587030b06 0x1040f783df072a))) (q (q (w 0x24bc4c2892880db 0x2e6c4888923119a 0x14b447a86a70822 0x160c03680bd0a52) (w 0x1c0c58280070e16 0x79c1ca83df12f6 0x8240f3406d872a 0x1b61ca806d037b)) (q (w 0x1c0c385858310c5 0xf7e71f8692872b 0x1e9c3af8e8511c5 0x24446e580411396) (w 0xbec3bb8218889f 0xb8c22788f505ea 0x2e3435386930df6 0x2e7432085c50a52)))))) (q (q (q (q (q (w 0x1b43858b47072a 0xe562f481ef0e06 0x24bc32d873d1421 0x24a446689231242) (w 0x1a9e381844f8082 0x85c3c283e9116d 0x3ae45a0889d100e 0x244c465891b02e6)) (q (w 0x1a9c47088fd122a 0x1b45038583072a 0xdba1cac0410e16 0x14a429686af0f9e) (w 0x343578c528ef3 0x394a357ccb90a52 0x17a43818007178a 0x1c0c5828b470ef2))) (q (q (w 0x1a9c1ca86af0bd2 0x14a21cac70b1222 0xe543ac86a78a1e 0x36745a343958e06) (w 0x15b2357cd13029a 0x1ffc3acc0410306 0x16c43574779950e 0x1e145d8889e8d5f)) (q (w 0x14a426f8759100e 0x248449181bf0306 0x160c0f7821511c6 0x136a036c06d072a) (w 0x1b42f98bd913ae 0xe5435785b50b62 0x1b638589110e06 0x10421cac1bf10d5)))) (q (q (q (w 0x136e0f6852d1a7a 0x14a426f83951245 0x1b44908e0d0b06 0x3a54474406d8e06) (w 0x24920fcc1f9117e 0x1040c181bf03ca 0x60c0df87da83cb 0x383447189230082)) (q (w 0x24921cac9210e06 0x1b448845b59eda 0x185c72b406d8e16 0x344c3438a3510c6) (w 0x179c30bcb471dde 0x160c2f285470a8a 0x2494036870b0e06 0x23d417d889e8d5f))) (q (q (w 0x23344718d431762 0x1d844978e93037e 0x3a4c38f88070f0a 0x15147778d131246) (w 0x1abc49285830bca 0x1abe381806d1242 0x218e2a28d13089d 0x1abc492806d0e06)) (q (w 0x151c2a286168d5f 0x1c2c38185830bca 0x1abc49281ef00da 0x179443189248bcb) (w 0x238a2f2c06d0e06 0x7c646688b903e2 0x24942a485451a26 0x179603686af0bca))))) (q (q (q (q (w 0x1040bc83c719c1 0xe7c5844617887e 0x201443d86550e3e 0x3a24447898d15ce) (w 0x10432d873d037e 0x6fc35f46af887e 0x248a35fc0410f3e 0x20145bc816f0e3e)) (q (w 0x6fc2c186bf111e 0x1b449080410f3e 0xe52036c7030bca 0x1b42f285830ba6) (w 0x10fc518871e80db 0x24421cac8370ffa 0x1782036c70b00da 0x10425480991af6))) (q (q (w 0x1afe3668b9a8bcb 0x1e7e02082370f49 0x24ca3d2c46d10ed 0x2e123edc0410fb6) (w 0x377c44f48638c82 0x227635a834e90ef 0x19445f583f71a35 0x295c41b88511042)) (q (w 0x196c253887b1106 0x24a241bc43f1612 0x10476e48838e7a 0x244e32d88ec916f) (w 0x2e7a464c13f1191 0x1044ca497b9a7a 0x263632d894c930b 0x2b6a4cac65b15e1)))) (q (q (q (w 0x85c2f94a07887e 0x29944944a1189a2 0x1f4e20387d29463 0x10458687b911fd) (w 0x6c47a4852c8f73 0x75c49244db89b6 0x2996091816483af 0x16fa582c3f714d5)) (q (w 0x129c47645bf87de 0x1d144944b7991ca 0x2b3e5678924970b 0x2e7e49084a71251) (w 0x24ba458c8c91161 0x2d0447948c994c2 0x3e6a46ec93d11ba 0x247c46588e117e2))) (q (q (w 0x8dc44d491f922a 0x10fc2f24a61914e 0x2e9e2548ba69683 0x6225d5c2251f19) (w 0x15ac38f804b0126 0x204452b87fd0906 0x10421f84a90bc2 0x6260208ba68097)) (q (w 0x227a5d3c24d1a39 0x3dba5a0c9211682 0x1ec14b4bf18082 0x137c5eb4c5380de) (w 0x2f5e02085290a5a 0x2b9c5034c698a62 0x90c67e4c8f9006 0x103c12686209947))))))) (q (q (q (q (q (q (w 0x10421f84869953 0x26364c6895299c3 0x24ba0c4c1fb0311 0xa4c00641fb9106) (w 0x33f62878da69107 0x34164aa82371211 0x3c60788dd512a5 0x2332445c0411115)) (q (w 0x83c2f94d0b9db2 0x3ddc4754d0d89a2 0x1044c74d1b91aa 0x62621f8188931f) (w 0x97e0f3825f03d9 0x1b42948cfd1bfd 0xece1d9893a99fb 0x77a0edc04103b5))) (q (q (w 0x1042f141df8082 0x177e02085de8bc7 0x7820eec04103b9 0x1042b741e18082) (w 0x15b6020856c8adf 0x17822b5c0410ad5 0x1042b845e18082 0x120e02084828ae3)) (q (w 0x11fa242c0410909 0x104243447f8082 0x2a3e0208a8e890f 0x170a4c5c0411315) (w 0x1044bb45c38082 0x1e36020878c92ef 0x223a5b5c04116d5 0x10439c488f8082)))) (q (q (q (w 0x300e0208c028e73 0x28625bac04116e9 0x1044294a198082 0x30960208c2490a7) (w 0x31225d9c0411765 0x1044cb4c498082 0xf8e02083e2932f 0x2fa267fc04119fd)) (q (w 0x1047084be98082 0x319e0208c669a3b 0x280a1f4c04107d1 0x10443f4a038082) (w 0x356e0208e8490ff 0x21f23d1c0410f45 0x10440c487d8082 0x35760208ea69033))) (q (q (w 0x2bd26afc0411d21 0x1047634af58082 0x35f60208ece9af7 0x274257ec04115f9) (w 0x10477949d18082 0x369e0208eea9b0b 0x28a26c9c0411b25 0x10478f4a298082)) (q (w 0x36e60208f389b53 0x3d42676c04119d9 0x1044f14dc18082 0x258e020896293c7) (w 0x1f026e1c0411f0d 0x10470d47c18082 0x26d602089b49bab 0x26fa6ebc0411ecd))))) (q (q (q (q (w 0x1045e649bf8082 0x2aae0208aaa979b 0x22255cc0411571 0x10444340898082) (w 0x1936020864c910f 0x3dc204dc0410135 0x1047994ddb8082 0x10602081109bdf)) (q (w 0x39bc31a866d19f1 0x3cdc44741119bda 0x384642b8cfc99f3 0x386e0458099119d) (w 0x23f2715c2091199 0x10fc56a47a38f46 0x2e740a68b8895ab 0xf1c6fd4b9d9256))) (q (q (w 0x37ee49788cd1222 0x84c31f8401007d 0xfe2a38d13042a 0x1df452f8bef0ad9) (w 0x1cd447181731a8a 0x3a1604588cd03de 0x12547428cb91485 0x2c9a742c47b0be6)) (q (w 0x324c01f8e8518f2 0x24ac2a3806d0be6 0x30a44918b9d0b06 0xae4115403f9256) (w 0x133c5c78dbb04da 0x18fc37b86ff0d9a 0x24ac01f88570aae 0x18fc50d403f973a)))) (q (q (q (w 0x9412a45578dee 0x2e7642b85ec8d9b 0x9543fd80cd05bd 0x3a1627585809853) (w 0x3a2616d8edb05b9 0x17166f887a50b89 0xafa745c4471429 0x30b42424e8f851a)) (q (w 0x3cd41a68b2e9d23 0x1bc0e44e959736 0x14d429c87dc9d3b 0x14e61a6838e8a6b) (w 0x280e21f82851405 0x9be31a826f17a5 0x2fd2264c4c91eb9 0x14a42bc850f167a))) (q (q (w 0xbac6b888f4967b 0x3a9e2ff862097eb 0x2b2455d85ff172d 0x2e5e1258d7106de) (w 0x17ca758c44d14e5 0x1a02759cbe71dde 0x204442685e108c6 0x18fc64c4eb9895a)) (q (w 0x121264cc6ff0df6 0x19bc03c4ec1814e 0x12742c385e080f3 0xf4403d8e8e9d8f) (w 0x3b3e2468c569d1f 0x191a76ac70d0bb5 0x5c40ee4d9d9b3a 0x3b6e09c87549db3)))))) (q (q (q (q (q (w 0x16aa76ec26d1e21 0x2d42775c5030216 0x19b46a04ef189ee 0x3c1e3678b9a9de7) (w 0x3c6e53882b91621 0x3c7e0048bf31635 0x5b2790c1931cc9 0x3fa791c1c912d6)) (q (w 0x3cce0b28f2f92d6 0x78479bc7850f19 0x2f605e8d229e73 0x15242f781c102c9) (w 0x3cee2a481668383 0x39827a4c0af1e9d 0x56407f4e618016 0x1cc27a7c07d0392))) (q (q (w 0x10c40224f518cb2 0x3d5e1428b748863 0x74c74f82eb12e1 0x392e7258df492e3) (w 0x14b40668ecf1b39 0x1c1c57582b50e92 0x13e408c84ef0776 0x8ac195824b0a52)) (q (w 0x3454883831bb2 0x9040df89110492 0x24826cec9c714f2 0xfdc26f81731aae) (w 0x14a449188cd0176 0xf44575892b0a5a 0x238c1dd870b0e1a 0xcac1258927045a)))) (q (q (q (w 0x2a441c18dd90456 0x6fc4888249001a 0x36744e38a790482 0x29e4124800d1b9e) (w 0x189442c4d57938e 0x340435b85f91252 0xeec38382d1125e 0x2c641fb84df0232)) (q (w 0x1c2c495852d0a52 0x24b456483970692 0x249c12085311aae 0x2a440a9832b0496) (w 0x271c53c8249001a 0x266a42cc1bf1222 0x1adc1fb89290bf2 0xb442968b191a02))) (q (q (w 0xd2438583bb1256 0x355c4968ac9072e 0x2a440a9824b124e 0xcac383892f10b2) (w 0x6fc4888249001a 0x266e53c89c70482 0x137c35b85f91361 0x24b4385811d1256)) (q (w 0xcac39a83830696 0xdc40df8911138e 0x24a40ff88cc9363 0x2a1449283bd07a2) (w 0x31642a386f50776 0x26c411583971bb2 0x904383892f1336 0x22e4195824b124e))))) (q (q (q (q (w 0x9240068a9102a6 0x6fc48889c714f2 0x17e46e841ff90b2 0x162c2ef881112e6) (w 0x151c38589251256 0x8b439a8ac91aae 0x248c42c824b124e 0x65c0f888cd0352)) (q (w 0x6fc4888a9102a6 0x92400681ff0232 0x30fa4b9ca79138e 0x6bc5668e350432) (w 0x14a42a28b370a7e 0xfdc4cc86251252 0x1cd458c8b1b0a5e 0x21641258927045a))) (q (q (w 0x4640a98371032e 0x8ac1c1892d03fe 0x34548824112e6 0x24444e38a790492) (w 0x22449241ff837e 0x8ac1c1892d03fe 0x1cd40068a9112e6 0x92c12481bf1222)) (q (w 0x7fe4e38a790482 0x126242cc4ab113d 0x3c4453c49739a66 0x35bc4944999938e) (w 0x8aa4cdc2e305ea 0x2444713819b1d7e 0x6fc6ee49b1837e 0x2b366478bb8950b)))) (q (q (q (w 0x2c663528bf70ae1 0x11ec4e38d711da9 0x6fc488800b000e 0x6fc42f4bf794f2) (w 0x199a5fbcbf710bf 0x6fc48886678492 0xdb45fb89c714f2 0x130c6644bf7938e)) (q (w 0x24b435b8ab2991f 0x1c1c4978ba10cb6 0xc2c55d8d231252 0x2664385892b06d2) (w 0xb8c4e38d71124e 0x248406082e11502 0x29e40df89110526 0x199c1b6499997ee))) (q (q (w 0x29e40df89111332 0x7fc1b74667938e 0x1c342ee41ff938e 0x7fc196832b001a) (w 0x26660df8911138e 0x2202559c6b7125d 0xd8c1908a791332 0x24444e381ff0cce)) (q (w 0x2e5c76a41ff837e 0x1c4e381bf1222 0x7fc53c80c10016 0x176a0a9c66702a6) (w 0x248c4cd87fb0496 0x8ac383892f0e1a 0x1c2c0a98383070e 0x3040568921113e)))))))) (q (q (q (q (q (q (q (w 0x1c33389c70116 0x6fc48881ff0016 0x276c490415394f2 0x24ac03385f9159a) (w 0x2bac494870b0776 0x29dc49388e31a46 0x233416e82e3045a 0xd8c542892f1362)) (q (w 0x54c5ac89c705c2 0x24440ff82930cce 0x24a2440ca79037e 0x176c4ed8b550986) (w 0x19c04485f9124a 0x1c2c1dd892d1256 0x220411583490706 0x2c00387351246))) (q (q (w 0xb8c1168a77124e 0xd8c542892f05ba 0x54c5ac89c705c2 0x24440ff82930cce) (w 0x24443868a79037e 0x16347154153837e 0x120a0ffc589124a 0x12ac58e86679366)) (q (w 0x248444f8ea10ee2 0x24e40f648819252 0x64c61b88cc9273 0x54c0df891102de) (w 0x266e725836c9333 0x67c0698d31149a 0x67c2e049b18816 0x276e0a981bf1222)))) (q (q (q (w 0x24e24cdc19f1335 0x29340f189db0052 0x54c0698a471336 0x2b924cdc1bf1222) (w 0x17ac03c49db9f4a 0x22045eb85e7166e 0x18c04588f5087e 0x1c1c49781ff1cd6)) (q (w 0x3934067885f0bb6 0x2a444d0847b11de 0x7b410781d301a6 0x24444ed89231336) (w 0x24443868153037e 0x6fc5954079837e 0x24b45868a9890bf 0x2004298854712fe))) (q (q (w 0x24bc0ff856b17ae 0x13e421f892b0e0e 0x7b404586df149e 0x217c491820d0e6a) (w 0x1e40a989db1336 0x1b7e26f81bf1222 0x1c2c497897f0dd1 0x24b458687070fd6)) (q (w 0x14c42a3843f090e 0x14a40458a4f07ee 0x1cd436f81ed0a5e 0x54c4ed899b041a) (w 0x248c03c81bf1222 0x2964491407990be 0x24440a989db03de 0x1c3403c8925037e))))) (q (q (q (q (w 0x22c52780b7113e 0x54c0df8911149a 0x6fc48881531776 0x16245a046df925e) (w 0xec423d885f1246 0xdb46fa81ed1342 0x23bc548832d11ea 0x74c39a892f0dbe)) (q (w 0x54c4ed81ef01a6 0x1e449281bf1222 0x10dc5c543b1950a 0x2334491848b0936) (w 0x64c0d3840b1362 0x276c0f7816f148e 0x1e449281bf1222 0x54c1d88e47149a))) (q (q (w 0x391c4908a4f03da 0x183a36fc1530762 0x74c39a804b03fe 0x1b7c03c892503de) (w 0x276c103889f036a 0x12e0a981bf1222 0x22c05b880f113d 0x233436f8079124a)) (q (w 0x293438689230096 0x24440a983b11c8e 0x12e0a981ed037e 0x9ec16f8a2f04a5) (w 0x3a9417d892d1e4e 0x308c4948737124e 0x129c57388111172 0x200c3fe8b5b0a62)))) (q (q (q (w 0x1c7c44f89991716 0x7bc06983c9087e 0x11ec1d88e47149a 0x78c523816f0dbe) (w 0x64c466858b13b6 0x54c02581a71246 0x1e449281bf1222 0xdcc1bb88488097)) (q (w 0x34e04b848280f3 0x54e39a84ab179d 0xc1a0f1c3071255 0x3cb433442539052) (w 0x38342a388c88763 0x1b7e16688f48793 0x1ba63f8878503b9 0x386c55e88830e1d))) (q (q (w 0x22c3b888f505be 0x135444f803f0d32 0x13bc27584c31242 0x53428886f70d16) (w 0x7ec1e488c91c1a 0xfec118879a8e6f 0x14415181090672 0x1a94304860b157e)) (q (w 0x15c44c386510d3e 0x297c5798ac710e6 0x10fc2fc87e90fd6 0x42439b84828213) (w 0x249c490849b087e 0x188c275892309be 0xfc22085110dee 0x38340fd814d0986)))))) (q (q (q (q (q (w 0x14a2084c3c91192 0xfc34c81091d2a 0x38340fd88c90792 0x42435385ec8213) (w 0x86219cc3c91c1a 0x8a41c58aad0192 0xbd4065473781d2 0x1cdc1c7822b1d9a)) (q (w 0x5a410c473781d2 0xd4c11483010192 0x1fae07486fb0db2 0x1cdc1c48b3d0431) (w 0x125407480430fd6 0xce42e283f518f2 0x324c2f98d1510ae 0x15743208c5d1c22))) (q (q (w 0x1a6462f81090bda 0x23241e48e0d007e 0x13f429445c583f6 0xce42e2800b0e6f) (w 0x317c08485ed10ae 0x232401f86990792 0x1c94084ce0d03f6 0x5a408a813483f7)) (q (w 0x14a209ac2210a52 0x63c11589e5022a 0xce438287368673 0x5a209ac109026a) (w 0x11e4224800d0246 0x4d410e821f0102 0x3a5c1158c9303f6 0x11243928478826b)))) (q (q (q (w 0x7ee6498109001a 0xce644f8a8311c5 0x111c49187071222 0x7ec00580cb092a) (w 0x23d464982e31b8a 0x32e15b810905ea 0x290c5aa844900d5 0x216a0fdc47b001a)) (q (w 0x23fc48887b700f2 0x22e40fd8e671476 0x19dc38889271256 0x1e6084829d08ae) (w 0x4d415b816b0196 0x8ac17a82ad11ea 0x3a5c64983f50086 0x18fc32086870d6a))) (q (q (w 0x1bfc79a86fb15ae 0x42436e8a63147a 0x2c1c5928a1a8197 0x7ee0848a6d026b) (w 0x19b437b8e970455 0xf260848e310c7e 0x1dfc43981e3124d 0xfdc0eb88e31ab6)) (q (w 0x14b42dd808b0192 0x95428e87311a56 0xe0c1a489110e0a 0x324c556822b0e0e) (w 0x1a343788623197a 0x9b41e483f50cd6 0x32c56b8109026a 0x371419c41e383f6))))) (q (q (q (q (w 0x233452f8ee08673 0x272c29487a109be 0x22c19c8b3d12ea 0x119c4888923092a) (w 0x1cc438388f50e0a 0x78c7078ef305ea 0x1bc465e837105c6 0xf241fa866b0d1a)) (q (w 0x2b5c084813504da 0x42438181fb0196 0x1a4c31f8ef68197 0x7ec56b80cb0d2a) (w 0x2e1449240cb8212 0x17b4589852c83c7 0x42406581e3035e 0x4246538c948197))) (q (q (w 0x1edc47f45c59462 0x3e0439bc9271256 0x244424682dd11ea 0x200639b88f48fd7) (w 0xabc29487eb0a59 0x8ac77983d3056a 0x1fcc36e86770692 0x1c0c36786fb06e2)) (q (w 0x32c2e281fb1e0e 0x1edc48247eb8212 0x20023dbc94b129e 0xe0c00682550ff6) (w 0x1c1c1158c931222 0x143c398866d0d0e 0x1bdc36e867709de 0x1b3c37d83710fe6)))) (q (q (q (w 0x17140fd8f070e06 0x1fac29481fb8212 0x21bc11540cb8196 0x78c08487311de6) (w 0x119c65b8d5a8b8b 0x31122d3c5bb0b4e 0xcec27086c706ee 0x1a943508e7d0542)) (q (w 0x2b1c5028aef0752 0xc5c3be877f141a 0x24ac0c18a870bf2 0x1c14381813f1246) (w 0x238c084871111fe 0x1fae5fd86088eff 0x1e142d3815b06d1 0x21bc27e87eb105a))) (q (q (w 0x17e447a82f50456 0x1c0c491892b0672 0x238c1cc854b0e0a 0x190437a862305c6) (w 0x32f4493868d0efe 0x150456b81090d26 0x153c45c8c5903c6 0x1b7406585471b8a)) (q (w 0x16ec2e2815a8b4f 0x190472b83690442 0x2b5c34686ef0dea 0x1c0c2a7854118b2) (w 0x56e2a381e30212 0x35a40648d6103d9 0x1e434d892a8b8b 0x1a4c15b82850752))))))) (q (q (q (q (q (w 0x15b408481e30cd6 0x1e840b78a0d14be 0x2dec04589cb03ce 0x160c2338923092a) (w 0x88438187310e0a 0x31dc1808e0f1de6 0x19040ad85c511ea 0x169c17186ef0dea)) (q (w 0x19ac65e86930d1a 0x1b740848c5915ae 0x78c2a5854f0a82 0x1e61cc80cb0a8e) (w 0x24420adc7070211 0x3a9a03cc15b00f2 0x1cc22d3c2d50e06 0x1c0c1148ef315c6))) (q (q (w 0x18e42d385c58602 0x3e2433586930d1a 0x268c50d83f50812 0x28c4261853f0a8a) (w 0x424065807914da 0x19b4157873080f3 0x169e1c687768197 0x2fb234dc6411981)) (q (w 0x1c023bfc1091de6 0x1dfa380ce970716 0x238a3bfca6d0d36 0x1e860bc81831c56) (w 0x18e408485c50d25 0x3e222e2ca310d1a 0xfcc335869301d2 0x131c26281e28fd7)))) (q (q (q (w 0x3a424b480180f2 0x28c2407c693183a 0x216e0f1882d8a8e 0x286c37b842516f9) (w 0x216c2f687250b66 0x4243828a3103c6 0x203c50d485b9002 0xdc439b480f9d92)) (q (w 0x1b7453886fb0706 0x203c53689110456 0x9c417e82fb11ea 0x1ca439286930d1a) (w 0x424381870700f2 0x1cde42d86771002 0x3a5c37d877f0e61 0x42434982fd0456))) (q (q (w 0x1cdc2f68a6d1e4a 0x1dfe42d80791002 0x1bec1a581fb0a41 0x1cac391822b07ea) (w 0xf243bf866d0cd6 0x1cdc2f68a6d1e4a 0x216c400810900f2 0x29b40848ce503f7)) (q (w 0xfdc4d743c990b6 0x21cc4e586090116 0x1c8e420883b0f52 0x10dc23c80e10929) (w 0x31641f987230cae 0x249c47a85f9050a 0x29c417182fb0c46 0x24ac1e486930d1a))))) (w 0x1c1c03c8a6d1222 0x216c40081090e06 0xe183f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,47688366796045946595128224375317454862),(2,220453289410566),(16,126455515504777),(22,123709555343393),(24,17833685210871661313736710),(27,7969898751338826858631),(30,4888595568657767060404891605606545),(31,1121528813466951794),(32,9150620989088540393569),(37,63),(54,133605495619790),(60,13892714625),(65,15435980899),(66,39216363952735839507381492535377657994),(68,74961887142613322904313953),(77,74962256289190918019350625),(84,4206235996809310306327),(94,8892118868581959327883),(101,9335151512112028033195),(105,12322785372643845726225),(111,109412078534791),(112,123160067956865),(115,65289705754905495026737299),(118,71334740848004539675189385),(120,138554573062273),(132,2064513),(135,130869245464505973024653331),(136,616567288468577138173910843565),(144,123709085188241),(147,7859258829188887683219),(151,7969952807180618113160),(152,4949432886693967323635782427803794),(154,1139543211977146575),(155,62266099893248066233385094),(160,517290349550174368700421426912865582178348),(163,13355960679953819361322),(166,132506252378321),(167,13356424607341898162218),(169,319422685204933056862561189905),(173,1532033),(174,87421510426652),(176,1085487920612253835),(196,38689205310399632042614801),(198,27202970889757340920266758),(214,981886983952629915),(215,123709286916303),(222,123705729720474),(223,516155),(224,8301845569073558265992),(226,121508719665298),(234,120407194648609),(235,123155906789409),(236,131953275027600),(237,10551816850933027127318),(238,10551816850933027127310),(239,10551816850933027094542),(240,10551816850382935736334),(241,16107962497),(242,67704568679283300885594143),(248,86871888822305),(252,1008893188151312417),(253,14497210497),(255,725166959570427995),(256,85771571437601),(269,4543774787472882811956385713053832),(273,222104838832168),(280,31131758528153741401669642),(286,10847144907794660253719),(287,133606166618259),(297,1914093070531223622),(303,8264929562378313613464),(308,104579684166843116713918490),(311,9298280541963484094633),(316,1532018),(338,74962366951659658565574834),(341,128452353101016640017219596),(344,138548934877277),(349,5111711970866114490478215791067284),(385,594274089419844137426158207116),(386,136904768684149),(387,1612351895497400390),(398,17531416866987303042629638),(401,138544975421531),(404,9003105606938620502163),(412,67705675718114904082087983),(423,9187577558973267247304),(434,1794172),(446,119857237205085),(447,4427475311459307946008),(450,120408805523591),(457,136351858475160),(458,124825575786311582350811195),(465,1414163272303001642),(466,1414163272303001626),(467,1414163272302936090),(468,1414162721943142426),(469,136351858450599),(472,307042983687456023622700843014),(473,9298276038911934242894),(485,1089973376687325319),(494,1531994),(495,8892267494516890919078),(496,16443441365),(497,38689020838445948128845853),(498,10551947470165694996494),(500,10551785325185745502233),(501,4722722293080878473238),(502,599232499111769452597506064552),(511,1837524727892598790),(513,1121523315976560841),(518,123705729720462),(536,977373488317800582),(537,1049431081818857606),(538,76171514199764864320585902),(540,856689267197407851383156326406),(542,37222846517226809697148522232261279888),(544,16711950546),(551,9298239996920776065083),(559,96217938993297),(570,995390085313699978),(574,85770296074299),(575,1504246261309063238),(576,233653469265962),(577,1504246261309063182),(578,1504246261309030414),(579,1504245711217672206),(580,66499000698579723998519450),(581,932356186829086879),(599,100616522227758),(606,1035929630799093894),(612,9335174030110903509197),(621,4665494015986607841878258310414482),(637,7637789816663504404615),(652,8301994203254759858316),(653,623997044361407791259945992392),(654,936862534161784971),(659,118761350307975),(666,1837521980254421017),(668,1103483625746530456),(670,4427619444241717592088),(681,8892344074405005230233),(682,136903761952921),(683,76473745668184817987723480),(686,9298280542513307295960),(693,1558296054712647754),(694,1558296054712647706),(695,1558296054712582170),(696,1558295504352788506),(697,995415928669298886),(699,133055739748507),(700,121510196502728),(701,12482633771),(719,1035928531555958918),(720,1013431426891776160),(723,136901614207129),(724,66196547657538609962229900),(725,3099395317538511470598),(730,123155906756641),(732,139103053611165),(735,1008927827197239452),(736,13289087122),(737,12987016787981636993041),(738,5030621959227740592161417774366849),(739,133055538389127),(740,12987052816778924777545),(741,10551974489564368805902),(742,316940156034318402448647249937),(743,1085468127255675049),(744,8043708236831950323793),(749,8929260079450311245958),(750,133055537864839),(751,12987084341976316444704),(752,12987084341976316379168),(753,12987084341976047943712),(754,316941969902739739749866799121),(775,1532028),(777,9187528014429362528439),(779,37782326473737725026844701),(791,4612194968619949875217),(795,1135039612752502985),(801,120410416078987),(806,1558365331662716954),(818,87421510361227),(819,1661872248267030542),(825,131957301805227),(836,15906513073),(840,936862535571259531),(845,1121528812326559913),(851,14832828629),(853,788221204926414987),(855,4612194975768923201595),(863,9187573055923462799541),(864,13355960679952678346799),(866,75264598469620858474897608),(868,1139547611231748312),(870,1035927981128999055),(877,114363102224523),(879,11142617080943813640206),(880,5030636814205906635218876694396975),(884,12359597770156563185678),(896,75264192569185943292158081),(909,1008923428546789520),(911,1558296054712623130),(919,134706416558269),(921,133603213631654),(924,28455206974),(931,213856219643910),(932,9298280542513307254996),(933,130305953980587),(934,123705729695897),(935,1121529912375025817),(936,213308745809960),(937,222652312666118),(938,224851335921670),(939,224853617901608),(940,12765561280206010277919),(941,123709823721632),(942,8043730777923791315082),(943,3514655),(944,3547451),(945,1013397337668722827),(946,1139534415280079048),(947,23575750664013640577925126),(949,3514641),(950,3547409),(951,216057524879400),(952,113259361722383),(953,3547417),(954,3186971),(955,1121498023584923801),(956,27808651527885493341773846),(957,3383583),(961,136905573728409),(962,3547423),(963,218256548134952),(964,220455571390504),(965,7261360160768925166130698052501575),(966,28992077886),(967,3187043),(968,1085463728873414795),(969,11585361472654636605471),(970,3350823),(971,3186987),(973,17531121683048928624328710),(974,3187015),(975,38689426536200734379425806),(976,1013398432951787547),(977,38219077857660543034895253730585075744),(978,132505983885488),(980,3547439),(983,711654513233231905),(984,8117409665079062012051),(986,3023201),(987,40213812381354693191903533852608888879),(988,74960116115567355374223382),(989,75264524642109965081100456),(990,3547447),(991,2103172047373022330904),(992,4722929496602324992062),(993,128103306305670),(994,16309248216),(996,2842939),(997,13208332681418425950255),(999,136355079839911),(1000,3252597),(1001,112163676168327),(1002,218258695880776),(1003,3318099),(1004,1824026575072108616),(1005,554659402002359395574820093978),(1006,224306009833544),(1007,557139818393957665187208216715),(1008,1622099),(1009,1837511533753065478),(1011,134704671441075),(1013,5132046386646281077086516443095185),(1014,3481935),(1015,3514703),(1017,136905573990569),(1019,4612122917624927993888),(1021,96768768655499),(1022,3383643),(1023,2842911),(1024,14027448449),(1026,3514715),(1033,4462655056206179551408873255616652),(1034,133605763981519),(1035,13577312604388663763017),(1036,576493741612089370),(1037,13023919262985399754778),(1038,76171477306276165937881288),(1039,222109000056931),(1040,1504252308690165830),(1041,1720521),(1043,2941263),(1044,3481959),(1046,131956496605313),(1051,571966081251109704570960994364),(1052,770203507882049675),(1054,3615976219646072840234),(1059,200666509836360),(1060,37480832969660159670714408),(1061,76171477306276165937889480),(1063,1612407420834603046),(1064,3481969),(1065,7708172398800220013494626989596701),(1066,309514329630174494103362068497),(1067,123709890977992),(1068,79172421165135),(1069,16107823233),(1070,73148498539320759702372486),(1073,1121528812863414441),(1077,4722780864068645937214),(1079,101167352160403),(1080,1085468127255666827),(1081,3449191),(1083,106390785351392678063595552),(1084,12987016787981905813536),(1086,4612231017210392854588),(1087,4722929496601989447742),(1089,842269349062525062),(1090,4169401060405654708286),(1091,8929260029963160502310),(1092,6789122479188067098759),(1093,28186771518),(1094,36573880323514957748928556),(1095,28723642430),(1096,1035927977571672118),(1097,1135039061318017102),(1098,837766299459616934),(1100,1089987120784138406),(1102,9187559539076259971189),(1104,1080977169931051089),(1109,708174850526816272957429399599),(1111,123708951330963),(1112,6715317487937110900759),(1113,7969952822572371615880),(1115,27717009467),(1120,8855148809893817745441),(1123,2072666),(1127,96768432914478),(1132,73148498426729119146401926),(1134,856730677112889084747889475675),(1147,626472622171585121259710218448),(1148,69520097640890996618215539),(1149,9335137995266167873743),(1161,1080950780377014302),(1166,4462595626923232900505789285925004),(1167,343040851092110532613663108647696220938272),(1180,842269348727087246),(1186,1085491220019675289),(1195,74962293182698311858643142),(1198,6789108968389117878408),(1201,41875712504042078660114793303865016376),(1203,133605361385670),(1204,95667176218673),(1205,14832836817),(1206,113813011112078),(1207,1013429227197423769),(1208,11142342353119804121105),(1209,981898531508961418),(1211,4612231017210124419128),(1212,9150621011627119288416),(1213,65289668825384701358342279),(1214,932357836364963985),(1215,3449209),(1216,7637780809464249835658),(1217,14564294809),(1218,4722803382616404246560),(1219,1630356947285434410),(1220,13872496542763753201752),(1221,4722803382616941117472),(1222,1135039062525976672),(1223,4722780864068645797914),(1224,1612416766616289350),(1225,932356183070220359),(1226,109412398870099158672826415),(1227,4722803380417380991008),(1230,7674777890846512652426),(1231,3099395317540793450536),(1234,8486150848330982481935),(1235,79171347030041),(1236,3088695),(1237,9150666051479267909830),(1238,120407194755214),(1239,977397681265098894),(1241,3023183),(1242,38689795660246588066226193),(1243,116562259992721),(1244,954876934080757899),(1245,111526358554691710335696904),(1246,91277699689437103546294314),(1247,539789009958036508878114643982),(1248,2482463),(1249,62871780364736984255660168),(1250,10603716663),(1251,12215107647),(1252,16711803081),(1253,1360119526280519694),(1254,981898531575742554),(1255,123705729622158),(1256,563012081197498416),(1257,14020088512500382261301),(1258,132506722082992),(1259,1712329),(1260,4612122917624525439038),(1262,9335169526511208620205),(1263,1085484072322023622),(1264,8892366588004559020166),(1265,153519073715405641344901922830),(1266,9334975834338937225364),(1267,88521223381088),(1268,121504357154906),(1269,15503843470),(1270,29017651170518961222123548),(1271,1044962122311065775),(1272,136904768422041),(1273,1121523865665077401),(1274,1013424278857834649),(1275,1751932692720738310),(1276,1121530463808848073),(1277,8855450584058294812829),(1278,3514721),(1279,4722776354421503148046),(1280,1085491219751575712),(1281,225329268581196321876955488270),(1282,3449143),(1283,13356005721448121065551),(1284,120407060603014),(1285,2892123),(1286,3416379),(1287,102814874558598),(1288,1013428676904296593),(1289,1013430326843285711),(1290,127007553347786),(1291,123709823385753),(1292,4722645723640808816662),(1293,139103322218696),(1294,15101239494),(1295,3481903),(1296,93469629595694),(1297,120407194820742),(1298,10588710352276196573206),(1299,123709890961565),(1300,4722830383871055749134),(1301,127005875388591),(1302,3416445),(1304,16644964481),(1305,11584965138294637977631),(1306,9150670557827942711496),(1307,213310893555784),(1308,69519986919886462005698694),(1309,102815075917971),(1311,842261101919944838),(1312,14698610835),(1313,87420973473870),(1314,138554371711148),(1315,102815008776326),(1316,96217939001483),(1317,1121523315976560825),(1318,12215238719),(1320,113811198828698),(1321,18136064262251954405949466),(1322,120407261962387),(1323,3383631),(1325,8523179476360577040518),(1326,1139543211977187537),(1327,3416411),(1328,8486322008206566809616),(1329,9335174030110500782264),(1330,7969714102104837218440),(1331,9335065927774847107184),(1332,2744607),(1333,198094285153421644000561152017),(1334,16644833409),(1335,76473708761179823231574216),(1336,1121528814205984976),(1337,127007486197902),(1338,1044962120432017583),(1339,1040432130981970062),(1341,13208413754460270542886),(1342,66196252509633430609363084),(1343,842269899086766219),(1344,932347939015483531),(1347,10551947470165694996502),(1348,14497259667),(1349,14295441555),(1350,9150670557827942449320),(1351,4722645723640808783886),(1352,102816686727315),(1353,132505715417264),(1354,1135030266030686301),(1355,116010826260627),(1357,37783396492999085888569418),(1358,837760799686606894),(1359,279798327893830694733579763729),(1360,3449203),(1361,6494024117452704669832),(1362,132502963200105),(1363,114363101986951),(1364,87421711761561),(1365,58491143595840572172175143684769849376),(1366,833263249520951440),(1367,96217938935951),(1368,932332543839166602),(1369,138546586230899),(1370,120410684883144),(1371,65289669010057027776749704),(1372,4722911475605067776056),(1373,842273747646120104),(1376,1918659564040838266886),(1377,1918673076490464280582),(1378,9298275992726473170974),(1379,3416435),(1380,136351858401432),(1381,11142112676136213594126),(1383,123155504037921),(1384,13651153631026661179442),(1385,7674777882052365959310),(1386,32644354792833212232359950),(1387,132505379938511),(1388,14094557319),(1389,1630371792168960074),(1390,113810192195719),(1391,111225640025575111036100625),(1392,109412682498185),(1393,1117027414004408500),(1395,3481963),(1396,3984830019282997207066),(1397,103915594293390),(1398,96218677321870),(1399,11585073225236054728730),(1400,13355929148158552530991),(1401,3416427),(1402,4464548965584470523936),(1403,72846045714492562034884760),(1404,1040455771018895529),(1405,4280162598437968822346),(1406,576493741612089391),(1407,1085497268072218825),(1408,3187027),(1409,4206235996809310306322),(1410,492724317066838446410618322961),(1411,1085491220020134095),(1412,1711436585461579836),(1413,134704738697416),(1414,136351656902713),(1415,113810125045895),(1416,1121528813870252208),(1418,112163810402442),(1419,126457931743375),(1420,34760233285631686878838810),(1421,126457931743366),(1422,1657393389933035568),(1423,136904298930380),(1424,12281339943),(1425,14497210569),(1426,15101190345),(1427,123708951331019),(1428,136904298856608),(1430,14094229639),(1431,1135041812513841332),(1432,12765709902292852490266),(1433,14832779468),(1434,132505044336841),(1435,15101272268),(1436,14832779473),(1437,1080963428250878096),(1439,132502963167313),(1441,91268995047467),(1442,1013430876397363357),(1443,1135039612819579088),(1444,73448995856160252103032966),(1445,8523206506205483950226),(1446,8892375597952793968813),(1447,8486484144393913065499),(1448,15503868111),(1449,195616893917576365164294520846),(1450,114363102093451),(1451,1013430876934234265),(1454,986376289995956366),(1455,13577312604388730871887),(1456,61057026490673648194666635),(1457,1085494518957400233),(1458,12987052816778052313120),(1459,13577366650331360264209),(1460,76473708761179823164465352),(1461,27918336062),(1462,1040451374650351820),(1463,15200693646216236204092),(1464,113810125045899),(1465,9187577559523492823249),(1466,576493191252230170),(1467,1080961228623446157),(1468,8855364983771751915550),(1469,114363102478471),(1470,981899081869263046),(1471,15975159621249294188566),(1472,1720409),(1473,109413756493959),(1475,9187577558973267321032),(1476,136904298954960),(1478,130307229155533),(1479,1121528813467541680),(1480,13208413754460270772294),(1481,100617193595046),(1482,1121523315976634537),(1484,1040455772629491847),(1485,1121530463808970968),(1486,1013430327178821832),(1487,131955220553809),(1488,623997044361407791257462661287),(1489,12765561280205473407007),(1490,891425031574052344718489616454),(1491,1040428282691068039),(1492,626472924513770026206316077244),(1493,1135039612752101545),(1494,1013428676837245085),(1495,69520134529876093897367686),(1496,86441110967250403264249873),(1497,12323397906179002335311),(1498,1135039612819472588),(1499,9187573055923462799573),(1500,12765709898993511948317),(1502,123708816728209),(1503,981886983818403975),(1504,1085491218744606873),(1505,133603012305043),(1506,9298280541963484373200),(1507,229255422951498),(1508,1040455770549117063),(1509,9187573055923462873301),(1510,12322861933837510909966),(1512,14630379595),(1513,127558852501670),(1514,9150521906047507890285),(1515,7969407821041325654030),(1516,123709286916241),(1517,940873120095320660024565923891),(1518,792729753094414482),(1519,702645114417979425),(1520,87971601719431),(1521,123705729687694),(1522,8043712773423704948874),(1523,132506252443808),(1524,563012082808258622),(1525,13577366650333038387279),(1527,1769555),(1528,227808473205771007812436181006),(1529,1035943925054292115),(1530,8523224524998146662417),(1532,544757697290793403921059741836),(1534,14094033031),(1535,1085466478122492072),(1536,14496194631),(1537,100957333674368742474727496),(1538,7627077366491404415415201427030088),(1539,179771359182854),(1540,1085466478122434705),(1541,136904298954912),(1542,14020088512500852465756),(1543,15503917257),(1544,1085494518957547718),(1545,132506655146185),(1546,15089792453708613804042),(1547,15638134985),(1548,136904701657289),(1549,1801502528748806162),(1550,132506990485703),(1551,132506990485680),(1552,4206317070399232958482),(1553,15503917191),(1554,1504253408134668358),(1555,8265136755452319170704),(1556,4665464295148688608783003817214086),(1557,37480131907821365445066780),(1558,1769543),(1559,199018182058061),(1560,198465338834984),(1561,65289816399338940839116936),(1562,120409073909919),(1564,9150666051479267508390),(1565,14228791500),(1566,27717009470),(1567,1085491220020101280),(1568,12483739711),(1569,138554572284025),(1571,121510733349021),(1572,37782916796570231252451357),(1573,91279803055165096853897263),(1574,8560329705972183711912),(1575,1089973376687325330),(1576,1089998115900416135),(1577,783720353943920781),(1578,16711999689),(1579,9187564032779745624237),(1580,16711885004),(1581,100067437764751),(1582,76171514204273961841959128),(1583,9298280542513911234761),(1584,101716906614956),(1585,1139547610493149365),(1586,17531343052985563827470346),(1587,4722888963654916128830),(1588,3394610786062217854990),(1589,911193692718559914615343013959),(1590,102816619479187),(1591,1135041812513849533),(1592,1139547610493419733),(1593,7969817691493806317713),(1594,1139547611365474472),(1596,136904298832075),(1597,623997044361407791259610415304),(1598,1139514621654532253),(1599,139100905865373),(1600,842273747645841542),(1601,13872496542763753201720),(1602,132506990280785),(1603,8892393620597372199057),(1604,13577348635934797389872),(1605,127558852821199),(1606,932333094467485841),(1607,7261726632733180496448369571192930),(1608,1121515068766748853),(1609,14497210503),(1610,9335174029561080512725),(1611,76473745650164371560169672),(1612,9187564034978970435768),(1613,932325396946477190),(1614,9187564044322335940742),(1615,921139219441970303187357958226),(1616,1139547611365736648),(1617,1121523314097250473),(1618,13651153627726985224245),(1619,15503917263),(1620,127008761045127),(1621,14020088512500852293692),(1622,13208413748962376736809),(1623,114363101986891),(1624,1612398074985767010),(1625,819750800968704143),(1626,121510599155912),(1627,114363102478351),(1628,16309223571),(1629,1135039612819472587),(1630,1121528813870244045),(1631,9298280541962209190092),(1632,1085495067505270953),(1633,14631428297),(1634,133606837706953),(1635,8486344547653704114310),(1636,7261726632732959085979889155498082),(1637,8117553796213210562703),(1638,13208332681419164295238),(1639,1630356946144419851),(1640,1040455772629557383),(1641,1089990971155439762),(1642,127007485812883),(1643,1121523315305160857),(1644,130306356682952),(1645,7969952822573982228616),(1646,111225898316026437949849648),(1647,123709018439840),(1648,1504252308622983182),(1649,119861331747017),(1650,1139547611097571545),(1651,1139547610023592096),(1652,2974031),(1653,139103322218713),(1654,576493741612023834),(1655,8892375600151817486536),(1656,1121528813870399686),(1657,1121520016837714127),(1658,9187582063123053093072),(1659,87421443252359),(1660,38688983814330319892619278),(1661,1121523863249158325),(1662,8486497689285307252936),(1663,12765561280206010277917),(1664,1135039612819210412),(1665,716158662817693830),(1666,8855473083357954695207),(1667,114852675792881974466011165),(1668,13892698247),(1669,386265100908553022112253861902),(1670,1013428676904345745),(1671,1842004685268148230),(1672,1824007878944710662),(1673,123709890822301),(1674,1013428677374443677),(1675,13429788193594314203180),(1676,132503232192687),(1677,47524566194755786625199409716464574496),(1678,4722884453456339779622),(1679,1085463728873414798),(1680,8892380097151891718286),(1681,1085463729074946190),(1682,932356186829086859),(1683,8486322025257252274310),(1684,896312544523829383),(1685,837765749099577482),(1686,1044962122311000233),(1687,1013412731167154318),(1688,936862535235526815),(1690,8265123232005697019962),(1691,8117414157133615882380),(1692,1049465169229701254),(1693,1630362444038250538),(1694,14496686215),(1695,1040428282691272873),(1696,1085497266528559277),(1697,11585118278274758598685),(1698,86441553689108172293513230),(1699,85221950218374),(1700,96218677100583),(1701,1008893188419747873),(1702,114363102011527),(1703,1896072624640639014),(1704,1634898480936575074),(1705,8080651300866537078923),(1706,113811198722191),(1708,9150670557827942441133),(1709,86446239585456102966550542),(1710,4612194968620151210001),(1711,4464548963385447268384),(1713,136901480038553),(1714,8043712770123626700938),(1715,837765749099683982),(1717,14020102025498824507437),(1718,1035948324644085894),(1720,127005942538415),(1721,986375739099136134),(1722,1139544861981777981),(1723,8892344068353730928655),(1724,8523413684433464967302),(1725,563012082405433386),(1726,7708172342585058572317944185184282),(1727,14295883911),(1728,199026838945834),(1729,127008761307302),(1730,316950431165883833704062992415),(1731,986376289995858059),(1732,127007821758663),(1733,8523413689381267292294),(1734,1612380483537928295),(1735,8855274904080005603375),(1736,1878064824006098994),(1737,4722645732437975711782),(1738,11437499272096421175334),(1739,119311173279886),(1740,936862535705018507),(1741,127558852665510),(1743,73148498426729119146459279),(1744,729159),(1745,127008760782983),(1746,14496981139),(1747,38689205305889983759122461),(1748,62266099888730167451058198),(1749,8486511180284925698087),(1750,1135039611141693582),(1751,1121528813870399654),(1752,11585118260682304167978),(1753,8302030247448095752349),(1754,71333560143779537324466315),(1755,30829600828698431366184966),(1756,38689205305888334693007386),(1757,1121528814205796553),(1758,927828394320977935),(1759,111225898279992691517685777),(1760,4722884429816101527578),(1761,38690090848697359949873208),(1762,123155906691105),(1763,12322934001327489499150),(1764,13577731441903123890273),(1765,113260301246479),(1766,96218006151303),(1769,56826413423925238221193362),(1770,2596457950851410630761257678528574),(1771,5111781311527983705351631355232316),(1773,38689795628726339617931296),(1774,2072634),(1775,106390084321065885076029457),(1776,100617260753031),(1777,38688983890914605919617038),(1778,729171),(1779,87971601817747),(1780,1094501167113855110),(1781,7969898751338826858641),(1782,1121528814205984944),(1783,38688983814345163366719510),(1784,1085491220020134100),(1785,1139547610493419701),(1787,9335174027362191507637),(1788,981871585487577118),(1789,11585690287660746555439),(1790,132505379938449),(1791,599232500292505204447992463560),(1792,1117024664621359272),(1793,131957033476281),(1794,1630362445313171503),(1795,9298140884736309698590),(1796,1121523315976298665),(1797,8043694749126906568850),(1799,9335151509361906786461),(1800,8486515705333084176584),(1801,1117024664621293736),(1802,70428415436174596618125454),(1803,1080981022584717456),(1804,1103483076057931942),(1806,74962256293718159898493070),(1807,76473561182720885484126380),(1808,14497259669),(1809,102815008669830),(1810,15089576277628300705802),(1812,981898531710288010),(1814,8855364996965891448886),(1815,130304208887976),(1817,8929061901823173083271),(1818,8892375602350840471697),(1819,1612351895497400358),(1820,128106460790951),(1821,66800715464475091397607563),(1822,7600761199081552486428),(1823,1067455378080784550),(1824,130305752514731),(1825,83571004678233),(1826,76171477306276163790143656),(1828,96768767614991),(1831,126457662718035),(1832,8965946382770330919069),(1833,1035946675377078406),(1834,74962293209700666021634215),(1836,133602945056915),(1837,8965941874773059690639),(1838,1630441611157323818),(1839,85768416796697),(1840,96768768565387),(1841,8855148803289835233310),(1842,87421711761553),(1843,828762947488833683),(1844,788217906391654539),(1845,1040434330609311916),(1846,8855450582408893153424),(1847,1121530463808970936),(1848,828762948495360138),(1849,9298280542513306992820),(1850,8265069165717538734161),(1851,1013424278857842825),(1852,136904768413877),(1853,114852565094406981922807837),(1854,11437499272096421175318),(1855,11437526291494759424041),(1856,97318457401482),(1857,981870484633411611),(1858,990912328840593562),(1859,1008926177123631179),(1860,8597218666330316988586),(1861,1040451924406165709),(1862,1139534415280013472),(1863,71333523232276441975726225),(1864,1504321028166901774),(1865,711654509138894875),(1866,76171514204273961841918163),(1867,134705208270977),(1868,8265069139324829949967),(1869,1135043461982863577),(1870,66496823744058005491163275),(1871,10603716655),(1872,131951059410991),(1873,13356005721448120803375),(1874,1085463728873529489),(1876,6936696433977169379421),(1877,1121528812594897041),(1878,1837537373954220104),(1879,1842038771873669164),(1880,1040451924338524299),(1881,1085491219214500000),(1882,788217906391629969),(1883,233653469462570),(1884,124524082295749764014538784),(1885,932341891634380939),(1886,3763460089243790032902),(1888,12322785372643577421855),(1889,127008760971369),(1890,76171514199765414411894955),(1891,106390194929469433955590176),(1892,1013428677307007121),(1893,1013428674152865937),(1896,4206258514807782735890),(1897,9187573055923462873297),(1899,1751930493697449994),(1900,86440483764441098257408014),(1901,15089576277628300640262),(1902,100617193644201),(1903,1013430876934668495),(1904,12765583798204147130397),(1905,921139219441970303187357696050),(1906,1121528813467697312),(1907,123709823328401),(1908,14314948153214964662301),(1909,28110587807869520008265734),(1910,891425031574052344718489354278),(1911,1085489020795486384),(1912,127008291545235),(1913,1139543210836074669),(1914,1121520016233332893),(1916,9335174032310597722319),(1917,1823983689688825871),(1918,1085491220019667089),(1919,1085495068646301872),(1920,8523224525001301680266),(1921,716158662213771398),(1922,72845418363038630533013646),(1923,9335174030110903435477),(1924,626472924366146514227314466984),(1925,1010267275345448851108805279782),(1926,103916131229862),(1927,86441553765684210439553055),(1928,101167352111273),(1929,1121520017038999712),(1930,9298140851200600817696),(1931,9298276025712023183453),(1932,96768164479022),(1933,1121528813870252205),(1934,1121528813870096557),(1935,1035941176275222675),(1936,102815008792721),(1937,4239479217460481894408915371786376),(1938,1121528812259319953),(1939,842269349196734606),(1940,824254950418817166),(1941,1139547609419391129),(1943,66801158213357756927279240),(1944,309512515798606105955778404366),(1945,547222696003848360892736569480),(1946,1121528813870317752),(1947,19261292606),(1948,4722645723090717425678),(1949,1013411081966788756),(1950,6493974569610130817105),(1951,981886983952621703),(1952,66498483964537087903039633),(1953,321263112565330333312722423503567937839244),(1954,6789217058629136621704),(1955,136905372278937),(1956,62871780292669494613074056),(1957,133603012305077),(1958,133602945179801),(1959,36558171682014199202284711022618157201),(1960,1139544860908814445),(1961,940910601038889697840082829372),(1962,7674566190327541407759),(1963,576493191252271130),(1964,1824007880823758854),(1967,98967926169768),(1968,13208386727914703872047),(1969,111829881506892948152139803),(1970,11437733490063571353655),(1977,1117024664487215311),(1980,8117414155483744403483),(1981,9150593986187239162008),(1982,8117553796212875042955),(1983,11585118260681968443421),(1985,680007),(1986,1117015867118993560),(1988,1040450825162973326),(1989,136355885498548),(1991,8892371094902654230704),(1992,3874072990348069928984),(1993,87971601727633),(1994,127007485845643),(1996,1040445326933450891),(1997,47524322875165791460532466453152391200),(1998,837765747488931879),(1999,981871590654828571),(2000,11142189237329946075153),(2001,2312447262090281893444593884856351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216c08488fb03f5 0x1fac5b643c981c2 0x1e407085f10792 0x216c40081090e0a) (w 0x7c44f140e183f6 0x238c74982850a9e 0x248c47a808b0172 0xbec24a8a6d1222)) (q (w 0x32d450d85b905c6 0x7ec67180e11dde 0x2004383870510b6 0x1e6084873500f2) (w 0x2482070c8050e3d 0x129445241fb80f2 0x15c428185d70faa 0xcd477183a10e3e))) (q (q (w 0xbec17a87d10456 0xa1433488f5108a 0x2b1c41089870502 0x20943f7880515e6) (w 0x42438886091056 0x78c33b8a6d0dba 0xe862fc81fb087e 0xf26272831b1631)) (q (w 0xec614482810761 0x12961d38d750e3d 0x210441f8761100a 0x1c441e483b1130e) (w 0x142c34f45d7887e 0x138441d883d1542 0x1d1c1d88a37130e 0xfec2eb8187030a)))) (q (q (q (w 0x42438883a107f2 0x17e40fd81e30cee 0x327c2858afa8743 0x194441d8aa10aca) (w 0x61c14484a48baf 0x6160c283c8830f 0x13842b885d70ad5 0x6143aa88690fba)) (q (w 0x182400e83f9030e 0x1d8443988050c16 0x1944420883b107e 0x188c37786410742) (w 0x115c33586930d1a 0x42438885f918b2 0x10fc53686dd03c6 0x1c0c495418583f6))) (q (q (w 0x4244918185030f 0x61649381090e0a 0x6160c2815b1221 0x4240c28ce514e1) (w 0x4220c2c1e314da 0x1e43b843a18e06 0x1c1450189228793 0x24440fd81090e6a)) (q (w 0x614171849b02b6 0x175e2a08dfc894b 0x1c8e0c281e314da 0x2752395c7050211) (w 0x195a39bc7310dde 0x10fc142848319d2 0x1c1c0fd89110bf2 0x37b4493872b1246))))) (q (q (q (q (w 0x1364381846f1256 0x1e408484a50e46 0x10a424d81e314da 0x175c1e444a5830a) (w 0x6140f18a6d094a 0x38246fb8bfe894b 0x29b408486351bda 0x37dc11545d783c6)) (q (w 0x42434582f505f2 0x182a3bfc1e314da 0x22c1168483104e 0x32c57587d185b6) (w 0x1f463e882dc8197 0xa644c38d510ff5 0x10fc06587d104f6 0x56c38285f91246))) (q (q (w 0x1cdc34786230dde 0x17fc2eb89270efe 0x1364381846f1256 0x10a425288f50e46) (w 0x7ec0c2849b12d6 0x1e40848a6d03c6 0x182c72484828197 0x20ec41f88730fde)) (q (w 0x56e21f85f9130e 0x17e40ad827b0fa1 0x14fc065415b887e 0x133c5338108830b) (w 0x61406585eb0cee 0x238c05389e2894b 0xb0414285c51dfa 0x244403c89210e6a)))) (q (q (q (w 0x32c2f881ef0e0e 0x1294084869305c6 0x1cc41a68e188b8b 0x16722ebc24b1e1a) (w 0x15244058219036a 0x120c27084130faa 0x2fc452f87ed0ae2 0x25c3be878116a6)) (q (w 0x1c4439a81d31762 0x10fc06585d30212 0xa8c1d3459d83de 0xfdc24347238552) (w 0x1f1c11687ed0c42 0x1cde18b8aef14a6 0x1ff406c81bb0e3d 0x1bac43a886d0eda))) (q (q (w 0x1cc442486b5005e 0x1c4439b83bd0552 0x47c087476d887e 0x1d1c43a813b09ca) (w 0x19a435a88430dd6 0x1c441de82a90e62 0x47e3558d2a821f 0x23c0878a53045a)) (q (w 0xc5c3b6808b0126 0x24b445c88cd11fe 0x238c104820d161a 0x248433b85310b3a) (w 0x115c311891100f2 0xcd40c28aff07ea 0x1a3413882f50456 0x1a4c17182fb113e)))))) (q (q (q (q (q (w 0x12942f881ef0212 0x22c08f408f8196 0xc5c5298737045a 0x2b0401781508127) (w 0xea40dc813b0512 0x1d841ca80011cfa 0x21d443687730f7a 0xf0c39886b50dd6)) (q (w 0x8244668093077a 0x23fc2ce831711c6 0x14c4084892d1172 0x248421f89110196) (w 0x188c58681ef00f2 0x61457f83f508ae 0x9c417a822b066a 0x1a4c17d889f0d1a))) (q (q (w 0x23c06584a50be2 0xbd411585d70a92 0x1a3413885c511ea 0x1c1449187070d26) (w 0x1e8406584a50212 0x2cdc2d9866b0be2 0x1c1c48884a50196 0x23dc08487051246)) (q (w 0x61425281090bfe 0x32c2a380cb1256 0x6065882d0742 0x23e2db82150bdd) (w 0x1094049c7250ded 0x40848a1b0a5a 0x14a2065ca3103c6 0x30b40a9410f8002)))) (q (q (q (w 0x17b44948bd9113e 0x5cc0f180010196 0x158403c864c823f 0x92c3fd800c82a3) (w 0x29c47f8c2311ea 0x201c3c281dd07d2 0x3cc10b88b902a2 0x47c70b8c9509de)) (q (w 0x1cd40b9810f09be 0x17b451880790212 0x406585ef03de 0x10fc54f411f83c6) (w 0x227c0f789290e6a 0x17bc08f88cd042a 0x47e0f180010196 0x42408f81831bb9))) (q (q (w 0x47c3958922823f 0x297c5f78570823f 0x5e421f88210fd2 0x233424d89231222) (w 0x1cac29683f70412 0x17b408f88e30bde 0x424383800103c6 0x343474640cb8196)) (q (w 0x1b4495411f841e 0x54e26f810e82a3 0x24a0c2ca011d19 0x23d20dcca1b0c7e) (w 0x437b41e39a32 0x29b40008092872b 0x37f41e444a58212 0x1bdc48886cf1406))))) (q (q (q (q (w 0xb8c3bf88f50e0e 0x1294346868f0936 0x32c00081090e6a 0xf26395892314da) (w 0x8ac1ec84ef09b5 0x1b3c64c87310692 0x1e43838dff07e6 0x190431f872b0002)) (q (w 0x1c0c06583c90c6a 0x37fa252c10914da 0x1b46ff44db8d9e 0x18fc31a84a50a1e) (w 0x32c00080790792 0x3d62036c72b14da 0x219c304857107f6 0x20fc3638873100a))) (q (q (w 0x17e43288afb1076 0x1c1c48883a11256 0x8ac49384ff066a 0x18fc320863507ea) (w 0x32c08487110c46 0xe8621f8a6d0dba 0x10fc2fc830515f5 0x29b400086c91256)) (q (w 0x362430c43058212 0x17fc18289271e0e 0x19b433583a10d92 0x4084806d0cb2) (w 0x248c53681530196 0x29c2036c10f0e56 0x3074296410f829a 0x43948a1b060b)))) (q (q (q (w 0xf2603680cb0212 0x17b424d8c2d1041 0x15c440187ed0792 0x244449187a1087e) (w 0x1b40c287070e0a 0x32c000810902a6 0x160c68589e880db 0x1b447187110e6a)) (q (w 0x29b40c281ef0ba6 0x54e08480010196 0x1fb41e4c43f0905 0x248c6a284a58f02) (w 0x4240c281ef0e6a 0x126c03688e3012e 0x29b406580010bda 0x233404b81530e0a))) (q (q (w 0x84c03688e3113e 0x40658185042e 0x54a27fca6d0212 0x109471a88f5014e) (w 0x16dc50d82190a5a 0x61403688e30b5e 0x42400080cb14da 0x12941f2415389fe)) (q (w 0x244424d81ef11c6 0x17b40c2806d0e0e 0x32c53681530002 0x227c04b88c70212) (w 0x238c0a985ed09aa 0x40658a6d00da 0x1ba424141538212 0x188c0ad892a894b))))))) (q (q (q (q (q (q (w 0x14a437b892709da 0x126c6fe86cf1e0e 0xbec0a980010212 0x137c1d044ff8196) (w 0x14a432c866d0cd6 0x408486950d26 0x227c17d84ff0196 0x248c053809711ea)) (q (w 0xe8603680cb11c6 0x229c311868b02b5 0x5343678f070dee 0x23d447180971146) (w 0x17b424d84d51aee 0x4241d0803f0372 0x54c03680cb0002 0x1bda0adc1090e0a))) (q (q (w 0x17fc5ca41b99d2e 0x121a1d0c6410d92 0x4fc21f81df14d2 0x22e41fb892311fe) (w 0x1cd437f838d0a5a 0x238c431872b02b6 0x4065864100da 0x3d1c2da44ff82a6)) (q (w 0x13fc0a9806d0196 0x42427f81ef030a 0x42227fc0cb0002 0x7bc0658001030a) (w 0x19b417e868e8b3b 0x42438085c58456 0x13fc0a980cb0002 0x1b42ce85b51b8a)))) (q (q (q (w 0x1aae3678eaa8baf 0x8aa363c66d1c1e 0x175c31f86c71e56 0x16746e281d70b6a) (w 0x1b406580010212 0x2f1a2cec4ff02a6 0x24ac32c877d0bf2 0x1c0c398843f07ca)) (q (w 0x3a5c38383d71222 0x1b1c49385d78456 0x32c084863f0c6a 0x167427f815b02a6) (w 0x1cac491806d11c6 0x6e600081b88dd3 0x32c08486e90b8a 0x23d22e2c4ff02a6))) (q (q (w 0x2444171877f0672 0x19b4383868d0d1e 0x32c08481b90456 0x248c27f815300da) (w 0x14a20dcc5c50e56 0x19b4707870309b6 0x1cac00080790212 0x32c0dc86350c7e)) (q (w 0x18d449385d702a6 0x54c06581090372 0x238c2ce84ff02b6 0x1e6395892300da) (w 0x6e649181731199 0x6e40008c2d16a5 0x16740ad872b00f2 0x10fc39a806d11c6))))) (q (q (q (q (w 0x54a03cc72b1246 0x6e45f84339872a 0x1cd419c863f0b72 0x56c0a980cb0212) (w 0x248c03688e30b3a 0x6e603c85830e56 0x4240dc872500f1 0x37c42c18bd680f3)) (q (w 0x1e40ad800107e2 0x37c20dcc43f0196 0x1b047cd43398d9e 0xe2474488f51a36) (w 0xabc37b86fb0432 0x1c9c1ec8f1d056a 0x1674395806d0e6a 0x4243838153007e))) (q (q (w 0x1e1406584d50bde 0x120c3f48af30fe2 0x403c85ed0936 0x1cc201fc15b087e) (w 0x54c000803f0672 0x424065866d00f2 0x1e408481b91436 0x286c0a68dba807f)) (q (w 0xd24531415b8b5e 0x1b3c398822b0373 0x37cc11543399be2 0xce62f683390d0a) (w 0x27e41fa415b82b6 0x16bc2d9815b0e5a 0x13fc03c803f0672 0x42400080cb02a6)))) (q (q (q (w 0x43e783810e807f 0x1b442f681b91751 0x1e40a986d10aae 0x56e08480010196) (w 0x61450d85e91b75 0x13fc0ad822b0cda 0x4065815300f2 0x2c1429641b98212)) (q (w 0x383c38389151d06 0x135426786cf1146 0x6e42f68df10936 0x239c0ad822b0cda) (w 0x13fc2ce8079007e 0x32c03681530e56 0x7ec00081090e6a 0x2b5c78d822a8003))) (q (q (w 0x3c1c1d086d11242 0x1a6c63a403f9736 0x1a3437f86f70cda 0x1e6336822a80db) (w 0x8aa065c06d0c82 0x1cc2084c06d0c82 0x11241fa86cf0d4e 0x7720a9c0bf092a)) (q (w 0x272c6ee415b812a 0x25439c8a1f0373 0x23d40a988e3113e 0x18fc000800d0096) (w 0xbd417e82e300da 0x32c34981091de6 0x7ee5f9852882a7 0x22c19cc9cb1221)))))) (q (q (q (q (q (w 0x14a42bc8495072b 0xb8c31f86f10e62 0x439c8a1f0d26 0x17e418b8906899f) (w 0x1e8c455869f0d46 0x7b44f281690f5e 0x123c26f8119022a 0xfd423c852d0a52)) (q (w 0x1bec35a86cf0e4a 0x10c15b8705099e 0x222c550863f0c82 0x293447a888f0ebe) (w 0xbf417a815303f6 0x424779870300da 0x4065869305c6 0x17e448540cb8e0e))) (q (q (w 0x4263068609046e 0x54e08489a511d5 0x3e6a065cc930195 0x7e421e81fb937e) (w 0x123e000808b015e 0x7e421e815303f5 0x2dc4471848f0436 0x223c5aa88730ebe)) (q (w 0xfdc277800d1116 0x2df4583852111ea 0x4382872907be 0xd241a582290c46) (w 0x19ac1fa86871882 0x190412a87070c7e 0x1f0c36886fb0706 0x54e03680cb1e56)))) (q (q (q (w 0x448881e51245 0x34aa0f2c8e303e2 0x4220fcc51d0192 0x222c49383f710e6) (w 0xc0447a80b9092e 0x160c2dc81e503f2 0x9540a986930e62 0x188c00081351926)) (q (w 0x310479582290c82 0x1bec1a487050706 0x1b431f80cb0da2 0x1b601f87030e0e) (w 0x4065c9851249 0x130c6e2849b0213 0x2ea209ac04b098e 0x12fc56b85b90d9e))) (q (q (w 0x4d609a806c82a7 0x3a2447a837d0f6d 0xad437b87031a6a 0x1b7411583d3055e) (w 0xdc43f98c7d0cee 0x1bec26187050692 0x7962c18ef91752 0xf640fcc37d1249)) (q (w 0x218c38281fb8456 0x1bec1a484c303ca 0x4d42c18ef91752 0x42209ac06d007e) (w 0x39c1ec81ef03f2 0x39e382849b0456 0x42662081fb0211 0x340f2c0bf03d5))))) (q (q (q (q (w 0x39c08481ef15ba 0x1c1424d8349071e 0x212073c7071882 0x2f7c492408583ca) (w 0x7bc042822b0716 0x2ea40a985830196 0x1bec3f9868b01ce 0xb0477c8b730dee)) (q (w 0x130c263849b0002 0x2163838c410972 0x38e4065c00712e5 0x1bdc34582df1a72) (w 0x21447a80c91df2 0x8840f540858e0a 0x39e064822b1c1e 0x3274014800717c9))) (q (q (w 0x54e544800c8213 0x1bdc08483cb11b2 0x28e470782208213 0x4240628d9f0456) (w 0x130c2638ad701ce 0x1c1438384b9097e 0xe0c5b988630e06 0x3be404286fb0712)) (q (w 0xfe01f806d026a 0x1b63508aa11115 0x1ce2042c03f1241 0x1cf449e40e790a2) (w 0x7966c88b6a8213 0x187a0f0c0a703c1 0x131c34941f987ee 0x956240873883f7)))) (q (q (q (w 0xf7e5e08d131289 0xe4221ec43f1799 0x1a52240c6f3069a 0x133407f448f8c72) (w 0xd2467d44bf80fa 0x1bdc29c86fe899f 0x13fe573873889b7 0x196c39e8c3d16dd)) (q (w 0xb7436682da8a3b 0x148608d833085bb 0x284229cc4b50bc1 0x3b9c50d85578ab2) (w 0x16be25385e28b3b 0x3246b287cf05bd 0xf7e10983de8b8b 0x125a2ebc7ef111d))) (q (q (w 0x10fc12a45e998b6 0xf441e7822a84ab 0x1a6e21f85708d0b 0x363a351c8570bdd) (w 0x1b0616682cf050a 0x41c280804f0b55 0x20146dc8cff1746 0x223c3af81dd0026)) (q (w 0x262c20c81711432 0x2e4449346cd930a 0x4c1408ac08dd3 0x28640ee83a7009a) (w 0x2dac506888f0ebe 0x127c3ee46eb837e 0x16544c2449f8946 0x1adc43f44a38e7e)))))))) (q (q (q (q (q (q (q (w 0x125c2118cb48e03 0x126c5c44423892a 0x2e242a38e108e4b 0x1cae1c083688e4f) (w 0x2daa396c04b10f9 0x195a39ac0010096 0x2e8c46544ff89fe 0x3b2232bc8c511a2)) (q (w 0x2dfc3c647378a92 0x8943368a8c8edb 0x1dfe18b8b748ee7 0x38523c0c2f91a7d) (w 0x7b40648b5500ca 0x89c06483831302 0x1b6c69c8d208f43 0xa623d1c0c9000e))) (q (q (w 0x32469c87af9272 0x38e43d747b78f46 0x12623d7c0c91a62 0xb7c71c8b0f162a) (w 0x1edc3d784b90d16 0x34c23d1c0c90f46 0x1e8c1708e151c72 0x89c06486350f42)) (q (w 0x10a426e47a18452 0x1e8e382845289bb 0x37ba333c6670d01 0x37aa3d7c1bf027e) (w 0x27ec26b47b78422 0x1f0e1f787d289af 0x38e0b480e302cd 0x121a3e3c197038d)))) (q (q (q (w 0x25ac77747cf814e 0x1f4e6a7888a8fa3 0x2742036c5f900d9 0x17e44a547eb894e) (w 0x2ef410a8f128fe3 0x33cc64a47fd9a26 0x45474801835e 0x4025888e9007)) (q (w 0x202e28884fc900f 0x23a21f5c00107d5 0x66c74e480f9c0e 0x20960f781d71b8a) (w 0x209e4508e751299 0x20ae1c386411ce5 0x20ac1b68e6b1741 0xc84196822b070e))) (q (q (w 0x20ae79b83e4865b 0x24ba0c4c5890311 0x20b6000867d0cb6 0x12c4718dcb1a15) (w 0x12ac242483b9242 0x20fe1c18f4a907b 0xbc2420c38913e5 0x3ce2178c76f0f56)) (q (w 0x7aa3d5c1d3138a 0x3cc5aa485b8192 0x90444a485f9cc2 0x119424b48678456) (w 0x42449b44658932 0x195c1e389488213 0x283452f83a50ade 0x195e7418d5b0efa))))) (q (q (q (q (w 0x4493806d1255 0x21a6320869480db 0xfe23d8c59007d 0x233447181f3113d) (w 0x22060048cc690eb 0x35b2450c18f1cc9 0xa3c05e48a58012 0x22ae1f389bc817b)) (q (w 0x3b6229cc7450a71 0x1d142d748c9837e 0x2263a180888b5f 0x31c230bc58d0c2d) (w 0x1d1475c45518aa2 0x9be383826e8e87 0x221a39bc2170e6d 0xfc436248878096))) (q (q (w 0x232e0048a388d8b 0xe12468c1bf1bdd 0x6fc50143858492 0x106000804091b3) (w 0x1f02084c1091ea5 0xfc401e473d8e7a 0x1f061088f4e807b 0x1b226bc3f109ad)) (q (w 0x12c6d4406d8096 0x23de3a28dd491df 0x247a001c1bf0005 0x43dc48fb9d3e) (w 0x242e62189628f73 0x273a366c1bf0d99 0xe1c1b6491f8172 0x1b740444937848a)))) (q (q (q (w 0x1d063a08dc28113 0x1e7a443c001110d 0x8a4088479f87ce 0x1c0639d87008223) (w 0x376a39dc3831e11 0x134c01e47458e8a 0x135e1f984d6807b 0x1ee2477c00111dd)) (q (w 0x1b7448547b98096 0x20de2c488369217 0x26aa4a2c1951551 0x35324b1cc23081e) (w 0x336424a4975936e 0x1aa4292499992da 0x266e1e28d6a8d53 0x261a4d0c2b31519))) (q (q (w 0x251a34ec5710d3a 0x236e4b288db1772 0x15c42b5816f1d51 0x269632d8c489347) (w 0x252c4a787f10fa5 0x253e3af88068fa7 0x7724d8c24b0c41 0x240a2b6c56d0ffe)) (q (w 0x25223ffc8bd027e 0x1ec0e748bd91ba 0x6b402c81d091bb 0xaec0e540598366) (w 0x9441328baa835b 0x34b41388d3e84a3 0x1a6e0c1869a8577 0x6ca4dec2651725)))))) (q (q (q (q (q (w 0x2c06649bf80be 0x3cdc0ee49c58012 0x271c4078984939f 0x276e21f8948938f) (w 0x24fc499898d04a9 0x162439e40f181e2 0x7bc0e681d693c7 0x1b362c586cc93d3)) (q (w 0x27ce3288ce90905 0x23a24fcc98314c9 0x173448849c7938e 0x44918921113e) (w 0x23a22e6c04b11c6 0xe2c3c149fb9d32 0x280e1268d2a8717 0x248a02cc0590395))) (q (q (w 0x81c5f043238646 0x124c1fb860c9423 0x22ac11b808b0cf6 0x2b82306c49b0f3e) (w 0x19ee07d80f90422 0x122a517ca5111e9 0x32469580290afe 0x3246b98a51034e)) (q (w 0x3a140d7457f834a 0xb042bf8a2e9463 0x14544b58cee8aff 0x80610089248a2b) (w 0x14a251ccb1f0dfd 0xbe44344a3d8a9e 0x178c2508eac90d3 0x1a4459a4a4d8bbe)))) (q (q (q (w 0x8aa348c40115ae 0x27b2527c2f305ee 0x13443fe49ed88c6 0x48c3e344d19dea) (w 0x2f6426a84d68f8f 0x23c3ad8b0a89af 0x131426b408f8b6e 0x135e5de8cdf166e)) (q (w 0x2e723adcd630431 0x1ca45a347fd8a8e 0x1bcc35947298d1a 0xa9465c832f1786) (w 0xcbc27c823f0bfa 0x145462e42a59972 0x1a2c32346f38c6a 0x7bc2e646478856))) (q (q (w 0x110252cc0f314a7 0x12dc52c4a639bfe 0x2144341892894b3 0x136c31180010e72) (w 0x1bc46b84a679882 0x298a323c2250c8e 0x2d5c533864713de 0x89417181d914b2)) (q (w 0x126c2ff87050e0e 0x1b5c1f785ef01e6 0x8a4381873107e6 0xad415c85ed096e) (w 0x10ac6508e128c8f 0xf84398442b844a 0x1732378c2b50572 0x6bc51c838f041a))))) (q (q (q (q (w 0x89411486f10dae 0x7bc38287030e0e 0x191c21585ef01e6 0xad415c87310bda) (w 0x249c66e892c871f 0x2144378c0011252 0x30ec2a8804b0e72 0xe3c00081d913de)) (q (w 0x1cc417186470856 0x3cc24d87030bfe 0xad415c85ed0bde 0x3cc1f08df081e7) (w 0x3ce15a82b90e62 0x24c0798c171435 0x1c1c2e6409381e6 0x10042f989f503de))) (q (q (w 0x14b450d859d0842 0x24c07985a31592 0xfb441d86e083b3 0xb8c52982f311ea) (w 0x7642db8583044a 0x17cc0f78b230e0e 0x168c50d8c0f13ae 0x76611480f30126)) (q (w 0x227c49084ab0de1 0x21440ec811f1252 0x2c8c21287290e72 0xb8c29689d7181e) (w 0x3cc04980011436 0xd2c0b240f38e06 0x156c79a41d982d6 0xf861428cec871f)))) (q (q (q (w 0x19421f6c06308f1 0x248c21f873915ce 0x1e2c304442b8002 0x227c7508b668aa3) (w 0x246f446479252 0x38f42c585d08dc3 0x317a2e8c98b132e 0x1184328478b8d32)) (q (w 0x96c305446188b2 0x11bc588426384c6 0x30fc6e2483b9bda 0x26ec34149f583de) (w 0x14a220fc41d083e 0x21fa4ddc4ed0a86 0x397c4924a398e7e 0xa40654a599172))) (q (q (w 0x32e06482e11a4e 0x2d12531c2851155 0x2d545b84a679a26 0x10fc2fc84fe94d3) (w 0x1e7c47a8a511242 0x29b6493804b0002 0x2c2453cc8350c65 0xef43ab81ff0d6e)) (q (w 0x1c1c1dd830f125e 0x137c08d86a50d3e 0x98420b83f70a5e 0x79c2fc8f611a3a) (w 0x1e7c514829f046e 0x30f443d81ed0116 0x222c4398b6b158e 0x23fc025800111ea))))))) (q (q (q (q (q (q (w 0x2dc42ed4a83924e 0x1a642ee8a83001a 0x121a541c1ed0ac2 0x2a1644783f70fde) (w 0x2c521843f0b82 0x7b4045804b0002 0x14ec588892c951b 0x204443c898b1252)) (q (w 0x30f449288b906fa 0x82c79080eb01d2 0x449080cf041e 0x79c0f781ed0096) (w 0x2a3c2ff8d8a951f 0x17745418a8d1533 0x2a0e0f685610d32 0x1fbc2b58f83090d))) (q (q (w 0x2dac44781ff14be 0x4383892f087e 0x7b404581e70096 0x2a0c2b5ca511242) (w 0x29b454286209507 0xb5c49085ff087e 0x1a64025800114a2 0x249a528c27b0116)) (q (w 0x294447a879f1532 0x1774541827b00c2 0x158434c800111fe 0x2b22528c1ed0116) (w 0x29b6653815f1496 0x12f42ff8297151e 0x345488c6d05ae 0x29442ee81e700c2)))) (q (q (q (w 0x12f60f685610d32 0x3c7449288371251 0x2484067892d041e 0x12c2cf8a6d10fa) (w 0x15ac0ff83bd0016 0x1c34115892f1246 0x99c1dd83490e0e 0x24ac0f38a910656)) (q (w 0x7b4012870b0bfe 0x14bc1fb8de284cf 0x10fc0ff8bd719a6 0xcae02580011246) (w 0x79c383892f0e1a 0x99c521870b0116 0xcac307426783da 0x31b43868a430116))) (q (q (w 0x1c2c0f381ed04ce 0x99c25e83dc84cf 0x215a133c70b1256 0xfec2d5432b8aae) (w 0x1394270898700a2 0x1c7c24384610826 0x10fc1e4886b0bf2 0x201439c8ae70fda)) (q (w 0x9943dd43dd911e 0x3712132cdaf1bda 0x12f60f7820116ba 0x3d822b5cd0303cd) (w 0x9dc219460f8c4a 0x10ce0c88aa884ef 0xc8a41bce5505bd 0x265a536c7090e06))))) (q (q (q (q (w 0x79a101c4a90406 0x2b742da4a83832a 0x188c6584a8583de 0x24a47508b1c951b) (w 0x39e0738682951f 0x324a341c0091c65 0x195c4714a998a8e 0x7241858a9511f6)) (q (w 0x1bd479f813306d6 0x1a34381870b107e 0x11ac54288f519a6 0x87c21b844708d2) (w 0x22c06280c7004a 0x153c2a584df0af2 0x34246a68b7b18b2 0x246498ad91afe))) (q (q (w 0x3164649436b9532 0x1e321b5c36b0972 0x265a235c0010096 0x14c44ba889f096a) (w 0x24a44928c931afe 0xdac0258a990002 0x2a142a78c9286d7 0x3d121b5ca9906d6)) (q (w 0x2b5c4ab46578702 0x227c2e189288e17 0x1c27d48fb924a 0x13a628184e889f7) (w 0x255e00380c1175d 0x92414682f505b5 0x7bc09085f28493 0x75c0f8854910ea)))) (q (q (q (w 0x1cc36d806a8243 0x1ce0578b550892 0x2cea2abc5570d45 0x9d461c46a3844e) (w 0x25bc2f749758c36 0x3bec40f496f8be2 0x207e14289cb1156 0x1e3c77d879f0bf5)) (q (w 0xb9c17487510446 0x17ee1428ea3103e 0x1e3e25580990791 0x207e24d8b89104d) (w 0xfd421086a91825 0x2edc5cd86c9176a 0x1aa631a883b18b2 0x322c6c1868b0bd1))) (q (q (w 0x32cc68445e98812 0xfd2364cd831b16 0x13e4194446588ca 0x190466086fe8653) (w 0x150427685288c83 0x22ae09f8a86904f 0x31405f823f0019 0x81c0f5423f9f12)) (q (w 0x10242324a85816e 0x2a1e1078eb488cb 0x24e649c80290b81 0x3a224d9c9b31b7d) (w 0x25ca54cc2af1e3a 0x2a7e6c1840905ae 0x1cfe39f85891309 0x387a26bc21509ad)))))) (q (q (q (q (q (w 0x2f64047851900f6 0x23e2db85f1177a 0x4fc1f4837b1449 0x161425087dc86f7) (w 0x3b1c29a898b132e 0x15c21f4c88f13fa 0x20140be8a19020e 0xb446804519911e)) (q (w 0x28660008a18944b 0x33b2447c001111d 0xd045154abd8002 0x12640348972957f) (w 0x2b3676d853480d3 0x125a56cc6351d89 0x2b9634a82df1c72 0x2c4431a848d0c31))) (q (q (w 0x2bbe2a38f34891b 0x1fb457dc0010e71 0x151c7004aff9042 0x28065008d12960b) (w 0x29ba585c5490bd9 0x25c7484a6f87de 0x2c562d285ee9627 0x2d2258cca4704cd)) (q (w 0x35c416d8bc904ea 0x380c29542758496 0x92c6c146118c22 0x1fb464284849647) (w 0x25d459189210e72 0xfdc125804b0002 0x35c42ff808b1362 0x29045e84b2391ea)))) (q (q (q (w 0x26c41fb8921090e 0x1ce43f68d8311ea 0x12c0008b230dea 0x17fc04589ef0496) (w 0x38fc00688f51ae2 0x92c16980611b46 0x313a591c8f50bfe 0x92c5918d2b0016)) (q (w 0x23d451583b511ea 0x26ce4d9883c9647 0x227c4d98d831241 0x8ac68c82f31252) (w 0xb8c6b88a2b0682 0x29dc16d82bb0116 0x26c431183f71646 0x92c00085ff13de))) (q (q (w 0xa9400649b191ea 0x26c447a80c70182 0x3464356827493df 0x23d44d88a2b0682) (w 0xc961928a2a84eb 0x1fec17a86ad8456 0x29d401380cd10e2 0x92c4d88e5b04ea)) (q (w 0x23d46b889ef11ea 0x29d4358861084eb 0x345e480271456 0x26c447a824b0ff6) (w 0xf244b389228c23 0x26cc42683f714ae 0x43118e031b7e 0x1ac644f89290956))))) (q (q (q (q (w 0x29d41fb85d71079 0x12c00082e30d62 0x9d449488f51362 0x184444f89ef1242) (w 0x92c4d88e5b138a 0x18464f7827511ea 0x10fc358c7091245 0x1c0c497865b0cce)) (q (w 0x18445fa89290002 0x248413a89290956 0x9d644f89b113de 0x1fa457989870d61) (w 0x2482308c3f7107a 0x17dc53a86110812 0x24a41848af904e2 0xab413d889f1362))) (q (q (w 0x92c13a82df14ee 0xbe4356427191ea 0xb7c53b82ad04e2 0x23d44d8824b04ea) (w 0x22c4de82de84e3 0xb7c15686ad0496 0x92c138808b14ee 0x26c2138c9b111ea)) (q (w 0xbcc17b822b064a 0x3213ac27111ea 0x9d43fd8ba71cb2 0x23d412589b104e2) (w 0x9d678e83da84e3 0x272a192c1791199 0x138c35246119d42 0x21143a387d50626)))) (q (q (q (w 0x19e433488491086 0x13c00b82a704c2 0x38dc1678d93082e 0x1ce4414878d0f52) (w 0x13fc22e8b6b158e 0xb6c47a42a78bf2 0xc4e384892a85b7 0x1472271c3c710f9)) (q (w 0xfc4348451d8d6e 0x19a61718efe8ccf 0x30f22ebc5d71041 0x17e450346918002) (w 0x11fc2ec856e8d5b 0x16142c38a368bb3 0x161e1428d848b0b 0xc5c18683150bf5))) (q (q (w 0x1ce42c387a915ce 0x25c480430d8f1a 0x53477a45fb9136 0x33ac5f345b18b62) (w 0x286c2a946b1830a 0x22e20c2cbc1030a 0x2c5c0f64553827e 0x22c24b8dbc8e07)) (q (w 0x1c3e34c870e8e13 0x22c3f4c4c30929 0xfc4212870a9043 0xb0436444258c92) (w 0xc601883a28e17 0x210e00089ff128d 0x1944435871318cd 0x10fc025873915ce))))))))) (q (q (q (q (q (q (q (q (w 0x33342eb47138002 0x1e6c3cc83fb0faa 0x21cc21f84ff0516 0x7b22ebc0011116) (w 0x12ac5ea4739816e 0x251c42182550936 0x1b8449547998002 0x71c23a87b08dc3)) (q (w 0x8a40cb83cf0252 0x24a223ac1ef10ea 0xd523d8c92f0a3a 0x155a0afc15f1d36) (w 0x21ec5ed45578ab6 0x461e8819131e 0x3c6c35f822a8fab 0x405389ce8d7f))) (q (q (w 0x211622789109087 0x24a2073c00101cd 0x2b45b046e98dd2 0x11346238f7c9203) (w 0xc5c163876c92cf 0xf9e00083e70efe 0x24aa3b6c5ff1899 0x1a6419944f589ea)) (q (w 0x1ace359892a8667 0x1b5a36ac6990da9 0x1a6436c46d78d32 0x17fe34c85fe8db3) (w 0x13f2198c6990661 0x42f144fd8d32 0x177e00085de8bc7 0x1b92376c0010dd9)))) (q (q (q (w 0x437346e58002 0x13b6276892a8dcf 0x24aa279c4f31255 0x434044f989f2) (w 0x19f6000867c8d03 0x19fa390c0010e41 0x438e467f8002 0x178600085e08e3b)) (q (w 0x24aa365c6cb1255 0x1a64571432f865e 0x1d2634c87489367 0x24aa4c5c0011315) (w 0x2f2c49547338e66 0x27be0008c04939f 0x222a3c6c0010f19 0x45b5488b8002))) (q (q (w 0x21ae000886a94eb 0x3172429c00110a5 0x1a646284ae38d32 0x2c8e65c892a95f3) (w 0x24aa45bc001116d 0x1a646274b2b998a 0x265e00089969677 0x31ba59ec69918f5)) (q (w 0x1a646cf4b418d32 0x157634c855c968b 0x15da397c6990e5d 0x41f145778d32) (w 0x27fe00089fe87c7 0x319a5a4c0011a39 0x46df4b538002 0x2616000898496af))))) (q (q (q (q (w 0x206243fc00110fd 0x46f148198002 0x2d6e0008d7c96b3 0x369a57ec00115f9) (w 0x46c94b5d8002 0x2d9e7a6892a96c3 0x36e2514c0011451 0x46e04b6b8002)) (q (w 0x242e34c890a96db 0x26d25b7c6991f15 0x1a646eb49b58002 0x2dd6728892a96e7) (w 0x2ae2555c0011555 0x46834ab98002 0x221e34c888696fb 0x26a362c6c51255))) (q (q (w 0x1a6442e409b8002 0x234600088d090bb 0x22622eec6990bb9 0x1a642e348998d32) (w 0x205640a892a8b8f 0xf2a2edc6990bb5 0x42f243cb8d32 0x1e7e000879e8bcb)) (q (w 0x146a4c7c001131d 0x1a641d9451b8d32 0x2dfe34c8e948767 0x3b1a088c6990221) (w 0x1a646ff4b858002 0x2cbe34c8b2e9717 0x1baa3bfc0010efd 0x43d746eb8002)))) (q (q (q (w 0x2e4e0008cf88f5f 0x95227fc00109fd 0x436642558002 0x1eae00087aa8d9b) (w 0x1b25cac6991ce5 0x1a64669406d8d32 0x434c87d2972f 0x79600081e48fa7)) (q (w 0x266a405c6991015 0x20fc495499b8002 0x6260008188907f 0x18322e8c0010ba1) (w 0x47ab460d8002 0x20ae000882a973b 0x271a526c0011499 0xa9449549c78002))) (q (q (w 0x107e000841e854b 0x24aa379c6990de5 0x41f043298652 0x8fe11f892a87c3) (w 0xf723edc0010fb5 0x29b449543dd8002 0xfa600083e894db 0x24aa341c6990d05)) (q (w 0x1f144954ba19da6 0x26ee4dd892a8f8b 0x24aa290c6990a41 0x410146a98d52) (w 0x209e413892a8407 0x14625d3ce591255 0x1a644d845198002 0xa9e00082a69363)))))) (q (q (q (q (q (w 0xc322c3c0010b0d 0x1a640af40018002 0xc3635f892a82bf 0x1db235fc74f1255) (w 0x25a436f46998d32 0xcae1958ee68dbf 0x24423a7c21114f9 0x1db649188e31466)) (q (w 0x1e0c6b1854f0fcd 0x3244f547e78712 0x24e600489389257 0x12c44788050c99) (w 0x29f673684fc92d3 0x249a49cc0c31271 0x10fc34e414f829e 0x2ea61be871e8d3b))) (q (q (w 0x254a5b9c04b16e5 0x1a4443d4baf930a 0x1634070888e976b 0x297c53a40e18096) (w 0x68c49c800c94bf 0x1adc373419f833e 0x1c345288922976f 0x67e0cf835704f2)) (q (w 0x24e40cf8b1911fd 0xf1c5ad83a6833f 0x23321d3c1790b1a 0x644490892301c2) (w 0x29247ca816f034a 0x2abc50143c7925e 0x12a44c24939801a 0x82444f89251407)))) (q (q (q (w 0x23346f38a8503fe 0x2014348887b074e 0x244453a8a0d111e 0x179c4924a51833e) (w 0x121421b84a90b02 0x14a444f83f7090e 0x13dc39c808b0a5e 0x248c0d08a55135a)) (q (w 0x223c3f7893914a2 0x31041e3892b1242 0x24821e3c19f125e 0x64452445e79406) (w 0x24e662c8b9a8e73 0x26b657d85f91d6d 0x194a501c04b126a 0x12c57d8ae70106))) (q (q (w 0x14a2528c27b0cb2 0x92c59d4a759716 0x2a1615982950016 0x2b625adc129039d) (w 0x186a168cdaf05a2 0x2b444964a25944a 0x222c55088ff062e 0xb444978c411222)) (q (w 0x19c42c08a8509be 0x17fc3a5870f148a 0xacc14a806514a2 0x2a1612a89208e97) (w 0x196448881bf1246 0x6fe3a5870504f6 0x36f43a5cd2f1d0d 0x4ac33d81ef1556))))) (q (q (q (q (w 0x27a256cc1cd039e 0x14a4298898b03da 0x4c25dcca951d0e 0x13f45dc8b0b0726) (w 0x1e6445641318daa 0x17b42988ab91276 0x7bc5868aab1d0e 0x73c095867b15b2)) (q (w 0x1c343838131039a 0x2b9c32a888f13fa 0x12c71788f515f6 0x186c31186390d0e) (w 0x196421a82511af2 0x1c52885ff04f6 0x18402d80650016 0x291414983b5075e))) (q (q (w 0x19c433a846f07e6 0x4c615981bf0e0e 0x1a1c5e9822d16c1 0x86447a80f905c6) (w 0x16c13d8e230096 0x10c461f829300c2 0x2d8c522846f0bda 0x19c452885ff0262)) (q (w 0x1c1c33a83f3000e 0x57a218c2b3037e 0x10c41c0838f02aa 0xed41d785ed187e) (w 0x19d423783f3148a 0x17fc0988b631c5e 0x6fc383867114a2 0xed439541558566)))) (q (q (q (w 0x17fc0988b631c5e 0x6fc383867114a2 0x18d473c438f8566 0x5541c78f848863) (w 0x2c38683f309fa 0x4c45b18e2f0862 0xacc38386710cea 0x5562ff8a51037e)) (q (w 0x1854555874b0e11 0x340407c82cf0caa 0x2bec17187a915ce 0x201c4fe8b610f1a) (w 0x1c3447a804b045a 0xd2c02283670e0e 0x7340e7812b03de 0x2d8c717843102aa))) (q (q (w 0x19c41f7846f0262 0xed41498a450cea 0x1840df8707075e 0x1964003806500b6) (w 0x29442ff82b304f6 0x3e65c086ec80b7 0x2c341aa8115125a 0x4c61d783b50726)) (q (w 0x1c041d988db1589 0x2a5474388bd1472 0x30fa0aac88f100a 0x5520afc5ed02be) (w 0x4c4092815f033e 0x2bec4bf8ae70caa 0x1c3413d86591116 0xb441f986d508de))))))) (q (q (q (q (q (q (w 0x2d6c31183b51456 0x38bc3438bc9001a 0x17fc14b8a250c72 0x19d423b867114a2) (w 0xee41d78707148a 0x12c159805b0532 0x248430b88cc80b7 0x55618989228263)) (q (w 0x12c542405b80b6 0x16e02d827b0cb2 0x12c4e6825315f5 0x3514475415f87ee) (w 0x1e14414830711aa 0x11d40dfc78d15f6 0x12c4348e2f16b6 0x22c1fb8477148a))) (q (q (w 0xebc1dc800d0176 0x188c5bd815f0192 0xa5c24a82d31a02 0x1b6c14c870d04f2) (w 0xfcc23489df0972 0x94e02d82b30cea 0x14a458685311571 0x6fc0e781150246)) (q (w 0x57c129892d13ea 0x11dc522804b06de 0x22c1f989df07ee 0x2dec00682d70176) (w 0xebc13c870d0772 0x188c0648299076a 0x11a424a82d31a02 0x19d425c86db052e)))) (q (q (q (w 0x17fc54f82b300b6 0xa6414b870d04f2 0xacc33a84b90db6 0x1ef46ca415f80b6) (w 0x16c7208f98837f 0xacc0af87070532 0xa5e5a488d484a7 0x221a183cb491231)) (q (w 0xfdc3fd822d04a6 0x18436d84990d12 0x61c14c82951c82 0x16c159815f0e0e) (w 0x1c1c36d829882bf 0x57c339867108de 0x381202dc2b300b6 0x7320afc8eb0bf2))) (q (q (w 0x38da129cd370366 0x89c39d42958c4a 0x24647b088fc8567 0x23fc18b806c86cf) (w 0x10c65f08f02871f 0x11d64938f6111fd 0x10c230bc3171739 0x172421c44319bce)) (q (w 0x10e6447880513fa 0x1c722e4c3ef1ef5 0x18e635b8cab13da 0x1cc2339c15901ed) (w 0x147c36b467599ea 0x1a1e15a83da8cf7 0x79a344c3490721 0x7bc2f847098322))))) (q (q (q (q (w 0x1cee10a8eca8e57 0x2c4a3a5cdb30bdd 0x1564689479994ae 0x1566109896f0e96) (w 0x22b648b8d351309 0x12a434b82fd113d 0x22f631f89850936 0xbd447a80991451)) (q (w 0x22f449248d585c6 0x134e2698c86917b 0x80426682fd0d25 0x8a436b83f51c1e) (w 0x1ca439848db8cda 0x383c1ec842f0852 0x10be11489b30cda 0x7bc4c18e2102cd))) (q (q (w 0x35042668a591bfa 0xe441ec866d0402 0xd5c35882250452 0x7bc358472983de) (w 0xc1618285b891fb 0xc14398867b03a1 0xbf415b8201085e 0x19b40c381ef0452)) (q (w 0x8a45b78730860b 0x19ec3e886a68cf7 0x61c1828c1f11b6 0xc1639488fd0cda) (w 0x2ac0388839057d 0x2bf2038c66d05fa 0x23d44888187062e 0xf641de82011d4a)))) (q (q (q (w 0x339a157c3d3055e 0xf4e0f78ee514ba 0xf641e982af03ad 0x33dc00642af860a) (w 0x260c67e467b9476 0x1aac39845bf8b7e 0xa6c15f807f0b7e 0x7bc22f80710cf6)) (q (w 0x7ec6f68a5903ae 0xc14157820105fa 0x134a038c66d0e0a 0xa6e33686c70c7e) (w 0x3415fcdcd11e9 0x7340b78191173a 0x275c34b44d39a6e 0x303c49345bf8c7e))) (q (q (w 0x2142df88d50cf7 0x227c2dd85b90aaa 0x1c414d89a71172 0x37b22dfc3050cda) (w 0x1ad41c784d3056e 0x244418b85bf0e62 0x1c1c336818706ae 0xabc038829b1b8a)) (q (w 0xf4c49281ef060a 0x19d46f84071860a 0x16dc39886cf029a 0x252a14dc3d90cda) (w 0x265c3d4891714c6 0xbd447a86990f1a 0x19d45a6849b05c6 0x8941ab85310dde)))))) (q (q (q (q (q (w 0x1cc4367804b00e2 0xabe33681870e0e 0x11ec182c9d714e9 0x37b417a87ba87a7) (w 0x36ec53a44d3844a 0x21423d84d307a6 0x1cc436785ff055e 0xf64336818706ae)) (q (w 0x22f2157c29b0e0a 0x1c42dc80850cda 0xabc2c1829b0096 0xa6e15785bb18b2) (w 0x307460842af885e 0x19b42ff85b907a7 0x14441578528885f 0x1cc414d82290dae))) (q (q (w 0xabe33683d9085e 0x1ea44888a63124d 0x1dcc47a82e30f1a 0x1c1c02582af13ba) (w 0x254514429b8536 0xabe44f892711c6 0x1cc214dc29b030d 0x8a436b83f50f4a)) (q (w 0x14a21ecc66d183e 0x10be611827719b6 0x13f408a827702d1 0x9de2948c23085e) (w 0x1a4c347842f0299 0x85c2a480f30ee6 0x8a41c8804b0cda 0xb7a079c357044a)))) (q (q (q (w 0x2a2c47a8d1f1696 0x24840758dfd1086 0xbf40fd87730d26 0x8a410e88e31f3e) (w 0x87638389110cda 0x14c41de881b0bc5 0x1c6c24d827707b2 0x356449586930d1e)) (q (w 0x1c4382866d05ea 0xd5c1148391030e 0x185c47a43d9844a 0x265a1ecc18707b2) (w 0x1a3c24d82770a62 0x19b417a8d590d26 0x8941148391030e 0xb8c6da80ce84ef))) (q (q (w 0x1ea45a782cb0d92 0x2bf43c6879f077a 0x177413b88f5050a 0xf640b781ed0116) (w 0x894114821d0416 0xa6c03887050cda 0x244418b85ff0096 0x3cc49281870e0e)) (q (w 0x5e430b40f386ae 0x23d449188cd1222 0x2bfc491421d85ea 0x9de116862107ee) (w 0x22b457f85eb1859 0x17fc13b8d95122a 0x1e343de8357161a 0x2bda1c8c49b0096))))) (q (q (q (q (w 0x1a4c1c889210986 0x1c14336821d0ee6 0x61c383829b00e2 0x9dc0df40f381e6) (w 0x171424d89210f1a 0x356405e86930d1e 0x185c47188f505ea 0x233445c817906f6)) (q (w 0x19b418b8923125a 0xd5c58685ff0096 0x2f6382829b030e 0x1a4c24d86b11159) (w 0x3cc025866d043a 0x1c14038829b030e 0x249205ec707017a 0x248c466818516ba))) (q (q (w 0x3cc14d80710e0a 0x312a038cddd017a 0x1e340b78f9f0f52 0xb8c17a88f50c2e) (w 0xa3c75d40bd8096 0x1a4c24d8070830b 0x1c143368ddd017a 0x1c607981870536)) (q (w 0x2bec05ecae7029d 0x1cc2079c04b08f6 0x3cc04286ef12d6 0x89416e8a9904f6) (w 0x17fc03884d30e0a 0x1a3c3498357030e 0x21cc7b040f38cda 0x23d430b888b169e)))) (q (q (q (w 0x1c14347862301e6 0x1c4269804b0536 0xd5c33681870bfe 0x2d3c11b8b6081e7) (w 0xbd447a8617050a 0xa6c38280f305c6 0x17fc03884d30096 0x24441ab866d030e)) (q (w 0xa3416e40718e0e 0xc9449140f3844a 0x87640885e0837f 0x8f61af823d06b9) (w 0x9de33584b90d25 0x3fa14dc03b13f1 0x1eda192c2fd00f6 0xf9c3d5435f8a9a))) (q (q (w 0xe462a4852886f7 0x20f4302861f124d 0x1ea43f786230dbe 0x12c3c6888f01ce) (w 0x12ac47a86771d42 0x69c2ee43d9913e 0x99e012873304ce 0x249c07386230c3d)) (q (w 0x22c02588ff1452 0x19dc7508025004e 0x227c2558aaf11ea 0x99e1338a430162) (w 0x188c36f822d17a5 0x12c3c680e70f52 0x12ac47a86771d42 0x99c00680ab113e)))))))) (q (q (q (q (q (q (q (w 0x39e0458a43155e 0x23fc0738a29124d 0x340558ea11632 0x19dc55788f504ce) (w 0x12c0ed40e78116 0xf9e1fb883c84cf 0x1782078c04b01e1 0xd34115442f9416)) (q (w 0xbe417a8f351736 0x16de1d084da89a7 0x1b522ddcf1712a1 0x163443e45bf87e6) (w 0x17164978923119a 0x24ba2f5c7b11259 0x2ed4584447d88fa 0x67e0cf88f48ceb))) (q (q (w 0x32347c65b1359 0x13ec044469797c2 0x1a9e1c489f08d33 0x3712355c5490aa5) (w 0x26e44ef46c79936 0x26dc24946678cce 0x26c4924493815e 0x1b3e02588028d93)) (q (w 0x1b560f785f30b69 0x72236bc0411249 0x3a7202ec05d00ce 0x11f448840678422) (w 0x23d403482e088fb 0x7bc02e81d68e53 0x24444d2892e80bb 0x1cce46689251252)))) (q (q (q (w 0x377a3b9cd2711e9 0x1ec625a8b1d0f6a 0x542359c5fd0d65 0x38ec0e647b589fa) (w 0xb0c4b8481b80ee 0x16b43da48399a0a 0xefc774487d87e6 0x5dc0ba8afd0e8e)) (q (w 0x8bc11a8617062e 0x22f61798e8e915b 0x285434984691305 0x14c46534469994e) (w 0x236e62c8ca691ab 0x307451a48fd997a 0x24ae2a38ca6922b 0x28524b7c08b13d5))) (q (q (w 0x201a4b8cca712d6 0x14fc4d7497f8fde 0x77229fc409194e 0x38924d2c09d0302) (w 0x5f460a49a78272 0x26944d381db1006 0x249445c85b507d2 0x12c3c6878511c6)) (q (w 0xfa62ff827883b7 0x24945f384d714a5 0x60c1cc81311662 0x200e2b0815111c6) (w 0x200c4d7c187125d 0x20c27f4803850a 0x196c4d749b98096 0x2e224e6c04b04aa))))) (q (q (q (q (w 0x273449449df97b2 0x11ec0258a5f1006 0x200e21f82851372 0x2b2a218c2070861) (w 0x181e3b884870c0e 0x10fc14289b9030d 0x1ea42188606939b 0x201c3c684ff0fde)) (q (w 0x12c4e6892f0262 0x10fc142892708f6 0x37f434946079006 0xa1409889ae8f1b) (w 0xe1c5ca413188f6 0x3004352463d8c7a 0x2c40f648038c12 0x14bc20086e0939b))) (q (q (w 0x31468444f989f2 0x49e277812693db 0x2cca4f8c53b1315 0x7dc47149f5956a) (w 0x278a0fbc8b9113e 0x24b4491892f0d6e 0x24450813693c7 0x1d1a09bc18f0016)) (q (w 0x1b9204fc0a5013e 0x2963158609082a 0x1612315c2f518ad 0x1d7c25089a51dae) (w 0x12c44789971316 0x161420a8afe911f 0x13722eac04b0baa 0x124429280af166e)))) (q (q (q (w 0x12c4ec44dd8932 0x329c2a78f7293b3 0x25fe4bf8ec09417 0x84c532827302cd) (w 0x167a109c1230a92 0xcac45442738582 0x23040fa81f3129a 0x3fa0f9c8d711da)) (q (w 0x1a42460c49b05c6 0x12c4c546918096 0x28960f78de69317 0x10c1f7842d19bd) (w 0x17c2109ca650426 0x28622d9ccdf0b66 0x12c1664a198096 0xb2e02582ca859b))) (q (q (w 0xb3a164c04b0591 0x12c0ef42cf8096 0x77602581dc83bf 0xd821aec04b06b9) (w 0x12c4bb43618096 0x1fde02587f692ef 0x222a442c04b1109 0x12c57d488b8096)) (q (w 0x21ae025886a9473 0x2ec2522c04b14d5 0x12c4cb4a518096 0x27fe02589fe932f) (w 0x2d22529c04b17d1 0x12c5a94a578096 0x2616025898494bb 0x357243fc04b10fd)))))) (q (q (q (q (q (w 0x12c5ac4a5f8096 0x2a160258d5e94d7 0x274254cc04b15e9 0x12c5b049d18096) (w 0x2ad60258b6a953f 0x1d02485c04b1215 0x12c39e47418096 0x23de02588f68e7b)) (q (w 0x2ae24dac04b1369 0x12c3a24ab98096 0x2b160258f148e8b 0x1b024c7c04b131d) (w 0x12c38046c18096 0x2b660258b928e03 0x95227fc04b09fd 0x12c25142558096))) (q (q (w 0x129602584a48947 0x1f4a57ac04b1e61 0x12c0f247d38096 0x174602585d083cb) (w 0x15b2215c04b0855 0x12c415456d8096 0x1f6e02587da9057 0x56a1eec04b07b9)) (q (w 0x12c101415b8096 0x146602585188407 0x23eac04b0fa9 0x12c3f540018096) (w 0xa9e02582a68fd7 0x175a421c04b1085 0x12c57f45d78096 0x1b7e02586de95ef)))) (q (q (q (w 0x171228ec04b0a39 0x12c14b45c58096 0x179e02585e6852f 0x138a347c04b0d1d) (w 0x12c39f44e38096 0x78602581e08e7f 0x19d221cc04b0871 0x12c4d646758096)) (q (w 0x2b2e0258aca935b 0x17aa183c04b060d 0x12c11e45eb8096 0x2bee0258bae847b) (w 0x27c24d2c04b1349 0x12c4f149f18096 0x278e2c1898a8097 0x48257fc16f1431))) (q (q (w 0x16c47724b0b83a6 0x200626188008b63 0x1b32128c25104ad 0xd5c1e341f583ea) (w 0x329c5cb8b5084af 0x1b364a788c8878f 0x329c333850d1aa5 0x3045a246678812)) (q (w 0x199e33383130016 0x14a429885e31249 0x804275880713fa 0x126c56b84eb12ce) (w 0x2cd40b087e9092a 0x178e3868667089a 0xfdc333c22d110d 0x349453b82e1129f))))) (q (q (q (q (w 0x17c0328313089a 0x2d2653989269663 0x2cc447a83e11221 0x23c2598c16f08fa) (w 0x7c447985570a3a 0x7bc0f981d710ea 0x7a658581ef03d2 0x7a405780bf10e9)) (q (w 0x23320f4c5e30626 0x2fc47189110d9a 0x11f459881e90116 0xa143478b4883d3) (w 0x1fea0f9c911125e 0x387449b828f0612 0xc222abca770496 0x5c455e46cd9dba))) (q (q (w 0x8b414b830711c6 0x9ec14786cd0ff6 0x2ddc75d429787ee 0x7b414b806b15da) (w 0x17fc2268d250aae 0x7cc49442978626 0xc4c226829711ea 0x2cc40f4847d0bc6)) (q (w 0x23e40f48eb083e7 0xa5e189800b000e 0x11342758b330b01 0xa5c4be896d07ea) (w 0x113459881e903e6 0x3b7c59e86c883d3 0x2264125852309d6 0x34944b68967188e)))) (q (q (q (w 0xc4c22680070182 0x13720f9c1e90bc6 0x11344b383ef0802 0xc4c003885d052f) (w 0x22c05786c0860f 0x7341a1833289bb 0x282c701821f06d2 0x14340d785ff1916)) (q (w 0xa5c0578057017e 0x29cc6538971142a 0x7a40ce81f3060e 0x178c189844d0016) (w 0x23fa0f4c7050e1a 0xa5e48881f396da 0x29cc00380651a4d 0x1960f480c1089a))) (q (q (w 0x1574496872d15f5 0x160423e858312d6 0x1a2c25e84eb12ce 0x126c4b6816115ae) (w 0x1c144ab8313092a 0x113453981e900ca 0x146c37843078182 0x125424d896d12d6)) (q (w 0x2134171844d0e0a 0x1bc2199c0c10d22 0x16042758523167a 0xc1c348884d0666) (w 0x125424d896d1a4a 0x1943828a730626 0xc1e17180c1089a 0x12544b688571461))))))) (q (q (q (q (w 0x1fea199c44d0182 0xc4c19983070cce 0x29cc69283f700ca 0x1aa032c0c1089a) (w 0x23fa035c28f056e 0x7a42268a73055e 0x190c03288f51d42 0x12e44b689f4851f)) (q (w 0x3a14226828f092a 0x1134147849515ae 0x234c5be8916851f 0x2612157c98d12a6) (w 0x1a4443d82af03ae 0x160c42b84950936 0x1c342c0870512ce 0x190c1478161089a))) (q (q (w 0x125427589b6856f 0xade15b828f089a 0xadc1f884010925 0x1b1a147c28f089a) (w 0xa3c05f800b000e 0xc1e2d28874856f 0xc1c2c08a130be1 0x2bc22681ef056e)) (q (w 0x195215bc28f017e 0x643aa87e5088a 0x7740818acb0586 0x1d7c1b3815f0d9e) (w 0x2bcc4458873100e 0x11ac3d483390e6a 0x398c41c8a6082bf 0xb0e05f80af09ba)))) (q (q (q (w 0x1964311845702bd 0x2cd4349869507ea 0xce417182c315ae 0x17fc6c5846b0f52) (w 0x158423d84eb0e1a 0x23d40f48047000e 0xa3c05f808b00ca 0x57e2268313056e)) (q (w 0xb8c16187d10a51 0x25c423587a90672 0x11340af870d0b02 0x22c03288f503d2) (w 0x36ac3e9415f851e 0x8763bd821c851f 0x23a446284a311e5 0x298452b88a6856f))) (q (w 0x201c3af82b702b6 0xfdc24d83130e0a 0x12643f48d4b092a 0x5bc0f4844d02c2) (w 0x57c0d2805f033a 0xadc06511ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4612194957624565162015),(1,5821333837407952451712065195991054),(2,220453289410566),(16,126455515504777),(22,123709555343393),(24,6368825186185023938097789209231366),(27,7969898751338826858631),(30,72845750544066088493457553),(31,1139547611097325772),(32,1117019163707097185),(37,9298276025711687770209),(44,4462669911486872350414054800654482),(45,1941675),(46,67707963380129261694312481),(50,120410416210059),(51,66496713050082214595928203),(52,981898531509198990),(53,61057284826165919385501835),(54,126451622764594),(56,139104395567159),(57,936862535705043083),(60,1139543212782157992),(65,15435980899),(66,1139547611097399374),(68,1035928528602734689),(71,76473413541193956875018385),(73,9335174021313803460781),(77,9150666050926625734753),(79,1751943688910684175),(82,113652235457531251960594505),(84,4206235996809310306327),(94,15680768410428006883370),(101,69521278340602505079373983),(105,12322785372643845726225),(111,109412078534791),(112,562999986502213658),(113,7969822186296535294095),(115,842260551291756657),(118,71334740848004539675189385),(120,76171182081803195714895914),(121,8486344547104082747565),(124,1693468916733247544),(132,114857251103380087652335676),(135,76473745654671270729228504),(136,75264524642086874934255731),(143,1139534415279677585),(144,10604478497),(147,959364587500806291),(151,7969952807180618113160),(152,5755897611387981488175),(154,76473745654660274001789006),(155,927837191421534355),(160,517290349550174368700421426912865582178348),(163,13355960679953819361322),(166,132506252378321),(167,13356478657140603379754),(168,121510666289266),(169,118761551118470),(170,933978),(173,1085493968732020875),(174,87421510426652),(175,120410416038027),(194,932341891634405515),(195,2072690),(196,4612122917624323760145),(198,27202970889757340920266758),(207,12550660142),(214,623988277582909994478114914452),(215,123709286916303),(220,1360226178908413966),(222,123705729720474),(223,119857236893723),(224,8301845569073558265992),(226,121508719665298),(234,120407194648609),(235,123155906789409),(236,972877036053012616),(237,1008893188150878287),(238,1288047087694594062),(239,1288047087694561294),(240,10551893420373029634070),(241,132503232192558),(242,63779392602162),(244,120410416275595),(248,86871888822305),(249,819718358127042586),(250,436899195593678877),(251,86871620321313),(252,127558852329543),(253,1085497266461343889),(255,725166959570427995),(256,123155772473377),(257,436897547668365329),(265,557138305576345566531099426950),(269,4543774787472882811956385713053832),(270,1292586425543950368),(273,222104838832168),(280,31131758528153741401669642),(286,767611684168065468537604784168),(287,8523373159735077625970),(292,8892172917275381571719),(296,9298244480727046742150),(297,4462669911486872350414054800588938),(298,59379735453738),(299,9298199440881474789408),(303,8264929562378313613464),(305,1612345298024603689),(306,75264524664630714949877934),(307,1288047087694594070),(308,104579684166843116713918490),(311,1121528813870080169),(312,15503646766),(313,1035928531555631151),(314,76171514199764861837590708),(315,1139543210769096880),(316,1532018),(327,69521499588904560504864815),(330,13208413755560453529638),(331,837769593967050778),(333,61662633112125981460684945),(338,113811735601266),(339,307043890381942346629874270246),(341,128452353101016640017219596),(343,940910601038970794523507818588),(344,138548934877277),(345,9335174029561080242357),(349,1040455770481967273),(351,87971601637422),(356,1360113478899417126),(357,1360113478899417102),(358,1360113478899384334),(359,1360112928808026126),(360,76171514199764864320528555),(365,96768433111086),(366,8486322025807343861928),(376,4132304886632685076520),(385,594274089419844137426158207116),(386,69521278381151396682121331),(390,75264524642104469267742834),(393,1794162),(398,17531416866987303042629638),(401,138553095626845),(402,72845455256526777952116872),(404,1099002566040248434),(405,123709756219537),(406,9298280512273448853676),(407,100617327632498),(408,819754100241612915),(412,1360189345268883470),(423,9187577558973267247304),(430,1396146674501828646),(431,905309847033118865),(432,1396146124410372118),(434,1794172),(435,886434588225968631786351575087),(437,136903090692231),(445,34758794277445106609111062),(446,119857237205085),(447,4427475311459307946008),(450,120408805597319),(453,136905573703833),(455,1035927977638912059),(456,15101214873),(457,136351858475160),(458,1360189351644233775),(464,9335174030110903435433),(465,1414163272303001642),(466,1414163272303001626),(467,114860719424487787185266717),(468,1414162721943142426),(469,136351858450599),(472,307042983687456031870715838470),(473,9298276019114752237646),(483,1040451374582743155),(484,1504252308690165774),(485,837770147146031219),(489,1085497268072366281),(492,59848248285538505636569102),(494,4243215058298458464270),(495,132506251927705),(496,32989308641306),(497,3394610777814538248221),(498,10551947470165694996494),(499,12323321319691535917070),(500,1859771),(501,355810211233259542),(502,71334740861516985543000203),(511,1837524727892598790),(513,1121523315976560841),(518,123705729720462),(527,279801350429790208583092281358),(529,995414828620832910),(530,74962293196215708481609896),(533,119854015987791),(535,1562802403186180128),(536,10671595665),(537,87421711753355),(538,76171514199764864320585902),(540,299616249703458678612812840966),(542,12322861940434916220942),(544,16711950546),(551,9298239996920776065083),(559,96217938993297),(560,199018181959757),(562,1040448076048302222),(564,8892371089405028728985),(565,432),(570,13208904684753610670127),(574,138550948626493),(575,1504246261309063238),(576,1103501218134016168),(577,1504246261309063182),(578,1504246261309030414),(579,1504245711217672206),(580,66499000698579723998519450),(581,932356186829086879),(582,75264524642109966758838415),(583,1085494517749383337),(591,1837530776011939919),(593,563003285104230429),(594,24181431311140196295327758),(599,100616522227758),(607,72845344589573134576918664),(612,9335174030110903509197),(615,136904768463029),(616,1121520013012082833),(617,9187564043225642967215),(619,15100780689),(621,9187523502580377649304),(625,4612231017210392829981),(628,1522279352455815186),(630,14295916658),(633,117112149532786),(634,14698569842),(636,126457327280242),(637,932347389729431687),(638,981901281160478835),(639,6577274922),(650,1085495068377948360),(652,409868250168680467),(653,623997044287575774020696080499),(654,563016481593237564),(656,950359589014364275),(659,118761350307975),(666,1837521980254421017),(668,12987016787981905428497),(670,4427619444241717592088),(671,127008694198414),(680,886396504000112935318688727112),(681,83566574952471),(682,136903761952921),(684,123708950945945),(686,9298280537015010918515),(693,720663362090909830),(694,27808651527870649867649038),(695,1558296054712582170),(696,1558295504352788506),(697,995415928669298886),(699,121510196109427),(700,121510196502728),(701,12482633771),(703,120410416210079),(706,1747449987975569480),(707,4611951761045328355359),(718,139103321661585),(719,1035928531555958918),(720,1013431426891776160),(723,136901614207129),(724,66196547657538609962229900),(725,3099395317538511470598),(727,12987016787981637378080),(728,1121528813467205789),(729,139103322112160),(730,123155906756641),(731,626472924403049035414726164632),(732,139103053611165),(733,9298276029017134923869),(735,1135043461982560371),(736,13289087122),(737,12987016787981636993041),(738,9298140883638408863804),(739,119860660068467),(740,1117015867454496920),(741,10551974489564368805902),(742,8043708259925788590112),(743,1085468127255675049),(744,65894057930196371574030368),(746,14315110301495865319503),(747,140212620060282283904344466085960017395722),(748,7018540696129529389610611375349786),(749,8486484171884657164403),(750,119856365101171),(751,1585320401323098144),(752,1585320401323032608),(754,29319845682389375690997777),(755,927794855726546961),(756,8892371099300633428145),(757,1135043461646278716),(765,7600878292668978028559),(767,1859699),(771,1035877947376361519),(774,59489078611643519304379446552884011050),(775,108203325485551235314933807),(776,11142914363599935102990),(777,9187528014429362528439),(779,517946396431999002),(789,9187564032779745616045),(791,4612194968619949875217),(795,1135039612752502985),(796,63140865400600210088290008187105935388),(798,76171514154702476680700019),(800,1121528812863619241),(803,13577884581334025363503),(806,1558365331662716954),(811,6752323570481717518472),(818,87421510361227),(820,1085495068646301745),(825,537328847096122236276697055372),(826,68727060791356),(829,14497161318),(830,1657386792527921232),(831,1657386792527921200),(832,1657386792527724592),(833,837770147750010995),(834,103916399558813),(835,1135011022429913265),(836,1116996623853338792),(839,563013182924054570),(840,413),(843,720663361352769674),(844,69520872417657841049870433),(845,12765556771658379255839),(846,896373164769172992403997802522),(849,131953543487632),(851,136904768413849),(852,1121528813869990002),(853,1013429216861216791),(854,109412398879118454166347855),(855,4612194975768923201595),(856,139104395993248),(857,1099004767009914994),(863,1121515066619011186),(866,9187559539076864057458),(867,67707483562114764608946209),(869,136905641074802),(871,17594266599438),(874,972891879325761569),(875,1117019166458962054),(876,1135041810500321395),(877,114363102224523),(879,11142617126028152455182),(880,126457662824562),(882,1693419988130267224),(883,1693419988130267192),(884,13208949747138566045766),(885,148570638288726494013376643090),(886,1693419987324829752),(888,13577920662914648899632),(889,76171514199764863985188979),(896,563016481593196636),(897,1035943376841859226),(900,87971601817739),(901,8523413689381267243055),(903,138553096355955),(905,4612203986266712850511),(909,1008923428546789520),(910,1711436585663037500),(911,1558296054712623130),(912,1711436585126035516),(913,1414190210337841178),(914,136904298954833),(915,9187514500330670375112),(916,8043712770123022581806),(917,123709823778849),(918,563016481593065532),(919,134705007009907),(921,76171182081785600173277216),(922,416),(923,123708950913169),(924,96217939026059),(925,123709554925713),(926,68727262290012),(927,563003285842821152),(928,544997684231733304),(929,15200626076826045120544),(930,508960090113040416),(931,213856219643910),(932,9298280537014675341427),(933,1013428677307007133),(934,123705729695897),(935,542279700448223087761007190156),(936,213308745809960),(937,222652312666118),(938,224851335921670),(939,224853617901608),(940,12765561280206010277919),(941,75262384581070898783813776),(942,8043730777923791315082),(943,3514655),(944,3547451),(945,1013397337668722827),(946,1139534415280079048),(947,23575750664013640577925126),(949,3514641),(950,11585537165273550176303),(951,216057524879400),(952,113259361722383),(953,8486322022506594091054),(954,3186971),(955,1121498023584923801),(956,27808651527885493341773846),(959,517946396431958042),(960,1085494515534741673),(961,136905573728409),(962,3547423),(963,218256548134952),(964,220455571390504),(965,9298280541962477576307),(966,1085497266796888209),(967,12322933998028954394641),(968,1085463728873414795),(969,11585361472654636605471),(970,3350823),(971,3186987),(972,15237983426389368627217),(973,17531121683048928624328710),(974,3187015),(975,463901001343385614),(976,75264524651106718908276895),(977,139101912785034),(978,132505983885488),(980,3547439),(981,247715023680618510),(983,3357573164031870754841),(984,37783101264017014923722769),(986,8154442781860782784658),(987,7969898749689559416977),(988,1116992773346967574),(989,75264524642109965081100456),(990,3547447),(991,2103172047373022330904),(992,4462667441652123926058495919726737),(993,13490135175),(994,14698610802),(995,56826413324833400894414988),(996,2842939),(997,13208332681418425950255),(999,12322780866295170981919),(1000,132505983983792),(1002,37783175028475312430604314),(1003,3318099),(1004,1824026575072108616),(1005,8265069139327850340378),(1006,224306009833544),(1007,557139818393957665187208216715),(1008,1622099),(1009,1837511533753065478),(1011,136901681406105),(1012,1085491219147604110),(1013,563012082338488368),(1014,3481935),(1015,3514703),(1016,1035951067315855456),(1017,136905573990569),(1019,563003285842886688),(1022,1121520016971923656),(1023,8043600154838469697559),(1024,9335174024063186772175),(1025,916183835901548323717679693874),(1026,3514715),(1027,428),(1029,1103501769634365555),(1031,9298167939323516395550),(1033,4462655056206179551408873255616652),(1034,123709085573234),(1035,13577312604388663763017),(1036,32989308665882),(1037,507612241893141447603477659787),(1038,76171477306276165937881288),(1039,9187559533578030284881),(1040,1085491219147603983),(1041,1720521),(1042,67707963308071667656384545),(1043,16711852146),(1044,3481959),(1045,409860003831472142),(1046,1657463208921595984),(1051,74962293209700666021634190),(1053,1121528813870227632),(1054,12322933991431280402446),(1055,136901480063090),(1056,1121523865665069209),(1057,355810211233259546),(1058,9298239996920776310940),(1059,200666509836360),(1060,37480832969660159670714408),(1061,76171477306276165937889480),(1063,1612407420834603046),(1064,3481969),(1065,940939013525403965817992208413),(1066,309514329630174494103362068497),(1067,123709890977992),(1068,79172421165135),(1069,113811198836895),(1070,69521019991610430659281011),(1071,7637740264971633303691),(1073,1121528812863414441),(1075,6863013053119621095596),(1076,1121528812326477993),(1077,50583642456143),(1079,101167352160403),(1080,1085468127255666827),(1081,3449191),(1082,86871888756769),(1083,106390785351392678063595552),(1084,12987016787981905813536),(1086,8154411253364453253266),(1087,68727262249052),(1088,1035930730914758803),(1089,842269349062525062),(1090,508960090381549647),(1091,126451555287078),(1092,6789122479188067098759),(1093,420),(1094,36573880323514957748928556),(1095,240187873930742777726315520023),(1096,1035927977571672118),(1097,1135039061318017102),(1098,837766299459616934),(1100,950361788238839923),(1102,9187559539076259971189),(1104,87421711704209),(1106,126458535723155),(1109,86441553675610017862246425),(1110,4243016879570935930909),(1111,123708951330963),(1112,6715317487937110900759),(1113,7969952822572371615880),(1115,3383355),(1118,8707705472140105195665),(1120,5903611202507966652465),(1123,2072666),(1124,10551803340134145040398),(1125,8486326528306452881555),(1127,96768432914478),(1128,409860003831472150),(1130,15503843417),(1132,27506014231101416629723150),(1133,136904701501644),(1134,66497856833785376934101137),(1143,927837191353401366),(1147,37783396483986388673036367),(1148,69520097640890996618215539),(1149,12987588814957059964960),(1150,136905372786895),(1152,61057211016662830317445259),(1157,76171182108771461058199608),(1161,1080950780377014302),(1162,9150670557827942711495),(1166,4462595626923232900505789285925004),(1167,123708950962321),(1173,136904701649103),(1179,136904701305001),(1180,1121530463808970956),(1186,120407194837145),(1191,126457193226355),(1195,8486434621845811880075),(1198,6789108968389117878408),(1201,1117024664487215239),(1204,119860592525338),(1205,14832836817),(1207,15503843343),(1208,127008425763018),(1209,981898531508961418),(1210,9150666051479267647654),(1211,563016481593032760),(1212,9150621011627119288416),(1213,65289668825384701358342279),(1214,932357836364963985),(1215,360331405596942367),(1216,7637780809464249835658),(1217,14564294809),(1218,53332488618016),(1219,1630356947285434410),(1220,13872496542763753201752),(1221,53332488683552),(1223,50583642456090),(1224,1612416766616289350),(1225,932356183070220359),(1226,109412398870099158672826415),(1227,53332220182560),(1228,1067469673812541582),(1229,1711436585662636077),(1230,7674777890846512652426),(1231,3099395317540793450536),(1232,74962293182675219765354664),(1233,856711332602670283501880361034),(1234,10551947481160811274251),(1235,1841989291702673418),(1236,3088695),(1237,9150666051479267909830),(1238,63229167198250),(1239,1015922),(1240,127005874872366),(1241,1117027412326383731),(1242,508963937799495697),(1243,116562259992721),(1244,126451555319850),(1245,14295441522),(1246,12282372265),(1247,8043618172539877081231),(1248,2482463),(1249,62871780364736984255660168),(1250,927828394523099279),(1251,623989487689330235919275655198),(1252,16711803081),(1253,1360119526280519694),(1254,87421510361223),(1255,9187564043226247241842),(1256,68727060693040),(1257,14020088512500382261301),(1258,132506722082992),(1259,1712329),(1260,563003285842837578),(1261,1135026961186938955),(1262,9335169526511208620205),(1263,1121520017039065233),(1264,8892366588004559020166),(1265,121502545149984),(1266,9334975834338937225364),(1267,88521223381088),(1268,67707963312575267686416417),(1269,15503843470),(1270,13892837511),(1271,931039717331005828323848421448),(1272,544988887400054809),(1273,3984938116670512775182),(1275,1751932692720738310),(1276,7526992244335807979656),(1277,8265069173412978876431),(1278,3514721),(1279,50033148420110),(1280,8892344074954693935261),(1281,8486430078658799058986),(1282,3449143),(1283,13356005721448121065551),(1284,120407060603014),(1286,3416379),(1287,102814874558598),(1288,87421711687815),(1290,127007553347786),(1291,123709823385753),(1292,17594266632214),(1293,139103322218696),(1294,15101239494),(1295,3481903),(1296,93469629595694),(1297,120407194820742),(1298,87421711704097),(1299,123709890961565),(1300,463901001410535438),(1301,127005875388591),(1302,3416445),(1303,113810125045806),(1305,11584965138294637977631),(1306,9150670557827942711496),(1307,213310893555784),(1308,424),(1309,102815075917971),(1310,16711827609),(1311,842261101919944838),(1312,14698610835),(1313,87420973473870),(1314,24181431293125797785845777),(1315,102815008776326),(1316,96217939001483),(1317,1121523315976560825),(1318,123323420671523352985853984),(1319,98967926202513),(1320,10551893412126692425745),(1321,68727060889680),(1322,120407261962387),(1323,63228831383590),(1324,123155772538913),(1325,8523179476360577040518),(1326,63779392733266),(1327,563012081130274833),(1328,8486322008206566809616),(1329,11142297323721472737327),(1330,7969714102104837218440),(1331,1013424278790725789),(1332,114363102126219),(1333,409871001766641678),(1334,7651205213),(1335,9335169526511208890573),(1336,1121528814205984976),(1337,127007486197902),(1338,69521278381151396480745587),(1340,15053083657681976754216),(1341,13208413754460270542886),(1342,594279228978066643760893263987),(1343,842269899086766219),(1344,932347939015483531),(1345,120407261962397),(1346,544988887132012576),(1347,1013406134097363089),(1348,14497259667),(1349,14295441555),(1350,1612416773058781282),(1351,13577884581334025371695),(1352,102816686727315),(1353,132505715417264),(1354,1135030266030686301),(1355,116010826260627),(1356,544988887400448032),(1357,37783396492999085888569418),(1358,837760799686606894),(1359,26391433527334),(1360,3449203),(1361,6494024117452704669832),(1362,132502963200105),(1363,114363101986951),(1364,87421711761561),(1365,7140032177226632345236223594078240),(1366,833263249520951440),(1367,96217938935951),(1368,932332543839166602),(1369,138546586230899),(1370,436899196801646618),(1371,65289669010057027776749704),(1372,66527433523256),(1373,842273747646120104),(1374,32989308600346),(1375,1040433231030558895),(1376,1918659564040838266886),(1377,1918673076490464280582),(1378,1135026959375073312),(1379,3416435),(1380,136351858401432),(1381,1360119526213337102),(1382,240187269024894923367306575878),(1383,123155504037921),(1384,13651153631026661179442),(1385,7674777882052365959310),(1386,32644354792833212232359950),(1387,132505379938511),(1388,409845160357371918),(1389,1630371792168960074),(1390,113810192195719),(1391,111225640025575111036100625),(1392,109412682498185),(1393,76171514199764863985320051),(1394,72845455409661261185933454),(1395,3481963),(1396,3984830019282997207066),(1397,103915594293390),(1398,96218677321870),(1399,1121528813870391480),(1400,13355929148158552530991),(1401,3416427),(1402,37782289526180541676888078),(1403,50033148420166),(1404,1040433780785995891),(1406,32989308665903),(1407,85214298890262),(1408,3187027),(1409,4206235996809310306322),(1410,1080992018774827176),(1411,1085491220020134095),(1412,1711436585461579836),(1414,136351656902713),(1415,113810125045895),(1416,1121528813870252208),(1417,12323397862743259471889),(1418,1013430327178428573),(1419,126457931743375),(1420,102816619421830),(1421,126457931743366),(1422,1657393389933035568),(1423,136904298930380),(1424,12281339943),(1425,14496718962),(1426,15101190345),(1427,123708951331019),(1428,136904298856608),(1429,132505044328562),(1430,14094229639),(1431,1135041810433212531),(1433,14832779468),(1435,15101272268),(1436,14832779473),(1437,837770147146121331),(1438,623997044287575771271648575603),(1439,132502963167313),(1440,1135041810500395123),(1441,91268995047467),(1442,69520097640890996618289267),(1443,1135039612819579088),(1448,15503868111),(1450,114363102093451),(1451,13577312602188029493265),(1453,66497856869814173953056908),(1454,3579078221850168524829),(1455,13577312604388730871887),(1458,12987052816778052313120),(1459,100617461899378),(1460,76473708761179823164465352),(1462,517946946456313882),(1464,113810125045899),(1465,623996741465770981068261556284),(1466,6789226065828525613170),(1468,8855364983771751915550),(1470,14020088505352482938909),(1471,76171514199764863649734771),(1472,1720409),(1473,109413756493959),(1474,12986944727088460570656),(1475,9187577558973267321032),(1476,136904298954960),(1477,569518312498392242719450267763),(1478,130307229155533),(1479,1121528813467541680),(1480,13208413754460270772294),(1482,9298280537012527595635),(1483,981904029939548275),(1484,1040455772629491847),(1485,1121530463808970968),(1486,32438948847642),(1487,131955220553809),(1488,9187564043226247209074),(1489,12765561280205473407007),(1490,891425031574052344718489616454),(1491,100616455217266),(1492,104580126879696435267887130),(1493,1135039612752101545),(1494,1013428676837245085),(1497,12323397906179002335311),(1499,13872514559911175979064),(1503,981886983818403975),(1506,9298280541963484373200),(1512,14630379595),(1513,127558852501670),(1516,123709286916241),(1518,792729753094414482),(1520,87971601719431),(1521,123705729687694),(1523,132506252443808),(1525,13577366650333038387279),(1527,1769555),(1532,544757697290793403921059741836),(1534,14094033031),(1537,100957333674368742474727496),(1539,179771359182854),(1540,1085466478122434705),(1541,136904298954912),(1542,14020088512500852465756),(1543,15503917257),(1547,15638134985),(1548,136904701657289),(1549,1801502528748806162),(1552,4206317070399232958482),(1553,15503917191),(1554,1504253408134668358),(1555,8265136755452319170704),(1556,4665464295148688608783003817214086),(1557,37480131907821365445066780),(1559,199018182058061),(1560,198465338834984),(1561,65289816399338940839116936),(1562,120409073909919),(1564,9150666051479267508390),(1567,1085491220020101280),(1571,121510733349021),(1577,783720353943920781),(1578,16711999689),(1579,9187564032779745624237),(1580,16711885004),(1581,100067437764751),(1584,101716906614956),(1585,1139547610493149365),(1586,17531343052985563827470346),(1588,3394610786062217854990),(1589,911193692718559914615343013959),(1593,7969817691493806317713),(1596,136904298832075),(1599,139100905865373),(1600,842273747645841542),(1601,13872496542763753201720),(1604,13577348635934797389872),(1605,127558852821199),(1606,932333094467485841),(1607,7261726632733180496448369571192930),(1608,1121515068766748853),(1609,14497210503),(1610,9335174029561080512725),(1611,76473745650164371560169672),(1617,1121523314097250473),(1618,13651153627726985224245),(1619,15503917263),(1620,127008761045127),(1621,14020088512500852293692),(1622,13208413748962376736809),(1623,114363101986891),(1626,121510599155912),(1627,114363102478351),(1629,1135039612819472587),(1631,9298280541962209190092),(1633,14631428297),(1636,7261726632732959085979889155498082),(1637,8117553796213210562703),(1639,1630356946144419851),(1640,1040455772629557383),(1642,127007485812883),(1643,1121523315305160857),(1648,1504252308622983182),(1649,119861331747017),(1656,1121528813870399686),(1657,1121520016837714127),(1659,87421443252359),(1662,8486497689285307252936),(1664,1135039612819210412),(1668,13892698247),(1671,1842004685268148230),(1672,1824007878944710662),(1673,123709890822301),(1674,1013428677374443677),(1675,13429788193594314203180),(1679,1085463728873414798),(1681,1085463729074946190),(1683,8486322025257252274310),(1684,896312544523829383),(1693,1630362444038250538),(1694,14496686215),(1695,1040428282691272873),(1697,11585118278274758598685),(1699,85221950218374),(1700,96218677100583),(1706,113811198722191),(1715,837765749099683982),(1720,127005942538415),(1725,563012082405433386),(1728,199026838945834),(1729,127008761307302),(1731,986376289995858059),(1732,127007821758663),(1733,8523413689381267292294),(1734,1612380483537928295),(1738,11437499272096421175334),(1739,119311173279886),(1740,936862535705018507),(1741,127558852665510),(1744,729159),(1745,127008760782983),(1746,14496981139),(1749,8486511180284925698087),(1750,1135039611141693582),(1751,1121528813870399654),(1752,11585118260682304167978),(1755,30829600828698431366184966),(1758,927828394320977935),(1762,123155906691105),(1763,12322934001327489499150),(1764,13577731441903123890273),(1765,113260301246479),(1766,96218006151303),(1769,56826413423925238221193362),(1775,106390084321065885076029457),(1776,100617260753031),(1778,729171),(1779,87971601817747),(1782,1121528814205984944),(1784,1085491220020134100),(1788,981871585487577118),(1789,11585690287660746555439),(1790,132505379938449),(1793,131957033476281),(1794,1630362445313171503),(1795,9298140884736309698590),(1796,1121523315976298665),(1797,8043694749126906568850),(1803,1080981022584717456),(1812,981898531710288010),(1814,8855364996965891448886),(1819,1612351895497400358),(1824,130305752514731),(1825,83571004678233),(1826,76171477306276163790143656),(1831,126457662718035),(1833,1035946675377078406),(1838,1630441611157323818),(1843,828762947488833683),(1844,788217906391654539),(1845,1040434330609311916),(1847,1121530463808970936),(1848,828762948495360138),(1851,1013424278857842825),(1852,136904768413877),(1853,114852565094406981922807837),(1854,11437499272096421175318),(1855,11437526291494759424041),(1856,97318457401482),(1859,1008926177123631179),(1860,8597218666330316988586),(1861,1040451924406165709),(1872,131951059410991),(1874,1085463728873529489),(1877,1121528812594897041),(1878,1837537373954220104),(1879,1842038771873669164),(1881,1085491219214500000),(1886,3763460089243790032902),(1889,127008760971369),(1896,4206258514807782735890),(1899,1751930493697449994),(1903,1013430876934668495),(1904,12765583798204147130397),(1905,921139219441970303187357696050),(1906,1121528813467697312),(1909,28110587807869520008265734),(1910,891425031574052344718489354278),(1912,127008291545235),(1914,1121520016233332893),(1916,9335174032310597722319),(1917,1823983689688825871),(1918,1085491220019667089),(1920,8523224525001301680266),(1921,716158662213771398),(1922,72845418363038630533013646),(1923,9335174030110903435477),(1925,1010267275345448851108805279782),(1927,86441553765684210439553055),(1928,101167352111273),(1932,96768164479022),(1933,1121528813870252205),(1934,1121528813870096557),(1935,1035941176275222675),(1937,4239479217460481894408915371786376),(1938,1121528812259319953),(1939,842269349196734606),(1940,824254950418817166),(1943,66801158213357756927279240),(1945,547222696003848360892736569480),(1946,1121528813870317752),(1949,1013411081966788756),(1950,6493974569610130817105),(1952,66498483964537087903039633),(1953,321263112565330333312722423503567937839244),(1956,62871780292669494613074056),(1960,1139544860908814445),(1962,7674566190327541407759),(1967,98967926169768),(1968,13208386727914703872047),(1969,111829881506892948152139803),(1970,11437733490063571353655),(1977,1117024664487215311),(1980,8117414155483744403483),(1983,11585118260681968443421),(1991,8892371094902654230704),(1992,3874072990348069928984),(1993,87971601727633),(1994,127007485845643),(1998,837765747488931879),(2000,11142189237329946075153),(2001,2312447262090281893444593884856351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5431387e314ad 0x246c48c8367046e 0x185c18941618c2e 0xd8215bc8df11c2) (w 0x28411b81610632 0x1ef41bd87ab1232 0xb0e445887308d6 0xb0c0a1814502c1)) (q (w 0x23fc189888b10e6 0x11c23d815b056e 0x5bc03288f503d2 0x29cc0af81a50356) (w 0x11e226815f00be 0x1bfc1b686231b19 0x56e6d0848480cb 0x57e3a08da114f5))) (q (q (w 0x1e6a0b0c0c71a11 0x10fc4c386510546 0x38dc4148a3883d3 0x2134301867e856f) (w 0x1b82161c691153e 0x110c6674307854a 0xe8c02883a48667 0xdee6e6856a86cf)) (q (w 0x5b21f8c45f11e9 0x9520b6c38d0aaa 0xa9c4d644018cb6 0x162410e83e48887) (w 0x111632c89ac843b 0x340222fc83b1271 0x3cd2088c6350222 0x117a249c83b18b2)))) (q (q (q (w 0x35c21a6c493069a 0x14dc2d54493957e 0x178422c804f09c2 0x7745d18ee10bbe) (w 0x162c3af880513fa 0x120c22d898488b3 0x12f640387ef093a 0xffa247c2ff091d)) (q (w 0xea21ffc13d134e 0x4e43a944dd8d3a 0x28c1fd84868273 0x248c0c18910890f) (w 0x10543a385848aaf 0x159c23f8483002e 0x1c022c2c9a502fa 0x14cc51b458b8b12))) (q (q (w 0x1d7c4d28ed7111e 0xbcc6e245e3900e 0x190e01981d88c07 0x235a333c72d1259) (w 0x344a34ec8a903fa 0x3b5c3d546c193ae 0x30cc45985288d93 0x1b865c089768d9b)) (q (w 0x57a3bdc31703c9 0x8b41b047ab846e 0x1d444fb86c88fa7 0xa0c13e822f046a) (w 0x11ac3d482cb059a 0xde2a6803684fb 0x137c4918323131d 0x79c0b78bfd124a))))) (q (q (q (q (w 0x2c4100894503de 0x2ff426f864c8507 0x8044a28807100a 0x31400f80b10382) (w 0x3160f781e702de 0x12040e884770e61 0x195c1eb85b902c6 0x152410082830256)) (q (w 0x89c0ec854d1306 0x7c05881ef018a 0x249421e889e803f 0x14ba062c08b1246) (w 0x3d20e0c52d172e 0x7aa0ecc0fd08e2 0x1a7200fc1ef003e 0x64c45c8be701ce))) (q (q (w 0x7ac0f38acf02a2 0x240f78be115ba 0x12ac46c4283803e 0x244444f89291246) (w 0x23d4750808b1486 0x2b3c0a880c317ce 0x7bc5f08add03d6 0xa0e141801f0012)) (q (w 0x14ac2f7857703cd 0x30c1ca88f48647 0x215c5f38ea1186a 0x23d423587a90a8a) (w 0x7bc01383230186 0x177400f80b1159e 0x227c0fe88cc803f 0x7bc00f81ea8163)))) (q (q (q (w 0x7c1898283003f 0x75c3e18c46803f 0x7bc2d0801f0b6a 0x2ff2141c72b03fb) (w 0x260c03e80f70afa 0x16d401981ef03ae 0xc8e00f82831b8a 0x4ac38687050d0d)) (q (w 0x3fc191874f039a 0x7f40f7898300fa 0x16d46e2803303ae 0x2ada0fec01f0506) (w 0x1ec1fa822b080e 0x34f407b432380fa 0x5ac0968323072b 0xcc0fe864302ca))) (q (q (w 0xa0c2da81d71b8a 0x25ea0fec01f03de 0x1f0c689428383de 0x7bc1418dc50bea) (w 0xd41ca4283803e 0x16d40fb85f51a26 0xd600f81ef0506 0xda141c01f0da9)) (q (w 0xde2fa8d130386 0x5ac0b2812d0645 0xdc6e280330c86 0x7c0f780350506) (w 0x21d401986cc806b 0x240f7803503e2 0x1a240e84035803e 0x8ac09586571112)))))) (q (q (q (q (q (w 0x3fc2a7832505fe 0x260c03e81ef0066 0xd42a48dc503ae 0x6e43384037803e) (w 0x11ac23c87a90572 0x2ff443e803708aa 0x22c0fe8009000e 0x2cc47a80ff05c6)) (q (w 0x7bc01980f7016a 0x37140eb898300fa 0xd600f80350a92 0x7c401bc4d703ed) (w 0xd405ac5b50167 0x15245d64035803e 0x7bc0fb8dc510ea 0x6e601a842d003e))) (q (q (w 0xcc2da8a1d17b1 0xd400f80230372 0xce00f80b28047 0xb7c170826d1ebd) (w 0x344c3da85268373 0x4b40d785ef0b4a 0x15240b280350012 0x1b3401181ef0066)) (q (w 0x240f780330a92 0x9e412940338046 0x1c4f4857d09fa 0xad423885290012) (w 0x190c0b5826d0456 0x34f43e183f503b2 0x16d40118165025a 0x7bc6e2803503ae)))) (q (q (q (w 0xfd443e801f0066 0x26dc00487c30a52 0x8c0f78165025a 0xcc6e281d70b6a) (w 0x28a20b2c035003e 0x8ac17b88f51b96 0x2e0c0b188ff0256 0x37140eb85b503de)) (q (w 0x31820b1c92705c6 0x76415a81630692 0x8c0f78027081e 0x5942a189b71306) (w 0xd40198dc50b6a 0x23dc4924027803e 0x24b4298892f02c7 0x24a44db89210a9e))) (q (q (w 0x16d40b285431bfa 0x7c01a80331b8a 0x61c3828b968387 0x17dc5e889f283fb) (w 0x22c012864b0c3a 0x1a1c1ed81d9044a 0x6cc0e4812b0cb6 0x75c011849b03de)) (q (w 0x2484238854f0852 0x150c6fe8929136e 0x249c003892f1b8a 0xd44b581fd0386) (w 0x260c013852f0012 0x7c01985b502ca 0x29742fb89aa804b 0x249c01283130d6e))))) (q (q (q (q (w 0x137c0fe892f0386 0x24b400480270a5e 0x5942a18dfd0a9e 0xcc01a8dc50b6a) (w 0xf244914025803e 0xac04588070fde 0x58c493840f048e 0x24b429880230936)) (q (w 0x24846fe89290a9e 0x150c3868dc5136e 0xf54497803502ca 0xf3c1e8822b0b6a) (w 0x7c01981d7004a 0x201c40289a28047 0x103c29784df087e 0x24bc4918163124e))) (q (q (w 0x24b429887070e1a 0x24846fe89290a9e 0x8c6e28543136e 0xd44c1847103de) (w 0xcc2da816503ae 0x1dec4884025803e 0x14bc12784df11fe 0x249c311840f0c3e)) (q (w 0x21b435b81630dca 0x26cc3988691125e 0x4ac01282530626 0x2484494802303a2) (w 0x37f44db847108de 0x153c2a18983125a 0x37140b2853112d6 0xd401985b503ae)))) (q (q (q (w 0x7e0f78007003e 0x6740e683bd0a39 0x37140eb81ef00de 0x13dc0cc85808047) (w 0x55c79e8a52804b 0x153c3a487830c46 0x1e344948023125a 0x2d0434383db057a)) (q (w 0x19c2d481cd0256 0x94006806f033a 0x16d400f81ef0626 0x963888dc503ae) (w 0x942d685751665 0x1a1a012c36503ae 0x1bc03381cd0256 0x3d42108573004f))) (q (q (w 0x260c1fa803b01ee 0x1bc031844b0b52 0x37140eb85b503de 0xa6c623402b8e22) (w 0xd0c0d640338b5a 0x13dc08e80330396 0x7bc015800d0246 0x37140eb85b5003e)) (q (w 0x941b28a090e22 0x285a012c01f03ae 0xdc01285a503de 0xcac43a402b804a) (w 0x96012802b03e2 0x96012801f03a9 0x1ea424288c10599 0xae403846b0fde))))))) (q (q (q (q (q (q (w 0xce40387ef19c1 0x2e4490852f07ee 0x6c408c82010116 0x2db201ac0251246) (w 0xd40f5403788fa 0xd60f781e703de 0xd4055c0ab03d5 0xfd201ac1ef0402)) (q (w 0x289400640f59046 0x55e0f78709003e 0x1a4c7504035806a 0x1b042f7416385c6) (w 0x2c605888b882cb 0x2f8c0f3805f0eb9 0x55c0f780b10722 0x2f6202fc035004a))) (q (q (w 0x23d2058c01f02a6 0x5442f841539d4a 0x138c497415783de 0x66648888cd125a) (w 0x16cc3958583144e 0xb40ab854703de 0x2cdc0584157923e 0xd401281570996)) (q (w 0x7bc055403580be 0x7c201ac05f006a 0x135c090405f89ae 0x2c616c88f48157) (w 0x25a20abc3f715ed 0x238c01285570fc2 0x248c24d8157006a 0x26da0cec921004a)))) (q (q (q (w 0xd46e285b51376 0x146c02c41ad833a 0x24bc2c487d5077a 0x24440f78c951516) (w 0x75c2da812d1246 0x238c0128557124a 0x12c49241b3806a 0x74407789f88097)) (q (w 0xef402585b900b2 0x6b40d9809b052e 0x238c49285571252 0x131c012801f03de) (w 0x75c4db812d0982 0x371425d8983194e 0x12e01a819d0b6a 0x21d2077c6cb0d65))) (q (q (w 0x12c26281f70ab2 0x344a025c035033a 0x21d42a485f5164a 0x6760f781f71b8a) (w 0x17d45928d130241 0x6b601a804b03de 0x347a0d9c0bb11e9 0x70e05d8a351c82)) (q (w 0xd40ce80bb15a5 0x24a453d822d0096 0x125424b83f70386 0x67444588730176) (w 0xd4493892d0096 0x7566d2859e8387 0x24a40ea87ab11fd 0x3941b886490d2a))))) (q (q (q (q (w 0x48c53281670072 0x75c00f81ef0d8e 0x24b40ce888b10e6 0x2c8a072c8f5124e) (w 0x23fc1b882371b2a 0x7bc09181d502ce 0x23a20eac8f5003e 0x23fc044859f0f26)) (q (w 0x1bc07d82e314c6 0x23d407281d5001a 0x28343d487bd0386 0x7c0f7873508d6) (w 0x24440eb804b033a 0x249c49680251246 0x32072c035035a 0xfbc01d8f4913f2))) (q (q (w 0x7bc0d681d701ca 0xd4025819d003e 0x7c044892481cb 0x6b60728549125a) (w 0x8dc5318f551595 0x11ac3d481ad11fe 0x249c48881ef11ea 0x15342a183f500fa)) (q (w 0x15240eb804b033a 0x24a20d6c03501ca 0xd44194892f1536 0x180c129822b07ae) (w 0x17f421b803905f6 0x25f407b80fb0846 0x1cc00681ad0176 0x14c4012801f03de)))) (q (q (q (w 0xfd403e892d124e 0x12c0ce854d0a86 0xd4072854903ae 0x39402f85b481cb) (w 0x17e0258035033a 0x2492072c58b1249 0x238a0cec6251b92 0x137c40388050d36)) (q (w 0x9449189111636 0xd400f805f1242 0x24a435a873c80bf 0x16e4782892f069e) (w 0x3d2401c803b0456 0x75c2da81ef015e 0x320d6c5831b8a 0x1afc0d681c39646))) (q (q (w 0x16d42a7801f02a2 0x1dda0eac1ef1652 0x48c54581671d56 0x1b4c1c541d98a9e) (w 0x340d68073197e 0x16e428d8f2503b2 0x37140eb801f1392 0x7bc59485b50a9e)) (q (w 0x27e42ed41ad83aa 0x6b467e83ef0076 0x37140eb801f03aa 0x7bc59485b50a9e) (w 0x75600f85da835b 0x2a2c58d87b71715 0x75c00f81d50246 0x7562da854f1b8a)))))) (q (q (q (q (q (w 0x14a41fa81191e81 0x1bda0ecc1231516 0x14b440583f71322 0x17e444588730a52) (w 0x75c0ea89c903b2 0x16d42a789271b8a 0x17c0f78b29035a 0x75601280350096)) (q (w 0xae409680ed07e9 0x9c11581d11c16 0x3ec01c803b0d0e 0x34363806f1e92) (w 0x37140eb85b503de 0x7c627c81d881db 0x3fc07b89bf004d 0x1bc2968411084e))) (q (q (w 0x1afc0f8800d01da 0x7c0d681d5030e 0x153c6e281d7004a 0x7bc0258b290b6a) (w 0x21aa013c05f006a 0x94491852909be 0x2214492405f9242 0xbec3e840ed8a62)) (q (w 0x24842c180ed1252 0x9f47c840ed92e2 0x21b44718dcb0dca 0x1a4417182a90782) (w 0x3ec4bb87010e5a 0x1adc07688f501a2 0x17c298854f125a 0x1f4233897102a2)))) (q (q (q (w 0x16e41fa8911125e 0x9400f81ef1a26 0x2c0a4804b006a 0x17e2c180271516) (w 0x15c432885031841 0x1cd44028af30ade 0x10fc23c8659100e 0x404005860108aa)) (q (w 0x6b6490892302de 0x344497866b0605 0x2db447f8a2b01ca 0x7c0f78659057a) (w 0x17644fd40d1877a 0x201c53587ef100a 0x7c635b86e483ab 0x75447a8a2b03e5))) (q (q (w 0x6b40688479086e 0x24b4297892107ee 0x33541de89111246 0x153c0b78119022e) (w 0x7640e481d10a92 0xd7c1fa805f00fa 0x12c01a802503de 0x48c0138a8b0016)) (q (w 0x37142a4821280bf 0xd400f81ef00be 0xb202fc0350242 0x1e4447a402d8096) (w 0x4865f7898e81a3 0x248c2c188e30aae 0x23d20d6c035004a 0xbec47a41f3949e))))) (q (q (q (q (w 0x59a109cae903fb 0xe415a822b0692 0x1644df80f701f6 0x9402581ef0392) (w 0x7c02f800d00de 0xd40168dc503ae 0x9b40b54167835a 0x3ea07fc03901fe)) (q (w 0x8ac34382bd07da 0x10141fa80ff18fe 0x9c02581ef0a5a 0x7c02f800d00de) (w 0x4b409581ad1b8a 0xd401681d702ce 0xfd415c8f42844b 0x3ec01c803b0456))) (q (q (w 0x8944f489bf01ee 0x6b40b3812b025a 0x75c6e2800d00de 0x9400f81ef005a) (w 0xb602f804b006a 0x27a40e889bf0ce5 0xee6e281d703de 0x5bc47a843f03a9)) (q (w 0x14bc0e380ed07ee 0x24846e281ef02b2 0x75c2a68cb512e2 0x6401541678a92) (w 0x24942ab81e10872 0x14bc3af83f711c6 0x22c05688f5100e 0x5443da816701ee)))) (q (q (q (w 0x160c65a89711242 0x9c02581ef0076 0x94491854d0a86 0x34037854f125a) (w 0x37140eb801f00be 0xae01a802d0a92 0x160c2dc8cab125d 0x1964578403b83ae)) (q (w 0x2bcc516803b08f2 0x75c03789110e6a 0xb8c56a403b9b8a 0x54423c87c10cb2) (w 0x26fc49088f50076 0x22c3638063015a 0x9449189110096 0x24b42a1854d07ea))) (q (q (w 0x17c006806f0a9e 0x15246e281d7003e 0xac1de8035005a 0x1964109867080c7) (w 0x1740b78479087e 0x1bc491815100ce 0x19e4908dc503ae 0x11e2072c65901c9)) (q (w 0x37140eb806f00ba 0x3b401d88f480bb 0x19c072805d196a 0x56415a8c7f125e) (w 0x3dc07d89210072 0xac1de806308ca 0x341fa892d00de 0x75c6e289111246)))))))) (q (q (q (q (q (q (q (w 0x15242a1854d0a9e 0x7c0f7805f005a 0x9c0258035004a 0x9e4012c035016a) (w 0x4ac1e781c6804f 0x248404580328057 0x2ce4039881b07ee 0x248c27e85bd0b82)) (q (w 0x71c096870d0e0e 0x340cd8291039a 0x7bc03d83d10f8e 0x75c2da8025003e) (w 0x3cba016c0271b8a 0x7346e98c73137a 0xe40f780250056 0xd617f84be8067))) (q (q (w 0x24b401a851d1251 0x9c0f7854f1306 0x16d4016822b0072 0xf5449783bd1b8a) (w 0x24b201dc1d7004a 0x24a4013851d0fe6 0x8ac2da8039006a 0x7bc0eb8dc5005a)) (q (w 0x9c49783f30db2 0x1b640968824806b 0x75c1ea85b50e5e 0x5b42c186668097) (w 0x16d401c81ef104a 0x108407f405d9b8a 0x24bc02e812d07ea 0xef41ea803b006a)))) (q (q (q (w 0x2c016822b0066 0x66c0158dc5004e 0x7bc01285b503ae 0x248c2c4892480bf) (w 0x24a401380230e5a 0xe3432286fc8047 0x17c01e8023125a 0x17409681c507ea)) (q (w 0x24bc01d80350096 0x371401983bd07aa 0xac115800b004e 0x942da81d70336) (w 0x19ea011c02d03de 0x31cc47f8a9f046e 0x37142da81ef0852 0xf544e8892e804f))) (q (q (w 0x9c1fa846d13d2 0x126c7918929025a 0x3dc17182ff04da 0xa4c0308aa311ea) (w 0x8ac01c802304f6 0x940f7819b0056 0xb46e281d70b6a 0x25741368f328047)) (q (w 0xac0e4822b0072 0x8c00681970246 0x16d4012801f03de 0x8e0168dc503ae) (w 0xfd41158327024d 0x65c09187b70072 0x1f4006898313f2 0x3714016802300de))))) (q (q (q (q (w 0x7c0f785b503ae 0x5240594023804a 0x2ac01140278046 0x15240b285f28057) (w 0x9c45c802b10ea 0x28fc011c1ef0046 0x7e00f81ef004a 0x8c00f81a303cd)) (q (w 0x1d4200fc1ef004a 0x56c3a24023813e 0x7c4928921173e 0x14ba012c8070fde) (w 0x2612013c52d1b2e 0x2e142f1402b803e 0xb6348881111a2 0xd82019c0a31a1d))) (q (q (w 0x1b3c3de808b1f3a 0x2cfc55c403588d6 0x5c52b4039932e 0x14c27f4015802a) (w 0xbd447a401780a2 0xf614688f48077 0x23d2025c24911e9 0x5c0ee405d9946)) (q (w 0x18669188f480bf 0x230a031c86911e9 0x26a46ca40678fee 0x3ca04fc6230dda) (w 0x1d144aa40ab85ea 0x12cc4cb40b3926a 0x227c1f383d8816b 0x8b440387ef1252)))) (q (q (q (w 0x1ea447a8ea1059a 0x2a5415740e588d6 0x3ce0dc8d7081db 0x3de4918f0f1241) (w 0x3ca07fc63f1a25 0x22c079c24b0926 0x49e403875f03ba 0x1d1a096c5311625)) (q (w 0x269451b843f0a32 0x306a0a4c8070ebe 0x20aa0acc503000a 0x3bec3d9415b92de) (w 0xc1f24165863e 0x8b40458aca8007 0x27a0b3c621092e 0x360c6458531045a))) (q (q (w 0x49c47a409f994e 0x3b5c3a841279086 0xb429b888e82db 0x13f42898058805b) (w 0x8442948c0f03b2 0x1524607847d1a26 0xef445c89250b3a 0x23fc14b88ab005a)) (q (w 0x234409385cd0f0a 0x248c0e9892108d6 0x248a016c9110aae 0x7c016891102b6) (w 0x3e8c138402d925a 0x2444491860106ae 0x1c7c3fc84e880b3 0x2740a187550c9a)))))) (q (q (q (q (q (w 0x20ac46888050146 0x248402c88ff100e 0x24442ab8923005a 0x7c491891102b6) (w 0x12742c985e0805b 0x56e29a8a4c80b3 0x201c4cb87ef0259 0xfdc4bf412d8952)) (q (w 0x96400c8db6832f 0x118c6358c248337 0x272c0cd8aca8347 0x372c1f5817f02f6) (w 0x74c1ab89b1024e 0x11ac3d489210c02 0x1f742998a4c824f 0x8f20cdc05916ca))) (q (q (w 0x3abc3738d9504ba 0x266c2c3819b0f2a 0xb20d6c3170d6e 0x6b449781b98e0a) (w 0x222c502812711fe 0x1a44408886d10f6 0x1804488892d1242 0x320d6c01f124a)) (q (w 0x72602381c59de2 0x7562ff81d199a2 0x265c4c1849b1d15 0x329c04f8531161a) (w 0x6b42ff802d013f 0x23fc492892d1222 0x7165cc81c483af 0xb40d681d503ad)))) (q (q (q (w 0x13d45a841ad803e 0x75e0a281de83ab 0x6b601681ad0625 0xce36780331431) (w 0xcc0a281430ea9 0x78641b88f483b3 0xb418981271221 0x7440164127803e)) (q (w 0x49c0ea81270bfe 0x154c3dc4127805a 0x3dfc46683df03ab 0xb418b8705125e) (w 0x1d8447f8911035a 0xb4189812708d6 0x7560ea88fe8427 0x1a0422d80d305dd))) (q (q (w 0x203424f87ad0b32 0x1b841bc8eaf0f0e 0xf041e2850309be 0x196c6068f7f15a2) (w 0x1c1449785eb0002 0x174c0168561062e 0x24844968911035a 0x1a4443d884d11fe)) (q (w 0x222c55088070fde 0x24a4093846b0ec2 0x34e01683130426 0x24bc2c381c511e9) (w 0x11c2ff83170372 0x23fc488802d01a6 0xb60168313024e 0x222069c68311e9))))) (q (q (q (q (w 0x14641d841278d06 0x20ac00984ff0ca2 0x19445d1846311a2 0x8b41b8815e835b) (w 0x2c6c2ed8899152e 0x198c329415f8d06 0x1a6447a41b98502 0x84e40b8eac838b)) (q (w 0x19f2047c215011d 0x1efa112c4610cba 0xe7c1508a1902da 0x98c32889ad00aa) (w 0x5b619d888b10e6 0xe3a11ec7050aad 0x24444c586e3024e 0x244411e8722848f))) (q (q (w 0x88c09e81388493 0x1541cf82a11432 0x98c32889ad02da 0x4e619d888b10e6) (w 0x118c22e8ba3118d 0xcec09c82a91092 0x2bcc4038805125e 0x222c43982630e6a)) (q (w 0x41418886ea82db 0x8f4127ca191032 0x2444041826302da 0x21cc33b892f124e) (w 0x3e20b6c02d1116 0x41c3a982230c5a 0x1a9400986b909be 0xe6c50c81dd00da)))) (q (q (q (w 0x26b402a839f0542 0x21b449389110ca2 0x2a84403875f0d22 0x20c39a8af31116) (w 0x345c299884681f3 0x26144c584610832 0x29742b181ac84a7 0x1cc438286b51246)) (q (w 0x196415482530b06 0x19dc48883bd01f2 0x2bcc4038805125e 0xa5a07cc0830e6a) (w 0x381447a823d024e 0x20c39a8af31222 0x96611e892e824f 0x774009831b0761))) (q (q (w 0x96450c8abd1032 0x49c1248253185e 0x19dc496891101f2 0x11ac3b088070ebe) (w 0x20c0b6873515e6 0x248207cc92f005a 0x22c3f487050856 0x26b421b839f03ba)) (q (w 0x201c3af89270ca2 0x49e041873515e6 0x53a0b6c8c7125d 0x6b421b864f0fd2) (w 0x774045816d0ac2 0x19dc4888127047a 0x2bcc40388050ebe 0x24bc01680830e6a))))))) (q (q (q (q (q (q (w 0xada07cc0f9124a 0x9ec045862d1a92 0x2af40ee824f11ea 0x1d7c07c823d07c2) (w 0x249c4968911100e 0x248207cc92f005a 0x10dc24c412790b2 0x5220d6c08b1372)) (q (w 0x19341fc871f0a06 0x2bcc11288051242 0x74348884d0e6a 0x21cc49386250c16) (w 0x20c11e88071116 0x2d0c0d6401d9246 0x77404583f7003a 0x8b4403875f047a))) (q (q (w 0x222c43986250c16 0x1c1448889270106 0x222c43980830dd2 0x24b449780f91252) (w 0x96c427401d805a 0x14c429b87d90446 0xf1444686e70dca 0x1c744e985930b1e)) (q (w 0x21b435b89110e02 0x222c439869110f6 0x1b942c7888c81f3 0x3e43308b810bbe) (w 0x266c4368811124e 0xc44348887b0d6e 0x18e207cc4df1222 0x5c41ce872d0a06)))) (q (q (q (w 0x1c4438741498306 0x347c4d08e448307 0x23d444f8f2905f6 0x74c4908dcb14a2) (w 0x60c64781dd0116 0x77404589250e22 0x2941c780f90292 0x249c445887310da)) (q (w 0x1adc036808314ba 0x24b400e869110f6 0xb4403875f1222 0x320c32d813881f3) (w 0x20c07c89290bd6 0x1a4439a886d15e6 0x1c4401689271222 0x76496801d0d6e))) (q (q (w 0x23d207cc58510f1 0x13ec47a413982c2 0x5863af81dc8293 0x130c6d6881d0fd1) (w 0x1fdc29881208307 0xbec0fd41218b12 0x14cc054898e835b 0x24bc56285890a6e)) (q (w 0x61c4918ab511a2 0x24442ab892d003a 0x27408381588153 0x155c490864d0e3e) (w 0x248c468882b0026 0x56640388051222 0x26720fdc1870305 0x1bc47f8453054a))))) (q (q (q (q (w 0x1cdc07d855300fa 0xb8c06b889f042a 0x294c4668c890936 0x61c49783a70cb6) (w 0x5640fd89290c4a 0x20143b080a9124a 0x11ac045884d10f6 0x23444158691100e)) (q (w 0x24b4488801d1246 0xc4a037c02d124e 0x7600f806f003a 0x1eea037c0830dd1) (w 0x123c11582fb18c6 0x1f631a8f1b1622 0x1f46fe85411e0d 0x2a6320830c80fb))) (q (q (w 0x343c4d380a303bd 0x28c0eb40fb82fe 0x7ee1c1886e83af 0x20fc434862b0455) (w 0x16c34942498936 0x1bcc2a58ae2849f 0x3164597852884a7 0x14a212cc83b08be)) (q (w 0x1e2a12dc4eb0a82 0xbec10d425d8a96 0xe1c788421b9bfa 0x1f62ff807c84db) (w 0xce29e89a70065 0x153c3ff8067117d 0x13ac6c440678a62 0x265a13ec5290a5a)))) (q (q (q (w 0x150423242838936 0x11a42af428d994e 0x2a4c5a8850d15ae 0x17fc7b94291994e) (w 0x8b431181f88537 0x7e61668b57107a 0xabe24c8d291a4d 0x41c19f86291581)) (q (w 0xe9435286a11006 0x1d844458aa110e6 0x141427342b988d6 0x256a15ec6a50d42) (w 0x262a16cc9410242 0x14c40338cad0b76 0x3b5c19f82b90ea2 0x17e415082890d42))) (q (q (w 0x21cc5b683170efe 0x4fc0a2888b1542 0x116415e40679432 0x21843fa8ee3079a) (w 0x3b5c002833f0f9a 0x17e415082890d42 0x2a845b683170efe 0x5140a188071116)) (q (w 0x14cc2a842b99432 0xb862a7852c85bf 0x2b9205ac5370169 0x77205dc4c70176) (w 0x1d7c082833702ca 0x201c5ce83e11432 0x50c60383fc82cb 0xc3c56142ef828a)))))) (q (q (q (q (q (w 0x1b3c1b080a10632 0x371a050c88b140a 0x14e04e81dd00a6 0x262a04ec53113c5) (w 0xa9c3e542f591aa 0x195435a8f50854f 0x160c2b2856703ca 0xbd417dc73515e6)) (q (w 0x298c06b879e85ff 0x35415540d7850a 0x3560a089cb078a 0x225c4768ddf11e5) (w 0x203c4c242ab91ce 0x2fbc352430396f2 0x1d142fc830d8a62 0x239447588ed062e))) (q (q (w 0xc464458aa111c2 0x300a153c2a71c09 0x2b2a18cc5d50f3a 0xefc1e181750046) (w 0xc5c57e8617115a 0x240a011c46b0f52 0x16545be41758e7e 0xb8c552431f8cb6)) (q (w 0xa145318f61135a 0xc962c18c0a8647 0xca65f38a271401 0x1ff42f6863f168d) (w 0x1492195c4c30a8e 0x1564466433b9356 0x90612088f48687 0x23d2063c0c711e9)))) (q (q (q (w 0x30c47a424d849a 0x33e16080ce8187 0xc0217cc2f911e9 0xa4c47a43018582) (w 0x92e12588f48527 0x23d205bc0b711e9 0xb5447a42d785ae 0x30606088f485ab)) (q (w 0x23d2064c0c911e9 0x2b447a42d385a6 0x90e12188f4815b 0x23d217bc2f711e9) (w 0x2a0447a42f385e6 0xd7e1608aac869f 0x23d21b0c48b11e9 0x2bb447a436595d6))) (q (q (w 0xe2e16088f8870f 0x362a1c6c2c11689 0x34fc47a43958582 0xe764ee88f48737) (w 0x23d21cfcbdd11e9 0x378447a43a5955e 0xefe6aa88f48763 0x23d21e0ce7111e9)) (q (w 0x347c47a43c99302 0xf564e188f4879b 0x23ba1ebc2c10f75 0x3c9c47a43d98582) (w 0xf96160888087b7 0x232a1f3c2c110b9 0x173c47a43ed8582 0xe161c288f487fb))))) (q (q (q (q (w 0x23d2202c2c114b5 0x21c447a44079492 0x861608020881f 0x23d2210c2c10869) (w 0x382447a425f84be 0x109e65488f48847 0x23d2214c2c118a5 0x30a447a442d9d12)) (q (w 0x10e61608f1e886b 0x3a0216ec2dd11e9 0x1e0447a443d8582 0x11663d088f48897) (w 0x23d222dc85f11e9 0x29fc47a445d90ce 0x11962bf88f488bf 0x23d2128c2c104a1))) (q (q (w 0xaec47a446790b6 0x99616082648577 0x23d2065c0cb11e9 0x39a447a446992ae) (w 0x11be54388f488db 0x1b7a238c90111e9 0x220c47a44818582 0x122e26988f4890b)) (q (w 0x23d2055c0ab11e9 0xb4447a4185830a 0x95e12b88f485a3 0x23d2247c73911e9) (w 0x225447a44939ace 0x127645e88f48933 0x23d209bc2c1026d 0xdec47a406b80d6)))) (q (q (q (w 0x39616080e486f7 0x23d201ac03511e9 0x86c47a42498492 0x2ee05d88f48437) (w 0x23d2136c26d11e9 0x91c47a415f82be 0x3ce07988f4848f 0x23d2157c2af11e9)) (q (w 0xf1458441ad835a 0x10bc38f41418282 0xf160a88be68583 0x22e2217c01d11c5) (w 0x377c29d889f07e2 0x24bc2328923158a 0x12ee1028e428967 0x70a25fc2090651))) (q (q (w 0x70e2988209057e 0x13064e48c59192d 0x135c44f84ab1625 0x85426844c58a8e) (w 0x138e262892089a7 0x11045c385111679 0x1d2c6798ef489d3 0x189c4cf44f98412)) (q (w 0x248c2ab812089f7 0x2e7c39f89228a07 0x2a241fa450d925e 0x97462c800d0a27) (w 0x2ee0fe80ba8a37 0x3fe10c80ff09b5 0x31643c5825b07e9 0x1476218889e84b7))))))))) (q (q (q (q (q (q (q (q (w 0x11944714527919a 0x10cc102837a8a57 0x10ce46688b906f7 0x248c3a28b5d0a76) (w 0x24944948b9f1242 0x11b42b5453d925a 0x28ba15fc209057e 0x143449241a18342)) (q (w 0x150e281892e8a1b 0x155479a8cd70eed 0x1e1402981d88a8b 0x152e40387ef08d6) (w 0x2902188c31111d1 0x4fc01a454d8a9e 0x342a688b90a56 0x10bc09c8911062e))) (q (q (w 0x8f415c4035808e 0xae63888927124a 0x21e2188c9110622 0x238c32d854b0426) (w 0x249449789291242 0x1a444268811124e 0xd601a89110622 0x84e48882b911c5)) (q (w 0x2494494855700cd 0x244401a8357124e 0xd600f88e30426 0x9ec3bf816f145d) (w 0x19e1ab84650196 0x2484041830d0b5d 0x1a4440889251252 0xd4033888b1542)))) (q (q (q (w 0xda01ac911062e 0xd201bc16f032a 0x17e44aa4035803e 0x16042a98afe8197) (w 0x233426f85590b4a 0x2b6c7bf86a5086e 0x24bc494852b0106 0x222c550846b0ec2)) (q (w 0xc5c01a873515e6 0x294a109c7051222 0x7643ee849f0c4e 0x2b6c19986bb0876) (w 0x24844718083071e 0xd5c493892f1252 0x1c14488873515e6 0xbb427d430d8426))) (q (q (w 0x12ac52f843b14a6 0x6e456d86bd0d76 0x2484041838f113e 0x2bcc493892f1252) (w 0xc3401b846f0e6a 0xd5c48887050426 0x27245c34037806a 0x20c00e86a10d6a)) (q (w 0x19c4458aa111c6 0x19e4888317006a 0x32b435c83f9133d 0x1414220892d1722) (w 0x1a9432f865d09be 0x2484041838f0856 0x21cc1ab89271252 0x84e4458aa1062e))))) (q (q (q (q (w 0x47c2d984cb166d 0x84c01a411f841e 0xd60338911006e 0x24a449086ad1245) (w 0xd201bc927125e 0x19e47024035803e 0x24a4041847514c6 0x1ea44888357124e)) (q (w 0x2bcc445887308d6 0x3201ac0350e6a 0x2904033ca23080e 0x14f42d7853112c6) (w 0x24a44928f731242 0x84e47186911022 0x19341fb84df0675 0x10fc0bc84ab08fe))) (q (q (w 0x23344638705113e 0x248449482bf023e 0xb447182131ee6 0x1fbc48880350bfe) (w 0x23ea016c807100a 0x329c14685310366 0x1a44408840302f3 0x105457b88c68427)) (q (w 0x300c21f88c685db 0xbb451b879d0c02 0x16bc43c85070346 0x24941098921173e) (w 0x1fbc348884d1022 0x14b20d1c929100e 0x17b424d88c702ae 0x248460c85471436)))) (q (q (q (w 0x17fc01681a31256 0x3ab2016c01f006a 0x21e402981d9083a 0x5e44908b5f0b5e) (w 0x1a444268811124a 0x201c3f7846b0f0a 0x24ac27141579252 0x3dfc4668c1902ae)) (q (w 0x24a4471865b003a 0xb401a85ff125e 0x201c3f7846b0ec2 0xd20abc911062e) (w 0x7c0ab802d04ae 0x4519816c805b 0x244449488e3062e 0x55e016846b0ec2))) (q (q (w 0x5b638282ff1245 0x6dc615865d1a75 0x21e4176850705f6 0x5b44908b9f0b5e) (w 0x1a444088035124a 0x24a4388873515e6 0x2bf41de8617050a 0x5b60168911062e)) (q (w 0x248401181bd1199 0x17fc4968f731cfe 0x185c0b7846b0f7a 0x1c140df4179862e) (w 0x23c44f41a389f2 0x1c1449181bf0f1e 0x5b40bc81a31242 0x24a430b8afd077a)))))) (q (q (q (q (q (w 0xb440387ef006a 0xd6488831702ae 0x24a444f84b5151d 0x1a4442689250862) (w 0x11ac3b08dfb02ae 0x244401a892f062e 0x1604491408f805a 0x2b442c1856709be)) (q (w 0x5b621b816f181a 0x13e426886471241 0x23c104816d125a 0xa1430b865b0caa) (w 0x2134494892f1bf6 0x11ac3b0869110f6 0x1cd4579888b1542 0x244418b8157005a))) (q (q (w 0x61c016c01f006a 0x262c28486c2806b 0xfcc11f408f8e7a 0x3e820abc8db194e) (w 0x12cc471416d85d6 0x24820bcc925125a 0x24b40bc862517d6 0x24a4493892f124a)) (q (w 0xd43488811109a 0x95c4714179803a 0x7401a81790347 0x195421b860c82f3) (w 0x189432d8a53033a 0x2134493892f125a 0x222c439846b0f52 0xa14494873515e6)))) (q (q (q (w 0x5e448880350d22 0x24b45368140833b 0x24a40ce8601125e 0x1cd4426887b15e6) (w 0xb40bc89250d22 0x50600f80351222 0xb40bcc3130a05 0x67601a8925125e)) (q (w 0x119c491820710ed 0x14320dec8e30a56 0x23340ce81bd0626 0x1a44408887b063e) (w 0x24bc4948911005a 0x6f600f8925006a 0x1e243ec8865011d 0x36c417482e70446))) (q (q (w 0x21343b082c3102e 0x249c348846b1af6 0x24940a086dd005a 0x24a401a892f0cb6) (w 0x23e48881bd050a 0x2e7c317851d0e65 0x67447181571242 0x504488802d011e)) (q (w 0x249401a892f1252 0x113a047c01f037a 0x8341bd84670626 0x5060478911005a) (w 0x2334104846d0385 0x1d041898923074e 0xb44938141161a 0x24bc494808f1222))))) (q (q (q (q (w 0x21ec00e88e3125a 0x201423587610d22 0x5520abc357100e 0x55a0cec8cd074e) (w 0xd400e88e304ae 0x2444016819c82af 0x1d84348887b125e 0x676403880508d6)) (q (w 0x279c2ac8b150b99 0x156c0a0819d0e76 0x23c0ab80350ba6 0x238c3d781548283) (w 0x67645c8911005a 0x13e449183a71199 0xc920dec1d30a56 0x248c22786af0412))) (q (q (w 0x6740de89210626 0x24bc49489110282 0x23c0ab802d006a 0x11ac3b0869110f6) (w 0x14fa0a0c807100a 0x449741578192 0x244401a892911c6 0x322406a40018282)) (q (w 0xa14750889f151e 0x26540aa40d58cb6 0x35448f81559242 0x23c016892d125e) (w 0x21ec4268a390002 0x1cd4579846b0f52 0x244401a86911252 0x5dc2d540d58282)))) (q (q (q (w 0x19fc20d84b10122 0x1c8418a85971396 0x3a84547889f07c2 0x247c23e8dfb119a) (w 0x2134000808f09f2 0x1d843d4869110f6 0x24bc32d891108d6 0x50406a8929006a)) (q (w 0x2444494892f02aa 0x50439a8af3005a 0x3d92000c01f006a 0x7f41f88499161a) (w 0x238c000891106ae 0xf0c1d1402d803a 0xbc446680358502 0x2c341bc837506f6))) (q (q (w 0xb8c24c822d1b2a 0x4496867706ae 0x244418b801d11c6 0x28ba047c7610f7a) (w 0xdf2048c0c90926 0x248425489850e0a 0x3654116809101ab 0x50623587bd1222)) (q (w 0x14ac1be82f5048d 0x238c496814101aa 0x1ef4016889f003a 0x356000807108d6) (w 0x8b410180911241 0x2c3445c8d950a76 0xb444f80d506f6 0x1c41ab846b0f7a))))))) (q (q (q (q (q (q (w 0x400e88e3125a 0x61c492801f1222 0x50610686b081ab 0x22c3a8802f01b1) (w 0x9ec1448a210e8e 0x1dfc38f83c30376 0x1c1449181bf16da 0xbe4490822b066a)) (q (w 0x7c46684990122 0x12fc00c813b045a 0xb444f87b91b2a 0x1da43de808f100a) (w 0x1c445b846b100e 0x22e41ab8b0d062e 0x7447180d50282 0x660c380011222))) (q (q (w 0xbd417d809f1245 0x24b41ab8323124e 0x21cc23587a9050a 0xef430b85ff1116) (w 0x2444000831715fa 0x8c0ae402d8032 0x74471802d1242 0x24b423587bd1cfe)) (q (w 0x244418b861702de 0x249a011c01f0032 0x8b411b8ab91d86 0x2c3445c8d950a76) (w 0x24441ab85ff0046 0x6423587bd125a 0x2332011c925030e 0x1ef46ca84bf115a)))) (q (q (q (w 0x2c340c3802d88d6 0x6401183570282 0x4488801d11c6 0x8e61886328033) (w 0xf5c3358c590741 0x2c5c54e402f84ca 0x36541168091091e 0x5c085818a811f)) (q (w 0xa044dc877f0ad2 0x218443287750f12 0x23c1b983771dc6 0x1c440da837b1172) (w 0x238c23587bd0dba 0xc5c04186a509be 0x23e00c888b1542 0xcd43a388611dc5))) (q (q (w 0xbe4490822b0666 0x8ec08384990122 0x1c446ca8e7d045a 0x11ac3de86dd00e2) (w 0xc5c352873515e6 0x64000888b1542 0x219401a8788813f 0x27c19e82631dc6)) (q (w 0xae4471808f119a 0x1c4403689270106 0x21cc23587610dba 0x644458aa1062e) (w 0x39ba01ac1871222 0x8b43688d9506e2 0x17fc211861b0456 0xd40c3863500e2))))) (q (q (q (q (w 0x4488846b0f7a 0x8dc15340358032 0x21cc4938083050a 0x23e445873515e6) (w 0x61c01a89110e22 0xbc2ff818681ab 0x41ab803501aa 0x8b404840358032)) (q (w 0x1aac29440d59b2a 0x27c35288e309be 0x2a8401a89270106 0x1ef473e83171116) (w 0x1c44047891108d6 0xaa41d1409f9222 0x21943c48281135a 0x20c19e8ee304c6))) (q (q (w 0x11ac3b0806d124e 0x27c4458aa110e6 0x1b743888911062e 0x16da04fc1870032) (w 0x18d42648b1f0a8a 0x1c41ab8035013e 0x6600f80190002 0xd64968ab300d9)) (q (w 0x1c600c8911062e 0x11ac3c2808d00bd 0x4fc51e88b880bf 0x5ec273408d9cfa) (w 0x4fc3d787d71432 0x234131837f0446 0x1af40dc86a509be 0x20c49788e30d76)))) (q (q (q (w 0x11ac3de806d124e 0x1b7439a8af310e6 0x2364458aa1062e 0x8cc08383331581) (w 0x365473e89210476 0x6449781b901aa 0xd9c0858752813f 0x35618b8357052e)) (q (w 0x262c2f084610a69 0x3bb411d80d50e2e 0x88c3b787571062 0x1a9404f826306fe) (w 0x20c49786bd0372 0x19dc492806d124e 0x1d843de86911022 0x1cd4579887308d6))) (q (q (w 0x222c55083170dba 0x640388911011a 0x1c5470240718002 0x1b4041808f15fa) (w 0x244418b873515e6 0x1102038c01f00e2 0xc5c352803509be 0x2a8403889110106)) (q (w 0x16c2038c0191116 0xec62b408d8412 0x18c12782dc811f 0x24bc0bc88e2813f) (w 0x35600c8071124a 0xe9c3558d151199 0x155c4918b2b1432 0x1a4443d84c30656)))))) (q (q (q (q (q (w 0x201c402846b0ec2 0x6449780011222 0x56206cc071003a 0x1c447180d90626) (w 0x4ee038831281b3 0x10ca06ac0d901a9 0x2b14491853b074e 0x21ec0388313125e)) (q (w 0x201423587610d22 0x6406a8911100e 0x227c22c85e681b3 0xec0fe84db0456) (w 0x2334031809f06f6 0x261429883a70936 0xc4c5368ac51246 0x249449780d9125a))) (q (q (w 0x1a4443d807106ae 0x201c402846b0ec2 0x35400089110032 0xe9c25f88cc80e3) (w 0x1d84000813b1246 0x24bc348887b08d6 0x1c400c8807100a 0x149a038c91101aa)) (q (w 0x248c39f8d4301ae 0x11ac3b087a90276 0x249c06a80711222 0x35e4928019125e) (w 0x248c42b8e7701f9 0x181c26a8efd041e 0x36604589210ee2 0x4ec23e81bf07c1)))) (q (q (q (w 0x35c06c818309f2 0x298c3cf82e30116 0x1ea40008927050a 0x1c4488801908d6) (w 0x3aca038c01f01aa 0x1c206ac4d503fa 0x35e00c801d0346 0x2a14372841b13dd)) (q (w 0x20d40cd892111aa 0x1adc73f899b0eae 0x18040008677062e 0x21ec436881100e2) (w 0xa146d887bd0d22 0x24bc488846b0ec2 0x29b417a40d98032 0x42c38f40fd80e2))) (q (q (w 0x1624299886b1606 0x2d941898923158a 0x36407e892100b2 0x201c40286911022) (w 0x37ea06cc019125e 0xb418b8b0d07be 0x2444000801906ae 0x6fa016c01d11c6)) (q (w 0x299c23e83e10626 0x1c431b89110986 0x4c207ec0010032 0x24841898923097e) (w 0x364492802d01fa 0x7448888e3125a 0x35c000846b0ec2 0xf7c43a402d803e))))) (q (q (q (q (w 0x32ec4cc892081af 0x227c24d84a914e2 0x145c0fe8c5b132e 0x3cd473781110a62) (w 0x36bc1168d9506e2 0x1ef431a83570bfe 0x7f42e640d988d6 0x23f435482570626)) (q (w 0xb4488892501b2 0x7c000801900e2 0x36541b88aee81b3 0x3f62ff8daf045a) (w 0x273c0a68bc51711 0x1c401680d901fa 0x4488846b0f7a 0x1c6401540d98032))) (q (q (w 0x13c11782350062 0xb8c49289cb0592 0x29c46f6849b1742 0x6e470284ff0cb2) (w 0x108414285f70bfe 0x1ea43b08af301b2 0x2444497846b0e6a 0x1c400c800106ae)) (q (w 0x111c24a4001805a 0xae1a682588033 0xb656b84f10911 0xae2a3848b0055) (w 0x2a72018c00111fd 0x3240c7800d095e 0x714474404f945e 0x7400088df11e2)))) (q (q (q (w 0xd84226872880e3 0x182411683f7153a 0x25443f88979052a 0x52404d894d1296) (w 0x21cc03880c90062 0x123c02740d99116 0x61c18980ec809f 0x26c348887b009e)) (q (w 0x36403880310292 0x324079803081b3 0xf5206cc0d9085e 0x2fe410f89b705e6) (w 0x16e41f9808115c2 0x272426080270fce 0x7d404588cd06ca 0x238c492822b1056))) (q (q (w 0x231c159826d1222 0x2492076c0d90062 0x316422384950506 0x11c0068a410a62) (w 0x1c3c01880d906d6 0x27466540ed81da 0x3449184f71482 0x20ac0ee892502de)) (q (w 0xdac076808b0182 0xc4488846b0f0a 0x20c56d409d81b2 0x27447140ed925e) (w 0x2444a78026813b 0x1fc1ea40278192 0x11411082f3136e 0x27240f5804f07e6)))))))) (q (q (q (q (q (w 0x8ac1b584c10fce 0x13e13680c90566 0x32079c0ed1251 0x1c3c07ec0470342) (w 0xdac04e804f0223 0x2492027c0d90062 0x61422e409d8a86 0x227c3d889228277)) (q (w 0x7cc4928929125e 0xa94006813b05c6 0xdac189883f030e 0x13e01880d9009e) (w 0xefa0a0c2a50019 0x184c6cd4155854a 0xc41258ca71b06 0xa32027c0d9009e))) (q (q (w 0x13a06cc8db07de 0x2a2459e404f803e 0x4ea0acc5471392 0x31e458f87a30126) (w 0xacc400822b092a 0x13dc2204093809e 0x1c3c023800d02bb 0x13c13681490126)) (q (w 0x272440087648127 0x5de217804f0a8e 0x5dc387815d077d 0xc4027842f0126) (w 0x1b6c3ef4027804e 0x3476f81af07ea 0x151c15286c5164a 0x10bc01880270292)))) (q (q (q (w 0x5240a04093809e 0xc401380930182 0x3440a8a688127 0x5240138093054a) (w 0x72013c04f0062 0x13c01388df1256 0x9c02781570002 0xfd2013c02704e2)) (q (w 0x13e12e8c591922 0x24e12e8c590a25 0x10dc32886591229 0x55e26187e9092e) (w 0x8ac22481fb0019 0x150425c808f092a 0x5760a48027007e 0xfe217803f004d))) (q (q (w 0x1a3416a86f506d9 0xfc33582770972 0x4d4018826d02ba 0xfe23d842f004e) (w 0xfc38780470a35 0xc40a48027085e 0x5dc25c801882ef 0x66013803f0e1e)) (q (w 0x23c0bbc1fb0455 0x5e604983f30972 0xfc1368019077e 0x660188027085e) (w 0x10c1108983025d 0x7ac0f6845b0322 0x88201fc3f50192 0xa641c0818f079a))))) (q (q (q (q (w 0x8ac01f83c9001a 0x330c0f580910482 0x3f4064802703da 0xe746618b690292) (w 0xfe0a480fd004e 0x1fa45378a6908a5 0x52407e803f0986 0x640648031004e)) (q (w 0xfc0a48110807f 0x21201fc0190062 0x9b407e870f02ba 0x64064803f06d6) (w 0x66018802708f6 0x61c03881550305 0xfe01880270032 0x103c115803b0275))) (q (q (w 0x13cc0774071804e 0x23c031822a8123 0x20fc197809115ae 0x20fc03881408123) (w 0xc400c803f06d6 0x123c22d8220807f 0x3240f68b6703d6 0x5240c1814100e2)) (q (w 0x3260648027030e 0x244006883f00e1 0x6401f80c906d6 0xc41388031004e) (w 0x27345088bbe8033 0x2b7c04d889f004f 0x24a4493892d124a 0x9cc08b838a807f)))) (q (q (w 0x24600c807183da 0x10ba064c40d0361 0xce2048c0310122 0x24404580b91d42) (w 0x6423587a9085e 0x3be11683ca8123 0x24a4493892d052a 0x244018888b10e6)) (w 0x123 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,2312447262089544001159798068600846),(2,220453289410566),(10,63228830932999),(11,6576889867),(12,13893058606),(14,16644522015),(15,33),(16,126455045496879),(17,36271907132028932963270696),(18,1080987069696581646),(19,981886984019648647),(21,76171514199764864252928046),(22,596753597936247367525700157587),(23,76473745654668521614262319),(24,1523894),(25,556721892507934552494862193261506380161034),(26,1135043460975190066),(27,109417084915127458962456691),(28,72844274430684240670031904),(29,132503030833198),(30,102815948431406),(31,61149518437968576124573868827849515055),(32,1117019163707097185),(35,14698537099),(37,8892172917275247042606),(39,76171514199750018095030387),(41,827030388608137522873677111307),(44,12987070831176561827872),(45,1941675),(46,1121523314097201198),(47,441370357748867083),(48,1085462629361762350),(49,1121528812326428718),(50,108208048306936705356554343),(51,986375739367538734),(52,981898531509198990),(53,61057284817148273964965934),(54,126451622764594),(55,13208949747138566185030),(56,569508639874111488102987882543),(57,936862535705043083),(60,1139543212782157992),(62,9335174030110902853747),(65,15435980899),(66,1139547611097399374),(68,1035928528602734689),(70,1121528813467197597),(71,9187564032779745599534),(72,9150666050928236773491),(73,9298280541961671827571),(77,9150666050926625734753),(78,9298167939325394944031),(79,75264524637596469849096238),(80,2332613292030728471211282589278230),(82,113652235457531251960594505),(84,9187564043225643221106),(85,8892366574258851520558),(86,79724190720046),(88,792727004046802990),(89,72544035606949261717733408),(90,544997683828957216),(91,87420906364974),(93,1085481321864765486),(94,15680768410428006883370),(96,113809051181102),(97,87420772081710),(98,12323433967410943746127),(99,113809051148334),(100,557138910998495073977282707594),(101,1080990362124550243),(103,7600707155339020124207),(104,1085460978416574510),(105,837770145065492526),(106,1085491215993020462),(107,8892344040315849670689),(108,136904701501582),(111,109412078534791),(112,562999986502213658),(113,7969822186296535294095),(114,1080943080708104206),(115,842260551291756657),(118,13356577742923368374346),(119,837770145065492519),(120,76171182081803195714895914),(121,13356577748428644048970),(122,14228799692),(123,86446239810636085341716511),(124,3925385819705789048481302547171431579302223899),(125,1012721393246394804471865761817),(127,338961285010717125807891950385433435898000),(132,114857251103380087652335676),(135,76473745654671270729228504),(143,139103321710737),(144,563003285842427930),(147,113259362263121),(150,436892596711972881),(152,5755897611387981488175),(154,76473745654660274001789006),(155,927828944950026287),(156,13892640814),(163,13355960679953819361322),(166,132506252378321),(167,13356478657140603379754),(168,121510666289266),(169,1085460979356147758),(171,896343550735798021187047637090),(172,623997044287575776219114922099),(173,1010265462141119302712112185369),(175,487322569157738077124950816799053092544558),(176,1932061834408574990),(177,1062963870932803631),(178,34456562818037849755213850),(179,747785607533317614725862219823),(182,11142342370713131147281),(186,65893172346843405402685472),(187,1121496924073296019),(188,5111783787105203474290631269834798),(193,76171477306276167078764686),(195,2072690),(196,4612122917624323760145),(198,27202970889757340920266758),(203,896260311613825055),(204,9298276008122253205596),(207,12550660142),(214,1085497266461089838),(215,123709286916303),(217,113809185431598),(223,119857236893723),(224,119860056178803),(228,127008291545222),(232,1040455773435060407),(234,1116992773346967583),(235,10551893424771143294983),(237,1008893188150878287),(238,1288047087694594062),(239,1288047087694561294),(240,74962293209700666021363758),(241,132503232192558),(242,63779392602162),(244,7342474940275581871033313390575622),(248,13872514559911175979096),(251,86871620321313),(252,61151262878699353175269125449089949710),(253,136901480063123),(254,132503030603822),(255,725166959570427995),(256,123155772473377),(269,40047537157706143480741464713190244398),(270,309514329630138465305336471566),(273,222104838832168),(274,13578434003444725203021),(280,31131758528153741401669642),(286,139100703416347),(288,100616656707630),(289,127004935774254),(292,75264524556517928096899118),(293,127005875298350),(294,127004801294382),(295,132505111232683),(296,9298244480726576709679),(297,9298280541963484373107),(298,59379735453738),(300,76171514199764861233528947),(301,9298280541962678927475),(302,1135044011469906035),(303,8264857503134874009646),(307,1288047087694594070),(308,104579684166843116713918490),(310,136901479964718),(311,1121528813870080169),(312,15503646766),(313,1035928531555631151),(314,76171514199764861837590708),(315,1139543210769096880),(316,1532018),(318,127008291619020),(327,69521499588904560504864815),(328,9150670555078760980656),(329,102815813951534),(330,13208413755560453529638),(333,1117024664487059571),(338,113811735601266),(341,7140032174808780489829781929721886),(343,69520872489714884996612142),(344,138548934877277),(347,63228898762790),(349,1040455770146414638),(350,111838108831314865574789138),(351,123705729720366),(352,29319845736435871901810714),(357,1360113478899417102),(358,1360113478899384334),(359,1360112928808026126),(360,76171514199764864320495662),(361,97318255845422),(362,97317987409966),(363,94019452526638),(364,76170813119836344769839130),(365,96768433111086),(367,59485407240459688791779573989647155272),(368,16711729305),(375,23576710133417695275835402),(379,97318121644078),(380,132503030800430),(384,797231703320035375),(385,5111761499046967536030421218492446),(386,69521278381151396682121331),(387,126456119320690),(393,1794162),(396,55497337869988288668495286612819263560),(398,17531416866987303042629638),(404,132506251952285),(406,9298280512273448853676),(408,819754100241612915),(409,1630356946479964171),(417,123708950913052),(423,932347939015188526),(430,1396146674501828646),(431,833263249386504239),(437,136903090692231),(445,87421711753262),(446,119857237205085),(450,120408805269550),(451,93469830922286),(453,69520097640875602649964591),(454,69520097640875603253944367),(456,15101214873),(457,136351858475160),(458,8523413689381266964527),(461,1040428282355720238),(462,9335169526511208603694),(463,792727003308638254),(466,87420973473838),(468,1414162721943142426),(469,136351858450599),(472,100617260425262),(473,9298276019114752237646),(480,828762946549137454),(482,8892344073304755404914),(483,1040451374582743155),(489,1085497268072366281),(492,927828387811295254),(493,842268247806033966),(494,4243215058298458464270),(495,132506251927705),(497,3394610777814538248221),(498,1035930730914537519),(499,69521019991610427974770735),(500,1859771),(501,355810211233259542),(502,8486326520609804279855),(504,87421443252270),(510,1085468126920122414),(511,30830265051092275781885962),(512,563012081935835178),(513,1121523315976560841),(514,8523116425415165526063),(518,123705729720462),(527,279801350429790208583092281358),(528,76171514199764864320585775),(529,1121523315976249390),(530,74962293196215708481609896),(531,127008760717358),(532,770201857675075631),(534,8597218666330316947502),(535,16644522142),(536,10671595665),(538,4665464295148688577252307927875630),(540,1035941176275001391),(542,97318255804463),(544,16711950546),(545,37480943623100255049170982),(546,130299846254634),(549,1085494515199189038),(559,842269897073451054),(560,199018181959757),(564,8486434621845811585070),(565,432),(568,61057026490673648194641966),(570,13208904684753610670127),(574,138550948626493),(576,11142482000992471924750),(577,1504246261309063182),(578,842267148361449518),(579,12322888955435275247623),(581,9187564043225642967086),(582,75264524642109966758838415),(590,8707705471039519727662),(593,563003285104230429),(594,24181431311140196295327758),(599,100616522227758),(605,5940567750395011276889),(606,436892599731879950),(607,132506251944093),(610,100954493429766478849761311),(612,9335174030110903509197),(615,136904768463029),(617,136904298438801),(619,15100780689),(622,7343089025934010177375479330586650),(628,623997044287575776219719336051),(630,14295916658),(634,14698569842),(638,981901281160478835),(639,6577274922),(646,9298240000220116664352),(650,1085495068377948360),(652,409868250168680467),(656,950359589014364275),(668,12987016787981905428497),(680,886396504000112935318688727112),(681,83566574952471),(683,119859249930267),(684,123708950945945),(686,9298280537015010918515),(694,27808651527870649867649038),(699,121510196109427),(700,121510196502728),(701,12482633771),(709,4612231017211466883163),(723,136901614207129),(725,3099395317538511470598),(735,1135043461982560371),(736,13289087122),(737,12987016787981636993041),(738,9298140883638408863804),(739,119860660068467),(740,1117015867454496920),(741,10551974489564368805902),(742,8043708259925788590112),(744,65894057930196371574030368),(747,140212620060282283904344466085960017395722),(749,8486484171884657164403),(750,119856365101171),(754,29319845682389375690997777),(755,927794855726546961),(756,8892371099300633428145),(757,1135043461646278716),(765,7600878292668978028559),(767,1859699),(775,108203325485551235314933807),(776,11142914363599935102990),(798,76171514154702476680700019),(800,1121528812863619241),(803,13577884581334025363503),(806,1558365331662716954),(818,87421510361227),(820,1085495068646301745),(826,68727060791356),(834,103916399558813),(839,563013182924054570),(840,413),(843,720663361352769674),(849,131953543487632),(851,136904768413849),(854,109412398879118454166347855),(866,9187559539076864057458),(871,17594266599438),(875,1117019166458962054),(883,1693419988130267192),(884,13208949747138566045766),(888,13577920662914648899632),(889,76171514199764863985188979),(897,1035943376841859226),(901,8523413689381267243055),(903,138553096355955),(905,4612203986266712850511),(909,1008923428546789520),(910,1711436585663037500),(914,136904298954833),(915,9187514500330670375112),(918,563016481593065532),(922,416),(927,563003285842821152),(928,544997684231733304),(929,15200626076826045120544),(930,508960090113040416),(931,213856219643910),(932,9298280537014675341427),(934,123705729695897),(937,222652312666118),(938,224851335921670),(940,12765561280206010277919),(941,75262384581070898783813776),(943,3514655),(944,3547451),(945,1013397337668722827),(947,23575750664013640577925126),(949,3514641),(950,11585537165273550176303),(952,113259361722383),(953,8486322022506594091054),(956,27808651527885493341773846),(962,3547423),(965,9298280541962477576307),(971,3186987),(972,15237983426389368627217),(973,17531121683048928624328710),(975,463901001343385614),(978,132505983885488),(980,3547439),(990,3547447),(994,14698610802),(996,2842939),(999,12322780866295170981919),(1000,132505983983792),(1001,1396207697397170198),(1005,8265069139327850340378),(1011,136901681406105),(1013,563012082338488368),(1014,3481935),(1015,3514703),(1016,1035951067315855456),(1017,136905573990569),(1019,563003285842886688),(1022,1121520016971923656),(1023,8043600154838469697559),(1025,916183835901548323717679693874),(1026,3514715),(1027,428),(1029,1103501769634365555),(1033,4462655056206179551408873255616652),(1035,13577312604388663763017),(1039,9187559533578030284881),(1040,1085491219147603983),(1043,16711852146),(1044,3481959),(1046,1657463208921595984),(1054,12322933991431280402446),(1056,1121523865665069209),(1057,355810211233259546),(1058,9298239996920776310940),(1061,76171477306276165937889480),(1064,3481969),(1065,940939013525403965817992208413),(1066,309514329630174494103362068497),(1067,123709890977992),(1073,1121528812863414441),(1077,50583642456143),(1081,3449191),(1083,106390785351392678063595552),(1084,12987016787981905813536),(1087,68727262249052),(1091,126451555287078),(1093,420),(1094,36573880323514957748928556),(1096,1035927977571672118),(1097,1135039061318017102),(1100,950361788238839923),(1102,9187559539076259971189),(1104,87421711704209),(1106,126458535723155),(1111,123708951330963),(1112,6715317487937110900759),(1115,3383355),(1124,10551803340134145040398),(1127,96768432914478),(1130,15503843417),(1134,66497856833785376934101137),(1150,136905372786895),(1157,76171182108771461058199608),(1161,1080950780377014302),(1166,4462595626923232900505789285925004),(1173,136904701649103),(1179,136904701305001),(1191,126457193226355),(1209,981898531508961418),(1210,9150666051479267647654),(1211,563016481593032760),(1215,360331405596942367),(1218,53332488618016),(1220,13872496542763753201752),(1221,53332488683552),(1225,932356183070220359),(1227,53332220182560),(1231,3099395317540793450536),(1234,10551947481160811274251),(1238,63229167198250),(1239,1015922),(1242,508963937799495697),(1244,126451555319850),(1246,12282372265),(1248,2482463),(1250,927828394523099279),(1251,623989487689330235919275655198),(1252,16711803081),(1253,1360119526280519694),(1254,87421510361223),(1255,9187564043226247241842),(1258,132506722082992),(1259,1712329),(1260,563003285842837578),(1261,1135026961186938955),(1263,1121520017039065233),(1264,8892366588004559020166),(1266,9334975834338937225364),(1269,15503843470),(1270,13892837511),(1272,544988887400054809),(1275,1751932692720738310),(1278,3514721),(1279,50033148420110),(1281,8486430078658799058986),(1282,3449143),(1283,13356005721448121065551),(1286,3416379),(1287,102814874558598),(1288,87421711687815),(1290,127007553347786),(1292,17594266632214),(1295,3481903),(1296,93469629595694),(1297,120407194820742),(1300,463901001410535438),(1302,3416445),(1306,9150670557827942711496),(1307,213310893555784),(1308,424),(1309,102815075917971),(1312,14698610835),(1313,87420973473870),(1314,24181431293125797785845777),(1315,102815008776326),(1317,1121523315976560825),(1318,123323420671523352985853984),(1320,10551893412126692425745),(1322,120407261962387),(1323,63228831383590),(1324,123155772538913),(1326,63779392733266),(1328,8486322008206566809616),(1332,114363102126219),(1333,409871001766641678),(1334,7651205213),(1338,69521278381151396480745587),(1340,15053083657681976754216),(1342,594279228978066643760893263987),(1345,120407261962397),(1346,544988887132012576),(1348,14497259667),(1349,14295441555),(1350,1612416773058781282),(1352,102816686727315),(1354,1135030266030686301),(1355,116010826260627),(1356,544988887400448032),(1360,3449203),(1363,114363101986951),(1364,87421711761561),(1365,7140032177226632345236223594078240),(1368,932332543839166602),(1373,842273747646120104),(1377,1918673076490464280582),(1378,1135026959375073312),(1379,3416435),(1380,136351858401432),(1381,1360119526213337102),(1382,240187269024894923367306575878),(1383,123155504037921),(1388,409845160357371918),(1389,1630371792168960074),(1395,3481963),(1401,3416427),(1402,37782289526180541676888078),(1403,50033148420166),(1404,1040433780785995891),(1408,3187027),(1410,1080992018774827176),(1411,1085491220020134095),(1414,136351656902713),(1415,113810125045895),(1416,1121528813870252208),(1417,12323397862743259471889),(1420,102816619421830),(1421,126457931743366),(1422,1657393389933035568),(1423,136904298930380),(1424,12281339943),(1425,14496718962),(1426,15101190345),(1427,123708951331019),(1428,136904298856608),(1430,14094229639),(1433,14832779468),(1437,837770147146121331),(1438,623997044287575771271648575603),(1443,1135039612819579088),(1448,15503868111),(1450,114363102093451),(1453,66497856869814173953056908),(1458,12987052816778052313120),(1464,113810125045899),(1465,623996741465770981068261556284),(1466,6789226065828525613170),(1471,76171514199764863649734771),(1472,1720409),(1474,12986944727088460570656),(1475,9187577558973267321032),(1476,136904298954960),(1478,130307229155533),(1479,1121528813467541680),(1480,13208413754460270772294),(1482,9298280537012527595635),(1483,981904029939548275),(1485,1121530463808970968),(1486,32438948847642),(1487,131955220553809),(1490,891425031574052344718489616454),(1491,100616455217266),(1492,104580126879696435267887130),(1493,1135039612752101545),(1497,12323397906179002335311),(1499,13872514559911175979064),(1513,127558852501670),(1520,87971601719431),(1540,1085466478122434705),(1542,14020088512500852465756),(1547,15638134985),(1553,15503917191),(1555,8265136755452319170704),(1559,199018182058061),(1564,9150666051479267508390),(1567,1085491220020101280),(1578,16711999689),(1580,16711885004),(1585,1139547610493149365),(1586,17531343052985563827470346),(1588,3394610786062217854990),(1600,842273747645841542),(1601,13872496542763753201720),(1605,127558852821199),(1606,932333094467485841),(1609,14497210503),(1618,13651153627726985224245),(1619,15503917263),(1622,13208413748962376736809),(1623,114363101986891),(1626,121510599155912),(1627,114363102478351),(1629,1135039612819472587),(1631,9298280541962209190092),(1636,7261726632732959085979889155498082),(1637,8117553796213210562703),(1642,127007485812883),(1648,1504252308622983182),(1649,119861331747017),(1656,1121528813870399686),(1659,87421443252359),(1664,1135039612819210412),(1671,1842004685268148230),(1672,1824007878944710662),(1673,123709890822301),(1674,1013428677374443677),(1699,85221950218374),(1728,199026838945834),(1729,127008761307302),(1731,986376289995858059),(1739,119311173279886),(1740,936862535705018507),(1744,729159),(1745,127008760782983),(1746,14496981139),(1749,8486511180284925698087),(1751,1121528813870399654),(1758,927828394320977935),(1762,123155906691105),(1765,113260301246479),(1769,56826413423925238221193362),(1775,106390084321065885076029457),(1778,729171),(1779,87971601817747),(1784,1085491220020134100),(1788,981871585487577118),(1789,11585690287660746555439),(1793,131957033476281),(1795,9298140884736309698590),(1803,1080981022584717456),(1812,981898531710288010),(1814,8855364996965891448886),(1825,83571004678233),(1831,126457662718035),(1833,1035946675377078406),(1838,1630441611157323818),(1843,828762947488833683),(1845,1040434330609311916),(1847,1121530463808970936),(1852,136904768413877),(1853,114852565094406981922807837),(1859,1008926177123631179),(1872,131951059410991),(1878,1837537373954220104),(1886,3763460089243790032902),(1896,4206258514807782735890),(1899,1751930493697449994),(1903,1013430876934668495),(1906,1121528813467697312),(1909,28110587807869520008265734),(1916,9335174032310597722319),(1918,1085491220019667089),(1920,8523224525001301680266),(1921,716158662213771398),(1925,1010267275345448851108805279782),(1932,96768164479022),(1933,1121528813870252205),(1934,1121528813870096557),(1946,1121528813870317752),(1949,1013411081966788756),(1969,111829881506892948152139803),(1977,1117024664487215311),(1980,8117414155483744403483),(1991,8892371094902654230704),(1993,87971601727633),(1994,127007485845643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc0b7830b1739 0x244421780fd83da 0x1842088c0310032 0xfa097c08b0172) (w 0x2458783130192 0x1ea40978111000e 0x2444348846b109a 0x244018842f0032)) (q (w 0x55c0418186807f 0x24639a8af30306 0x8b40b18445174d 0x2e45218acb1396) (w 0x1ea42bd80910116 0x104492846b0986 0x6423d8911124e 0x27b42178031007e))) (q (q (w 0x10dc6c0403f885e 0xa142048a1502ce 0x1ea4579849b0123 0x24442358735132e) (w 0x249401f88d50032 0x3e5455889ea8193 0xa6c01f4111854a 0x1ea457980908277)) (q (w 0x130c00c846b0e6a 0x32409d8911007e 0x10bc01f80310222 0xf9c294403f803e) (w 0xea418582728123 0x1cd44978a0d047a 0x249c471857b0d1e 0xdac49480191222)))) (q (q (q (w 0x592064c031007e 0x6400089110aae 0x1f243b6413b8626 0x244408381050eb2) (w 0x28343b641419246 0x99c3bc877d021a 0x248c2ab89110282 0x238c064813a8283)) (q (w 0x7744e08aca8193 0x360c0458557045a 0x642ff80d903a2 0x3620a4c911007e) (w 0xc4c49180030116 0xfc00089110292 0x32430080190062 0x32da064c01f11c6))) (q (q (w 0x265c21b81dd0936 0x15ec49289b90aae 0x14c400c88070ebe 0x11ec01f80c9026a) (w 0x12e404941358e0a 0x22c17182ca8293 0x19640a48cc90d26 0x249c041800d135a)) (q (w 0x11ac3d4804706d6 0x2444142888b10e6 0x6401f80c90062 0x4d609a809d026a) (w 0x3c6c78e8ef90e61 0x4d20a4c22b0cda 0x4d6064803f11fa 0x32fc62c84ed0a51))))) (q (q (q (q (w 0x874768856c82ab 0x50444f809510aa 0x248c006858900e6 0x24bc22b89250aae) (w 0x244415281550972 0x32409a81870626 0x6401f803106d6 0x4d665d849480e7)) (q (w 0x1e2a039c07311c5 0x11ec2a387fd010a 0x20840ee41418986 0x15ec4dc8557086e) (w 0x504403875f0032 0x23f401f80c900e6 0x238c09d80c9007e 0x4bc07e4073803e))) (q (q (w 0x11ac3d4836b00e6 0x2444018803f0032 0x7242988ac48193 0x2fc06c40fd994e) (w 0xdac0648073001a 0x2a5a05fc03f0062 0x4445a885ff1496 0x32401880bf0223)) (q (w 0xc0205fc073007e 0x9dc11089e5137a 0x2e41f68113022e 0xe2c13983e701ea) (w 0x643f3854100e2 0xfc23d808506d6 0x2fc0188073030e 0x318c28a814881eb)))) (q (q (q (w 0x338c07a8635126e 0x2fc23d80850e0a 0x882042c03f0062 0x79c0498ccb0b5a) (w 0x288c00683e70172 0xdac00c87e700e2 0x1c3c023803f00e6 0x1c604280bf0062)) (q (w 0x2e42468f1b0601 0x3437981ed005a 0x24dc67884031446 0x17fc387804700e2) (w 0x2fc018836b0032 0xb6042803f00e6 0x340aa84b914d1 0xb4023c36b054a))) (q (q (w 0x1cc05f8031010a 0x151c048402d807e 0xfc00c803106d6 0x61c0234019805a) (w 0x1cc06480190062 0xfdc24b4019807e 0xb44958018808f 0x36844bf4019807e)) (q (w 0x2484471802d8e8a 0xe24032403f8032 0x7740098acd1172 0x14c400e823d1432) (w 0x9c4493888b10e6 0x205c0198eac8027 0x14c009892f0cb6 0x1fbc5798c2f0a0e)))))) (q (q (q (q (q (w 0x213439a89850ebe 0x20c45b8807132e 0x24844948271124e 0x7436e8019173e) (w 0x10fc252401391c6 0x6449085571246 0x2e7c01f8012803b 0x24440188929124a)) (q (w 0xc4c04e40138032 0x238c00981870026 0x5bc511864c8027 0x34c58d8bb309be) (w 0x20143f780191242 0x447f8271100e 0x24845cf87450a62 0xce00980191252))) (q (q (w 0x19a01fc175121d 0x2cec12585db114a 0x2492032c01901a6 0x15f41be40338066) (w 0x14c40f684310a52 0x1d1443c808b0ee2 0x27f40098921004a 0x24a400c8033100e)) (q (w 0x61c2864013924a 0x4e00980190626 0x248c20282050261 0x2c8c3e28c231172) (w 0x1992012c5310a76 0x22940324033834a 0x1c601880678032 0x57c4964073885e)))) (q (q (q (w 0x20a40188019124e 0x1ce49480731472 0x1104296894f1131 0x4c03980310a8e) (w 0x277a042c31300e7 0x72048c6c502a2 0x238c490889f012e 0x24440f801d8032)) (q (w 0x1cc009801902a2 0x2112048c42f010a 0x21400c82bf030e 0x1ce00980730122) (w 0x238c6e588c91199 0x1314042c0191222 0x4c49488e31242 0x1fb43af80730032))) (q (q (w 0x2462178a39100e 0x6448880f711c5 0x1204302883c812f 0x201c3af8096813b) (w 0x29546c38696812f 0x2744da40bf841e 0x24ba04ec89f0ee2 0x3d642980c9823e)) (q (w 0x24410783ed1f25 0x24600980730062 0x7042ed80291675 0x249a07bc0190872) (w 0x644948921013a 0x28e450f87ed0122 0xc4138807380e6 0x27613880308123))))) (q (q (q (q (w 0x23344918e7b0191 0x24b44888431017e 0x227c3b881f88193 0x4c06481179d42) (w 0x1fbc4908073085e 0x28e450f8851100e 0x640488735145a 0x4be09889228193)) (q (w 0x4ee2188131817e 0x32409d816d113d 0x10bc0098a39143e 0x6449089110122) (w 0x134c07240c99252 0x4c4908dcb010a 0x24406488070ebe 0x3d449140858032))) (q (q (w 0x244426980bf119a 0x1fbc0398013022e 0x287c4288807100a 0x1cd45168a0d1472) (w 0x248404280910192 0x134c09840738032 0x2484039816d113e 0x28e450f80131222)) (q (w 0x21400c80910192 0x132c5c440139252 0x1ce62a827d10ae 0x238c6e580031245) (w 0xe00c80011222 0x351a042c8a11e05 0xe240f381eb1cce 0x2442188a588123)))) (q (q (q (w 0xe3205fc1ef17c2 0x7ac1e08b751e02 0x379c55481910712 0x7bc05f8201159e) (w 0x4a05fc00111fe 0x1f9c47f4013803e 0x3d621780c98002 0xfcc02280ad0435)) (q (w 0x96c12e889f001a 0xe14492812d114a 0x248c189826d0e0a 0x6449080f503b6) (w 0x10bc00088ff0026 0x16943928b12808b 0x248426985cd113e 0x151c00c8a390fda))) (q (q (w 0x2e3c39340ad885e 0x294444f81fd09aa 0x4c05688cd02e2 0x1e144908911008a) (w 0x116217801908d6 0x1a7a056c63f0ab9 0x1284775850b0106 0x265c4c58a4d0b36)) (q (w 0x2b1c56683131012 0x5c42ab89f71a1e 0x12f44fe813d02fe 0xf6442181db0e6a) (w 0x24944908911100e 0x3d445c80191b96 0x168c05640f5808a 0x13ac0a68df10e4e))))))) (q (q (q (q (q (q (w 0x2b62a380130032 0x13d2022c0970089 0x10bc2208045015a 0x72022c8e301ea) (w 0x1f444f84a90e0a 0x6449289210026 0x56a00ec42f008a 0x27f40ee80fb00b2)) (q (w 0x8b416787a70ebe 0x22e42ff857b1b5e 0x372c00e892f0d4e 0x449088ff124a) (w 0x27448880130c6a 0x7600c842f008a 0x27418986010005 0x43a001c045003a))) (q (q (w 0x132458f886300f2 0x291200ec63518c6 0x9d41fb80751ef2 0x149444f8219001a) (w 0x2a2428f83830456 0x218c5bf849b09aa 0x2e246f88f351736 0x94c2a38c231dca)) (q (w 0xc400e86351082 0x6449080130006 0x2a203ac42f008a 0x1d44e7814d0a8e) (w 0x4c022842f0006 0xe2001c01f11c6 0x243458688b50a76 0x60098001120a)))) (q (q (q (w 0x4009805b03c1 0x54c05b83f103fa 0x102000c0130006 0xdec23e8b7301a6) (w 0x204455589248073 0xa6451040458032 0x1e00384af0186 0xc4009839d0dae)) (q (w 0xe402240758006 0xc4348807500e2 0x32000c0030002 0x33dc01cc03314aa) (w 0xc6c2d540458416 0x27c41998c2f0b22 0x20c4668b9d16ca 0x27f448889211172))) (q (q (w 0x6451c8ae7100e 0x3c50889cd02de 0x116022892d0112 0x24443b880ef1595) (w 0x11ac3d480890032 0x24b40188925008a 0xc407b80030002 0x11604e80018002)) (q (w 0x1c649282b10331 0x160201cc20b0071 0x13dc2e48b3308a2 0x288c019800d1482) (w 0x2be400180390032 0x2a12019c0010062 0x1c42548aa91c86 0x2484496889f1446))))) (q (q (q (q (w 0xc457c87050032 0x249400080330006 0x233421f83e28067 0x2444490837d1246) (w 0x2be404280398032 0x11401980310006 0x2eca038c9250002 0x1fb400685310322)) (q (w 0x12a451c8137150a 0x2484496889f0072 0x2be401980450032 0x1c400180010062) (w 0x47c0cc4001924a 0xc77e85830862 0x2a0a019c0010026 0x19a01cc0030412))) (q (q (w 0x2cb2022c003013a 0xe3459d81ed0afa 0x2c8416740678716 0x264382857b1bf6) (w 0x1ea43b08039008a 0x64490889f08d6 0xce00080310066 0x400184bf0025)) (q (w 0x1c727864c8003 0x6fc73d892f073a 0x644888923119a 0x201c40280010026) (w 0xcc018869110f6 0x24b401882710006 0x6fc2bd84dc800f 0x6448889211246)))) (q (q (q (w 0x1d8457388050002 0x1c2358a39100e 0x242000c01f0066 0x379c0324007840a) (w 0x2752019c0030062 0x275c26c852d0dea 0x7b416a808f13c2 0x2a5c27788990456)) (q (w 0x19458d81fb031e 0x34c136809d0032 0x4009808d0062 0xce0018033040e) (w 0x3c7438d8c271025 0x39e402b822b1e36 0x18d462a824503da 0x341c58b3b0322))) (q (q (w 0x6409b80130862 0x4009808d000e 0x1e01980030062 0xe340f6819501ed) (w 0xc409b800715f2 0x1e00180190066 0x97a019c0c90001 0x640328b1b0232)) (q (w 0xc003803101a6 0x53404740338066 0x151c0fd8a890456 0xc4136801300ca) (w 0x27401980010006 0x6421c80668067 0x28e4573857b029e 0xc01980310032)))))) (q (q (q (q (q (w 0x7ac00580ce8073 0x11600c8221080a 0x74220854716fd 0x96431e8c08803b) (w 0x4c31a8e7900fa 0x15e00080390062 0x1f9c02b801d0089 0x4001803115f2)) (q (w 0xe401980070026 0xdf2003c3130003 0x179c0f58a850976 0x9c44f80c50952) (w 0x248449689250112 0xc451c87ed000e 0xf1200ec0190006 0x4c00e80278412))) (q (q (w 0x400180070032 0x6fc07089ae803b 0x24444908923119a 0x1c00e80338032) (w 0xc4138801d8002 0x24940128ac48073 0x644888921125a 0xc00e8001030e)) (q (w 0x2482012c039000e 0xe600c8911025e 0x6404e80270002 0x7400080250626) (w 0x7600f80030026 0x7b4124816f0581 0x248c1838827074a 0x248404e831314da)))) (q (q (q (w 0xc400e80030032 0x1792012c0130002 0x10fc218889f14da 0x9400389230072) (w 0x400c8921124a 0x6600e8003017e 0x23400380010065 0x4c00e80030032)) (q (w 0x265a001c3990003 0x894248849b05be 0x2d4312843707ee 0x249c04189b90dd2) (w 0x21344968929124a 0x28e457388290d22 0x1c34000400788f6 0x256434789648027))) (q (q (w 0x1a3c479401992be 0x961908000803b 0x2013c3270001 0xedc0004031879e) (w 0xe60d580008067 0x2022c1a90001 0x64c0004057834e 0x19e1dc800080cb)) (q (w 0x2038c7070001 0xc14540758776 0x1f613c800080f3 0x2042c3af0001) (w 0xa4c000403d807a 0x23e1da8000811b 0x2048c3ad0001 0x291c000409787a2))))) (q (q (q (q (w 0x2761a780008133 0x2054c0030f35 0x374c00040ad8b82 0x2fe51d8000816f) (w 0x2061cbd30001 0xc63240c59576 0x34e73580008193 0x632077ca910001)) (q (w 0xf6c00040f58006 0x3ee507800081ef 0x2087c3e50001 0x1a14000411784de) (w 0x4be1968000823f 0x2098c45f0001 0xc18e413788d2 0x12e02580008277))) (q (q (w 0x175a09ecb190001 0x121400041418006 0x2ae05580008293 0x20a6c19f0001) (w 0x127400040e781ce 0x54e640800082a3 0x7a2000c3e90001 0xe1c11540038006)) (q (w 0x41c44886a482ab 0x238a082c143020a 0xd2083c08b03ba 0xdc41b6415780e2) (w 0x5760bb814882b7 0x25620afc3b10019 0x2e5c59641638bf2 0x177478c80290a5a)))) (q (q (q (w 0x1a3c48740298012 0x2b9c01b4165920e 0x193c2c541679472 0x1c49180f3125e) (w 0x7c51c892d15ce 0x4c0388167124a 0x5b62058972800f 0x1252003c00700f9)) (q (w 0x38b401f41718366 0x3c613d80f0807f 0x1e1425380f90e89 0x1fbc348881108d6) (w 0x128c07a40f9900e 0x228c0818145096a 0x22c0d981dd0d9e 0x9ec02a8437055e))) (q (q (w 0x25242fc868f15b6 0x1e1448189431282 0x15651c8ae708d6 0x342a78a8b1679) (w 0xa8405440f59186 0x3d42c4868f0cea 0x1b3c2e581450272 0x6040be846b0f0a)) (q (w 0x1d9c2b385388153 0x20442fc801509fe 0x102c3b9827b0d22 0x11ec054808b12e6) (w 0x6040be89c9026e 0x14c444e40a980aa 0x196c3fb858910fe 0x5c444d417592b6)))))))) (q (q (q (q (q (q (q (w 0x1cfc6ef84370936 0x2a4448890f15b6 0x2b9c348881102ea 0x2a64e480551472) (w 0xbbc0b8c82f1749 0xfdc0b841759dae 0x22c00a89730e8e 0x1fdc20c81750d9e)) (q (w 0x242406589610e7e 0x5f40c080a912aa 0x20a409b847b0dba 0x3d200ac0551472) (w 0x4844878139027e 0x4dc4e4801504ce 0x5602a846b0f0a 0x126c32881b3195d))) (q (q (w 0x271c48982ab0bf2 0x1a4440888eb11e6 0x4c00a8a3915ce 0x1e03e8071000e) (w 0x1e200ac5190005 0x205c14f8a370f2e 0x1a3c32d87eb0b1e 0x250402c887900a6)) (q (w 0x11ac3c289311286 0x1fbc348884d1022 0x224c5014055900e 0x324314855080b3) (w 0x17e4150833f0d76 0x24d4449810910fe 0x1a4443d80f9095a 0x162439f8a391052)))) (q (q (q (w 0x1c28640798302 0x249400f801300e2 0x198c330899e800f 0x32b418785370a66) (w 0xd44978ac5135a 0x28e441489270106 0x17c33180c88153 0x2a4656830f0b16)) (q (w 0x20c01a892f113e 0x248c51c8829124e 0x3402054c92d0176 0x238a064c0ab085a) (w 0x4c03880070152 0x4d2054c07d11fe 0x1b3c0458973151a 0x1cfc20c81750936))) (q (q (w 0x24bc44f8ac500be 0x238c49189270106 0x28e4414847b0cee 0x1b7400980bb026e) (w 0x23fc00380710152 0x2ec6e2892500fa 0x13940014007800e 0x20c4d281d70e26)) (q (w 0x11ac3c2892f1242 0x5202fca3915ce 0x2b9c4ad89db0bf2 0x11ac3c289a51472) (w 0x248c02f807c8153 0x4c03888e311fe 0x102003c01f000e 0x10600389250272))))) (q (q (q (q (w 0xec4298830b1005 0x25043a285f90c4a 0x28e44148931128e 0x26c494888b1542) (w 0x2e441fb81c08197 0x24a451c88290bf2 0xc6207ac09b0012 0x2cc21f8879094e)) (q (w 0x204405a80f5126a 0x1a4449488070fde 0x10fc02980148167 0x1e14059893b02c6) (w 0x2b9c40387ef08d6 0x26c00789291472 0x3e00f88e30196 0xec401482f90189))) (q (q (w 0x24b404480158096 0x1040038013001e 0x28c1fd8a6a801f 0x7c28c89a50006) (w 0x24fc3f88e871266 0x2b9c00788e91296 0x1042358a390f0a 0xda2007c07d0026)) (q (w 0x3dc11580c50706 0x24ba020c26d0366 0x104348881110ee 0x106494892300e2) (w 0x6cc0d6805b119d 0x12e46cc404b83fa 0x1841158383009e 0x13e060807104da)))) (q (q (q (w 0x2a3424b40538292 0x14c0064089826a 0x1c4136817906d6 0x2262fc808880a7) (w 0x3c00f80530081 0x1064928013000e 0x1e2029c0551291 0x224c02c8121102e)) (q (w 0x156348884d127a 0x281c57b83fb0151 0x2b9c2fc8055094e 0xb6202ac0531472) (w 0x14c02a893501f2 0x4c49480710606 0x1e9423c40538082 0x8ac266866f00fe))) (q (q (w 0x115400681fb0126 0x4b445181fd0262 0x54038826d1262 0x1fdc298852c80ab) (w 0x1c412e8411127a 0xa00ac055002a 0xe21f85f9090e 0x256c3fb8de513b1)) (q (w 0x269421f85190006 0x11ac3c28055002a 0x28e457388070fde 0x13840a0401580e2) (w 0x21ac151810b00a2 0x51c5c2865104d2 0x23942fc8df91c0e 0x1a4440888eb11ce)))))) (q (q (q (q (q (w 0x28e45738807100a 0x4c0298071002a 0x1e0208007001e 0x1fbc57389a50005) (w 0x201c28c8a390ebe 0x252c49f8e871266 0x10400f800711d2 0x1e0a6807d0026)) (q (w 0x3e13d80bd1471 0x1d7c0ef8ad90ffd 0x744754015900e 0x3b7c2bc8494803b) (w 0x1062778d97035e 0x1464a0868f1291 0x20a403483f700dd 0x6613d80191472))) (q (q (w 0x77c56c83430aa5 0x1d7c0b280190116 0x1c4948051100e 0x9ec494801d04f6) (w 0x93a00cc01300e2 0x64261818305a6 0x4c0078071000e 0x660288942801f)) (q (w 0x1d7c0ef80151161 0xc2c01a4015900e 0x17ac1de803580ea 0x24ba028c00f00e2) (w 0x14c42a48b0d12ee 0x130c2128b47160e 0x23fc02f892280a7 0x32417c805311c6)))) (q (q (q (w 0x3c496805100e2 0x952007c013000e 0x23cc47288e71226 0x3e007807c80a3) (w 0x3a00ec01d11d9 0x31c553405380ce 0x1661de85ea80ab 0x41c09b816d0ee5)) (q (w 0x3c0b788070ebe 0xa029c01300a6 0x248c4938921009a 0x2b9c40387ef029e) (w 0x28640ee81051472 0x222c55088070ebe 0x14c007816f11c6 0x7da007c07d0026))) (q (q (w 0x1360f780d501ae 0x2c2007c01f001d 0x1b3c04585fb0fa6 0x23fc2a9846b0f7a) (w 0x151c4e484e880a7 0x17e003800f00e2 0x14a41828511170d 0x1572037c54713ae)) (q (w 0x1bc3938b89182e 0x17c038806f8a8e 0x17e009800f000e 0x23c09280410239) (w 0x1e6169822b0292 0x45403a834902d1 0x143c27e8da50456 0x1e600380790a52))))) (q (q (q (q (w 0x27c03c85770881 0x2ca402a80ff0086 0x4c2a389c91712 0x130c03180bb0156) (w 0x10e02f800f000e 0x1fcc34580290869 0x29d426a85110dee 0x151c3c587270882)) (q (w 0x4c02f80710086 0x3e03e800f000e 0x248c46680e1125d 0x53400740299242) (w 0x10e02c807c801f 0xe5c02081290239 0x3bc592824105ae 0x524003855906de))) (q (q (w 0xd4047800f0272 0xd603e80710086 0x90408e834b0455 0x38a41b780ef0082) (w 0x6400e8ad90116 0xf4046808f0292 0x4c09c800704f6 0x1f401a8071119a)) (q (w 0x16403a4019801e 0x1ac2248b26803b 0x54c04e80c102aa 0x4e4003801d004a) (w 0x1c400c800f00fa 0x2e1c40584408033 0x1c403e81591392 0x6400ec013000e)))) (q (q (q (w 0xb5c0c14019803e 0x54c003836f00e2 0xd60078139011a 0x1c40c182d506dd) (w 0x109434a803b018a 0x3c009803507fa 0x57201ac0070986 0x3c1368139007a)) (q (w 0x34540a9875a8083 0x151c4e4804f1652 0x10402584c30272 0xd4007807d000e) (w 0x1f200cc019006b 0x64009807102ce 0x269428c80028083 0x249c4908923087e))) (q (q (w 0x2b9c40387ef0ebe 0x4c001c8e31472 0x10403e804d0032 0x2e044854019800e) (w 0x12e03380188083 0xe4022815f001d 0x126c378404f8032 0xe7c171800d16aa)) (q (w 0xdc402040558272 0x6402a811901de 0x3c348884d00e2 0x13c01b804b125a) (w 0xde51c8ae700e2 0x1f401b830b02ad 0x22c0c18002806f 0x201c3af807103ba))))))) (q (q (q (q (q (q (w 0x5bc00988e300fa 0x1c01b804d0032 0x1ba00ec01d0007 0xc038801d0026) (w 0xd400ec07d000e 0x104408c80ac806b 0xdbc257825d0882 0xd4019807100fa)) (q (w 0x1c00c8003003a 0x3dcc001c14d001e 0x3e03e80078bfe 0x143200cc4270291) (w 0x1004491401d8026 0x4c019c921125e 0x3c13d892900e2 0x1d40388042801f))) (q (q (w 0xd6047800f801e 0x2d4201bc1731245 0x85c79d40418a42 0x10e47f835d161a) (w 0x238c53e839100a5 0xd1428680430d46 0x11ac3de830b0662 0xc61c83ab045a)) (q (w 0x1d1449240438bfe 0xd7458689210a92 0x14a429888ff1252 0x1ef418580430236) (w 0xc61c822d08d6 0x4c00780710bfe 0x2712021c007006a 0xe6c1988a2105ee)))) (q (q (q (w 0x1c02182270486 0x7c01a800f0006 0xb5c034400f80fa 0x17fc00984091b06) (w 0xbe45d540358006 0xd542df80868087 0xf7c689839316b6 0x472025c12909ae)) (q (w 0x248421f89d909be 0x12c49789251246 0x10c115808d0252 0x4c01e803500e2) (w 0x3c02d83d3010a 0x17fc00184270292 0x233401b80288097 0x4c025803791c6))) (q (q (w 0x62025c03500e2 0x1c4021822b004e 0xf400780030096 0x47c2e240198bfe) (w 0xc225892d077a 0x3c03880750026 0x130c14840438032 0x12e00185e91f1e)) (q (w 0x14a406687d111b9 0x78c005811300c2 0x112c19885210456 0x624492404d8006) (w 0x24bc44f89231242 0xf7c0ea404f81a2 0x9c00688e3009e 0x2441858071009a))))) (q (q (q (q (w 0x64009804b084e 0x3c2ff80430006 0x17fc038804b006e 0x3e03e800f0026) (w 0x109c006401980ce 0x3c00180450072 0x3ec01440398bfe 0x5bc0018043884e)) (q (w 0x1c01c85ff001e 0x33541cf400780e2 0x17a400780190006 0x1e2ff8003000e) (w 0x1c01c80710085 0x3c0b780030bfe 0x1e001827100fa 0x14bc377811506a9))) (q (q (w 0x8ac30c80270a5a 0x21401e85ff0846 0x472007c003000e 0x1be437f83530a46) (w 0x8ac013800f0c2a 0xc00385ff0846 0x380c296400f807a 0x148c3a440198c32)) (q (w 0x47427780190c2a 0x9c038800f0696 0xc2ff84230456 0x22ea007c007007a) (w 0xfc2e587ff19c2 0x3c4367875f0fde 0x6613d8051100e 0x1c038803989a6)))) (q (q (q (w 0x9ec00a8050807f 0xd4c071803f002b 0x108c11580710df6 0x1c009803d0bfe) (w 0x6201fc08b0006 0x5200cc54f160a 0x6401f85a70072 0x3c641fb808b019a)) (q (w 0xd4007861b0c42 0x524038808d0026 0xc00385ff0846 0xb4c06c400f807a) (w 0x3e0018007001e 0x3c00980331251 0xa007c27b00e2 0x3a00ac5ff084e))) (q (q (w 0x3e0338015003e 0x5600983c70005 0x8ac04b804100e9 0xc003840900ba) (w 0x262c4924019801e 0x329c54a85310067 0xc00380711256 0xca00cc0130032)) (q (w 0x1c038892b152a 0xd4437d85310006 0x9c03a80310692 0x3c00380150032) (w 0x47c05b40158026 0x11cc0a8821e8033 0x151c04081c7039e 0x1c294854f18b2)))))) (q (q (q (q (q (w 0x1d42908113012e 0xaec00c822b012e 0x6600780030bfe 0x4c019c071006d) (w 0xc2200cc019002a 0x185465a82db08e2 0x316403b80ad039e 0x1bec37c863b001a)) (q (w 0xd1c1a08003000e 0xc403a8027068a 0x3c00c8229044e 0x5600980150066) (w 0xc0098cd5078d 0x3ec01b4019802a 0x54009801900e2 0x28840008da2802b))) (q (q (w 0x7c00a4019849a 0x1f4001800f0032 0x8ac01d8258801f 0xc038807d022e) (w 0xd1c1a08e6e802b 0x2a542e887da8033 0x23f401589231b8a 0x6403a816f01f6)) (q (w 0x340424581fd0a62 0x93400a8229099e 0x17fc00980c305a2 0x1c4007807d0c6a) (w 0xc1388003000e 0x183c47f4003829a 0x20a4003c927125a 0x3e49480031472)))) (q (q (q (w 0x28409f82e11171 0x221c31483f70886 0x249c47f823708ea 0x20a4388800f11c6) (w 0x3e49480031472 0x1ab418787f90579 0x5141778ac30eaa 0x18a414380a1020a)) (q (w 0x8dc3478a570c4e 0x249c49784750106 0x2bcc47f8a391052 0x24a44718735158e) (w 0xd72007c003001e 0x88a00ac30f06ea 0x9fc2fc8753195a 0x1e7c0828145050e))) (q (q (w 0x2a8451c88290d9e 0x222c5028237002a 0xa1c3aa8f0a8033 0x1e7c082814504c2) (w 0x222c55086cf1452 0x28e441482370c16 0x2c0468884e6804f 0x1074318882f1066)) (q (w 0x25dc37381e50a02 0x21b4117835906b6 0xae0a286b70d22 0x2b0c1bc82610dcd) (w 0xac00a82cd059e 0x221c2638046802b 0x22c04a8dcb113e 0x249c49682370032))))) (q (q (q (q (w 0x3baa00cc8e30006 0xcdc396871d08c6 0x295a015c10d0276 0x5c01582390036) (w 0x201c3af86cf03ba 0x222c55086a110f6 0x21b451c8829014a 0x17e4013402b8d22)) (q (w 0x98413f8022804f 0x29e2011ca290f3e 0x6c20b82610eaa 0x6e52b82b7059a) (w 0xb2a018c4c70111 0x227a019ca39143e 0x2540458dcb0062 0x20a433b80270063))) (q (q (w 0x6436e88e31472 0x1c40018927001e 0x2482007c01f11fe 0x4c4914019814e) (w 0x24940398922804f 0x25fc3e784a7087e 0x191c2a7852d07ee 0x201c3f789291172)) (q (w 0x24bc0018691109a 0x3c03886cf027e 0xd60018dcb1242 0x4ac0918429016d) (w 0x233410881cb039a 0x30341de8583036e 0x24a445c86470bd6 0x2134497816f125a)))) (q (q (q (w 0x1b3c09f869110f6 0xc403875f03ba 0x1c401a80191242 0x104c75e40358006) (w 0x25243e78483134a 0x1fbc300801313b6 0x1b3c0a281430006 0x5201cc8070ebe)) (q (w 0x21b43de892d0d6e 0x50c23587a90d22 0x19dc3008039028a 0x1b3c00181dd0842) (w 0xe62ff88070ebe 0x24f41d980151275 0x7740a181450072 0x201c3af86010d9e))) (q (q (w 0x21b423587bd0f52 0x17fc21086770d22 0x3c01a80190006 0x56471800300e2) (w 0x360c645826b0e15 0x5400185ff0033 0xb2007c8ff001e 0x24a44908925094e)) (q (w 0x85c0b540158006 0x52c1b688b90042 0x2624641853106e2 0x24b41ec86b701ca) (w 0x24a449789211b96 0x86348886d124e 0x134c4668af5004d 0x1e62013c003014e))))))))) (q (q (q (q (q (q (w 0x191c44f884d0956 0x1c44978547004e 0x9e49080150006 0x34c03a836312e9) (w 0x8540e6807b0852 0xef42c181b7119a 0x1c449785eb181a 0x394348816f10f6)) (q (w 0x24846e5892d1086 0x9c00a85ff0006 0x1c4010402d801e 0xc0078027005a) (w 0xac52e4015802a 0x238c00a89288043 0x5bc0b087a6802b 0xab46de8075059a))) (q (q (w 0xd8c12c82e305fa 0x39e41158b951e3a 0x18d46d78937045a 0x5400785ff00e2) (w 0x76c15e40278006 0x141c4830b0fea 0x8b411c836d06de 0x2a8408180170036)) (q (w 0x222c1f588430f52 0x372c493808308d6 0x1633b86dd1242 0x1c9c296849b032d) (w 0x2484001825d0a8e 0xc0138071000a 0x31a2002c015001e 0x248c562843f0b12)))) (q (q (q (w 0x24940538013125e 0xffa00bc00300e2 0x1fbc3e788b90826 0x10fc4ff818107be) (w 0xdc1ec88071086 0x29c03886011246 0x5400b80130006 0x1c449740159242)) (q (w 0x1adc0418020802f 0x372c493892d002e 0x54001800f06ae 0x2492002c8e3000a) (w 0x561b5892b01fa 0x4c1858f631245 0x201c3af81dd04e6 0x2c7200bc88b1542))) (q (q (w 0xb1c16288871326 0x10dc34780170116 0x5407989270106 0x21341b580031252) (w 0x24bc39a8af30d22 0xa7435e8230802b 0x6c185812f00da 0x774081818104e6)) (q (w 0x201c3af86dd0d9e 0x249c497846b0f52 0x248c47e89270062 0xc00a86770026) (w 0x14445887306d6 0x1200ac071001e 0x5a00dc0150536 0x1c40768e5d058e))))) (q (q (q (q (w 0x249c4948083052a 0x2bcc4458873125a 0x5400d80030e6a 0x8b40ad4017801e) (w 0x249c49482950e82 0x5c6498531125a 0x1400d888b10e6 0x24ba00bc015001e)) (q (w 0x14c4311892d03e2 0x17fc0388ca71916 0x1400a869110da 0x2bc099891c8037) (w 0x9cc00680250122 0x77461f854902de 0xfcc2398477171a 0x2c944258a350116))) (q (q (w 0x1c436b84c30306 0xc08780130b8e 0x6c403875f002e 0x238c0078005002a) (w 0x1c400e4005803e 0x560738928801f 0x3c00180010729 0x60078005161e)) (q (w 0x1400bcb710019 0x1242d5401b801e 0x36c20f85070022 0x12d429c85c301ba) (w 0x12046d58a610e86 0xcc3b589fd0f52 0x3a84403846b0d22 0x4040f6808b0172)))) (q (q (q (w 0x400780031252 0x1458780050036 0x171c0074001801e 0x4007c09900ae) (w 0x4440874001800a 0xdac0018b71001a 0x17fc1ca80068023 0x6e2e38098800f)) (q (w 0x400ec13d0009 0x2400a81ec8003 0x1400780050002 0xbc2104001803e) (w 0x42ff85db0006 0x262c147400f8026 0x1a5453a86230a62 0x13bc038825d152a))) (q (q (w 0x3ac588870309ee 0x7b406780e90862 0xc007800b017e 0x22e2007c001000a) (w 0x10c454a892d13e2 0x8640389fd1556 0x137c490886b1245 0x2a544c585310a52)) (q (w 0x1403880211552 0x3e492800f0026 0x2600480df0381 0x3c010c0050026) (w 0x140098009003a 0x1405c81ec8013 0x329420e8022801f 0x20c23a892f158a)))))) (q (q (q (q (q (w 0x21cc49288ff124e 0xe5436e888b1542 0x8e0f6808b0bfe 0x118429982e51119) (w 0x7fc54c8a29194a 0x11d44978ac5113e 0x24b449189270106 0x2a84439892511fe)) (q (w 0x8c39a8af31116 0x4c0f681e70116 0xc1ca8071001e 0x40048677000a) (w 0xad403a40018bfe 0x10f4349400f8602 0x2c3c000402380b6 0x2c3c00e8009000a))) (q (q (w 0x248a000c0050012 0x201449289211752 0x5bc02b8065100e 0x2004c0050002) (w 0x144f680050132 0x7b2000c01f0012 0x83c6464009819e 0x143b1800c803b)) (q (w 0x385c5c4401f8002 0x962a3855d0e92 0x213449481271059 0x401286230d22) (w 0x36bc3c58e52804b 0x42a3802504a2 0x1c400f80030bfe 0x2484323892e804b)))) (q (q (q (w 0x24bc5db892c804f 0xf7430d89268057 0x248c015858d0c46 0x2484466892f0ee2) (w 0x21b401382510026 0x945868691109a 0x1c400185ff003e 0x10341948014803f)) (q (w 0x4002801f0412 0x2fc1078008802b 0x400280150016 0x26002813d0006) (w 0x1a4a00ac005002e 0x2cf43208023001e 0x13bc08d84b7171a 0x151c22089c9115e))) (q (q (w 0x19a4514400b8016 0x1c49386231252 0x2c586802b11fe 0x222c436887300e2) (w 0x640f6808b0d22 0x2400e85ff0006 0x1e00a80050002 0x3dcc564835f1f1d)) (q (w 0x22bc08780ef096e 0xc0088b71001a 0x14000801d0bfe 0x8400480070026) (w 0x600080050e9a 0x15c0b780710051 0xe002800100ca 0x1400080570035))))) (w 0x7d0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h111 h117 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,Z792,(R u107 Z1777 107),Z2594⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,(R u53 Z1032 53),(R Z1981 u55 55),(R Z2883 u55 55)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,(R Z1229 u96 96),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨Z633,Z1423,(R Z2324 u111 111),Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z829 u96 96),(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z317,Z3906,Z317,Z317⟩,(R u18 Z1081 18),Z2016,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z472,(R (R Z4067 u32 32) u96 96),Z472,Z472⟩,Z1262,Z2166,(R Z3201 u61 61)⟩,⟨Z657,Z1464,Z2357,Z3538⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3809,(R Z189 u66 66),(R Z189 u66 66)⟩,Z948,Z1867,Z2691⟩,⟨⟨Z342,Z3936,Z342,Z342⟩,Z1129,Z2044,Z2978⟩,⟨⟨Z520,Z4127,Z520,Z520⟩,(R u82 Z1316 82),(R u107 Z2252 107),(R u63 Z3269 63)⟩,⟨Z704,Z1507,Z2378,Z3585⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R u53 Z2761 53)⟩,⟨⟨Z382,Z3965,Z382,Z382⟩,(R (R Z1181 u95 95) u119 119),Z2070,Z3086⟩,⟨⟨Z611,Z4164,Z611,Z611⟩,(R Z1367 u59 59),Z2276,Z3339⟩,⟨Z750,(R u63 Z1566 63),Z2459,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,(R u107 Z1789 107),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R Z299 u66 66),Z3882,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u53 Z1043 53),Z1985,Z2901⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1234 u96 96),(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z639,Z1430,Z2332,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R u98 Z1836 98),Z2654⟩,⟨⟨Z323,Z3914,Z323,Z323⟩,(R u18 Z1094 18),Z2020,Z2946⟩,⟨⟨Z491,(R (R Z4075 u32 32) u96 96),Z491,Z491⟩,Z1271,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),(R u125 Z3211 125)⟩,⟨Z663,(R Z1473 u61 61),Z2362,Z3543⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,Z960,Z1882,(R Z2697 u114 114)⟩,⟨⟨Z346,Z3944,Z346,Z346⟩,(R Z1151 u55 55),Z2051,Z2992⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,(R u82 Z1325 82),(R u107 Z2256 107),Z3318⟩,⟨Z719,Z1519,(R u63 Z2390 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),(R Z2779 u50 50)⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,Z1189,(R (R Z2088 u33 33) u43 43),(R Z3094 u59 59)⟩,⟨(R Z615 u75 75),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2294,Z3392⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1572 63),Z2476,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,Z814,(R Z1795 u97 97),Z2623⟩,⟨⟨Z306,Z3886,Z306,Z306⟩,Z1057,(R (R Z2005 u111 111) u119 119),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z437 65),(R (R Z4050 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,(R u98 Z2151 98),Z3177⟩,⟨Z646,(R Z1442 u96 96),Z2342,Z3496⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,Z924,(R u98 Z1840 98),(R Z2670 u50 50)⟩,⟨⟨Z331,Z3918,Z331,Z331⟩,(R u82 Z1108 82),Z2027,Z2958⟩,⟨⟨(R Z507 u66 66),Z4104,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1285 u81 81),Z2223,(R Z3229 u128 128)⟩,⟨Z669,(R u125 Z1483 125),Z2368,Z3559⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3829,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z964 u81 81),(R (R Z1901 u97 97) u117 117),(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨Z352,Z3951,Z352,Z352⟩,Z1156,Z2055,Z3004⟩,⟨⟨Z591,Z4139,Z591,Z591⟩,(R u82 Z1332 82),Z2261,Z3323⟩,⟨Z723,Z1534,(R u63 Z2402 63),Z3620⟩⟩,⟨⟨⟨Z276,Z3860,Z276,Z276⟩,(R u82 Z1009 82),(R u98 Z1944 98),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z398,Z3979,Z398,Z398⟩,(R Z1204 u32 32),Z2097,Z3112⟩,⟨Z621,Z1394,(R Z2302 u61 61),Z3424⟩,⟨Z778,(R u98 Z1736 98),(R (R Z2485 u111 111) u128 128),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z824 u96 96),(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z310,Z3900,Z310,Z310⟩,(R (R Z1074 u81 81) u117 117),(R (R Z2010 u111 111) u119 119),Z2912⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1251,(R u98 Z2158 98),Z3197⟩,⟨Z651,Z1447,Z2351,Z3521⟩⟩,⟨⟨⟨Z184,Z3803,Z184,Z184⟩,Z936,Z1854,Z2680⟩,⟨⟨Z335,(R (R Z3925 u32 32) u96 96),Z335,Z335⟩,(R u82 Z1115 82),Z2040,Z2969⟩,⟨⟨Z513,Z4111,Z513,Z513⟩,(R u18 Z1297 18),Z2241,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z690,(R u125 Z1493 125),Z2374,Z3575⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3835,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),(R u34 Z1906 34),Z2753⟩,⟨⟨Z374,Z3958,Z374,Z374⟩,(R Z1176 u95 95),Z2059,(R Z3016 u114 114)⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,Z1349,Z2267,Z3331⟩,⟨Z745,Z1546,Z2450,Z3637⟩⟩,⟨⟨⟨Z283,Z3868,Z283,Z283⟩,Z1021,Z1955,Z2872⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,Z1215,(R u107 Z2106 107),(R (R Z3119 u123 123) u128 128)⟩,⟨Z628,Z1403,(R u125 Z2319 125),Z3458⟩,⟨Z784,Z1752,(R u53 Z2499 53),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,Z795,Z1778,Z2598⟩,⟨⟨(R Z294 u66 66),Z3877,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1037,(R Z1982 u55 55),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1230 u96 96),(R u34 Z2122 34),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z634,Z1424,Z2329,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),Z2647⟩,⟨⟨Z318,Z3908,Z318,Z318⟩,(R u18 Z1083 18),Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z486,(R (R Z4069 u32 32) u96 96),Z486,Z486⟩,Z1264,(R u107 Z2198 107),(R u125 Z3208 125)⟩,⟨Z658,(R Z1469 u61 61),Z2358,Z3539⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3810,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R u53 Z1868 53),Z2692⟩,⟨⟨Z343,Z3939,Z343,Z343⟩,Z1130,Z2045,(R Z2989 u50 50)⟩,⟨⟨Z524,Z4129,Z524,Z524⟩,(R u82 Z1319 82),(R u107 Z2253 107),(R u63 Z3270 63)⟩,⟨Z715,Z1508,Z2379,Z3589⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3845,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R u53 Z2762 53)⟩,⟨⟨Z384,(R (R Z3966 u32 32) u96 96),Z384,Z384⟩,Z1182,Z2074,Z3087⟩,⟨⟨(R Z612 u75 75),Z4165,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1369,Z2281,Z3341⟩,⟨Z752,(R u63 Z1568 63),Z2460,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,(R u107 Z1790 107),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,(R Z1044 u17 17),Z1988,Z2904⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,(R u34 Z2134 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z640,Z1436,Z2333,Z3491⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3791,(R Z139 u75 75),(R Z139 u75 75)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1837 98),Z2655⟩,⟨⟨Z328,Z3915,Z328,Z328⟩,Z1100,Z2021,Z2948⟩,⟨⟨Z497,(R (R Z4076 u32 32) u96 96),Z497,Z497⟩,Z1273,(R (R u107 (R Z2220 u75 75) 107) u123 123),(R u125 Z3212 125)⟩,⟨Z664,Z1479,Z2363,Z3546⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3823,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,Z1887,(R Z2699 u114 114)⟩,⟨⟨Z347,Z3945,Z347,Z347⟩,(R Z1153 u55 55),Z2052,Z2994⟩,⟨⟨Z575,Z4135,Z575,Z575⟩,(R u82 Z1328 82),(R u107 Z2257 107),Z3319⟩,⟨Z720,Z1520,(R u63 Z2392 63),Z3596⟩⟩,⟨⟨⟨Z244,Z3854,Z244,Z244⟩,(R u82 Z1000 82),(R u98 Z1938 98),Z2793⟩,⟨⟨Z388,Z3975,Z388,Z388⟩,Z1192,(R u107 Z2091 107),(R Z3095 u59 59)⟩,⟨(R Z616 u75 75),(R (R Z1391 u75 75) u123 123),(R Z2297 u61 61),Z3397⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R u63 Z1573 63),Z2479,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,Z816,(R u34 Z1800 34),Z2624⟩,⟨⟨Z307,Z3895,Z307,Z307⟩,Z1063,(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1245,(R u98 Z2152 98),Z3194⟩,⟨Z647,(R Z1443 u96 96),Z2343,Z3500⟩⟩,⟨⟨⟨Z172,Z3799,Z172,Z172⟩,Z926,(R u98 Z1841 98),(R Z2673 u50 50)⟩,⟨⟨Z332,Z3919,Z332,Z332⟩,(R u82 Z1109 82),Z2028,(R Z2962 u123 123)⟩,⟨⟨(R Z509 u66 66),Z4105,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1286 u81 81),Z2235,(R u63 Z3235 63)⟩,⟨Z670,Z1490,Z2369,Z3560⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z966 u81 81),(R (R Z1903 u97 97) u117 117),(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨Z353,Z3952,Z353,Z353⟩,Z1158,Z2056,Z3007⟩,⟨⟨Z603,Z4140,Z603,Z603⟩,(R u82 Z1334 82),Z2262,Z3325⟩,⟨Z724,Z1535,Z2435,Z3632⟩⟩,⟨⟨⟨Z277,Z3861,Z277,Z277⟩,(R u82 Z1010 82),(R u98 Z1948 98),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z399,Z3980,Z399,Z399⟩,Z1211,Z2100,Z3113⟩,⟨Z622,Z1397,Z2307,Z3439⟩,⟨Z779,(R u98 Z1739 98),(R (R Z2486 u111 111) u128 128),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3764,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z826 u96 96),(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z314,Z3901,Z314,Z314⟩,(R (R Z1075 u81 81) u117 117),Z2011,Z2922⟩,⟨⟨(R u65 Z452 65),Z4061,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1254,(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨Z652,Z1452,Z2354,Z3524⟩⟩,⟨⟨⟨Z185,Z3805,Z185,Z185⟩,Z937,(R u53 Z1855 53),Z2681⟩,⟨⟨Z336,Z3928,Z336,Z336⟩,(R u82 Z1119 82),Z2041,Z2971⟩,⟨⟨Z515,Z4112,Z515,Z515⟩,(R u18 Z1299 18),Z2242,(R u63 Z3265 63)⟩,⟨Z691,(R Z1494 u95 95),Z2375,Z3577⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3837,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z972 18),(R u34 Z1910 34),(R u53 Z2755 53)⟩,⟨⟨Z377,Z3959,Z377,Z377⟩,(R (R Z1177 u95 95) u119 119),Z2060,(R Z3017 u114 114)⟩,⟨⟨Z607,Z4157,Z607,Z607⟩,Z1355,Z2268,Z3333⟩,⟨Z747,(R Z1548 u96 96),Z2453,Z3639⟩⟩,⟨⟨⟨Z287,Z3873,Z287,Z287⟩,Z1023,Z1958,Z2878⟩,⟨⟨Z403,Z4033,Z403,Z403⟩,Z1218,Z2109,(R (R Z3120 u123 123) u128 128)⟩,⟨Z630,Z1404,Z2320,Z3460⟩,⟨Z786,Z1765,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3739,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z804,(R u107 Z1780 107),Z2604⟩,⟨⟨(R Z295 u66 66),Z3880,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u53 Z1038 53),(R Z1983 u55 55),Z2897⟩,⟨⟨(R u1 Z420 1),Z4041,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1232 u96 96),(R u34 Z2125 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z637,Z1428,Z2330,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z906 82),(R u98 Z1828 98),Z2652⟩,⟨⟨Z319,Z3909,Z319,Z319⟩,(R u18 Z1087 18),Z2018,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z488,(R (R Z4070 u32 32) u96 96),Z488,Z488⟩,Z1265,(R (R (R u107 Z2217 107) u111 111) u123 123),(R u125 Z3209 125)⟩,⟨Z659,(R Z1470 u61 61),Z2359,Z3540⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3813,(R Z191 u66 66),(R Z191 u66 66)⟩,Z952,(R Z1874 u33 33),Z2693⟩,⟨⟨Z344,Z3940,Z344,Z344⟩,Z1132,Z2046,(R Z2990 u50 50)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R u82 Z1322 82),(R u107 Z2254 107),(R u63 Z3272 63)⟩,⟨Z716,Z1509,Z2380,Z3591⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z997 82),(R u98 Z1932 98),Z2767⟩,⟨⟨Z385,Z3969,Z385,Z385⟩,Z1185,Z2083,(R Z3092 u59 59)⟩,⟨⟨(R Z613 u75 75),Z4167,(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R Z1388 u75 75) u95 95),Z2283,Z3382⟩,⟨(R (R Z771 u75 75) u95 95),(R u63 Z1569 63),Z2472,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3749,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z810,Z1791,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z302,Z3884,Z302,Z302⟩,Z1051,Z1991,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,(R u98 Z2145 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z643,Z1440,Z2339,Z3493⟩⟩,⟨⟨⟨Z146,Z3792,Z146,Z146⟩,Z917,(R u98 Z1838 98),Z2656⟩,⟨⟨Z329,Z3916,Z329,Z329⟩,(R u82 Z1103 82),Z2025,(R u125 Z2956 125)⟩,⟨⟨Z498,(R (R Z4077 u32 32) u96 96),Z498,Z498⟩,Z1274,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3220⟩,⟨Z667,(R u125 Z1480 125),Z2364,Z3547⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,Z1893,(R u53 Z2706 53)⟩,⟨⟨Z348,(R (R Z3946 u32 32) u96 96),Z348,Z348⟩,(R Z1154 u55 55),Z2053,Z2995⟩,⟨⟨Z588,Z4137,Z588,Z588⟩,(R u82 Z1329 82),(R u107 Z2258 107),Z3320⟩,⟨Z721,(R Z1526 u32 32),(R u63 Z2396 63),Z3598⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,(R u82 Z1007 82),(R u98 Z1942 98),Z2794⟩,⟨⟨Z391,Z3977,Z391,Z391⟩,Z1201,(R u107 Z2093 107),(R Z3096 u59 59)⟩,⟨Z617,(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2299 u61 61),Z3399⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2482 u111 111) u128 128),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,Z818,(R u34 Z1801 34),Z2630⟩,⟨⟨Z308,Z3896,Z308,Z308⟩,(R (R Z1071 u81 81) u117 117),(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4055,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u98 Z2154 98),Z3195⟩,⟨Z648,(R Z1445 u96 96),Z2345,Z3506⟩⟩,⟨⟨⟨Z174,Z3800,Z174,Z174⟩,Z934,Z1850,Z2678⟩,⟨⟨Z333,Z3923,Z333,Z333⟩,(R u82 Z1113 82),Z2031,Z2965⟩,⟨⟨(R Z510 u66 66),Z4108,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2236,(R u63 Z3236 63)⟩,⟨Z671,(R u125 Z1491 125),Z2370,Z3572⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z967 u81 81),(R (R Z1904 u97 97) u117 117),(R (R (R u53 Z2724 53) u55 55) u61 61)⟩,⟨⟨Z357,Z3955,Z357,Z357⟩,Z1161,Z2057,(R Z3012 u114 114)⟩,⟨⟨Z604,Z4154,Z604,Z604⟩,Z1337,Z2265,Z3327⟩,⟨Z729,Z1536,Z2446,Z3633⟩⟩,⟨⟨⟨Z281,Z3864,Z281,Z281⟩,(R u82 Z1011 82),(R u98 Z1949 98),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z400,(R (R Z4019 u32 32) u96 96),Z400,Z400⟩,Z1212,(R u107 Z2102 107),Z3117⟩,⟨Z624,Z1398,(R u125 Z2308 125),Z3441⟩,⟨Z781,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2487 u128 128),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z827 u96 96),(R u34 Z1813 34),(R Z2644 u123 123)⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,Z1076,Z2013,Z2932⟩,⟨⟨(R Z455 u75 75),Z4062,(R Z455 u75 75),(R Z455 u75 75)⟩,(R Z1256 u17 17),(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨Z653,Z1453,Z2355,Z3531⟩⟩,⟨⟨⟨Z186,Z3806,Z186,Z186⟩,(R Z940 u17 17),(R u53 Z1860 53),Z2682⟩,⟨⟨Z340,Z3930,Z340,Z340⟩,(R u82 Z1120 82),Z2042,Z2972⟩,⟨⟨Z517,Z4113,Z517,Z517⟩,(R u18 Z1303 18),(R Z2247 u43 43),(R u63 Z3266 63)⟩,⟨Z695,Z1500,Z2376,Z3579⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3839,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z974 18),(R u34 Z1911 34),(R u53 Z2756 53)⟩,⟨⟨Z378,Z3960,Z378,Z378⟩,(R (R Z1179 u95 95) u119 119),Z2063,Z3071⟩,⟨⟨Z608,Z4162,Z608,Z608⟩,(R Z1363 u59 59),Z2269,Z3335⟩,⟨Z748,(R Z1549 u96 96),Z2456,Z3641⟩⟩,⟨⟨⟨Z288,Z3874,Z288,Z288⟩,Z1025,Z1969,(R Z2880 u55 55)⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,Z1224,(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨Z631,(R Z1415 u32 32),(R u125 Z2321 125),Z3462⟩,⟨Z788,(R (R Z1768 u33 33) u43 43),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,(R u107 Z1781 107),Z2610⟩,⟨⟨(R Z296 u66 66),Z3881,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u53 Z1039 53),(R Z1984 u55 55),Z2898⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1233 u96 96),(R u34 Z2128 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z638,Z1429,Z2331,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3787,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z907 82),(R u98 Z1829 98),Z2653⟩,⟨⟨Z320,Z3912,Z320,Z320⟩,(R u18 Z1089 18),Z2019,(R u125 Z2944 125)⟩,⟨⟨Z489,(R (R Z4073 u32 32) u96 96),Z489,Z489⟩,Z1267,(R (R u107 (R Z2218 u75 75) 107) u111 111),(R u125 Z3210 125)⟩,⟨Z660,(R Z1471 u61 61),Z2361,Z3542⟩⟩,⟨⟨⟨Z194,Z3816,Z194,Z194⟩,Z953,Z1880,(R Z2696 u114 114)⟩,⟨⟨Z345,Z3943,Z345,Z345⟩,Z1141,Z2047,(R Z2991 u50 50)⟩,⟨⟨(R Z536 u43 43),Z4131,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1323 82),(R u107 Z2255 107),Z3317⟩,⟨Z718,Z1510,(R u63 Z2385 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2768⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,Z1186,(R (R Z2086 u33 33) u43 43),(R Z3093 u59 59)⟩,⟨(R Z614 u75 75),(R (R Z1389 u95 95) u123 123),Z2285,Z3385⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u63 Z1571 63),Z2474,Z3680⟩⟩⟩,⟨⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z812,(R u107 Z1792 107),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z304,Z3885,Z304,Z304⟩,Z1052,Z1997,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z429,Z4049,Z429,Z429⟩,Z1239,(R u98 Z2148 98),(R u125 (R Z3175 u117 117) 125)⟩,⟨Z645,(R Z1441 u96 96),Z2341,Z3495⟩⟩,⟨⟨⟨Z158,Z3793,Z158,Z158⟩,Z922,(R u98 Z1839 98),Z2665⟩,⟨⟨Z330,Z3917,Z330,Z330⟩,(R u82 Z1107 82),Z2026,(R u125 Z2957 125)⟩,⟨⟨Z501,(R (R Z4078 u32 32) u96 96),Z501,Z501⟩,Z1277,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3222⟩,⟨Z668,(R u125 Z1482 125),Z2367,Z3553⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3828,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R (R Z1899 u97 97) u117 117),(R u53 Z2710 53)⟩,⟨⟨Z349,Z3949,Z349,Z349⟩,(R Z1155 u55 55),Z2054,Z3003⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,(R u82 Z1331 82),(R u107 Z2259 107),Z3321⟩,⟨Z722,Z1532,(R u63 Z2398 63),Z3613⟩⟩,⟨⟨⟨Z275,Z3859,Z275,Z275⟩,(R u82 Z1008 82),(R u98 Z1943 98),Z2795⟩,⟨⟨Z392,Z3978,Z392,Z392⟩,(R Z1203 u32 32),(R u107 Z2094 107),Z3111⟩,⟨Z618,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2300 u61 61),Z3410⟩,⟨Z777,(R u98 Z1735 98),(R (R Z2484 u111 111) u128 128),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,Z821,(R u34 Z1802 34),Z2636⟩,⟨⟨Z309,Z3897,Z309,Z309⟩,(R (R Z1072 u81 81) u117 117),(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4056,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1248,(R u98 Z2157 98),Z3196⟩,⟨Z650,(R Z1446 u96 96),Z2348,Z3517⟩⟩,⟨⟨⟨Z176,Z3801,Z176,Z176⟩,Z935,Z1852,Z2679⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,(R u82 Z1114 82),Z2039,Z2966⟩,⟨⟨(R Z511 u66 66),Z4110,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1293 18),Z2240,(R u63 Z3246 63)⟩,⟨Z681,(R u125 Z1492 125),Z2371,Z3574⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3833,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z969 u81 81),Z1905,(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨Z363,Z3957,Z363,Z363⟩,Z1167,Z2058,(R Z3015 u114 114)⟩,⟨⟨Z605,Z4155,Z605,Z605⟩,Z1341,Z2266,Z3328⟩,⟨Z735,Z1545,Z2449,Z3635⟩⟩,⟨⟨⟨Z282,Z3866,Z282,Z282⟩,(R u82 Z1012 82),(R u98 Z1950 98),Z2859⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,Z1214,(R u107 Z2103 107),(R (R Z3118 u123 123) u128 128)⟩,⟨Z626,Z1402,Z2309,Z3445⟩,⟨Z782,Z1746,Z2488,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z828 u96 96),(R u34 Z1814 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z316,(R (R Z3903 u32 32) u96 96),Z316,Z316⟩,(R u18 Z1077 18),Z2014,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,(R Z1259 u17 17),(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨Z656,Z1455,Z2356,Z3536⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3808,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z941 u17 17),(R u53 Z1866 53),Z2690⟩,⟨⟨Z341,Z3931,Z341,Z341⟩,Z1126,Z2043,Z2977⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,(R u18 Z1306 18),(R u107 Z2250 107),(R u63 Z3267 63)⟩,⟨Z701,Z1506,Z2377,Z3582⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3840,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z981 18),(R u34 Z1916 34),(R u53 Z2757 53)⟩,⟨⟨Z381,Z3964,Z381,Z381⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z3085⟩,⟨⟨Z610,Z4163,Z610,Z610⟩,(R Z1364 u59 59),Z2275,Z3337⟩,⟨Z749,(R Z1552 u96 96),Z2458,Z3642⟩⟩,⟨⟨⟨Z289,Z3875,Z289,Z289⟩,(R u53 Z1027 53),(R Z1979 u55 55),(R Z2881 u55 55)⟩,⟨⟨Z405,(R (R Z4035 u32 32) u96 96),Z405,Z405⟩,Z1227,Z2117,(R (R Z3122 u123 123) u128 128)⟩,⟨Z632,(R Z1420 u32 32),(R u125 Z2322 125),Z3463⟩,⟨Z790,(R (R Z1770 u33 33) u43 43),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
