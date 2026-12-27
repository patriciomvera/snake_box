import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 66524816023593) (lf 16175177933) (lf 141838208024582)) (node (lf 14161207443) (lf 1035945575462789254) (lf 16443613405) (lf 14161207443)) (node (lf 2147696662) (lf 132505178546321) (lf 95667712540696) (lf 2147696662)) (node (lf 1450125) (lf 15101305045) (lf 131955220676686) (lf 1450125))) (node (node (lf 84122371432583) (lf 103916399648923) (lf 132507057856721) (lf 84122371432583)) (node (lf 5838659603) (lf 129206375243915) (lf 8658034753) (lf 5838659603)) (node (lf 35736342732817) (lf 14832836821) (lf 123155772080156) (lf 35736342732817)) (node (lf 1450033) (lf 15101305041) (lf 128657893703776) (lf 1450033))) (node (node (lf 13758603405) (lf 12685107357) (lf 2007157) (lf 13758603405)) (node (lf 101715094446217) (lf 1695823) (lf 3211577) (lf 101715094446217)) (node (lf 1008894837687255184) (lf 1777753) (lf 113261912113206) (lf 1008894837687255184)) (node (lf 1080969475564880016) (lf 127008828350631) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 927820697673220230) (lf 106115489988768) (lf 7986667575) (lf 927820697673220230)) (node (lf 85772310036618) (lf 62127843434513) (lf 3187075) (lf 85772310036618)) (node (lf 1400875) (lf 136903762043081) (lf 133053390143546) (lf 1400875)) (node (lf 531455546046693398) (lf 130307900334283) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 9799024774) (lf 136902151184567) (lf 7584211023) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 16376496316) (lf 7748434236364146507923)) (node (lf 1318945) (lf 63227757748243) (lf 113259898847256) (lf 1318945)) (node (lf 1941645) (lf 14832738461) (lf 123159664394326) (lf 1941645))) (node (node (lf 109961364447366) (lf 103366643826842) (lf 132506722107568) (lf 109961364447366)) (node (lf 100615582834835) (lf 6241755211) (lf 3162371) (lf 100615582834835)) (node (lf 53330676293657) (lf 14832803989) (lf 136349911810076) (lf 53330676293657)) (node (lf 62125695688721) (lf 194620672491619) (lf 128658296356966) (lf 62125695688721))) (node (node (lf 43433863553039) (lf 1581245) (lf 16443662549) (lf 43433863553039)) (node (lf 6789122479188201341064) (lf 14027448523) (lf 3227973) (lf 6789122479188201341064)) (node (lf 19596214312) (lf 53332287348761) (lf 126456051843126) (lf 19596214312)) (node (lf 102816619585683) (lf 127008761233574) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 88520417992841) (lf 1745097) (lf 4722911483302723125304) (lf 88520417992841)) (node (lf 1286173) (lf 62128917192721) (lf 95667175669776) (lf 1286173)) (node (lf 15772016811) (lf 123709622493337) (lf 1572928) (lf 15772016811)) (node (lf 101717107957911) (lf 129758144315562) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13355786375) (lf 136352328261814) (lf 7449960495) (lf 13355786375)) (node (lf 116558702747794) (lf 15638143177) (lf 1056891) (lf 116558702747794)) (node (lf 6509830173) (lf 133055135768722) (lf 126454038577176) (lf 6509830173)) (node (lf 61026184060943) (lf 1761487) (lf 136353804124246) (lf 61026184060943))) (node (node (lf 11476787339) (lf 1548349) (lf 4501537041969656250418) (lf 11476787339)) (node (lf 118209782145171) (lf 14832738507) (lf 3350935) (lf 118209782145171)) (node (lf 123705863938201) (lf 531473140380483606) (lf 1425454) (lf 123705863938201)) (node (lf 16174686383) (lf 16242262243) (lf 131957099724906) (lf 16174686383))) (node (node (lf 96216999387275) (lf 576496490458316848) (lf 8121147495) (lf 96216999387275)) (node (lf 7969822190145161576584) (lf 13893197967) (lf 3277145) (lf 7969822190145161576584)) (node (lf 100617059360903) (lf 66526963769417) (lf 136351656640566) (lf 100617059360903)) (node (lf 102266796662930) (lf 132506789404873) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 7674638256168252850316) (lf 56630687948871) (lf 136904835801273) (lf 7674638256168252850316)) (node (lf 121506572230805) (lf 114912858284177) (lf 113259361976336) (lf 121506572230805)) (node (lf 129205167055019) (lf 136904298930329) (lf 131954281152576) (lf 129205167055019)) (node (lf 101167352037526) (lf 16175177963) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 11208417415) (lf 33539064422427) (lf 62129856716849) (lf 11208417415)) (node (lf 3691192343) (lf 1663051) (lf 974959) (lf 3691192343)) (node (lf 4362346513) (lf 14564368595) (lf 100066027552796) (lf 4362346513)) (node (lf 96768768688294) (lf 576514084792107040) (lf 1966192) (lf 96768768688294))) (node (node (lf 13624500363) (lf 1423171021246464028) (lf 134156727894226) (lf 13624500363)) (node (lf 963870385950048390) (lf 15906513101) (lf 3309861) (lf 963870385950048390)) (node (lf 106113677861009) (lf 14564384919) (lf 131953073193006) (lf 106113677861009)) (node (lf 12953460881) (lf 4353927054535982596134) (lf 136355683172466) (lf 12953460881))) (node (node (lf 113811198713999) (lf 106115557171377) (lf 7986896983) (lf 113811198713999)) (node (lf 1946378251) (lf 53331750412365) (lf 3244397) (lf 1946378251)) (node (lf 100067236438150) (lf 136903762043093) (lf 123157785346106) (lf 100067236438150)) (node (lf 1499191) (lf 136355080093896) (lf 1499191) (lf 1499191))) (node (node (lf 10403094675) (lf 127007486173319) (lf 136904768684216) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 123709085556881) (lf 126453501706256) (lf 8117414157133615939732)) (node (lf 1548459) (lf 1810525) (lf 1687630) (lf 1548459)) (node (lf 35737953558569) (lf 1941739) (lf 35737953558569) (lf 35737953558569))))) (node (node (node (node (lf 1138823) (lf 66524816023577) (lf 1941709) (lf 1138823)) (node (lf 12013756563) (lf 5436416071) (lf 16443613373) (lf 12013756563)) (node (lf 2147696654) (lf 8265082710607389065360) (lf 100065759117336) (lf 2147696654)) (node (lf 1941681) (lf 15101305037) (lf 133054732320846) (lf 1941681))) (node (node (lf 110510650499207) (lf 103916399583387) (lf 132506990739664) (lf 110510650499207)) (node (lf 3691175943) (lf 129206509461643) (lf 8657969249) (lf 3691175943)) (node (lf 53328528777233) (lf 16443449557) (lf 126454307012636) (lf 53328528777233)) (node (lf 35737416622121) (lf 15101304993) (lf 131956428636256) (lf 35737416622121))) (node (node (lf 1171471) (lf 1548475) (lf 1675405039931916340) (lf 1171471)) (node (lf 119307280490633) (lf 495439944778072078) (lf 3277117) (lf 119307280490633)) (node (lf 1008911880453062808) (lf 53332287348821) (lf 117659958689846) (lf 1008911880453062808)) (node (lf 1466419) (lf 127558852821190) (lf 1466419) (lf 1466419))) (node (node (lf 927837190414786698) (lf 106115221553312) (lf 2039929) (lf 927837190414786698)) (node (lf 102265051635858) (lf 62128917192781) (lf 3219847) (lf 102265051635858)) (node (lf 58827831894059) (lf 119311441666201) (lf 136351925076026) (lf 58827831894059)) (node (lf 531455546046595094) (lf 129207851638955) (lf 531455546046595094) (lf 531455546046595094)))) (node (node (node (lf 9597689991) (lf 136901614297241) (lf 7584210991) (lf 9597689991)) (node (lf 86321931657363) (lf 14564335817) (lf 16376365244) (lf 86321931657363)) (node (lf 2214830105) (lf 133605092925651) (lf 117657945423896) (lf 2214830105)) (node (lf 1062952877965000844) (lf 1008927826794610844) (lf 126458199326806) (lf 1062952877965000844))) (node (node (lf 10403029131) (lf 103366643761306) (lf 1085497268139327664) (lf 10403029131)) (node (lf 118207768879251) (lf 6241787981) (lf 3285391) (lf 118207768879251)) (node (lf 53330676293649) (lf 16443416725) (lf 100067235512366) (lf 53330676293649)) (node (lf 62126769446929) (lf 133606435250403) (lf 131956831289446) (lf 62126769446929))) (node (node (lf 3154239499) (lf 12953559197) (lf 16712114389) (lf 3154239499)) (node (lf 7969714099905612644488) (lf 114912858300559) (lf 3260741) (lf 7969714099905612644488)) (node (lf 1368103) (lf 66526426882073) (lf 128655075131446) (lf 1368103)) (node (lf 133603213631667) (lf 1908841) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 6493974569610265067656) (lf 1745101) (lf 136905641238745) (lf 6493974569610265067656)) (node (lf 51131384569883) (lf 132505178595533) (lf 100065222246416) (lf 51131384569883)) (node (lf 12550758539) (lf 136903762026649) (lf 123158187999296) (lf 12550758539)) (node (lf 100617327796375) (lf 129207784521898) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 136351858475160) (lf 7449927759) (lf 10134610055)) (node (lf 1237015) (lf 14564270217) (lf 1056879) (lf 1237015)) (node (lf 2214797329) (lf 6241820755) (lf 131951596797976) (lf 2214797329)) (node (lf 495422350444281870) (lf 15034138830) (lf 1835104) (lf 495422350444281870))) (node (node (lf 13624270987) (lf 35738222026805) (lf 134706483716307) (lf 13624270987)) (node (lf 118209782145159) (lf 15906480331) (lf 3178789) (lf 118209782145159)) (node (lf 106113677893777) (lf 531473140380385302) (lf 123156980039726) (lf 106113677893777)) (node (lf 106114751783057) (lf 1892455) (lf 133056611369066) (lf 106114751783057))) (node (node (lf 113809185431691) (lf 576496490458316832) (lf 8121147479) (lf 113809185431691)) (node (lf 7969822190145161560200) (lf 13893165199) (lf 3244381) (lf 7969822190145161560200)) (node (lf 127005875364007) (lf 53332287234073) (lf 105565599039546) (lf 127005875364007)) (node (lf 133053122240658) (lf 136904835915977) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 7674638256168252850312) (lf 127007486189767) (lf 136905574121688) (lf 7674638256168252850312)) (node (lf 121506572230797) (lf 132506252353743) (lf 117657408552976) (lf 121506572230797)) (node (lf 129204361715851) (lf 136903761928345) (lf 133053792796736) (lf 129204361715851)) (node (lf 100617260679318) (lf 132507057873101) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 13355901063) (lf 67624059232283) (lf 4722875450107926216752) (lf 13355901063)) (node (lf 5838675991) (lf 1486246156249423882) (lf 70376932425838) (lf 5838675991)) (node (lf 6509830161) (lf 14832804051) (lf 102265050841116) (lf 6509830161)) (node (lf 96768768688270) (lf 576514084792041504) (lf 1982578) (lf 96768768688270))) (node (node (lf 86321394720907) (lf 12953559227) (lf 134156727894194) (lf 86321394720907)) (node (lf 1253401) (lf 15906611405) (lf 3326245) (lf 1253401)) (node (lf 123705863905425) (lf 14430134471) (lf 136351119769646) (lf 123705863905425)) (node (lf 16174817457) (lf 128108608643271) (lf 16174817457) (lf 16174817457))) (node (node (lf 113811198697611) (lf 106115288670369) (lf 7986896951) (lf 113811198697611)) (node (lf 3959660571) (lf 53331750412361) (lf 3285391) (lf 3959660571)) (node (lf 126455515504774) (lf 119311441764505) (lf 126456320278586) (lf 126455515504774)) (node (lf 65424767508519) (lf 136355549880520) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 12013707411) (lf 127008023044231) (lf 8255332459) (lf 12013707411)) (node (lf 8117414157133615939724) (lf 132505178579089) (lf 131951059927056) (lf 8117414157133615939724)) (node (lf 1400973) (lf 53332555767837) (lf 123159127523406) (lf 1400973)) (node (lf 35737953558553) (lf 15906726093) (lf 35737953558553) (lf 35737953558553))))) (node (node (node (node (lf 1204359) (lf 94300641405253634983526424) (lf 7584211051) (lf 1204359)) (node (lf 14161240211) (lf 5973286983) (lf 16443482301) (lf 14161240211)) (node (lf 2147663886) (lf 8855446076609772716176) (lf 102264782405656) (lf 2147663886)) (node (lf 1548429) (lf 15101304989) (lf 136353267253326) (lf 1548429))) (node (node (lf 110511187435657) (lf 102816351084699) (lf 132506990739632) (lf 110511187435657)) (node (lf 5838659591) (lf 113263389532298) (lf 8657969217) (lf 5838659591)) (node (lf 53330676293661) (lf 14564368533) (lf 128653330300956) (lf 53330676293661)) (node (lf 35737416622097) (lf 1013430876934635680) (lf 133055940280416) (lf 35737416622097))) (node (node (lf 3154255887) (lf 12685107357) (lf 16712114419) (lf 3154255887)) (node (lf 101715631349897) (lf 495439944778039310) (lf 3350935) (lf 101715631349897)) (node (lf 1008911880453062800) (lf 53332287348809) (lf 1490998) (lf 1008911880453062800)) (node (lf 63225878470707) (lf 127558852821158) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 927837190414786694) (lf 178126521466952) (lf 4722911483303528562744) (lf 927837190414786694)) (node (lf 102265051635850) (lf 62128917192777) (lf 83572547584016) (lf 102265051635850)) (node (lf 12550791339) (lf 136903762043033) (lf 113262583201856) (lf 12550791339)) (node (lf 531454995955236886) (lf 129758144512202) (lf 531454995955236886) (lf 531454995955236886)))) (node (node (node (lf 10134560903) (lf 136902151184537) (lf 7449960551) (lf 10134560903)) (node (lf 117108525703317) (lf 15638077641) (lf 15839494332) (lf 117108525703317)) (node (lf 2214830097) (lf 133605092909203) (lf 1245208) (lf 2214830097)) (node (lf 1433647) (lf 1843415) (lf 131955757547606) (lf 1433647))) (node (node (lf 13624254603) (lf 846779546229620890) (lf 1990771) (lf 13624254603)) (node (lf 100615582834823) (lf 7315628109) (lf 3293443) (lf 100615582834823)) (node (lf 88521223381137) (lf 9003002018649834406036) (lf 105564793733166) (lf 88521223381137)) (node (lf 12953460911) (lf 15705358563) (lf 133056342933606) (lf 12953460911))) (node (node (lf 3154239495) (lf 1548445) (lf 136355885498580) (lf 3154239495)) (node (lf 7969822190145161576596) (lf 14027448519) (lf 3342661) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 66526963769429) (lf 131953610063926) (lf 56628540203047)) (node (lf 133602945163411) (lf 66528037642343) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 7674566190327676371080) (lf 14228750536) (lf 136905641238713) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 114912858316945) (lf 102264245534736) (lf 121506840682651)) (node (lf 15772115115) (lf 136904298930377) (lf 126456722931776) (lf 15772115115)) (node (lf 101167352135846) (lf 1941613) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 11208351879) (lf 136352328261784) (lf 7449927727) (lf 11208351879)) (node (lf 1677910035) (lf 15638012041) (lf 1007735) (lf 1677910035)) (node (lf 4362346521) (lf 7852433491) (lf 133051108442136) (lf 4362346521)) (node (lf 495422350444249102) (lf 1843297) (lf 1884262) (lf 495422350444249102))) (node (node (lf 11476885643) (lf 35738222026781) (lf 134706483716275) (lf 11476885643)) (node (lf 819738705199775878) (lf 13758980237) (lf 3195173) (lf 819738705199775878)) (node (lf 123705863938193) (lf 14564384979) (lf 126455514972206) (lf 123705863938193)) (node (lf 132504104607919) (lf 61029808136231) (lf 133057014022256) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 576496490458251296) (lf 8121147447) (lf 96216999387271)) (node (lf 1269787) (lf 936862535504150670) (lf 3318163) (lf 1269787)) (node (lf 127005338427527) (lf 66526963769369) (lf 113262180548666) (lf 127005338427527)) (node (lf 133053390676114) (lf 136905372803273) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 7674638256168252833928) (lf 113812943986823) (lf 136905574121656) (lf 7674638256168252833928)) (node (lf 121508719763613) (lf 132505178595473) (lf 1179664) (lf 121508719763613)) (node (lf 129205167022219) (lf 8265118743802991411352) (lf 136352327729216) (lf 129205167022219)) (node (lf 1515577) (lf 16175177963) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13356032135) (lf 67623924883483) (lf 4722875450107926020144) (lf 13356032135)) (node (lf 47832447000599) (lf 129206509478091) (lf 8658034801) (lf 47832447000599)) (node (lf 6510092321) (lf 16443416787) (lf 105563585773596) (lf 6510092321)) (node (lf 96768768655502) (lf 576514084523606048) (lf 2031736) (lf 96768768655502))) (node (node (lf 10537246859) (lf 106115557187741) (lf 134156727763122) (lf 10537246859)) (node (lf 101715631349911) (lf 14832738445) (lf 3211559) (lf 101715631349911)) (node (lf 123708011454617) (lf 14430134423) (lf 102266795671606) (lf 123708011454617)) (node (lf 16174686353) (lf 128108608643239) (lf 16174686353) (lf 16174686353))) (node (node (lf 113811198697607) (lf 106115490054320) (lf 7986798679) (lf 113811198697607)) (node (lf 102814874558611) (lf 62128917192783) (lf 3342709) (lf 102814874558611)) (node (lf 126456052375686) (lf 123709622509769) (lf 128655343566906) (lf 126456052375686)) (node (lf 252231819058266134) (lf 1925227) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 10403111059) (lf 963883583378350214) (lf 8255332411) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 132506252353737) (lf 136349106503696) (lf 8117414155484147122316)) (node (lf 1941675) (lf 53332555702301) (lf 126457662455886) (lf 1941675)) (node (lf 66524816023607) (lf 16175177933) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1204363) (lf 106115288719513) (lf 7584211047) (lf 1204363)) (node (lf 14161436819) (lf 14027399367) (lf 16376496348) (lf 14161436819)) (node (lf 1745010702) (lf 63227757764691) (lf 105563317338136) (lf 1745010702)) (node (lf 1941693) (lf 14832803997) (lf 1753174) (lf 1941693))) (node (node (lf 109960827576454) (lf 103366643826858) (lf 132506990543024) (lf 109960827576454)) (node (lf 5838921751) (lf 128656552321162) (lf 8657838145) (lf 5838921751)) (node (lf 53328528744465) (lf 16443482325) (lf 131951865233436) (lf 53328528744465)) (node (lf 62126769446959) (lf 1859683) (lf 136354475212896) (lf 62126769446959))) (node (node (lf 5301739535) (lf 12953559197) (lf 136905641320661) (lf 5301739535)) (node (lf 119309428072601) (lf 495439394686681102) (lf 3178821) (lf 119309428072601)) (node (lf 1008911880453030032) (lf 66526963769431) (lf 123157516910646) (lf 1008911880453030032)) (node (lf 11289920815357093109778) (lf 127558852591782) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 927837190347636870) (lf 1679561) (lf 4722911483303528431672) (lf 927837190347636870)) (node (lf 102264984453258) (lf 53331750363153) (lf 85771570872336) (lf 102264984453258)) (node (lf 11745452171) (lf 136904298930389) (lf 117660629778496) (lf 11745452171)) (node (lf 101717107957927) (lf 129758144512170) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208302727) (lf 105565532897432) (lf 7449960527) (lf 11208302727)) (node (lf 116558434312338) (lf 14027399305) (lf 134156258083004) (lf 116558434312338)) (node (lf 4362346525) (lf 117661972979858) (lf 123155503644696) (lf 4362346525)) (node (lf 26941189316623) (lf 1843407) (lf 133055269191766) (lf 26941189316623))) (node (node (lf 10403045515) (lf 102816283967642) (lf 4501537042520553046066) (lf 10403045515)) (node (lf 118209782161559) (lf 14027432139) (lf 3326211) (lf 118209782161559)) (node (lf 106113677893785) (lf 1761367) (lf 113261375242286) (lf 106113677893785)) (node (lf 11879702673) (lf 16242229475) (lf 136354877866086) (lf 11879702673))) (node (node (lf 5301985295) (lf 1581121) (lf 8121147507) (lf 5301985295)) (node (lf 7969822186296669536392) (lf 14027448463) (lf 3342667) (lf 7969822186296669536392)) (node (lf 10847144907794660253702) (lf 53332287332377) (lf 133053121708086) (lf 10847144907794660253702)) (node (lf 133603213598867) (lf 136905372803303) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 136905641107641) (lf 7674638247921714299016)) (node (lf 86322065875085) (lf 132505178595529) (lf 105562780467216) (lf 86322065875085)) (node (lf 102816082649227) (lf 123709622395033) (lf 128655746220096) (lf 102816082649227)) (node (lf 101167352135830) (lf 200118431989836) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 13355835527) (lf 1531963) (lf 7449731119) (lf 13355835527)) (node (lf 1677910023) (lf 8560262142083443769480) (lf 1007727) (lf 1677910023)) (node (lf 6509830169) (lf 6241853525) (lf 136349643374616) (lf 6509830169)) (node (lf 495421800352890894) (lf 576514084792107088) (lf 1917034) (lf 495421800352890894))) (node (node (lf 13624369291) (lf 35738221977629) (lf 134706483585203) (lf 13624369291)) (node (lf 963853893275631750) (lf 14832771277) (lf 3260709) (lf 963853893275631750)) (node (lf 123708011454621) (lf 14564384967) (lf 128654538260526) (lf 123708011454621)) (node (lf 132503030849681) (lf 4353927054535982596166) (lf 136355548954736) (lf 132503030849681))) (node (node (lf 113809185431687) (lf 576496490189815840) (lf 7986896999) (lf 113809185431687)) (node (lf 1946378259) (lf 1712209) (lf 3162467) (lf 1946378259)) (node (lf 127005875298439) (lf 103972048106303450790821912) (lf 1523770) (lf 127005875298439)) (node (lf 4094074931) (lf 131957033582792) (lf 4094074931) (lf 4094074931))) (node (node (lf 10134659219) (lf 127008023060679) (lf 136905573990584) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 132506252353741) (lf 123154966773776) (lf 6936696433977169445004)) (node (lf 1450155) (lf 9150593986187708924056) (lf 117661569302606) (lf 1450155)) (node (lf 35737953558581) (lf 15906726093) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 7305658333200028598407) (lf 549472143847866394) (lf 4722875450107657584688) (lf 7305658333200028598407)) (node (lf 3691175955) (lf 113813212455051) (lf 8658034785) (lf 3691175955)) (node (lf 53328528777241) (lf 14295916693) (lf 1277980) (lf 53328528777241)) (node (lf 96218677297294) (lf 15101305049) (lf 126458870415456) (lf 96218677297294))) (node (node (lf 10537279629) (lf 12953559227) (lf 133605831098546) (lf 10537279629)) (node (lf 101715631349909) (lf 8707854109071898132620) (lf 3277107) (lf 101715631349909)) (node (lf 123708011454609) (lf 972895731106496662) (lf 105565330604086) (lf 123708011454609)) (node (lf 132504104607889) (lf 128108608413863) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 783705509597364358) (lf 106115490054304) (lf 7986798647) (lf 783705509597364358)) (node (lf 102814874558603) (lf 53331750412305) (lf 3252619) (lf 102814874558603)) (node (lf 3825541159) (lf 136904298930391) (lf 131953878499386) (lf 3825541159)) (node (lf 531455546046693414) (lf 67627280851019) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 12013723795) (lf 1035941177416278150) (lf 8255266875) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 123709085524113) (lf 85772107743256) (lf 8117414157133615890572)) (node (lf 1548465) (lf 1567303803253391388) (lf 128656685744206) (lf 1548465)) (node (lf 66524279136281) (lf 1974509) (lf 66524279136281) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14b60d481ab0a59 0x14b427481a709dd 0x101c204857c89d3 0x16ee145826c8a5b) (w 0x16f62d5840b0a69 0x16f420384150a71 0x16fe02281928b7b 0x144a2e0c1a504ad)) (q (w 0x170e2db85a306aa 0xe721b1c36304d9 0xba427c45c5823a 0x101c24d45c78b56) (w 0x7f40ef45c988a2 0x7cc0a583b88b97 0x173e0fa81ee8b9b 0x1746165828f003d))) (q (q (w 0xfbc26484df09b1 0x5c40cf43ef84ca 0x2b40a881f089b3 0x17560d382568ba7) (w 0xe722ebc34708cd 0x155a093c2e9024e 0x114c2c545d988fe 0x10342d545db88a2)) (q (w 0x11742c845dd880a 0x15422efc5db0b5e 0x150a2f0c45308c2 0x178e2f0859108aa) (w 0x179622884550a91 0x17942a8845f0b5d 0x179e0b181928bcb 0x17a608e811909ed)))) (q (q (q (w 0xf622f5c1cf0011 0x56a2f6c289077e 0xfa22f7c01d04ee 0x17ce0cd85f18066) (w 0x17d608b80990209 0x17de0bc817d0911 0xf122fcc3f10845 0xd9423c45fb82a6)) (q (w 0x17fe222843c8bfb 0x15a2300c3f107c9 0x22301c593094e 0x181e06e860581be) (w 0x12c426646098aae 0x9b2305c4bb04ca 0x982306c3830702 0x183e124848d0306))) (q (q (w 0x6621b1c35b06c5 0xe3c2bc461182a6 0x39400380e28c27 0x3960e1821e81c7) (w 0x18562c284550a81 0x14fa30bc07d0171 0x98230cc56708c2 0x1876124861b835a)) (q (w 0x12d230fc15303e5 0x13060a484c109c6 0x12dc0e384ab097d 0x12ae1248260838f) (w 0x12c60a484b10975 0x11da25dc02f033d 0x5dc11344bf888a 0x8a2310c23b04ba))))) (q (q (q (q (w 0xd41134623847e 0xff421146258452 0x18a60b883e88c4f 0xf9a315c4450875) (w 0x1114239462d8756 0x127425185a68c5f 0x15ac24f85748c63 0x129c25085a68c67)) (q (w 0x127c2a846338c66 0x6ec13046358a8e 0x98a31cc2490c6f 0x18f612f863b82fe) (w 0xf1a2ecc5d90b2d 0x54c0cf463f82a6 0x156c11a85228c83 0x19160be81988c87))) (q (q (w 0x13041024647884e 0x5bc25d822a840b 0xca407880908977 0x93407e432980f2) (w 0xa341ec44c18712 0x16c2324c427084a 0x163a325c40d080e 0x148a326c45d08ae)) (q (w 0x127c2db464f81b6 0x7ba2dbc6310b46 0x10a2318c0a90392 0x14e2328c28b0522) (w 0x14da329c5b10822 0x14de329840b080a 0x194e01b83e90761 0x19560bc818707d1)))) (q (q (q (w 0x87a32bc34b08cd 0x6840c94659838a 0x58c0cb465b84c2 0x12a627084a88cbb) (w 0x78a32fc293004d 0x52c0f1466183fe 0x19960d082568cc7 0x199e0fd81fd0a2d)) (q (w 0xc0a334c2ef04d9 0x19ae2128427051a 0x19b6018803307d5 0xf9a337c1fd04ad) (w 0x8d4129467187e2 0x19d6193838a8ce7 0x113233bc3f1090d 0x5340ca46798646))) (q (q (w 0x19f604c81e08cf7 0x66a33fc1c503c1 0x1222340c17902fe 0xf4421146838882) (w 0x1a1e11882548d0b 0x122a344c3270919 0x69427d468b847e 0x6340d3868d8a72)) (q (w 0x1a36274868c8d1f 0x1192348c1ff0ae9 0xc841364693879a 0xf661ec84228d2b) (w 0x9b234bc36d04d9 0xf3420d46998636 0x1a761eb84728d37 0x119a34fc15b03e5)))))) (q (q (q (q (q (w 0x12a426346a18882 0x97a254c2650002 0xbf413644c78426 0x1a960e581f28d47) (w 0x8aa353c1cb045d 0x182c0a446a98476 0x1aae118848c8c17 0xe72191c323090d)) (q (w 0xc9c21c46ad85d2 0x1ac611a82548d5f 0x1ace24883490731 0x14ae295804509d5) (w 0x1ba0e3c1c70291 0x40235ac2b7057a 0x26c08046b781aa 0x1aee0e5843e8d73))) (q (q (w 0x1af61468287078d 0x121a35fc3ab0871 0x10dc22646c1830e 0x1b1625082528d87) (w 0xb0a363c4a50935 0x10a2364c40905ba 0x4bc12f46cb879e 0xdbc1b4826c8d9b)) (q (w 0xd9e1b3869686d3 0x9b21b7c2f70d45 0x194421286978802 0x1b3e02381028d47) (w 0x11a2368c0db0201 0x13fa369c3cd06aa 0xa236ac4e5021a 0x1b5e03a80710016)))) (q (q (q (w 0xf9a36cc1cb0875 0x27419946db87f2 0x1b7e02381048dbb 0xe4a370c0a70201) (w 0xb6c1ce46e3872a 0x1b961aa839885b7 0xe621dbc3cb076d 0x195411346e786f2)) (q (w 0x133626682648dd3 0xe6a375c24b0d99 0x108423946ed85ae 0x1bc616e841c8ddf) (w 0xa061c8828105a9 0x7b40f7801902b5 0xe5e16e83968de7 0x122a040c08103dd))) (q (q (w 0x132413246c18d82 0xf1400e827c8993 0x9e41e446f58786 0x1be61ed83c28def) (w 0x121a37dc3cf08e5 0x45c1cc46fd888a 0x1c0605381e08dff 0xa92196c08d0659)) (q (w 0xe61f383e50072 0x1124381c381090d 0x1c1e1bc839a8e0b 0x1232384c3cb0849) (w 0xf3c211470b82f2 0x1c3e10186c48e1b 0x1c460f7801903d9 0x242389c20908ed))))) (q (q (q (q (w 0x93c346471580f6 0x171625385c48d1b 0x1742020c0410981 0x128c09344c184ea) (w 0x174625186ac824f 0x1b72356c4a70731 0x118424d46dd8692 0x12b625680008e2f)) (q (w 0x522000c4af0001 0x12d40a444af8966 0x12d625b81488967 0x9920a4c4b90291) (w 0x138426b42658996 0x12ce27184b2896f 0x12d225cc4df0991 0x136c13244b589b6))) (q (q (w 0x12b626a84ac84cb 0x1b0a000c4c50001 0x11542e544c5863a 0x132e01a86528993) (w 0x1b7226ac11b0d9d 0x7a40e844d788c2 0x137e15d842689b7 0x382270c3fd07b1)) (q (w 0x172e11484e3806a 0x194e11781790451 0xc6c35746c3810a 0x10ec18e843e8d5f) (w 0x1c6610182528dbb 0x238dc1870915 0x29608280a50142 0x98238ec4470df5)))) (q (q (q (w 0x21c187471f848e 0x1c8e0ab81f08e43 0x1232392c665084d 0x8540f747278806) (w 0x1cae08a86b88e53 0x12322e7c1c30b9d 0x29c082472d847e 0x1cc6124848c8e5f)) (q (w 0x18da399c0150011 0x11ec24d46378476 0x1cde0fa82568e6b 0x126a013c027019d) (w 0x8ec130473988fa 0x1cf604d81048e77 0x126a39fc4590935 0x112c360474188ae))) (q (q (w 0x1d1606a86e08e87 0x4023a3c3f50849 0x81c36647498126 0x1d3615883e48e97) (w 0x109a3a7c24d0919 0x5b41f3475182fe 0xe24136475387f2 0x1d5e2468755870e)) (q (w 0x109c3acc17f0919 0xe41f282af0562 0xc2c196475b87f2 0xc84191432d8892) (w 0x1d761e883c28647 0xa1c211475f84ee 0xa3421247618512 0xeac1f24763884e))))))) (q (q (q (q (q (q (w 0x112418584388ecb 0x12e4269837e8ecf 0xf2414483c486ff 0x134e16e839c8973) (w 0xe23b4c1f504a5 0xeac3b2876b8562 0x1dbe16083928edb 0x1dc614582910bf1)) (q (w 0x1dce1fc82430919 0x8aa3bac4330911 0x1de60ba877781be 0xf0a3bac7750071) (w 0x1b0a3bdc3cb04de 0x5b411546c3810e 0xeba3bfc23b0efb 0xfc42fc803907a2))) (q (q (w 0x1e0e0e581ec8f03 0x34406980770121 0x34e16e839a80ef 0x5623c2c20904b9) (w 0x1e1e1e283c3003a 0xf923c4c0d50205 0xf5413643f387e6 0xd841ac826c8f17)) (q (w 0x1e3e1e983c28f1b 0x1e461b9836b04d9 0x16ee19082b70b75 0x1e4e1fc86550919) (w 0x1e56115808303a5 0x7240f94797844e 0xc741df833e8f33 0x2bc23c847703e2)))) (q (q (q (w 0xfe43a7479b8416 0x1ab609486ac8e9f 0x1c8a215c1bd0855 0x72c1144723815a) (w 0x1e7e01f806a8f3b 0x1bf424482450715 0xffc24447a1888a 0x1c6e38d86fc8f47)) (q (w 0x1c8621c87210875 0x121a3d2c23b04b9 0xa7413647a78b76 0x9a4225869c8f53) (w 0x1eb6225826c8f57 0x109a3d7c3f90911 0x1ece1fa87b1837a 0x2923a1c74304d9))) (q (q (w 0xfca052c10301b2 0x9a41c543f3853a 0x1ede104825e8f6b 0xf1a3dcc2b10d29) (w 0x6e413047bb8796 0x19a23dfc23f0f7b 0xc8c136466985d6 0x1a62191c3f10ee2)) (q (w 0x55c37b46998562 0x55c13c83c68def 0x1f0618c83108ee3 0x1f0e1e182910df1) (w 0x9343e2c3ff0919 0x10a40c184228f8f 0x9ce139878e8f93 0x8a23c7c5df0935))))) (q (q (q (q (w 0xff43d647cb8bd6 0xf54124848d0916 0xffc0dd84268f9b 0x1224193826c8f9f) (w 0x10843e68249056e 0x6ec21247cd851a 0x19f23e6c7cd07fe 0x120423947d1838a)) (q (w 0x1f5623584228fa7 0x12223ebc3fd090e 0x1f343e747d98306 0x1f3e14883da8f9b) (w 0xfa23edc2e90735 0x5840c947dd82e6 0x1f8610185508fbf 0xe723f1c3410739))) (q (q (w 0x1b9428147e58692 0x1f9e02781028dcb 0x66a3f4c1a704a9 0xffc21347eb8362) (w 0x1fbe122822a8fdb 0x8aa3f8c0430205 0xc6418747f382e2 0x1fd60ae819e8633)) (q (w 0x67a313c3cf0c4d 0x6723fbc19d02ee 0xacc15247f9836e 0x8a23fdc3eb07ce) (w 0x129c24d47fd839e 0x3ec03c80fe8fff 0x1d414a86d69003 0x5fc0c1848c8daf)))) (q (q (q (w 0x8ac04182269007 0x201e15d83d8900b 0xf22404c14b0329 0x6c432446638cc6) (w 0x203615783029017 0x10fa407c07f0011 0x54c0f8481183a2 0x20560be84249027)) (q (w 0x13d240bc1590791 0x69c0d2859905ea 0x206e09086b09033 0x122440ec2bb0715) (w 0x52c0cb481f8916 0x208e1e783c49043 0x56a330c09d0cc1 0x8d43624825877e))) (q (q (w 0x20a622286d8904f 0x1222415c3d50845 0x21c0e883f90486 0x20b6222843b0872) (w 0xace1f382b307d5 0x13b62aa86cf09d9 0x20be027804509e1 0x264418c04f0209)) (q (w 0x134e25184d29067 0x20d605384610661 0x13ba41bc0ff01c1 0x161a41cc56b0236) (w 0x1cca41dc54508c2 0x1cce0cd8199005e 0x59441ec22b100a 0x1224193844c907f)))))) (q (q (q (q (q (w 0x842421c48d1083 0xb7c1cd484583ce 0x7e13c801e908f 0xf2213ec4b904f9) (w 0x21043b948498756 0x1e5a420c24307f2 0xc6c187484b8486 0x1a26344844c909b)) (q (w 0x1b6a427c3ff1015 0x1a04115485182d2 0xba42c0485382ca 0xd54286485585be) (w 0xdbc21448578b3a 0x216e0a881f290b3 0x10f242ec4450911 0x9b23fec7fd010a))) (q (q (w 0x67217cc2f905fe 0xbfe40780130032 0xe2a42fc1f103da 0xc9c3aa82b70c1a) (w 0x5f424685f710c3 0x90c113486382f2 0x5a433848658396 0x11dc14883d690cf)) (q (w 0x102c20f486988ea 0x21ae1358302883f 0x21b60be81830331 0x95a437c0250195) (w 0xadc1c54871894e 0x1224430848c90e7 0x21d61e7842490c3 0x19fa3a8c3ff0ea1)))) (q (q (q (w 0xfc4244467f813a 0x21e6180826c90ef 0x1d923e7c4710f9d 0x21ee1d583eb02fa) (w 0xf4c25c81e708f1 0x21fe01b80e690fb 0x123a440c2090f49 0x7b2441c755049a)) (q (w 0xa341ed48858412 0xd1c1a5850e910f 0x145c1a485a68697 0xd54285434b8696) (w 0x21c0ea48898b12 0x22242c8488b886e 0x92412e434b8696 0x662446c1ad1113))) (q (q (w 0x6b412e40318062 0x2246104888c911f 0x7c40f6807f03a9 0x17ce0b985f29127) (w 0x97a018c0310339 0x107a44ac20d047a 0xae41f448978946 0x2266208849a8573)) (q (w 0x20e22f3c4110bcd 0x4bc44a45e98bd2 0x2256177882a9073 0xcb242dc0b310b5) (w 0x128c069432d86b6 0xd661ac879a86b7 0xe7238cc49f0e31 0x1284392479b893e))))) (q (q (q (q (w 0x198e22a86628e4b 0x18e031800300c9 0x1ff2032c3870659 0x99c3c0432d839e) (w 0x4a609487188f03 0xa9a38cc4a50ba9 0x84c12e47fd806e 0x227615782a49137)) (q (w 0x56a1dcc3cb0771 0x7c244fc1d5000a 0x111443448a18026 0x228e042843e90d3) (w 0x1cca452c2490f09 0x12e41ed48a7806a 0x1abc39043c5878a 0x22ae0bb862c9153))) (q (q (w 0xf22456c3cf08e9 0x1f4070427d84fa 0x22c614a8028915f 0x502459c0ed0281) (w 0x8a245ac2f505e6 0x2bc0f748b780fa 0x109c22488729173 0x1b0c0b580e090e7)) (q (w 0x72c21e8229044e 0xffc34487a28d87 0x22f60be82269177 0xf1245fc00501c1) (w 0x6b43d248c182a6 0x12d625a84c29187 0x2014115803701c1 0x23160b8883c8987)))) (q (q (q (w 0xe6a463c3c105a9 0x1540cf48c9824a 0x23360e582269197 0x72c3c1801903dd) (w 0x5b446688408f07 0x3b407048cf8476 0x112c190847691a3 0x23560dc814091a7)) (q (w 0x11e2450c0151141 0xb52145c28d0516 0xdc405b427584ea 0x23660a8819e91af) (w 0x7ba46dc17f0061 0x60c42148dd80fa 0xede13883b691bf 0x7b2470c0b103dd))) (q (q (w 0xd1c1cc48e382a6 0x1e1e1e7878691cb 0x2012473c20f08ed 0xe442bc48e982ca) (w 0x105420885a891d7 0x23be06d851e91db 0x6ec12e48f18206 0x1140ca48f38492)) (q (w 0x23de222847491eb 0x122232cc47d0cb1 0x8fc11348f988da 0x23f611f848891f7) (w 0x23fe23e847b0ab9 0x142a480c45f0b59 0x782285c0a70132 0x126a481c1c508b6)))))))) (q (q (q (q (q (q (q (w 0x26c2a14905893e 0x13da285c50b0a06 0x24122a1c113022e 0x166c2c9859d089e) (w 0x19ee022867a920f 0x24262a8814d0b5d 0x16fe20881630b7d 0x23320f1c0a703c5)) (q (w 0x5fc0cc490b82da 0x7ec08a8252921b 0x105c0278194921f 0x244e20a849a9223) (w 0x15c248ac0450209 0x15fa274c68f09d2 0x982347c4170822 0x79c0cc41b38366))) (q (q (w 0x72c21e4917844e 0x9c420982c49233 0x247628581009237 0x1c248fc15310d9) (w 0x40a490c1890306 0xd4416d4923808a 0xd46216889285b7 0x942492c0dd0011)) (q (w 0x7d438c425183ea 0xfbe15683ee924f 0x66a494c1690c59 0x1743fb492b80b6) (w 0x24be14e83e8925b 0x24c621f86dd061d 0x1c7e0d6812f0e3d 0xc043c8871d04d9)))) (q (q (q (w 0x1d52499c6cb05f6 0x24d61ff848d0ec6 0xf22494c3f91251 0x24d2169c19d05a6) (w 0xd342664935849a 0x24de250866e869b 0x57249cc36f084d 0x11143d14015802a)) (q (w 0xc5618a844282bb 0x1c6a221c17d0919 0xf5442c471b888a 0x112c17c83a490b3) (w 0x1114245493b86e2 0x19443e98762927b 0xfe442e47d387aa 0x25061d58786927f))) (q (q (w 0x109c32882bb04d9 0x65e02781968ca3 0x22ac1f282c9084d 0x19a2455c3f10756) (w 0xc5421849438896 0x12dc26e83a9085e 0x20b218ac4af0962 0x1af434243a98756)) (q (w 0x13402584ac885f 0x12b604381d08863 0x122a257c3f11085 0xfc421344b78892) (w 0x1946190865089bb 0xfa235ec16907d1 0x25160bb882d8306 0x109c21484010f15))))) (q (q (q (q (w 0x1e2e17d88788803 0x129c12a48798802 0x7b401882fe928f 0x67217fc1531026) (w 0xffc0d88427059e 0xc442f419d82a6 0x109c3b188608063 0x1d263a481ee90bf)) (q (w 0x1d522c7c44f0b1d 0x12fc47b893d0522 0x252e3aa838a9293 0x21824a6c3010d09) (w 0x253e26e876302f2 0x25461e883010851 0x12324a9c6e70919 0xffc43a49558e0e))) (q (q (w 0x1d5e4a6875692af 0x82c1e9837308f1 0x25660b4890c929b 0x256e0ca814b1125) (w 0x3fa4aec0490325 0x30e036817f0186 0x16a24afc2490f79 0x94a2eec5dd0c96)) (q (w 0x103c2c1464b83fa 0x11642dc45838b66 0x3c067496188a6 0x25960d2866e92c7) (w 0xc24b3c0450e5d 0x5bc3bb403182a2 0x25a60bb87ee8eef 0x19924b5c6e10aa1)))) (q (q (q (w 0x5f4115496d83ea 0x72c3a4496f830e 0x25c602284f48e93 0x23b24b9c72f0a89) (w 0x8e24bac5370f0e 0xfec1f44239896a 0x118422c854e87f7 0x232e0b888ca896b)) (q (w 0x21d2380c4610e01 0x67a4bbc18702fe 0x10142cc497980ba 0x25f64b8872e92f7) (w 0x16024bfc8e50b39 0x15324c0c40f080a 0x13ea4c1c549079e 0x215642a84f105ba))) (q (q (w 0x26163d281770d51 0x261e20b84150af9 0x14dc47684351159 0x25d64ba83b112ea) (w 0x262605381fd03c1 0x8a24c5c3470b39 0x152207ac0f501da 0xdd24c6c46108ba)) (q (w 0x11dc23a83210522 0x263e0d7819a88eb 0x102c2cc499182ca 0x199c3f085029327) (w 0x199c34885068fc3 0x1a46197850a8ccf 0x126a4cac16d0ce1 0xf3c23c49978d1e)))))) (q (q (q (q (q (w 0xbd40de86ca9333 0x266e20a89930b2a 0x374076893d03a5 0x25f42a2499d848a) (w 0x1bb4037499f8a62 0xde406281830ddb 0x12fc42e80530056 0x74c0a280e1127a)) (q (w 0x4241108083133a 0x424096899e818b 0x165c39a859a9343 0x5b44cd84451347) (w 0x8ac4d2c5310bee 0x14fc4b384ee934f 0x90c06289a69353 0x3161a089a1028a))) (q (q (w 0x1bec0fa85d50a99 0x12d44c68445097e 0xd0406284610c32 0x31629883910212) (w 0x35430cc6e10a89 0x1114390498d8212 0x254e0be89529343 0x207649e881d10b9)) (q (w 0x8aa4d3c7e90b31 0x24ba4a9c10912a6 0x90c4a9492f87ee 0x13da062c0c5131a) (w 0x3142c9495392ce 0x26362218226818b 0x89a4d5c24501ea 0x1ea41f249a5934a)))) (q (q (q (w 0x269612189a48f53 0x111412185f7044d 0x26ac0a289a5096a 0x106c2cc40c5818a) (w 0x1dcc1f683ff0a6e 0x109c2cc441b891a 0xe6c4b482d705d2 0x106c1bc80ed0902)) (q (w 0x69427a82450212 0x11dc298856909ea 0x126a174c4790796 0x4b4174441b91da) (w 0x3142c983410416 0x12d60b5822a85d3 0x17441bc87c50b31 0x91408484f50732))) (q (q (w 0xba61748593025a 0xfe44b4c4c307d1 0x6f43f649a582da 0x1cd42cb49ad85ea) (w 0x14c44cd89a5135f 0x51412181cb0b36 0x166a4cdc0c505d2 0x72c4cd89b188b2)) (q (w 0x90c312499b818a 0x26cc07086529367 0x82c31882e91336 0x129c4d440c5818a) (w 0xba44a9854685d3 0x1232174c12d0212 0x254e3aa826d07fa 0x11dc23c844b07aa))))) (q (q (q (q (w 0x1d5433487d69337 0x266c1b9836b0f22 0x129c25185710faf 0x1f5c2d149a98416) (w 0x82c4d4856b094a 0x15c2174c24505d2 0x1f5e25384a3135a 0x15ac25289ad0b45)) (q (w 0x31417481450fae 0x3161c885870a62 0x22174c3910b0d 0x1f5e31887111366) (w 0x16742a289890ad1 0x259c27e49898bc2 0x70c062898892cf 0x264c1f885969313))) (q (q (w 0x11ec2cb49a98822 0x16641f889ae935b 0x13d41a389a90ba2 0x2584298859d0b36) (w 0x21042cb49af9086 0x26d24dbc411136b 0x166c4b0849b08f6 0x14c40e589b70396)) (q (w 0x26de15183e8936b 0x31431989b51311 0x26d617a87249313 0xccc234826f0f75) (w 0x78c0a5814d0b2a 0x15a4053834703fa 0x1eee2f0859d0a8a 0x14c24dcc1fd0ba9)))) (q (q (q (w 0x26ee06286330f76 0x26da45ec2431179 0x90c4d249b782ea 0x26d42ea8598934b) (w 0x51445e87d703ea 0x4242ce85691356 0x262406286330a62 0x90c48540c59376)) (q (w 0x1a8635084888faf 0x89a062c0c50b25 0x3142c347df8fbe 0x5f43ca40c58722) (w 0x2626121877c8f2b 0xe4a378c1a70de1 0xfc42c049ab818a 0x26ee20b868f0816))) (q (q (w 0x25524dec8550735 0x13d416f81a50d0e 0x6944ae46878af2 0x26fe12187c492bb) (w 0x25962c2896509e1 0x270620b840b0b01 0x270e2da87350b61 0x8a40e5896f1085)) (q (w 0x270a4e3c243138b 0xcac04849c392c2 0x10d41f5407980f2 0x89c40284c303a6) (w 0x1c5619587148123 0x27262b285c109e1 0x1d8c21382b70605 0x273601780e09397))))))) (q (q (q (q (q (q (w 0x15924e7c27f067d 0x13d22a0c54112ca 0x9942684965908e 0xaa418b828506ae) (w 0xb7c16182c5073a 0x110c1154265882e 0x267445e4357848a 0x25941bc848d06ae)) (q (w 0x26ac0a2824511d6 0x25942a043578212 0xa141bf44d18a62 0xb141ce82a9062e) (w 0x13d420b82df0586 0x20bc074854109a2 0xd5c2988109028a 0xa162c98603018a))) (q (q (w 0x34c075c0eb0205 0x34e0d3804f04aa 0x27042be81bd10e9 0x22f2154c4151376) (w 0x24424442c38f2a 0x1232048c3f902da 0xd6c1bc82c38586 0xd942ea81f5097e)) (q (w 0x109c17d838a862f 0xffc0de844b06af 0x15a2268c9bf0f46 0x15062688599062e) (w 0x4241c988eb0486 0x90c2684795825a 0x129c251857109a3 0x1e562c9812d0f2a)))) (q (q (q (w 0x94a16cc2d90699 0xf7c14d434d846e 0x1bc4364835b055a 0xdec266429b882e) (w 0xb641cc42ad86fa 0x1db442142d98736 0x10544dd857d091a 0x34c294437b8d1e)) (q (w 0x34e2a285d503fa 0xffc4df832706ad 0xbec33a43578f46 0xfc426e848d0912) (w 0xd5e0de835686fb 0x15a429880d30b32 0x192c2a240d38c66 0x34c11885690b3a))) (q (q (w 0x15e42c980d38c66 0x14c4142812d0f2a 0x56a142c0c50212 0xd941ac808d12c6) (w 0xf7e10580af03e2 0x17bc1df899b07ad 0xf7c1228311067e 0x17f40a281cb03e2)) (q (w 0xe4c45c8365015e 0xa141058631018a 0xefc188833e87af 0x840ad8359077f) (w 0x11dc0f88715019e 0xd9405785fd0396 0xf5c09689ab1172 0xd66142820b0c62))))) (q (q (q (q (w 0x80425882db05b1 0xb6612a823704ae 0x3ae12a804f01d5 0x233435281611041) (w 0x13d21ebc0af05b7 0x259447543df834a 0x23400e80268963 0x19e4226833f04d2)) (q (w 0x2bc45c81f1098a 0x95c1ff868c803b 0x1234245801d03ea 0x20bc1eb84b106f2) (w 0x14c412288eb082e 0x18cc14281090b26 0x3144d5814506b2 0x90c1bd401d8ad2))) (q (q (w 0x31612183d6804f 0xdf42cb847b120d 0x69c2cc82430b36 0x105c28f82d90342) (w 0x69c4df859885b3 0xb641bc851f01d6 0x3ae20b804f018a 0x23ac298859d0b26)) (q (w 0x26ac1ac86330212 0x15a400e812d050a 0xa164cf8586803b 0xfc438642d98212) (w 0x15242a6854b05ea 0x147c05386d086b3 0xdee2c385570a8a 0x7408482d9025a)))) (q (q (q (w 0xdf606d810285b3 0x155a258c91509e9 0x57c10244c5803a 0x95412b8195046e) (w 0x264c1e7859482bf 0xb244a24205882a 0x165c102842310ea 0x104420a89a90b2a)) (q (w 0x1ce2266c5311326 0x25242cd45ef88b2 0x82c12a82310bde 0x4240a284cd07be) (w 0x131416c85870a62 0x1bcc2ec80e4899b 0x20642cc86cb09ba 0x95429881a1034e))) (q (q (w 0x39628f823501b6 0x7408484cd025a 0xe4c26282d90416 0x22ac126884285b3) (w 0x264c4d485950b2e 0x514266c411082a 0x1ec22f7c53105b2 0x264c4d4867985ea)) (q (w 0x17be2f786c98a62 0xfc4365c5d90935 0x25fc1bc848d0e73 0x9542ce84530462) (w 0x13d41a385d10b32 0x147a1efc3df0b3a 0x1ce421346b18d62 0x167440c859908a6)))))) (q (q (q (q (q (w 0x1ac439cc1a70342 0x13142f783df025a 0x742c385310212 0x40a16cc59305b2) (w 0xb641c943df8436 0x203216cc5690c06 0xfc41f484dd0ec6 0x9961328846898b)) (q (w 0x23aa2f7c80903e1 0x129c13246b1882e 0x23ac27a80bb08c6 0x14c41c8882f065e) (w 0x86610c819284cb 0x694253810304aa 0x155c35884f50f2b 0x14c41c8882f0212))) (q (q (w 0x1ac62c982d9003a 0xaa61c884170551 0x2036478804f11d5 0x7429881090aae) (w 0x15a4358812d05b2 0x25c408e8972803b 0xb5c2fc42d98a62 0x82c23c83410b8a)) (q (w 0x264c102859705b2 0x81629884110b0e 0x22358c11d0e5d 0x20660e587830c4a) (w 0x20862c380a70a89 0x3540c981610fdd 0x11408e8103034a 0x2622455c53109ea)))) (q (q (q (w 0x4744a349078f12 0x22ae10288aa928f 0x258e08e88210961 0x206408e84a7135d) (w 0x91412b81f50c62 0x6944b1811d094e 0x22ac27a85870a62 0x129c0af85189033)) (q (w 0xb642c348ab823a 0x147c102815e85b3 0x76408e84a70176 0x118c2988045034a) (w 0xb9c05282ac82bf 0x16744bf83470b8a 0x11408e84a70a3e 0x2960af85870a62))) (q (q (w 0x111425f83191231 0xb6405284f482bf 0x5b44ba40a59032 0x260c3a282290456) (w 0x1054205811d08f2 0xd0439b82450a62 0x64408e84a70732 0x24f416141918a62)) (q (w 0xab61bc8245040b 0x105420586b106b1 0x14c415681910822 0x47425385d48323) (w 0xe6c171860a8587 0xd1416181f703f2 0x129c08e83990686 0x166a16cc5310a8a))))) (q (q (q (q (w 0x165c3ff847b02ba 0xb642cc82f50f66 0x1e5a16cc83b048a 0xb62171c3a902da) (w 0x4020c8c2ad0322 0x6442c342ad823a 0x35c21881488323 0xb0c0fb81f90dc2)) (q (w 0xdac40e42c3823a 0xb0c28f42d9897e 0x13442cc42c38a62 0x47439785450586) (w 0x161c2a280a50322 0xb0e08e88708323 0xb9e29884a70f75 0x161a18cc3f11369))) (q (q (w 0x6461c9819105ce 0x22173c8a10011 0xbb403643438f06 0x2b4068803f0f22) (w 0xd1602b820b0042 0xd6610586310c09 0xd64115816b0011 0x82c3188245068a)) (q (w 0x13444d28536868b 0x740528191068a 0xea608e874886b3 0x1ffa268c73f0b35) (w 0x11ec2cd45c59362 0x26942e286058b2e 0x12d612184b48b8b 0xd640af85c50b0d)))) (q (q (q (w 0x741058631068a 0x23b20afc191014a 0x7cc12081571216 0x37c06e8009015a) (w 0x55c00f43458396 0x7e01080ad00ae 0xd1445d88410a6d 0xd1612289c5048a)) (q (w 0x7c1d682411215 0x37c0e589310012 0xb5c036401f81ba 0x3241a080ef073a) (w 0x84056805701a2 0x17544e140dd8c0e 0x3740fa88bb1082 0x161c122811d094e))) (q (q (w 0xfc07d401f803e 0x7c12289c481bb 0x22fa00fc531068a 0xd5c29b40ef8006) (w 0x57c00f89a50486 0xd1600e80a50322 0xb3417886f90f1d 0x18141ab88431242)) (q (w 0x14c4d282430762 0x129c31880e10752 0x10c463435981aa 0x56c35d82ed0562) (w 0x1e64042838b05b6 0x1124070848d0152 0x72c36189b3117a 0xb6e12180ef0a62))))))))) (q (q (q (q (q (q (q (q (w 0x22f40f383c50f1d 0xb6c1d886051086 0xd644d2824306ae 0x57c00f84a7068a) (w 0x271c00e80a50322 0x1fba00fc19102be 0x7c1c940a582d6 0x8ac0bd80f6803f)) (q (w 0x14073415f8482 0x1b9c06141918006 0xd043c882ed00e2 0x30e01f811d094e) (w 0x21fc1768921057d 0x234045832904da 0x30c06880cd004a 0x1fc40c88617007e))) (q (q (w 0x1c2061c0d5023a 0x6f43a342db8cca 0x39c02982da8653 0x21ba029c11d094e) (w 0x20041c487550f22 0xb6e01f824d0116 0xbc417687550e85 0x7d416d803f00a6)) (q (w 0x185c08e82850186 0x4c05c40538322 0x1e4401280d100da 0x1d2061c3890eaa) (w 0xbc401280c312da 0x3dc07d808b0eaa 0x474253824d007e 0xb6e22584768187)))) (q (q (q (w 0x47414280530185 0x30e12680dc80a7 0x7c00e80530725 0x376017828080a7) (w 0xa5437981eb01a1 0x11dc225826d129a 0xa06105879108f2 0xa1612683890e4d)) (q (w 0xa144a482811125 0x7c00e820b049a 0x4741bd405380a6 0x23c2140c01f00a6) (w 0x3942ab42ed808a 0xe4c105811d094e 0x14e00f80530502 0x13d2072c4cd0a61))) (q (q (w 0x394364828185da 0x7c02985310aae 0x114c3ff40e5823a 0xab610d82ac85db) (w 0xab405084310205 0x86c43882010292 0xbb412a811d0466 0x1ce4298811d094e)) (q (w 0x155c2ce8531094e 0x7c029858701ca 0x14e08e83de803f 0x272200fc01f0725) (w 0xf3c2fe81f50652 0x10542be89c10d1e 0x9c1c88531082e 0x4742538531082e))))) (q (q (q (q (w 0x7a013c01f0722 0x37c05240a191d6 0x95c0ed8910814b 0x260a072c11d094e) (w 0x12fc2a78457062e 0x91412b81f50bfa 0x129c05d80e51156 0x2ee0278365023a)) (q (w 0xb8c2ca814d1221 0x95c0fa84bf0c0a 0x129c12183650a8a 0x14c405d87ff023a) (w 0x1654499859a8177 0x9fa0a4c45f08b6 0x76e152833f0006 0x150410287d30ea9))) (q (q (w 0x129c2cc84f50486 0x6940d381a1023a 0x7c01380a10176 0xefc0ad40a18a62) (w 0x33400781cb0656 0x18c42fe847701a2 0x2bc10581f103de 0x7c00e83650142)) (q (w 0x2ee032826c8143 0xb0a050c0a10b39 0x1a5c3ab420183fa 0x194302420592a2) (w 0x16543ab820507e2 0x8e40eb84c9029a 0x47411880d301d2 0x69427a87ff042e)))) (q (q (q (w 0x6840d181a70b32 0x23ac2a284550402 0x9c05084630a62 0x129c2a2864b003e) (w 0x1812069c0a1023a 0x210430241d7895e 0x118c2cd844f0ffe 0x14c4027823107ae)) (q (w 0x113c062859a8403 0x23ac069804f0ffe 0x7c01380a10a62 0x14c41eb81d68467) (w 0x3ac1f8868683af 0x75c06282450c0a 0x118c1c885990466 0x34c10087e9009e))) (q (q (w 0x7c01380a111d6 0x9e08e8531094e 0x105c2c282a904c9 0x2861c8811d0a62) (w 0x6840d381490b31 0x14c413287ff01ca 0x23c2062c8eb023a 0x166c1fc885d049a)) (q (w 0x151406285d908fa 0x23ac0278557023a 0x209419f40c58a62 0x7c4068888b001e) (w 0x82c2fe88b908ee 0x16741b280c5015e 0x93442e400f8142 0x7400740a187f2)))))) (q (q (q (q (q (w 0x1ffa007c027003e 0x864081401d882e 0x31608e804f082e 0x6840d382050b31) (w 0x16542cd8065018a 0x13d400e8451089e 0x8c411a87950a3e 0x23ac0278417023a)) (q (w 0x1fa449a8598803b 0x251c40681a1094e 0x762ab811d003a 0x14c2032c3f90ed9) (w 0x7c013800f003a 0x64c10e8102801f 0xbec05d401d892e 0x13743b184f5101a))) (q (q (w 0xfc400e81a1034a 0x13c02987e90b32 0x155c23e88eb0b36 0x7c013800f0bb2) (w 0x3e29884a7023a 0x164a00ec3cf0651 0x3544b7400f801e 0x9e25089b8803f)) (q (w 0x24c2029c7450451 0x126a05dc1ef0152 0x4ac27340c58c66 0x163c2c840d3824a) (w 0xd1c23440e592c2 0x162c22c85ac81d7 0x5e41f341258c9a 0x10e4256843a8293)))) (q (q (q (w 0x1d8c193894a83af 0x1222100c489091a 0x1ea2102c227086a 0x81210cc26d07ee) (w 0x15a2119c3e307c2 0x5dc26e400f801e 0x99618384a88473 0xdf2154c1110a39)) (q (w 0x61c21242ad8222 0x116c22b85488587 0xb8c480854e85c7 0xbb6088851a85c7) (w 0x23fc2b0847f0b65 0x656417819485e3 0x22ea183c2f10935 0xca62db83178492))) (q (q (w 0x126c1a2c45b0a89 0x14c4347859708f6 0x1f342cc43578b36 0x128c24f859d06b3) (w 0xd5e2c9800f06ae 0x15fc292804f0559 0x44447842ad8aba 0xea62bc851f009e)) (q (w 0x1a4c2b143bf8aae 0x3a1ebc55b0abe 0xadc10043df8492 0x6ec1ff848d084e) (w 0x1512100c00f07be 0x265c218c59d08aa 0x8343f184be88bf 0x42409c885508be))))) (q (q (q (q (w 0x12b6106863c8953 0x3c10084a908be 0x139a22fc3570a62 0x117a254c1110236) (w 0x12b42db445f8bb2 0xdf429444ad8c72 0xd64298882f0ac6 0x12b4084812f0272)) (q (w 0x3c22f84a3093e 0x15e426a84f486b3 0x6e40bb86a901aa 0x26fa1bec23f04c2) (w 0x117e0dd83ff1396 0x167420f83cd0b29 0x215429884ad8b32 0x117c3d288690342))) (q (q (w 0xd5c1ac837d0272 0x5641e244af801e 0x60c47e843501de 0x12bc16c8621130a) (w 0x117c097823f0f4a 0xd5c1ac837d0272 0x6a427a44af801e 0x6a642a84ad0b32)) (q (w 0x122a256c7070e59 0x5641e284350e0e 0x12b445e896f01de 0x12bc10681a9047e) (w 0x4bc09c845f10aa 0xd5c298837d0212 0x9820d4c00f06b2 0x8fc0dd845f0272)))) (q (q (q (w 0x83441c82d886fb 0x8fc0d4837d0b6e 0x6a61ab800f06b2 0x164a06dc0db0d9d) (w 0x81c31e41a98352 0x6a4103888886af 0xd6600781bb001e 0xf7c12e818312a9)) (q (w 0x42409c835910aa 0x6a4007820706ae 0x128c2f3855e86fb 0xf7c12e81a106fa) (w 0x4e44178359055a 0x81c29886eb06ae 0xe4a156c00f0352 0x4e441785ef015e))) (q (q (w 0x8fc3d2825f0342 0x6a410385310d1e 0x14820d4c2ad001e 0x13dc084812f01b6) (w 0x6a60d4859281b7 0xd6a156c63d001d 0x44436843578222 0x14c409783be86b3)) (q (w 0x15621bec2ad001e 0xdf406dc57b01b6 0xab600782ad0272 0x4e412d894f0989) (w 0xab40d483f10c72 0x4e4255437d801e 0x16dc4de445f801e 0xfe4246837901b6))))))) (q (q (q (q (q (q (w 0x6a412482610212 0x3c156820d06fa 0x270424d40db88be 0x1224158867488bf) (w 0x46c10e86ce8957 0xf5c2bc84f50326 0x1a241d585e508be 0x27040fa84890882)) (q (w 0x20bc12c81a10b6e 0x6e40c1817707ce 0x14c4156820d01b6 0x164c1be800f0352) (w 0x8f4097826081b7 0x1e5c11987fa8327 0x1de40c9816d128a 0x3c0d480db047e))) (q (q (w 0x3c0d4823f0122 0x434290409181b6 0x2514255848c81b7 0x97436681a90306) (w 0x3c048820707be 0x64e17584268123 0x25f20d4c5b70935 0x8762a284f50236)) (q (w 0x161c2c982610372 0xa7433a42338722 0x60c4a2848d0912 0x8742c3425984ba) (w 0x14c411981390722 0x164c007809107be 0x8ce24f859c843b 0xab6114862501c1)))) (q (q (q (w 0xb6616c860509a1 0x1a2446682810aad 0x97c09c810905b2 0x81c37582490912) (w 0xa0425185988503 0x96429b81770a62 0x924100825d0306 0x87410380910dd6)) (q (w 0x2441c88587001e 0x16642e884f4801f 0x3e00785928123 0x141a100c4750915) (w 0x166a10ec11d022e 0x23d212cc55708fa 0x26c2c342818296 0x4cc28683910962))) (q (q (w 0x634007820904be 0x1ef216cc24b072a 0xf7e125837d8266 0x49c1bc87c50b19) (w 0x49e1ef84f30732 0x117e1be809b0961 0x92c22f824b024d 0xe540c6800f0696)) (q (w 0x634007850c824f 0xe4416c8127072a 0x45c0dc84e4824f 0xb6608482610236) (w 0x3c093c24b024e 0x97a22fc395031a 0x9243c2847d91aa 0x12b61ca84ab8412))))) (q (q (q (q (w 0x12be2ce84530b0d 0xe540c6800f095a 0x147c1ac8556895b 0x131604d850c86b3) (w 0x9721acc58706b2 0x72c45e447d88fa 0x167424d86a10c0a 0x8fc23e81f5119e)) (q (w 0x12ac1ca834b06b2 0xe440c6800f095a 0x13fa1acc39508be 0x50222fc1170222) (w 0x11f612f825d037e 0x12642ce89a90d41 0xe540c6800f0696 0x264c23e81f50722))) (q (q (w 0x63400783590492 0x23cc4c944ad872a 0x49c1ac84ad0412 0xe540c6800f0ad2) (w 0xd663f388ea824f 0x12b628483550b09 0x1b8c4e280d506b1 0x3c2558249077e)) (q (w 0x3c22f8395031a 0x21521acc395031a 0xe741bc860f0266 0x6ec33543bf8732) (w 0x92c142837d07fe 0xefe1ca83bf06fb 0xefa255c3550ac5 0x634007820910ae)))) (q (q (q (w 0x12321dfc359072a 0x21544aa44c981da 0x92c1ca837d0306 0x13f41aa84e486fb) (w 0xe641cd84ad05be 0x97c099837c85bf 0xd641df824b04ba 0xe540c6800f05b2)) (q (w 0x49c2b483590496 0xb66439848c824f 0x15da1acc4ab0a09 0xa9c13a437d91d6) (w 0x12ae1ad8598877f 0xe6c25682dd0b85 0x1392266c3950732 0x1652268c11b022e))) (q (q (w 0x144226ac58708ba 0x8ec48544f38692 0x91c01e80fc8a83 0x156c2288562807b) (w 0x113c22885ac8a9f 0x16bc22b85b88ac3 0x13c32e458b8ac2 0x9243d7458f8296)) (q (w 0x9241fc86890b23 0x1bcc44f88928b5b 0x16e6368851e8b67 0x222e1c24f024d) (w 0x11742c645c58546 0xb0c130458d8b56 0xa3c01442c38376 0x1612147c06b00e2)))))) (q (q (q (q (q (w 0x1ff2024c4fd0092 0x63427445d58562 0x179e0ec869089d3 0x22da18bc7cd062d) (w 0x11840f145ef80fe 0x181e229865683c7 0x1982305c49d0d35 0x9a442c445588aa)) (q (w 0x18c620b86f08c2f 0x2452325c41712b9 0x127c233464d8232 0xa6e252829a88cf) (w 0x18c2305c4070c15 0x6f443c4631894a 0x1976134886a8caf 0x198627a81130a19))) (q (q (w 0x1b42332c11309cd 0x42c332466b8216 0x9c42ca46658daa 0x1a1e170891a8ceb) (w 0x2334348c17704c1 0x7240044693847e 0x16ac20985808d2f 0x11c39e452d8a5a)) (q (w 0x12a406d84f68b57 0x12a6123861a81b7 0x186e2ae840d0ab5 0x1a6e2ca840d0b2d) (w 0x182a350c10b0a41 0x5a40cd460b8342 0x1b0e123888e8d63 0x156a2bec40f0af9)))) (q (q (q (w 0x1682364c55f080e 0x87a366c55908fe 0x1a4c46f46d191de 0x238236ac23f04c2) (w 0x73447046e38392 0x1bae10187188dcf 0x24c2378c15b0f31 0xc2c21e47078396)) (q (w 0xe7420c82568617 0x15bc23d85728833 0x106620c849a88f7 0x322154c11d0551) (w 0x15a232fc0cd0cbe 0x13841364739823a 0x1cfe1fa880a89c3 0x2023a2c1790ce1))) (q (q (w 0x15f42d44081810e 0x1034209857e8afb 0x20c451457d8afa 0x1d1e16582a48b53) (w 0x34c28e812309dd 0x48e184826481a7 0x87e12985cf043d 0x67a132c1511259)) (q (w 0x1a3439b430982ca 0xc2e224830a8b9f 0x1a360e6830d087d 0x9fa39bc21503e1) (w 0x5bc3fa427f8512 0x1d261f880388513 0x16c23bcc6670a7d 0x94a2d8c9810812))))) (q (q (q (q (w 0x43c27347958fc2 0x11442ca41198232 0x1ea604c86de89cf 0x1eee2a284f50a1a) (w 0x16fe2bf85bf09e1 0x134626885430a1d 0x13c22a1c1150a1d 0x4ae2bd85650256)) (q (w 0x141a3dec10f0a3d 0x13fa3e2c51d0216 0x7fc33144ff822a 0x13d40b1864a8fa7) (w 0x103c2bc41638ad2 0x1ce42c9464b8b2e 0x137e15b84de8fc7 0x6fc0da85bf0a61))) (q (q (w 0xadc40345bf8342 0xac44a284de8fdf 0x1fd60e1867c8fe3 0x1fee002807f139d) (w 0x15fe4c085b10afd 0xc340e845b18936 0x136e03f84da8ffb 0xaf615b82bd0dad)) (q (w 0x1b5e23983bb0871 0x10ea1adc11706b5 0x1c4e38984390ffa 0x13fa1adc35b0a19) (w 0x1bfc28444ff821e 0x164c42b83988ffb 0x15ac08785208fff 0x254443148078552)))) (q (q (q (w 0x54c0db86470332 0x1da63b48812901b 0x247c2fb890d0911 0x23040f984351033) (w 0xe3400780af02a6 0xe34007880d03e7 0x143424d843109ce 0x8d4367812909ea)) (q (w 0x85c2ec851f11de 0x103c1c685930b3a 0x1764482480d8b2e 0xe342c9859d042e) (w 0x14c240ec597081e 0x103c31f83c70b1e 0x163c1e884aa8b1f 0x10c4228859504ee))) (q (q (w 0x1ce44068755103a 0x16742b485930b2e 0xde41c686330af2 0x18fe1f887628b1f) (w 0xeac15d87670715 0xe342c9476d8eda 0x1ed613387b4901b 0x1922062c3950189)) (q (w 0x3c25583f1036e 0x4a4367850d09ea 0x15a428f823511de 0x1db41bc85790b3a) (w 0x1942c741b7872a 0x114420980c480cb 0x952062c59d0b2a 0x11460d081010436)))))))) (q (q (q (q (q (q (q (w 0x24c19f824d0ee9 0xfc431f876108a2 0x15e42b480c50956 0xe241c3826d00ca) (w 0x20341ca8633036e 0x22032c58f06f2 0x1ce440640c580a2 0x129c2b8406580ca)) (q (w 0x136c2ff41b78946 0x6640074451867a 0x207c107817f0bee 0xef41dd833f0636) (w 0xcfa1dec38d03ae 0xaf44de44db8dae 0xc6c1c5881f02fe 0xef4105814309b6))) (q (q (w 0xde41e78593036e 0x12fc228844508e6 0xaf61c68807042e 0xe2c40f817f09bd) (w 0xaf41d6869d0ece 0xaf61c684450f6a 0x49c2cc821d0e31 0x6642988593036e)) (q (w 0x82c12685f70fb2 0xeb421d81d703ce 0xaf43aa83d507a6 0x11cc25f81f5042e) (w 0x6de1c68065088a 0x1954158869903b5 0x1db434e83f110ba 0x2841c684450f6a)))) (q (q (q (w 0x19425f8451036e 0x8cc2c94065842e 0x167424e8598836f 0x15ec24f858483b7) (w 0xf0432284248467 0x74403f833f0776 0x137c1c586af0616 0x164a15ec38d036a)) (q (w 0xe3415e85310752 0x1fec21f42bd842e 0x85c15e83ad1022 0x1eea15ec38d0f6a) (w 0x16fc0da80db001e 0xc6c1c584df037e 0x6fe1c68065057a 0xc6c18587fb03a1))) (q (q (w 0x6fc3b687ef0716 0x6fe1c687b5042e 0x164c28f83570b31 0xe341bc82bd8af2) (w 0x10c440e41bf837e 0x6cc26843578af2 0x16dc26683a98212 0x163e0dd863e877b)) (q (w 0x92c38f83bd0b25 0xef4007835a877b 0x163c2bc85930b32 0xde40df83570eaa) (w 0x191a0dfc38d00ca 0x54c124886d10c2 0x137c1c586af075a 0xd5e1c687b5036a))))) (q (q (q (q (w 0xd6e2c981b70b85 0xe341ab83bd8a62 0xf64124886086af 0x1ed41ab876d07e2) (w 0x81c4464357871a 0xde41ab82bc8b1f 0xaf60df838d00ca 0x1941de81b51269)) (q (w 0x6d615e81bf071a 0xe5a0d9c1330365 0x15e42c9859910ae 0x92c3a581b50b6e) (w 0xde41c681bf057a 0x114419f41b580ca 0xf4c1dd826d0636 0x164442e83ad0576))) (q (q (w 0x12fc23987130492 0x85c03281b5088a 0x6d61ae860c80cb 0x14220dfc1fd0e49) (w 0xe6215ec5650d5a 0x127c1a083790222 0x6d428f859d0b26 0x45c3ff435780ca)) (q (w 0x14342ce8593093e 0xde41ab838906c6 0xe620dac065036a 0xd0428f811f0c06) (w 0x14341af859306f2 0x92403281b506ca 0x1941af8321103e 0xd843aa81b5088a)))) (q (q (q (w 0x1f12032c065036a 0x1ddc3e5411f89fe 0x15ec25682bc836b 0xd5e0b2822a857b) (w 0x1a921aec5eb0ca5 0x24921b0c1570166 0xe5e466879d006a 0x13da1ddc5e50935)) (q (w 0x1ea427b43bd8b82 0x114626885470a1e 0x11ce13d81550791 0x6d63bb89250369) (w 0x98227fc12f0425 0x8c441e459181da 0x18a22dfc2530342 0x24622f5c2bb0562))) (q (q (w 0x15ea322c31b064e 0xc9c47346478ffa 0x14340fa867c8d33 0x1abe03285568d5b) (w 0x7f415b82bb0e49 0x94c11887a28daf 0x7f436b838b064e 0x18cc403859d0ad2)) (q (w 0xb7446446d7871a 0xde428f85990b26 0xe342bc85690c66 0x95a36bc5450dae) (w 0x9c2d145bf8b7e 0x4742a340278b4e 0x59443682048e27 0x9140da815508e6)))))) (q (q (q (q (q (w 0x1d2e419850e840b 0x6840d2895109e9 0x9a0d2c7e104ae 0x151a013c1a5099a) (w 0x3c01385510dca 0x9e31982050a62 0x15e442784ab0b25 0x1b5c1c28755004e)) (q (w 0x1432013c3790d5e 0x3c15e85451066 0xe141bc80270a62 0x1544c840278dae) (w 0x150a0d2c245036a 0x17a40d2800f023a 0x1b5c3578385004e 0x172c47d40278ad2))) (q (q (w 0xc3421b811d847e 0x8cc2568646834b 0xb7c2c941b58af6 0x1d2c24f85168467) (w 0x7d411986350cfa 0x84c23e42338f4a 0x133215ec38d047e 0x16dc26385930212)) (q (w 0x9c11f8379057a 0x20fa15ec38d0d5e 0x8fc15e800f035a 0xaf61c686af004e) (w 0x1abc15e8205109d 0x10d40be88fc840b 0x1d7c07680f50d52 0x6d40dd823288fb)))) (q (q (q (w 0x3d423e81c30bca 0x14c426381090266 0x1d541c68379040a 0x1abc013823f057a) (w 0x6d416f8450840b 0x16dc26381090266 0xaf41c68379040a 0x4ce3578027047e)) (q (w 0x4cc09784a9001d 0x9e1c68027057a 0x5c4097c1ad1079 0xc8434c4133847e) (w 0x6d4121881e836b 0x20f20dac38d088a 0x90c0b2885d0306 0x1abc1c681b5001e))) (q (q (w 0x3bc05a41b5804e 0x207c34e831b09b6 0x1aa4402838d0f6a 0x1e3425f820d02fa) (w 0x1f3411f88fd0576 0x9c22286af036a 0x239c41e800e836b 0x9143c687d902fa)) (q (w 0x8161c48385088a 0x5f43ec85910d51 0xe1412287a1040a 0x11140da8389070e) (w 0xf5a013c6af004e 0x138c46641b58a9e 0x1a3436c84850f3a 0x1e7401a88cc840b))))) (q (q (q (q (w 0x8543738008806b 0xd840d8800f1366 0x19140e584df09c2 0x26ca119c2b7071a) (w 0x72c39442bd8396 0xb7c05880e085bf 0xd840f982bd06ba 0x7cc1d6820483e7)) (q (w 0xe343da838b0466 0x7ce01386af0c8a 0x1e0c102c00f0429 0xe14122839710b6) (w 0x9c35781cb03e6 0x1abc3eb802683e7 0xd6437f41f383e6 0x49c298858f0a0a))) (q (q (w 0xde41c68559093e 0x9c0f98563049e 0xddc19f406580ca 0x1e6410383ad0782) (w 0x69437180b10d1a 0x72c40f87b5023a 0x1a4a0d2c23f0c8a 0x7cc1c681a501ea)) (q (w 0x150401380650396 0x19601381f300ca 0xc341b082bd0011 0xeb20d2c4451232) (w 0x1abc41481a50fae 0x22013c02700ca 0x4c46c40658162 0x69646d84ba8163)))) (q (q (q (w 0x7ce30b81831055 0xb1a119c19b0a61 0x2c14b427184e2 0x7cc306400b802e) (w 0x155a00bc38106de 0x540cd41f391e2 0x8c43f440158332 0xaf617b8626852f)) (q (w 0x14c2163c3ff0e19 0xb7e0fa81a105fe 0x94a1acc0430209 0xb7e12a87e905be) (w 0xc421aec63b0f6d 0xfc0a14311863a 0xe443fd406f80de 0x1960598064863b))) (q (q (w 0x1fda058c1770161 0x874082436186b2 0xc00380b6872f 0x1be037807287af) (w 0x21d2228c44b0df5 0x16ec03a447d87ea 0x1c45340cb8196 0x4ec1b483a48957)) (q (w 0x13361578746895b 0xa9226dc40b0d8d 0x262431485eb0996 0x132e1fc87730ea6) (w 0x136226fc94d075d 0x17418444e182a2 0x138e02d80088613 0x1f4117450592f2))))))) (q (q (q (q (q (q (w 0x54434b422f8392 0xf2228bc1f103de 0x49c2b5454182a6 0x150e1d78752824f) (w 0x1d22a7c73d0b11 0x167203ac17f030a 0x1eb424344a18942 0x1d441d082f705fa)) (q (w 0x61c30185690942 0xe84415860c85ef 0x128417b83ff091a 0x12942cc85690c06) (w 0xac415242f78ad2 0x6c440a87ea8943 0x163e3f087788ab3 0x224a2c8c2350cb1))) (q (q (w 0x7ec48145cb88da 0x180e00382a48bd7 0x1e221b7c36f0e19 0xf3c37a46178212) (w 0x87408a856a8c4f 0x220c22586568c53 0x11441b7463387fe 0x6c42e0852e86df)) (q (w 0xdbc43a84f10256 0xbdc2b283ff0cae 0x4ae4cc81f508a2 0x11440958669058d) (w 0xbdc17189a28257 0x19c40d8853111da 0x109c0bb885d075e 0x952228c3ff0ea2)))) (q (q (q (w 0x268c2cd84570c86 0x18342f480dd0456 0x9b414f82bf0eaa 0x23b442e82f70896) (w 0x82c332825681bb 0x37423b888303ea 0x6f40d082f708a2 0x19c40d885310302)) (q (w 0x109c0bb885d075e 0xf541ff87510012 0x11ec3a040dd8f92 0x23b406e856d0ae6) (w 0x19c40d882f70a62 0x5dc3a8885d075e 0x122206ec3ff084e 0x56c402885d0b96))) (q (q (w 0xb8c17b830682b7 0x3740ad853111da 0xebc33881b10f92 0x109c0bb875110ba) (w 0x3740ad884b07fe 0x109c0d881770f92 0x3761ff875110ba 0x14c44768797060d)) (q (w 0xebc33881b105ee 0xe44092842702ee 0x56e1ff875110ba 0x9563a888f90e21) (w 0x8ac246875501dd 0x140ad825503aa 0x1d440bb885d01ba 0x1f241ea83ff084e))))) (q (q (q (q (w 0x56e17b849a81bb 0x15aa06ec12b01b9 0x94c2f482f70736 0xb5c11885e905ee) (w 0x4ae06e82f505e6 0x4ac0fa82db0cd1 0xffc430412b81ba 0x4ae06e812b05de)) (q (w 0x121a12ac5b90aad 0x4ac1bc89430dde 0xfc443040dd81ba 0xa7e302815a8257) (w 0x20fa15fc8ed02b5 0x3742bc42db8362 0xbbe09f873a85c7 0xc1e306802500ed))) (q (q (w 0x1dcc4c480370941 0x5a44c74037928a 0x11ee121872688a3 0xd0e0e588dd0685) (w 0x217425781db0935 0x15fc1c68243117a 0x56a0edc1cb071e 0x210c24683a30f6e)) (q (w 0xe342c3859b08b2 0x13d433086ce89e3 0x56c12e82ef040e 0x184c06a84f10306) (w 0x161c2cd84590486 0x1e140ad42ef871a 0xbbc4e3822b02ee 0x161c2cd84590486)))) (q (q (q (w 0x76c1c7857f071a 0xe1409b860e83b7 0x13c6092849a85df 0x9a4226836710fa) (w 0x14be1d882f7071a 0x1ca2b2c2f5084d 0x3fa2e5c0550042 0x60c42e46358482)) (q (w 0x190e0bb87970c77 0x4ba322c8e90011 0x402097c1650476 0x3c1ba401f803e) (w 0x16fe0b285be86eb 0xc3a323c97705b5 0x1e4425f4661810a 0x112c183893a8ccb))) (q (q (w 0x25e209dc13b08ee 0xb34214415582aa 0x7f436243078bda 0x10f4196884c8853) (w 0xc6c330432d8d16 0x41e41081068bdb 0x40a330c1090205 0x43c33940d981b2)) (q (w 0x1a662ee849a8d27 0xcca34ec7bd0ad1 0x7f42a946af9042 0x43c29446c58ac6) (w 0x114c0ad46c78aea 0xca417b46c78d8e 0x1b5e1ff86488653 0x6b40b2823b122d)))))) (q (q (q (q (q (w 0xc8c17146d99186 0x1b9622b859a8dc7 0x1ce2373c5c303a5 0xe3c265424f849e) (w 0x964302824f0b26 0x97c1038796849f 0x4241278569047e 0x93e12c860502e2)) (q (w 0x1dcc24883790fb5 0x23140d88599049e 0xf9a127c2590c0a 0x12040e9844d09be) (w 0x1ebc0b88805044e 0x164c3b983810c1a 0x93e12c8605049e 0x231412781af09e9))) (q (q (w 0x96412182590c0a 0xf9e1218258849f 0xbc004805d006d 0xf9c40287f3118a) (w 0x132e12c860502e2 0x137e0a983af10a1 0x137c2a281fb03bd 0x70c26584d90296)) (q (w 0x5c424a83e7044e 0x93c28682590c0a 0x93c0998568849f 0x2732099c60504b2) (w 0x18143bf824f8106 0x1dfc30244cb84b2 0x8242d644d984b2 0x96411f86050f2e)))) (q (q (q (w 0x4dc373859289bf 0x20c11284df04be 0x14c424884cb09b2 0x89612c823f0266) (w 0x96411f86170451 0x4cc29884970cb6 0x23ec11f81610086 0x1df2112c22504b2)) (q (w 0x132e302825907ce 0x1c6439c86130b25 0x4cc29880670582 0x132a26cc2250ad2) (w 0x1d52041c1d30106 0x128416580090016 0xbc127846d08de 0x8ac246848907d2))) (q (q (w 0xf9c10a816d07f2 0x9640e482250c0a 0x82c420400b8106 0x181412c80830016) (w 0x20e01782e68017 0xcc1f483f1134d 0x9143de88a10012 0x1244041822b0462)) (q (w 0x15a409985310c0a 0x2c12c81c9044a 0x7240ba82e68107 0x964302800b0106) (w 0x7ee0fd867c8107 0x32406682930d29 0x74e04181d28193 0x1a606780690199))))) (q (q (q (q (w 0x16642ce81fd09b1 0x24bc03483230f22 0x1fc03d805f00ce 0x14340e98005000e) (w 0x4cc302849503f6 0x2c0e182250ad2 0x9640b680830a8a 0xe143b9400b8c0a)) (q (w 0x1a7439c859300bf 0x19e112860504b2 0x964041c4970fbd 0x15a40d3800b0086) (w 0xa5c0998531044a 0x4cc298849100ce 0x1332033c2250ad2 0x19a403140cd8066))) (q (q (w 0x68404140638f16 0x21dc193806309ba 0x14c412c83e7091a 0xfc400580430266) (w 0x2e30280670b32 0x18e12c816d0c09 0x166420e82e10c25 0x130c1f483ed07e2)) (q (w 0x18c30284970922 0x164c02f8259047e 0x181424881a10dce 0x201411381330a62) (w 0x13d412c823f00c6 0x18e03184de80bf 0x18c3d281b900bd 0xb4250405f84b2)))) (q (q (q (w 0xfe43b9818b07d2 0xe3c007402d82da 0x9640b6884a80c7 0x4cc00740678c0a) (w 0x253430687728107 0x9643028753075e 0x181442080670106 0x3543be408384b2)) (q (w 0x147a0e9c2450fce 0x36602781d301b2 0x4267829b1019 0x161c04a809701b2) (w 0x45402781050136 0x4cc298805f0ad2 0x20c28682590c0a 0xa8c1fc83e88003))) (q (q (w 0x256302825902ea 0x55c260802300d9 0x241f4875501da 0xfe43b989a501e6) (w 0x2c1f3822b100a 0x181412c8067012a 0x181400085790a86 0x26c0b684b104b2)) (q (w 0x96430288eb0b0e 0x15a4041850d022a 0x4099853100be 0xb9409183308017) (w 0x1244359839d0556 0x164c1a48093092a 0x1340258115071e 0x23ac0498587020a)))))))))) (q (q (q (q (w 0x166c00085790016 0x143408a81330a62 0x602f85690106 0x13c27a86790af1) (w 0xfc40998531008a 0x630280010b32 0x143408a890704b1 0x181402f85690106)) (q (w 0x16ec32840018002 0x8e372849a8017 0xdd2022c1b10331 0x126a025c33911ae) (w 0x2c4018404d8002 0x12c2018c1e90d2e 0x50a02fc53109a2 0x8ac246806d01da))) (q (q (w 0x1bc0bb81830302 0x6e43d240678486 0x13240a0406780ce 0x26143d2863d0306) (w 0x9d41c9406d8486 0x57c3da40838baa 0x7c24640838106 0x134403681470106)) (q (w 0xebc3a9824300ce 0x24c0e58291078e 0x3405988a103d6 0x23c0f4828b0036) (w 0x72434b80ad04d2 0x62441b896e803f 0x1b40a38083091a 0xebc3a9824300ce)))) (q (q (w 0x72c00f847907a6 0xa2c00680b31142 0x2b4134808f03d2 0x76a006c1c90d2e) (w 0xf541e983af0ea6 0x341b384790002 0x360f481cb04ce 0x43b989bf03b5)) (w 0x340e5860d003f 0x107 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1982587),(5,132505983983792),(6,75263048704402045011157130),(7,15033811097),(10,1035927981665935530),(11,136905372737757),(14,1121528814138876049),(15,1089994819647266999),(17,1089941486756020327),(19,133605495595214),(22,1058459174747726000),(24,6899906540717217079434),(26,1094478076094898315),(27,129206442221745),(28,1062978719843991756),(30,8117436673482283974795),(32,112710479200404),(34,132502896591014),(36,9150512881256066572303),(37,616559731612153773378461909126),(38,133049497862254),(41,6936818042707483484192),(47,1008901984244334614),(49,13892960409),(50,118209782145162),(51,554660008642381353343316508808),(52,65288783350142316842197135),(54,8265010642566648103056),(55,554660008826812765283393061000),(58,936852637080494216),(59,65289816507427531120648328),(60,134700644655253),(64,116010826260627),(65,75263934148117583069634698),(72,1080943081916399648),(80,136905507037341),(82,12550643851),(93,73450582433781526690152601),(97,990879889489084561),(98,788210208870621318),(100,66800678634040638034854036),(101,4482848325663525781442146834940040),(102,14027415695),(105,864776900026572833),(109,123155772473377),(110,9187564034978701901902),(113,12483526811),(114,136355683942519),(117,38690090871215908446724152),(119,10470252679),(122,995398333932773533),(131,117659958198286),(140,85771571175457),(142,869297544366358674),(143,105563586494497),(146,133056343752823),(147,8265006136764238659631),(148,544988885588344857),(149,1085496716839944380),(151,12953542831),(157,75263934278722520475705489),(164,129758144512189),(170,1040445325121503367),(173,105561304514670),(174,136905507086524),(177,7084198301479983341615),(200,12483518599),(201,1085497266461581488),(202,7600707137191037755430),(203,495439392874512422),(206,1085494517682331823),(210,102816082608267),(212,9150666047623997079662),(217,869298093920854161),(218,614090803521065507914061922360),(219,16644833409),(223,72846488431799445993480224),(227,4206118886174890459154),(235,1099011914909302966),(237,8855491121400998453370),(241,47832514355238),(249,102265050628110),(256,75264635291042613279785112),(258,1117015865776611502),(268,1058470171474780360),(270,105563317608481),(271,3712052378170168827653900531400730),(279,842273747041968275),(281,96768432914478),(284,132506923434155),(295,98416760938639),(296,833236304170287152),(298,102265050628118),(306,113811735830663),(312,4058747614811778531342),(313,1121523315976560841),(318,8523413693231168536710),(319,1049465170840576134),(320,752161614132011025),(322,1679517),(324,69520134529876093897367686),(327,53198639705774138227523718),(335,1089999765569978478),(340,105563586043937),(342,846779546229506194),(345,129207784546474),(348,1058460825156141226),(350,1121528813870391501),(351,8634112159971669884975),(353,132506721984672),(355,136905372786896),(361,8523413689380864647334),(364,606664070385771539620917805212),(365,132503769145519),(367,69822218167598691608133664),(369,1121528812863488078),(372,1695830),(374,837755299107913761),(375,15101075613),(376,133056611958907),(379,1572993),(380,123709286916241),(383,1040432681274704047),(387,9150670541882943471783),(388,932347938948300935),(389,133605092925618),(392,134706416476306),(394,2474751112922487190193693381771304),(395,16242319553),(396,596758130965060786951930970144),(398,69521204589670402100715667),(401,132506923507916),(404,136355684024449),(406,73753441077988638246527154),(417,8965959894120512315530),(418,12214788211),(421,1117015867252736089),(422,4722659247635306905629),(424,837770698042949747),(427,103366643802266),(428,9596829718),(429,1117015865843703855),(430,1121502422436864160),(432,96218407763990),(433,119311441690777),(435,136904298930380),(436,123709622419609),(439,9187564045975429062872),(442,8265118743802991411374),(445,963872587053760544),(446,13825130574),(447,418880949934686236),(459,864774697848586254),(468,8265010643115799937057),(475,70424282919606135317782607),(476,8596714223584733315110),(477,9150620988538381877358),(478,554640663652155353976856240160),(479,579418810166048820720061988999),(482,1117024664487215270),(491,117657945956491),(492,9150670557827942711496),(495,12953297041),(503,490950639741468744),(505,1085496717980852429),(509,129206375235754),(512,1121528812595183792),(524,2596450522304480526742089292513312),(525,8634112124787297796143),(527,4722875446807511826479),(532,544971293066715168),(533,1085497268139327633),(535,1085497268072161446),(536,16644489335),(545,14765490347),(552,129204361502862),(554,544983387358937113),(559,85772108308513),(563,4464643554371925901368),(569,1040455773166362759),(570,75264635291046463315312792),(573,14765629627),(574,1121528814138876080),(592,121509860958346),(596,106114617442461),(597,96768768565387),(598,8302025739450220486801),(599,16644751479),(600,79167991578646),(601,26374209576),(602,12550619275),(603,133605428469948),(604,127008761258150),(605,846779546028261515),(607,136905506881720),(610,10201260055),(611,9150454358654328242328),(616,123155504037921),(617,508960090113040416),(618,15436791927),(619,436896997308817433),(621,549504033309073455),(622,132506923434160),(624,8670811988390866698375),(625,932341339932188806),(627,15436030071),(628,1080969473349263407),(630,7600896307067755954202),(632,8929260077246053302382),(633,8486186877131357364311),(639,9150454357005060808861),(642,7637740269920173834383),(645,117659959230487),(651,6899911046515867697290),(661,819750799357165583),(662,131956832059503),(663,333516933476033169834065012029532666806382),(667,131957100232815),(672,1040455772025577647),(673,133056679428283),(679,8265105168120842231822),(684,132506721837198),(688,133056342990967),(690,1085497266461343889),(702,128658297176175),(703,131957100494959),(705,1089999766509469807),(709,136355684073591),(710,1080990368768385136),(711,1116998272919207993),(712,4243043903368260198426),(724,133605830647955),(725,391856600438218769),(728,8855491110951678066806),(729,8929260061856649109678),(731,136355549806721),(732,85765866651670),(733,14832836817),(734,131956831797359),(735,6899870483875268853792),(736,4722659247634904252433),(737,869295341987176495),(738,1058459725509836934),(739,8855473062466563088465),(740,576527830633816167),(741,62870636662092568835793031),(742,453139857111976738960368787554),(743,72542375255890531606601760),(744,508960090112655377),(745,828762948495417479),(747,38690090871222505516490808),(748,15704998011),(749,126458199482487),(750,131957100691567),(751,136354878636151),(752,136351656632407),(753,136353804632183),(754,136354878374007),(755,83568722632727),(756,123158188392481),(757,4243043903368260165654),(758,121510397894811),(759,103366643605651),(760,1062978716085379211),(761,1062978716488294539),(762,53330005139470),(763,1999019),(764,132506923630800),(765,1044962122311065775),(766,1121523864993988761),(767,136905506832562),(768,132506923581642),(769,113263389532307),(770,16242262139),(771,4722911482202070384665),(772,86322065752122),(773,797203662082244711),(774,15101305032),(775,14765531296),(776,1040432131049119914),(777,1843278),(778,1117005969500332110),(780,100061396860954),(781,1053968769125048378),(782,12953444512),(783,1040432131183337622),(784,106115422945458),(785,106115422896282),(786,103366643826827),(787,75264524642109967228846280),(788,1008911879848075289),(789,136905506963634),(790,1094504467595583658),(791,136905507012824),(792,4169450602749730758703),(793,1121528811789459601),(794,8117409653533988520076),(795,132504104689824),(796,16174817440),(797,136905506652337),(799,132506923376816),(800,1040432130981970062),(801,1121499673859113137),(802,846779546028032134),(803,1121528813870080175),(804,1117025214578606256),(805,15705161839),(806,35737282199569),(807,1035913683047768091),(809,12550815898),(810,15772238013),(811,136905372631185),(812,517946946456313882),(814,1008923428546789520),(815,55616491349509745386061958),(816,10804740110),(817,69823804902845401987997718),(818,1121529911569744025),(819,1116998270905163831),(820,132505379938511),(821,32437539381270),(822,129207784038539),(823,4722911454162376327200),(824,132506923581610),(825,4722659249284775673885),(826,126449676312647),(827,134156593750236),(829,4058747597217511890961),(830,531455546046693401),(831,35667554821614120783503385),(832,12685009038),(833,15839232117),(834,1085497268072218825),(835,4169428079254035374094),(836,1117027414004564156),(837,134155184119995),(838,1094498968694874259),(839,128656685785135),(840,106115489947808),(841,576496490391207965),(843,842273747645841542),(844,8855491124145817600118),(845,15705358447),(846,12886179873),(847,8486326530506415587462),(848,1008892084880678937),(849,1085495068109471920),(850,1094477526070509718),(851,1094477526070542490),(852,106115422830746),(853,15839494205),(854,833249501866549298),(855,7896026183556961853510),(856,129204428857486),(858,8154384215269987958920),(859,10402136086),(860,47830903504921),(861,1094498968359362743),(862,129758144315567),(863,1099011915513651410),(864,1999068),(865,106115221545117),(866,9150449853946866901047),(867,74960485068459932761382945),(868,1080990366889271354),(869,1053944575976980590),(870,1053965470590263392),(871,43432856993809),(872,702628616106106930),(873,316949224417041257691416559641),(874,1116998823010820256),(875,136355616964784),(876,106115422937263),(877,15772434602),(878,133605831123122),(879,43432856961041),(880,47832447057946),(881,9187564045423861039182),(882,16241320039),(884,1058456975657287850),(885,4464621008332886638617),(886,3570063135776119052114335925764128),(888,69520134534379144305860742),(889,1035929081647349934),(891,1040455772629557383),(892,9150666051479267770566),(894,136905507045596),(896,47832514355250),(897,134156258123989),(898,133606502310101),(899,8966135550998922846354),(900,132506990280809),(901,15839494315),(902,1121528814205984976),(903,544971293066526745),(904,101167352135815),(905,1008906376451637281),(906,134702188167317),(907,576527829895405623),(908,508942495779250208),(909,16712098012),(910,9187573055923462799573),(911,106114617417881),(912,1099011914909532372),(913,1040432681274515591),(914,72846488431799445993488416),(917,47833118097433),(918,129757137608891),(919,47832447057934),(920,15839494337),(921,792729753094414482),(922,576525631207882859),(923,9150449852304847995030),(924,12885696545),(925,106115422879904),(927,1117025214511497391),(929,136903963279560),(930,132506923581629),(932,1085496717980844236),(934,1062978719844114637),(935,15772385437),(936,16174940349),(937,15772434619),(938,14832697501),(939,8892393620046274076817),(940,15839494321),(941,132506923581646),(942,1085494518957547718),(943,1085494518957662409),(944,132506990485703),(945,132506990485680),(946,1094504467595583690),(947,133605831139541),(948,571983612963129092403693584416),(949,8707921672962987114699),(951,15034138703),(952,1044962121035997319),(953,15772385467),(955,846779546028187787),(957,127008760471623),(960,8929309628392195866825),(961,1094477526137757831),(962,1121502422705299632),(963,9187564043226314096814),(965,132505379938449),(966,136903762043084),(967,9150621006130567921774),(968,136903761952921),(969,15772385482),(970,74960116115567355575631904),(971,1089974476467519658),(973,544988887132012576),(974,1094478076094898330),(975,6493974576207536177288),(977,16376537276),(978,106115422945456),(979,134156258058449),(981,1121528264047395029),(984,132506990542993),(985,132506923434129),(986,123160135016604),(988,121510599155912),(991,106115422748817),(992,133055471313042),(993,9150666051479267909830),(995,16175038621),(998,16712081601),(999,131957033476281),(1000,4353949547791953354777),(1001,69823804902845401920643094),(1002,9187582063123053093072),(1003,133606434889911),(1004,16376103089),(1006,1062978718233125003),(1008,1116992773347090489),(1009,15033958433),(1010,4722803379867624931353),(1011,43433863675930),(1013,132502896590990),(1014,16174940336),(1016,132506923540685),(1018,806209208243904537),(1019,11745411214),(1020,1085463728604979342),(1024,8117414157133615882380),(1025,1802417),(1026,103366643761299),(1027,123158188490785),(1028,752161614132011022),(1029,1117025214578606255),(1030,1761376),(1031,98416425255046),(1032,8966135548799832473746),(1033,1040432681274695830),(1035,8523413684433464967302),(1036,1099005314953765030),(1037,4722659249284238778385),(1039,1099001468609331356),(1040,14362787863),(1041,1121528813870399654),(1043,4464404832252841951261),(1046,129206173704362),(1047,113259361722383),(1048,43433863675926),(1050,48384350765111),(1053,14362787959),(1055,103366643810479),(1056,136355684114619),(1057,136355684122812),(1058,1116998273120755879),(1059,4722803382616336891921),(1060,1094503917571063974),(1061,133053457809578),(1063,136355616964783),(1064,15772434607),(1065,102816082509966),(1069,968374537145409671),(1070,136905507045564),(1071,132506990379184),(1072,129756399468732),(1074,133603213631658),(1075,132506923581615),(1078,15906234534),(1082,1121528814205984944),(1083,134156593750204),(1085,133606435250378),(1088,1121502422638190768),(1089,134156257919133),(1090,1121502422369714342),(1091,136355549880529),(1093,134704335896755),(1094,12953518255),(1096,136902151168175),(1097,1089973376754573478),(1098,1121528814205788361),(1099,4169432588351288246319),(1100,576527830432440367),(1101,9150454358654328373400),(1102,114912791191690),(1106,136902151168176),(1108,1099011914909589718),(1110,1121530463808970936),(1111,85772310077578),(1112,128103306305670),(1113,8265136729060617158800),(1114,8892272009660383592600),(1117,136355684163772),(1118,15906332850),(1120,9150666051479267631279),(1125,8670811983992216232071),(1126,1094478076094898346),(1128,995384038737985674),(1129,136904030462136),(1137,1040432681274720431),(1138,4722911471757045719072),(1140,103366643802259),(1141,1761358),(1142,128658296397871),(1143,10469466139),(1144,85765866651662),(1145,16174817464),(1147,136905507012792),(1149,106115422896298),(1153,517946396499173398),(1154,549505682912428129),(1156,9150620988537844391975),(1157,1094503914685292727),(1159,576496490458308633),(1161,576527830432407599),(1164,1099011913835569335),(1165,463918595744325646),(1166,963870386016223258),(1167,130307631538351),(1169,25840670949393),(1171,833228057832972320),(1172,133606435250351),(1173,932341891634380939),(1174,113811198886023),(1176,1094498968627724434),(1178,16174678173),(1179,544971292731113504),(1180,1085497267669598384),(1182,136905506914492),(1183,136905507037372),(1184,75264598474127207283736750),(1186,15772238001),(1190,1121523314298642585),(1193,1085484071852146845),(1195,136905372786864),(1196,129205301272742),(1197,599219200853962171641084895246),(1199,12953321617),(1203,74958714018880024914288672),(1204,8707921652069984190620),(1205,9150404781668655431706),(1207,15906332826),(1211,136905372786877),(1212,932341341542989959),(1213,16107036779),(1219,126457662529583),(1220,15772115098),(1221,136345952133207),(1222,120958897053874),(1224,102816082436238),(1225,16107036719),(1226,132506923581627),(1228,1121528813870317752),(1232,1121529913046384852),(1238,15704481907),(1240,16241320023),(1243,1062978718568767627),(1247,16175038651),(1248,131955220668463),(1251,136351992701082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143a04ac1b904c5 0x25404bc21d0c52 0x1dba04ac10909a2 0x2c634b80b30106) (w 0x2cc09280010835 0x17a06cc1cb0d2e 0x24c17b87a50372 0xc40f48697015a)) (q (w 0x56a02fc0d90106 0x864469844b0d16 0xe4c0008125075e 0x72c02f81e9001a) (w 0x36604186970166 0x16f43e683f30dc5 0x72c1d7803101b2 0x2cc1c9805f0162))) (q (q (w 0xc429880830d2e 0x26243aa80e08063 0xc41e483b10ee6 0x7ac0e481cb001a) (w 0x132006c6970036 0x1cd42d0401b85ee 0xe0c23d40318b4a 0x20e15782b880bf)) (q (w 0x2c600087cd02b5 0x15b427c810f1245 0x6f405886e50a46 0xac06f85310316) (w 0x5ac25a82db01aa 0x72c3e683ff0486 0x5bc02240b1801a 0x14c447680b0808b)))) (q (q (q (w 0x208c0f5800d008a 0x1160f581cb0762 0xebc15083231331 0x5d433883f107d2) (w 0x7a400681cb008a 0x1e343c880b6808b 0x12e135804a8163 0x1d0a059c2f709e1)) (q (w 0x11ac1ba847504d6 0x5bc0f5819e81b3 0xbc25a40f3801a 0x3ce298800d01e6) (w 0x9b2091c2210969 0x704225802d0a5e 0x408f813b08ee 0x12d402f80df0162))) (q (q (w 0x3400181c90396 0x11407989c1031a 0xb60f4810904be 0x7a4016800f0129) (w 0x12a016c0f3031a 0x12e00180b104ce 0x40ad86e50b29 0x9b40c183d31102)) (q (w 0x11dc22589c10806 0x3cc0c6804b08f2 0x72c0e4800d008a 0x25a202fc48d03d2) (w 0x22c4033409582ea 0x2bc4d8857680cf 0xbdc0e080670936 0x170a033c1e90396))))) (q (q (q (q (w 0x15ec03380b18946 0xadc0c587e70b02 0xbc01580010716 0x2704001822b01aa) (w 0x120423c844b005a 0x29402f804b08ee 0x7a402280f3031a 0x5ac0e5800d0392)) (q (w 0x2540ed402d801a 0x41b684770902 0xb402f83850c1a 0x7a4022800d0396) (w 0x1f041888476805b 0x34091802c805f 0x42403585e8805b 0x8e011859e808b))) (q (q (w 0x12ec0078391016d 0x34016838f0006 0x3409181c903d6 0x14e43698534801b) (w 0x3c29d85330a02 0x170c018402d8b16 0x14dc1e2858b005a 0x82442083290762)) (q (w 0xc5c36c81f503ce 0x6e4036402d8396 0x1b64007802d0f4a 0xb41048620805b) (w 0x12e01686208063 0xf04021833f0a9d 0x16a435286f10d6a 0x3bc1bb8029010a)))) (q (q (q (w 0xe2c08e88af0282 0x123422480f50f6a 0x5f431284891086 0x81c287810902ee) (w 0x8ec11386230d22 0xc4025802d0db2 0x12a02fc5c30097 0x16da025c05f093e)) (q (w 0x12c2d385c310be 0x8ec113817702fa 0x1b642988031005a 0xc61c88026805b) (w 0xd2c1d4849f0731 0x1a2444682070062 0x924244848d06f2 0x158417889048097))) (q (q (w 0x23c01e405f8bba 0x17c21d86dd0902 0xeb41ff80070956 0x18740d6814107f2) (w 0xe442ec878e807b 0x177424f803d00c2 0x5f40cd83ff07f2 0x1a342b0403d835a)) (q (w 0x127c2ec849b0bb6 0x14400485dd075a 0x79c0a8819b007a 0x247c1fc817d040e) (w 0x22340d6886d07fe 0x22442ce802d0096 0xb643d1403d8b26 0xca4124893507fe)))))) (q (q (q (q (q (w 0x17e20385988097 0x224a033c20911e5 0x6e442e84fb0502 0x9243c281a10306) (w 0x170c24980b100ce 0xb401e85310b26 0x6ec025402d8412 0x14c4016835a8097)) (q (w 0x16c407402d807a 0x82c1b88478807b 0x1ae1b3847880cf 0xb2036c20906b9) (w 0x340f840958c26 0x2c61048885001b 0x37e11781790bdd 0x22079c1790d4d))) (q (q (w 0x3cc3ce40f58bde 0x476248866e81e7 0x1982006c00d03d9 0x48e04a8691009e) (w 0x90c07ac03501e9 0x4ce302878303de 0x12442b4869d04a5 0x85c3048231047e)) (q (w 0x8fc08f81008277 0x35409d80ad048a 0x7d430288cd0d4e 0x1cb209dc0930266) (w 0x5f410a869111a2 0x2b400280030266 0x21720afc13b0446 0x1814111815f02fa)))) (q (q (q (w 0x3d20afc6530276 0x181409d815f02f2 0x4ee24b819681eb 0x8520afc34708cd) (w 0x21742bc806380c6 0x52c298817d0276 0x1a94432822302c2 0x181407a80f30266)) (q (w 0x48c302886502ca 0x219411181650a62 0x3d630280f301aa 0x48e2a9847f0add) (w 0x13ba07ac0f50bb1 0x46608c851d021a 0x1a7412283851319 0x4ce2ec87390b26))) (q (q (w 0x4ee11f869111f5 0x4ce2ec81090266 0x10e20b0c02d05ed 0x1f34171416b888a) (w 0x5d601888a882df 0x1bc2093c161024d 0x21c18e4197800a 0x7060bf8642810f)) (q (w 0x1aba0e4c4a505bd 0x129c20c41d3865e 0xfd42f887ea83b7 0x12742e441e782d2) (w 0x12e02582f683d3 0x15a20e9c45903a5 0x4ec2ec41fb84a6 0x81e11f832c8277))))) (q (q (q (q (w 0xe8c2ce815f0b25 0x4ec3d281f5092a 0xcbc10384450882 0x5f4396413b8c0a) (w 0x23ec0bb813b040f 0x1674303850c8277 0x8860af896a8433 0x8b209dc13b0bb1)) (q (w 0x122c42e85ed02fa 0xcbc30284450486 0x2172111c59d0bb2 0x90c136848b0576) (w 0x1672112c44507a6 0x88e30282230bfe 0x14a116c2430915 0xd340e34053848a))) (q (q (w 0x1814216821703fa 0x7f424a81e10922 0x16fc2984259814e 0x176409984910346) (w 0x88c09d856903fa 0x47412c80f50a8a 0x176409986e101ae 0x4ec2b480f50a8a)) (q (w 0x14c28f40d78446 0x15142ec813301ae 0xc34156405381ea 0xecc1d6843f0bb2) (w 0x12f40ef818f029e 0x10b424a84b3038e 0x35e30280530b0e 0x68c298883f0bb1)))) (q (q (q (w 0x40c04f80a301ae 0x8c411b81a10202 0x4cc248825304ae 0x4cc413409f81d2) (w 0x28c04f85448147 0x7f42a2409f81ea 0x110a04fc09f01ea 0x27c2ec851f048a)) (q (w 0x147c2ec8245044e 0x14c2c38031013e 0x9c103409f8c0a 0x181402985870722) (w 0x27c2b485d911f6 0x8c411f81fa804f 0x27e0fa85d90922 0x27c49e8389103d))) (q (q (w 0x18bc47b878d06be 0x18ac22283ad044a 0x4cc01385d90b3a 0x181402985870616) (w 0x9c06a8228804f 0x13c2fa40278bb2 0x17641218026813f 0x14342d584f4804f)) (q (w 0x1ac429840a38b0e 0x161a06bc043009e 0x28a08ec2c50cea 0xe3409f813d0212) (w 0x1762051c095005a 0x98207ac0f50396 0x10c099c1ad0d02 0x13c298413b8146))))))) (q (q (q (q (q (q (w 0x1b5209dc0950276 0x43428f414f8146 0x28c4af418f89ea 0x68e47785568147) (w 0x53c09d810d03e5 0xbbc05184f50a3e 0x202400640a3805a 0x256c24980a30412)) (q (w 0x14c40c181a110ba 0x124c124888d04ba 0x43609d80a30412 0x924449863b04b9) (w 0x2c605180b10412 0x684160813f0329 0x1b404a8531082e 0x223405880a30296))) (q (q (w 0x28c45280a30412 0x1814011402d805a 0x12fc00586fc8047 0x5fc12185b300db) (w 0x18204ac18712ee 0x61c03640a38f16 0x1814059406d82fe 0x1b414f40b18afa)) (q (w 0xbac030413b805a 0x494043878d05f6 0x1d8c3f589770276 0x6640a88187084e) (w 0x1c04a817f02f2 0x1b412181ef03aa 0x4ee16080dc810f 0x25dc04382cf0af9)))) (q (q (q (w 0x25421381790fd6 0xfa2043c18702fe 0x17a4082414f819a 0x15f41798565032b) (w 0x109c0a78043005a 0xbcc1c680b0838f 0x21c04981950163 0x1fac021806d029e)) (q (w 0x5e40c3802d084e 0x6564bb809502fe 0x14400480a9072d 0x10c0588023032a) (w 0x24c0cc81c702a2 0x1fac213814f010e 0x5fc04a806d02f2 0xb417b8977030e))) (q (q (w 0x165c0b185788047 0xa3c050814280db 0x9ac13487030606 0x334212846d084e) (w 0xfa4213889d0006 0x21c1d78744810f 0xb4011820b030a 0x25dc0bc818702fe)) (q (w 0x1094238802d0276 0x21e0c3817f0046 0xe34016880703e5 0x117c350850e812b) (w 0x18b40c1819a8163 0x11cc00481730cda 0x4ee35f83ab061a 0xc409d86770a59))))) (q (q (q (q (w 0x4ee20b85310722 0x14c41c8873f0a59 0x105c2988929082e 0x109c44e83e88287) (w 0xfd40b481e70362 0x50c222813a829f 0xe442bc83910c96 0x143404c85448277)) (q (w 0x38c01580fe8287 0x13c04a416381ce 0x8f426341958a62 0x71e084821d08be) (w 0x16642bc835509a5 0xcfa0efc50d0b3a 0x9b421b82770f86 0x77a0f3c0310d82))) (q (q (w 0x71c01889bf0722 0x11ac19f41c78396 0x10dc23b41df8872 0x83c0efc1df066a) (w 0x2d41e18817025e 0x5aa05ac1cf0396 0x2d60e380b50676 0x90c2468183107d)) (q (w 0xe34007803102d7 0x2d61c68593016a 0x77430a81f503bd 0x27c0e1839103ca) (w 0x52c1e181cb0132 0x14340e585450792 0x9ec1e485930032 0x2d4239800f0a62)))) (q (q (q (w 0x90c4c64099871a 0x2660188099013f 0xb430f820503dd 0x52e1e881a8816b) (w 0x52c37c804b0935 0x10c41c6833b0786 0xe3419e80b5004e 0xfe40a4848c8097)) (q (w 0xc421f862b0096 0x20bc478404b8276 0x4a428441498aae 0x1b02094c57b0b0a) (w 0x12c04c80311116 0xf140f581e68297 0x49a0d4c3ff0806 0x3c29881950252))) (q (q (w 0x1844016838d0722 0x8c4126817902fe 0xc422281a9091a 0x10e402580990ece) (w 0x52429841298296 0x1e2c40381990293 0x1d44479817902fe 0x10420183c5091a)) (q (w 0x6a625c826d088a 0x6a410884030e61 0xe341c884b904da 0x1ec2d487670062) (w 0x12c04c81291022 0x6a60a58439088a 0x1a020e3c2491089 0x12340ac87510146)))))) (q (q (q (q (q (w 0x28e3af826d07fa 0x1842b480690f29 0x71c1248681100e 0x1be424683370462) (w 0x79c13380410806 0x6a405185b702b2 0xc41c68391088a 0x1c00284390ece)) (q (w 0x204403f807b0b52 0x12c04c814b0252 0x12e0b480148083 0x252034c04303e5) (w 0x14c40a3882f01fe 0x6c40c0817f037a 0xb4018838d0722 0xe340d8800f011e))) (q (q (w 0x1674273849a80f7 0x1aa411d869080ff 0x25600784d0811f 0x111436b83ff0eb1) (w 0x266020803103ae 0xffc03d86fd0c91 0x1a3402087670062 0x3ec403407b8132)) (q (w 0x58403f40998212 0x1c6c2ec838d0276 0xeea03fc0310082 0x16dc09d85d90082) (w 0x1ec1c681d7088a 0x1b1429e407b80fe 0x28e0a1810080ff 0x28a094c5b70369)))) (q (q (q (w 0xe34094845f11de 0xe441fc80388147 0xacc1fb870a8073 0xe603d80310072) (w 0x151203dc0310e35 0x17942c7850d0cfa 0x70c0e582130f4a 0x4a60078803013e)) (q (w 0x72c24681830029 0x4a404f824302ca 0xe34020803900f6 0xad415240398062) (w 0xae0c4802b07d2 0xe401884350459 0x12a020c031013e 0x12a404a407b8756))) (q (q (w 0xcfa04ac10907be 0x84c0638277017a 0x11241d6825d04da 0xfe420181830866) (w 0x183c246848b127a 0xe4018802d0492 0x1a044038068817b 0x2640824069849a)) (q (w 0x10c04980ab0e66 0xd8c0cd83c1067e 0x5f40c4886d0866 0x1a4246848b0806) (w 0x1041c6800f017a 0x200c0188039075a 0x200c03d40698062 0xc41c6800f00d2))))) (q (q (q (q (w 0x1b5c05140698072 0x1234243817f0882 0x1c6c1d6874f07f2 0x10c40ad407b8062) (w 0x163c03d83ab0bb2 0x2f403480390e36 0x164c018813b0082 0x247c3ac4069871a)) (q (w 0x1c642cc407b85fe 0x14c40ca87c70147 0x167410184e700f6 0x25c1c885790ad2) (w 0xc438d8215071a 0xbdc1fc86ca80f7 0x12341268254818f 0xe3404b813b018e))) (q (q (w 0x1b0421a81ef0126 0x31e018871b042a 0x1ee063807b0a19 0x247c30f8435090d) (w 0x2bc1c6800f0062 0x30405f8074818f 0x33400480610112 0x216c0bf86810be6)) (q (w 0x10cc071848d03de 0x1e4c3a783f9086a 0x2bc06383ad0d82 0x2f4034807b001e) (w 0xc41c683910082 0x35407940318072 0x1060b180f88073 0x67a030c0310001)))) (q (q (q (w 0x203c0b980698a0a 0x204c47181530152 0xe943b583e480f7 0x2f605385488113) (w 0x14842b5812109ed 0x195442e40bf81a6 0x42ec80c187f2 0x14c40a681e2818f)) (q (w 0x82c0bf8545002a 0xc42c3866503ea 0xeac2ad83e30562 0x5d42ec83e110ba) (w 0x33600080c7088a 0x68c085807509d9 0x1834317851b052a 0xe841d1839f070a))) (q (q (w 0x17641f0885d071e 0x1434000844502ea 0x1eaa03ac0c7019a 0x9241c5820f010e) (w 0x111423a83ab049a 0xc84050838a810f 0x21740668075010e 0x31c15885d907c2)) (q (w 0x4018844502ea 0x405085d880eb 0xe2c15880c0810f 0x42ec8321010e) (w 0x147c1548672810f 0x12441248569049a 0x12fc0fa80750b26 0x176449f8001010e)))))))) (q (q (q (q (q (q (q (w 0xedc31740758002 0x1d41c7839f0af2 0x125c2ec83ab0b2a 0xe9c0188587092a) (w 0x1c6c000844502ea 0x21e2ce80758002 0x31e02a80210f3d 0x18ba066c7d5091d)) (q (w 0x136c29840d387a6 0x3e61c7852c81c7 0x15f429880170e7d 0x5e07c838f130e) (w 0xe0c1c083d304d9 0x14c2085c80301f3 0x6b42a284f50cf6 0x68417b810d0372))) (q (q (w 0x21744d880010936 0x165400b817f0306 0x166a00bc8030216 0x5fc0c1810b90ba) (w 0x5c1c68586821b 0x151433f850c802f 0x21744d881f5041a 0x11e4016817f0306)) (q (w 0x11e2090c10d002e 0x8d400b81a104a2 0xe1428f82f70ad2 0x15a2090c1211006) (w 0x143411580d50e56 0x19c0bf81770aae 0x155a00bc017005a 0x5dc09080171096)))) (q (q (q (w 0x161c0bf818310ba 0x4f43074067871a 0x20844a685948243 0x11c2c381050d0e) (w 0x40c01c88208253 0x12bc24d8001020a 0x6ac40d85570252 0x100201cc0470812)) (q (w 0x3cc12188bb002e 0x414081882101aa 0xe041c281f311e2 0x16641c685870742) (w 0xbdc1c680470072 0x15a428f838f0af2 0x5e30683850d3a 0xbdc12b81f500ed))) (q (q (w 0x271a01cc69d0ad2 0x208406a80d10416 0x7cc08281030126 0x1a741cf83a3071a) (w 0x5c27a8025070a 0x68401c40478c1a 0x94023804300e6 0xe14306801709ea)) (q (w 0xe7c1d183a10702 0x8ac1278226802f 0xce01984a08073 0x184a023c1b10a61) (w 0x257c27a40738d9e 0x1ce1d1801700e6 0x1cc06a808f0345 0x1ce00b83a3070a))))) (q (q (q (q (w 0xe14039895f031d 0x131a00bc0170746 0xb4124826100ce 0x19e00b839f0746) (w 0x192c20487810b31 0x161c4d8860d0936 0xe841c6838f0af2 0x1ce000806705ee)) (q (w 0x5b401b802b0315 0x90c1c783f91312 0x14c416d85b08057 0x86201bc2431062) (w 0x1c844d0844105ee 0xe0400b806700e6 0x1fd42864077871a 0x178c01b80270a8a))) (q (q (w 0xd41a140378a16 0x85401b8035938e 0x34c121811f05ee 0xe1403b83ad0c26) (w 0x19c015860d073e 0xe34039838f002e 0x12fc01a858e8057 0x161a01ac24303ea)) (q (w 0x5c1cf80350056 0xae039838d00ce 0x109c0d881bd0291 0x47c1d0838f07fe) (w 0xac1c2801700ce 0x268407c83ac806b 0x15fc0ad84af0c5e 0xe041c785d9006a)))) (q (q (q (w 0xe340398067073e 0x12841f440358056 0x7bc37983d702d2 0x21742448215086a) (w 0x7ca01bc3ab07f2 0x47c0bf861301ae 0xe14015801700ce 0xdc48e4077806a)) (q (w 0xd41fc808900ee 0xe7c1d183a1071e 0x1cc00b8067023e 0xe1401581a3071a) (w 0xe3435c8586802f 0xae286811f0346 0x12341fc83ff0b61 0x417b8017071e))) (q (q (w 0xd61c685871362 0xe342c389b10035 0x15f41d7875a806f 0x1da4056827c80cf) (w 0x1964087854b02a6 0x53c1d885830a4a 0x1ce11882f700ce 0x153203bc15312b1)) (q (w 0x14b42da80770cb2 0x102429880730afe 0xe3c3098417081e 0x8c401581a3071a) (w 0x157a01ac037006a 0x1024298855d029e 0xd42aa8417081e 0xd62b4838f006e)))))) (q (q (q (q (q (w 0x18b414c82710b29 0x5fc0c380d70f26 0xe342c3801702f2 0x14c201bc613006a) (w 0xdc20b852d1252 0xde3098035071e 0x176417b84af0935 0xd400b838d0e36)) (q (w 0xde1c780370afe 0x1ce021804f0465 0x46403bc2f90959 0x17642bf86c68113) (w 0xe3c0f9808907ee 0x1234015838d0b0e 0xdc2458449127a 0x1ca015c035002e))) (q (q (w 0x1234015817d0306 0xae00b8613006e 0x5fc49c403787fe 0xac01b848d0e0a) (w 0x226a015c017006a 0x5c09040358306 0x19ac28640378056 0xb401b850b0a3e)) (q (w 0xae2ab838d0056 0x1b7c27a81350185 0x15140168569022a 0x5c1c780d50af2) (w 0x183c2b440378056 0xdc39581010212 0x14341c68587002e 0xde1c68587098a)))) (q (q (q (w 0x131a039c02d02b5 0x4dc49e802d0496 0x16c2044c0170496 0xe3c3e3874f0bb2) (w 0x161c01b8461002e 0xac04482f7071a 0x23e48185148113 0x243a061c4610fa1)) (q (w 0x160c2da83f10d56 0xe3c20480c30ae6 0x23c2bc82f7002e 0x179c04486670036) (w 0xdc1c6858708c2 0x4dc263408f871e 0x764015808f0496 0x764107408f806e))) (q (q (w 0x112c1fb826c8187 0x34e00b848d011e 0x15f206bc4610035 0xec406b857f0c4e) (w 0xe342c3838f01a6 0x23c1778089006e 0x14b406b40d38056 0x99c03583d507a6)) (q (w 0x161c1c780c301a6 0xbbc0448037071a 0x144a035c08f0056 0x184c2048571121e) (w 0xd9c1b740d385ee 0x35c0698067057a 0xe3c03582310906 0x22401b838d0b0e))))) (q (q (q (q (w 0x1ae015808f05de 0x8c406988ad00cd 0x5c035848b0186 0x224015808f05de) (w 0xbdc24d838f006e 0x1184044800105de 0xac1c68587006e 0xbbc01540378aae)) (q (w 0x2340c480fe80cf 0x20241e3406b889a 0x13a416b828d023a 0x14c41d28287105e) (w 0x1ccc1b4826d00ee 0x184c2bf80fb1002 0x1d3c0c1818902fa 0xe341c787c7050a))) (q (q (w 0x19c01580370262 0x5c2458449091a 0x5c246848b00d6 0x93401580370262) (w 0x1d3c2d840378056 0xe3c49e89b10f8e 0x19c17b838d0b0e 0xac00b803700ea)) (q (w 0x41a015c02b049a 0x72c00f4037809e 0x7e00b802b013e 0x19e00b816b0055) (w 0x184c1c680370a61 0x90c246896f01aa 0x7c033802b002e 0x7e1058722802f)))) (q (q (q (w 0xae0c2817b1199 0xde2c580310bbd 0x12da033c6910455 0x1b842a3406b870e) (w 0xfc43a6874880ef 0x12fc1b384748113 0x17e2047c4450cca 0xd242e8409f8256)) (q (w 0xf3c2b8838f0ad6 0x15d400f85070ee2 0xb422e856d08a6 0x15b400f85070226) (w 0x13bc229857508ba 0x1fdc298401f805a 0x7c02b838f024e 0x159c22e856d02ae))) (q (q (w 0x6a00fc02d0012 0xb404b401b805a 0xb41c781268187 0x15bc17b889881a7) (w 0x14c206bc02d0246 0x35e00480d704ca 0x240a8816912f1 0x34c29840d781ae)) (q (w 0x138206bc0d701a7 0x544184405d80ba 0x7c06b80d301f3 0xa341df401f8012) (w 0xafa069c00304ce 0xb42f440d7805a 0x35e06b853081ff 0x35c07ac0f50001))))))) (q (q (q (q (q (q (w 0x35c383812481af 0x22ba06bc005075a 0xc3c2f6831f0c6a 0x72c01586a50ca6) (w 0x3423683b11232 0x35c0ab87710dee 0xb407c800f028e 0xae1c78003000a)) (q (w 0x1bdc1d882150f05 0x35e1c7800f005a 0x14c406b85df0835 0xac07a802d05ee) (w 0x193427a402b81f2 0x4160b6802a81f3 0x20c1f484210609 0x20e1c782c9051a))) (q (q (w 0x3542c386b90a19 0x244213817f0456 0x1cda048c00f0696 0xf840484107805a) (w 0x4c082808305aa 0x3c07f8593020e 0x9e43b8838f00ba 0x4e37b802b02ae)) (q (w 0x4c00683cf0b9d 0xb417b81570ee2 0x3fc0018005003e 0x4e1c7802b00ba) (w 0x242c329824101c1 0x1400185430396 0x1e0a009c02b0026 0x1652015c02d00c6)))) (q (q (q (w 0xb417b80011226 0xae01585310bbe 0xac3b882f5110d 0x1ecc2cc405d8026) (w 0x212400080e509b6 0x55c13c805d01ae 0x1400f85310056 0xf6a015c0130006)) (q (w 0x177c34c405d81a6 0x1fe407a805d0ee2 0xbdc01581511196 0xae0098057005a) (w 0x33c096871508ed 0xdac1ba405d81a2 0x8402e837106e6 0x7bc00185170026))) (q (q (w 0x86015820b015a 0x6a02ec38f00dd 0x30a00dc1cb024a 0x16f400d4063871e) (w 0x17400882d48037 0x26540de826b054e 0xebc00d82f50cae 0x15c001802d0396)) (q (w 0x4601580130042 0x6e0de88bd0ac9 0x3d41d689310165 0x384120822702da) (w 0xc002802d0ca6 0x4c008801b0b7a 0xf3c0fa80a28023 0x440ab8771001a))))) (q (q (q (q (w 0xc002801f00c6 0x264429880210056 0x3a008c01300ae 0x1d4039401384ca) (w 0xf3c3b8401b8022 0x9ac1ba84768043 0xb5438882a7086a 0x21241e5889705ae)) (q (w 0x9e43b886f707a6 0x1400f81a702ae 0xe5413285310006 0x1762c389b109aa) (w 0x362031c0210b31 0x1f3c1c78723125a 0x841c8877107a6 0x10d423b406f82ae))) (q (q (w 0x1bc37b815703da 0xc002801f124e 0x4c06182650a62 0x18e1c780630722) (w 0x161c4d8826501c5 0x1400f807500c6 0x16641c880110006 0x8c0ae40218042)) (q (w 0x1c44008800503aa 0xffc23884228047 0x8c01682c101ba 0x170427240238722) (w 0xbdc1de839d0692 0x8c17a82d7005a 0x161c0018005003e 0x4c06182650a62)))) (q (q (q (w 0x1442031c38f0722 0x1be2c383491226 0x49403789130b3d 0xbdc1a08477088e) (w 0x244a037c075005a 0xe7403a859f08ba 0x19a403181f500de 0x99400985310186)) (q (w 0xb5c1c880110b0e 0x8401682f70046 0x4c2794023871e 0xe3c01083910b0e) (w 0x171c01682f7073a 0xba2031c0210046 0x6a031c06308ba 0x6342de80630722))) (q (q (w 0x1632031c0210046 0x6342de801b0e32 0xe440fa80210046 0x6c02e858c80df) (w 0x15c01180210722 0x1bc01080230b7a 0x6a02bc18d00c6 0x167c1c8858908ba)) (q (w 0x16f4298838f00ae 0x6e010802304ca 0xc00d8391003d 0x4c061401b800a) (w 0x3a009c38f0036 0x7d4101850d0ba6 0x5dc36b401b810e 0x4c1f883e90eca)))))) (q (q (q (q (q (w 0x3fc39240218002 0x1400f838f0f66 0xfc401082c90006 0x4400f80870036) (w 0xc000838f0062 0x1652002c0f5000a 0x16641e583cd0ee2 0x161a002c087000a)) (q (w 0xc400d859301d6 0x21c2b48005071e 0x125401682f70002 0x141c8802a800b) (w 0x21407940058026 0x6e0e586bb1262 0x8bc4668681032d 0xa8c168800907c6))) (q (q (w 0xc400d83ab000a 0x1ba200fc1cb004e 0x72c03e819702e2 0x3cc018801b0756) (w 0x7e00f81cb004e 0x243128187136d 0x140e58027003e 0x5a4013401f8002)) (q (w 0xe3c05a4021839a 0x7c03a80050d3e 0x2400081cd0042 0x125c2e64021800a) (w 0x16641e68595092a 0xe9c04383e907e2 0x73401383ab0b2a 0x7c00280210012)))) (q (q (q (w 0x57c34086828047 0x164c01882d10b0e 0x7bc34f838f03ea 0x7c0438005092a) (w 0x73401383e10756 0x1b6c00280090046 0x8400481cd004e 0x3e2010c001000a)) (q (w 0x80c37585990632 0x14c4007850d0136 0x40188587071e 0x20b40cd4023810e) (w 0x8c013c05b02e6 0xa8c1c785930e72 0xb401080f50ad2 0x182c0cd4021803e))) (q (q (w 0x1ae2015c05b02e6 0x143438785570436 0xac02bc0090152 0x21c010800507da) (w 0x8c00080310b0e 0x15a41c785930e72 0xae016801f01ea 0x161c01680570ad1)) (q (w 0xa8c3ee4057810e 0x84002802b00ae 0x1ce401180010062 0x3d42b4838f0b26) (w 0x1662015c02d003e 0x1654011802b109e 0x1ce407a856900ea 0xb400f838f0b26))))) (q (q (q (q (w 0x1d9415180568047 0x1ce40188021000a 0x8c016838f0b26 0xfe400f800101ea) (w 0x16c144400581ea 0x9bc26b401f8006 0x118401885868043 0x166a011c45b0b36)) (q (w 0x15e22d802b8062 0x4aa02ec2c102dd 0xb441f540638c7e 0x18c26e406f8336) (w 0x1ce016856880c7 0x10f203ec1b105fd 0x151a041c3270636 0x128c2a34085802e))) (q (q (w 0x126c0f080878a9a 0x181429b85871362 0x142c09786230386 0x8340b68317005a) (w 0x9740fa817d1086 0xb411f884b02ee 0x21e37080868123 0x24406a802d1239)) (q (w 0x210c10686910212 0x212c0bb825d02fa 0x12c2048c23f005a 0x24409f85310a16) (w 0x210c084825d041a 0x212c0be869102ee 0x246097823f005a 0x17dc0bb84451135)))) (q (q (q (w 0x131a051c23f005a 0x8fc01682610382 0x1cb449e80348167 0x1da01ac23f005a) (w 0x46c2d340c38442 0x1c042a340cf89fa 0x30c06785d701a3 0x16dc24481c30882)) (q (w 0x60c06a82270bc6 0x1efc34881f5041a 0x97c130863700ce 0xb400b823f0b0e) (w 0x33e295810280cf 0x42400b80c30b0d 0x8342f181f500ce 0x57c06840c3805a))) (q (q (w 0x30c06a86230386 0x178c0fa80170b0e 0x1da061c02d041a 0x16dc35480d511ca) (w 0x1a2c3d185f706f2 0x8fc2c380c30882 0x19c084802d002e 0x259c2a840c3841a)) (q (w 0x14c42c3820d0186 0x4e4084812f005a 0x1b8406740c380ce 0x5dc35480d5005a) (w 0x42409c80c30f4a 0x19e097858700ce 0x1e940dc88b30069 0x28c35480b3002e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb201ac09100ce 0x1ed4077824f0052 0x21740c4837904b6 0x24f404380ed0282) (w 0x1aa406a82130f9a 0x2cc0848035002e 0x24403380a3044e 0x1dc0168587047e)) (q (w 0x2cc354810901aa 0x24400b80670146 0x164a014c02d0b0e 0x16ba01ac5990946) (w 0x1262c280491236 0x18e2033c861084d 0x1f3401688f309fe 0xbdc3e681b680ef))) (q (q (w 0xd600b8035002e 0x126a043c1c50da1 0x1540624091806a 0x23c007820e80ab) (w 0x12240c18403107e 0xc40148243045a 0x25422f4031802e 0x1641c94095872a)) (q (w 0xd438b40a3801e 0x30e316859a8167 0x1132062c3ab0b35 0x10b41d840cf885a) (w 0x34e21a859a81a3 0xe6206bc03504ad 0x11142cd40d9806a 0x3ae224859a81c7)))) (q (q (q (w 0x1192077c03508d1 0xd41cd40f3806a 0x3e60e5859a81eb 0x166a07fc4470b35) (w 0xd41294103839a 0x41e21683ae820b 0x166a087c6a50b35 0xd420f41138e3a)) (q (w 0x46621688ba822b 0x210a08ec8cd0b35 0x23dc2cd411f885a 0x48e25f859a8243) (w 0x392093c9410b35 0x10b43cb40e5885a 0x49621681248253 0x166a05dc0bb0b35))) (q (q (w 0x21ec2cd412b83ae 0x4c635f859a825b 0x1da209ac035043d 0xd44234137806a) (w 0x286050859a8273 0x166a09dc7d70b35 0xd4349413f8c5e 0x50e01a87e48283)) (q (w 0x166a0a3c03511c9 0x10b4000414982ea 0xbe216802e8003 0x166a0a5c71b0b35) (w 0x1ac2cd40c18182 0x23e047859a80d7 0x13200dc01b0b35 0x166a01ac035085a))))) (q (q (q (q (w 0xc42cd404d8106 0x20e22b80908063 0x164a0a6c57d0121 0x1a3c04841579316) (w 0x576208853082b7 0x165a0b0c0230121 0x39c07d416392f6 0x10142a640e79002)) (q (w 0xde407a40fb8a96 0x446088808482d7 0x14fc12581b3001d 0x14620b6c0170e26) (w 0x212088c16d0222 0x4460888503022e 0x444275811b0109 0x4462098090810b))) (q (q (w 0x167208dc0170b25 0x2fc0b6c569037e 0x6f40dd86850eaa 0x1214075885f0cd2) (w 0x46e08d839501c6 0x105c06280530121 0x10aa024c5850092 0x11ac0b740538602)) (q (w 0x5c62be84250582 0x1ec20b9c1bd0bd1 0x9b444180bf05f6 0x42431c83ff019e) (w 0x5d60ad8530819f 0x201a0bcc243023d 0x15941c9417b849a 0x17a41ff8017037a)))) (q (q (q (w 0x60608480170c72 0x5ee00b824902f5 0x201c01f88010081 0x123c19583910cba) (w 0xe1c40340418212 0x1fb43b180cf0082 0xffc015817302f2 0x6040bd80170c72)) (q (w 0x1f3434e40418212 0x42a067c041049a 0x159443a857d006a 0x33c05f81bd00c6) (w 0xffc01180410f9a 0x18cc1ea8052817f 0x1f3405f85e907fe 0x5d2020c0170082))) (q (q (w 0x33435186690362 0x112c000802308d6 0x14e1ff810b091e 0x2fe43a81b10f0d) (w 0x14c0b782c1029a 0x8c0ec874f01a2 0x9341ff810b0002 0x41c044814c80a7)) (q (w 0x401182c70113 0x14c12683ff0216 0x222066c16f0582 0x9341ff810b0002) (w 0x2272044c16f0582 0x10bc4a281590006 0x2fc3aa81b101a2 0xb04066808910ea)))))) (q (q (q (q (q (w 0x42c01181d902de 0xe029824d07fe 0x1d5419188950299 0xe2400185bb058e) (w 0xffc085800100a6 0x1d72001c24d0046 0x93408c40538ec2 0x7f40af40898006)) (q (w 0x1842c985690b0e 0xe140118091019b 0x9342448441091a 0x213c29888ed07fe) (w 0x33e001859d0006 0x19a406980490a61 0x14c2c381b105ae 0xac3ab89350d0a))) (q (q (w 0xffc244806b12a6 0x19a40ad4049849a 0x254c49a80470d0a 0x8c0678049019a) (w 0x12341c2806b0006 0x93404484890882 0x24dc2b4404787fe 0x19a41dc84228093)) (q (w 0x242420a81390b0a 0x1242d785a709fa 0x14c433880c3074e 0x6840de81b102ee) (w 0x8c0ec804700c6 0xde403580030082 0x934044848d070a 0x19a001c07707fe)))) (q (q (q (w 0x23cc109813d0f6a 0x6ec3e683ff091a 0xc0ec82490c72 0x1264778658808f) (w 0x14e0d8815d0121 0x52033c1671255 0x40b0406b82ca 0x23b416d853080ef)) (q (w 0x2262ad87530486 0x6c4433806b0c35 0x1dc04484150a62 0x5ba035c10703b2) (w 0x219c0b884270f4e 0x105429881b11016 0x15b2044c3ff0826 0x22432785230b22))) (q (q (w 0x1ac08380470006 0xbf43da406b80ee 0x25dc068809f091a 0xffc05f83cf0e1a) (w 0x1fc082855280ef 0x5e408c82310092 0x1dc1ff8041008e 0x1260ec800300d6)) (q (w 0x5ba035c1fd01e5 0x52c03a800b0222 0x167403585688017 0x10941e580470046) (w 0x1d44085407587fe 0x180c0e8407787fe 0xb041d6804d0182 0xadc0b7812b0716))))) (q (q (q (q (w 0x52c07180770b76 0xffc0ec807510ea 0x13610b80490006 0x6f408d806d0a61) (w 0xf643f880470362 0x1243da810b056e 0x123424483270716 0xc1ff804d02fe)) (q (w 0x5fc384806a809b 0xffc4df848d0ac6 0x14c384406d8046 0x158c2ae85d900d6) (w 0xe2c15b816c80a7 0x14c1218489064e 0xc020802307fe 0x14e026806d008e))) (q (q (w 0x21dc098817f0dad 0x1fc41c580eb0636 0x124001806d00a6 0xe0238569009a) (w 0x90c0bf800b0ab5 0x134001810b12ee 0xe024802307fe 0x109c16b804102d5)) (q (w 0xffc24387a302fe 0x5c2c980030882 0x2e1fe81928007 0x242011c3d3027d) (w 0xd1c0ed4041880a 0x101c2ca404783fa 0x13605985868093 0x151a029c0410b45)))) (q (q (q (w 0x151a035c02d0006 0x168c202802d009a 0x1ac09786cd0b42 0x1b3402985a0809b) (w 0x4bc016854700ae 0x10a2026c04d00d6 0x1c040e182290462 0x15e1d6812a80a7)) (q (w 0x10a40d0823100c5 0x9b2031c1fd01ae 0xfd435e406b81fe 0x31411c867080db) (w 0x1de081800880eb 0x5e203fc02b0725 0x1b0a044c3f110ea 0x404477871f0d5a))) (q (q (w 0x1ba04fc499038a 0x3a037c0c502d2 0x5c04b40b3802e 0xa443dc83fa817f) (w 0x48c2fb808f075a 0x38c0a581490242 0x5a40c180c2811f 0xb443f5406f80de)) (q (w 0x1b60b4814f00da 0x1b8402180d510a5 0x177404840438e5e 0xae01580ba8183) (w 0x3ea023c453008d 0x404140bb8dc2 0x20e20a85308003 0x1c42e5803b0011))))))) (q (q (q (q (q (q (w 0x154154821d0212 0x166202ac3950bd2 0x8aa038c5790812 0xdf2061c17702fe) (w 0x1c2066c531082e 0xe44066864b029e 0x1840484071865e 0x33e0a98818819b)) (q (w 0x18441f480330eb1 0x69403240338c82 0xe4403f81f106a2 0x1c40664065871a) (w 0xd3c1a983ee819b 0xb7426980f50c62 0x14c40b4803281a7 0xce1ee83f901a6))) (q (q (w 0x17ec067846d00c9 0x1dec08a406582a6 0x14c402781a7058a 0x1c401980d100ca) (w 0x1654039844f0b3a 0x33422d854508ae 0xb741c6839100fe 0x5ac246403391d6)) (q (w 0xb1c16b897707fe 0x113c2ce80330b32 0x1fc06684570b2a 0xd42019c38d0722) (w 0x1fc006c153001a 0x3c105838d0722 0xcc286404f871a 0x4288404f809e)))) (q (q (q (w 0xcfc040802e8003 0x174c2fe836504fe 0x400780af0416 0xe341c8807f009e) (w 0x242000c03300e2 0x40388061006e 0x4dc118811e805f 0x3c057891f00e6)) (q (w 0xbc1c6839100fe 0x6019850d0002 0xe341c8834500fd 0xe342c98001019a) (w 0x2c41ef84d08003 0x6bc0d685e8805f 0xe34474800e8067 0x240d780c6806f))) (q (q (w 0x3c08488070bd2 0xb43488128809f 0xe4403f8109009e 0xde01b838d0002) (w 0x1ddc40387bf01b5 0x3c0008109006e 0xcc1304037871a 0x6bc2f440658212)) (q (w 0x41c6800f00ca 0x17a401f880680e3 0xe34000800f00ca 0x32c0128754807f) (w 0x17a404580710156 0x42401b803f01ce 0x3c0328807009e 0x9b201bc38d0002))))) (q (q (q (q (w 0x26415b8025011a 0x12ac02a804501ee 0xdc003803b00a2 0x19440385e900e2) (w 0x3c40680010212 0x21c1764007871a 0x424118873b048e 0x3c019802d010a)) (q (w 0x1840038739004b 0xe34000880d00fe 0x25404b40078722 0x1c4068001071a) (w 0x1e02c84508003 0xa2019c5d90121 0x5f408e40378002 0xc612184890062))) (q (q (w 0x161a01dc06f0a61 0x14341a4803f8002 0xc60718030808b 0xd2022c0450b25) (w 0x242027c00101ca 0x5c022405189aa 0x156155837e808b 0x165c137854102b9)) (q (w 0x1c941f8833301a2 0x76c2cc814305ae 0x16624b80730406 0x50c1f882d70e49) (w 0x76c2cc869b00c3 0x125c02c85690406 0x167404d8045005a 0x13c01f800101ca)))) (q (q (q (w 0xb240bb83e880b3 0x1c604483f10e4a 0x1c9408382c90c01 0x164a038c3f100e2) (w 0x9bc0e9405980b2 0x34434d86630103 0x1664481855700e2 0x76c00085870a8a)) (q (w 0x39402287e1092e 0x1512038c0010a16 0x240c2ab408583fe 0xa42b440878a8a) (w 0x1c404280870113 0x16402783930a16 0x13e2c9859d0002 0x13e02781170b25))) (q (q (w 0x24401f84530b39 0x13c02cc07f000a 0xb410a807c80e3 0xb5c03a859702ba) (w 0x42c385990286 0x80c022849903b6 0x80c0304075892e 0x161c03a85990d36)) (q (w 0x11424c81db0002 0x167403984970406 0x25c2c9804f00e2 0x843e94061805a) (w 0x1662010c09d018a 0x16540778003079a 0x860ff80450042 0x1512038c0c50cc5)))))) (q (q (q (q (q (w 0x1784027859d0042 0xcc00080610b0e 0x403085870bc2 0x16541da84548043) (w 0x151426b826f00e2 0x42c3850b010a 0x84030804f0b3a 0x151400181628067)) (q (w 0xe019802100c2 0x14a010c0610a89 0x142c2ce80210d6e 0x1f8400180010b0e) (w 0x4001808900c2 0x5c2c981170b26 0x41c940038a1a 0xd422c803e8043))) (q (q (w 0xde406c85928067 0xd600180450296 0xb1c45680ff0cd1 0x5c0198034808b) (w 0x38c1218200809f 0xd82029c0030002 0x7427a406182a6 0x57432689930b2e)) (q (w 0xc03980610a62 0x7600085870136 0x1a6c2ca886700bd 0x41c2ca808300bf) (w 0xd200ec04f003a 0x155a00ec01d002e 0x26c2b485450bd6 0x9cc14e806a806b)))) (q (q (q (w 0x58c062812d0256 0xe4c001820f008a 0xd4107808f0002 0x13c0008587003a) (w 0x2da00ec0170006 0x251423e403581be 0xb3416483c301a2 0x102c2cc82c7079e)) (q (w 0xfc04d80610a62 0xfe00180010726 0x23b202fc10700bd 0x17c29885bd132a) (w 0x74027803f020e 0xd64340403f802e 0x428581650252 0x255c0bb812880bf))) (q (q (w 0x13c001899312ee 0x23b4083899480c3 0x17c29880610b7a 0xfe01f801d009e) (w 0x3e400980350c3d 0x14a01ac0030002 0x7401a8053841e 0xd60008393007e)) (q (w 0x400d80c50b2d 0x1142cc405f82ba 0x14c4205805f041e 0xfc00e804f006a) (w 0xd600083930006 0x400d813b0759 0xd401f801d00a6 0x6c4025401d802e))))) (q (q (q (q (w 0x7605f801c806b 0x264c2ab809f0a61 0xc3e680290a8a 0x13c01680010a16) (w 0x6440ac4029803a 0x44c190832501fa 0x22d40c483c70ab2 0x109416682cf0cd2)) (q (w 0xb1c4bb81bb0586 0xfe0168003079e 0x191c0ae81270b2d 0x264c01d4045805a) (w 0x11401f403b82c6 0x41c980290076 0xa6027801d0006 0x7201dc1ad0095))) (q (q (w 0x16f2001c0030f9a 0xc01685dd0076 0x5c014804f003a 0xc017801c8007) (w 0xb4a001c50d002e 0x54c03680d10362 0xb4448f86bc803b 0x2302014c1530fee)) (q (w 0x3c00e802901a2 0x18c2b4401d8006 0x8400e85450b3a 0x198c18382d28053) (w 0x16742b481fd0362 0xa40688545014e 0x42c38003001e 0x1662014c021003a)))) (q (q (q (w 0x15142ce8569008e 0x740008587092e 0x164c01480330042 0xc105800c803b) (w 0x67c1688944801b 0x1a02014c1690332 0x1512017c65505a2 0x342c385570086)) (q (w 0xc007801d0002 0xfe00685448077 0x240c0fb81f90629 0xfc05381c50ad2) (w 0x118c24c84970766 0xec1ee80010b0e 0xc0078033003a 0xf0c1a080808077))) (q (q (w 0x3440b183cf00ba 0x7400685870076 0xcc001800f0002 0x82006c7e30042) (w 0x21440074007800e 0x7600681070006 0x400681250299 0x1e42010c01d135a)) (q (w 0x6c442780dd0016 0xb040068003001e 0x10342a5400b8042 0x302010c0bd014e) (w 0x49400e89ad0016 0x2e00b8001001a 0x41bd400d806e 0x3438f800b005a)))))))) (q (q (q (q (q (w 0x36a006c00b0006 0x1c00ec0030e3e 0x1e00b800b001a 0x134006802500c9) (w 0x1c4d6800b0006 0x1e00180b3002e 0xbfc081817700d1 0x12bc005c20b11c6)) (q (w 0x1c000883b02a6 0x502006c003001e 0x151428f859d03fa 0x1ec0208524804b) (w 0xd1c0ed81f50e46 0x42c385270a52 0x3c003856900fe 0x8d40e440338006))) (q (q (w 0x1ea01dc5210b46 0x76c0b180ad03ea 0x16640ab8091026e 0x42c38033046a) (w 0x155c0ce803b001a 0x3c003856900fe 0x3c0a9800b0006 0x2e003807f0006)) (q (w 0x15a4012c0250aad 0xb3c2ac40338016 0x1bc05d82c7079e 0x3400580910066) (w 0x42c38003001e 0x2e0d1800700fe 0x148c29381e90a51 0x4040498134801b)))) (q (q (q (w 0x213c0d1800d046a 0x36001800f0aae 0xeb403380770055 0x23a015c06d0362) (w 0xc10580070002 0x2c012800d801a 0xd430d40258ad2 0x842dc40338d92)) (q (w 0x434001800f0096 0x20ec04880250066 0xc007800b001a 0x1c2b480010b0e) (w 0x2c00286188017 0x1fc00085870346 0x2a405a400b800e 0x1fdc02d80090206))) (q (q (w 0x3c0a9800704ca 0xf43fb400d8006 0x82c00988e31026 0xc0078153001a) (w 0x860038058801b 0x9600485c5004d 0xa40a880030152 0x40c01240278bba)) (q (w 0xa40a8800703de 0x1662012c0270bba 0x3c42780210092 0x1c03f800d0006) (w 0x400280508043 0x16003807f001a 0x1c001802b0049 0x841058013000a))))) (q (q (q (q (w 0x1fc001800f001a 0xc4c02a4005800e 0x20d43cd81470506 0x20842ce81570666) (w 0x161c2f085930a8a 0x1400580e90002 0x1d543c88022801b 0x1c001814b050a)) (q (w 0x15a009c00b001a 0x4c00380e30142 0x1f8c0058005001a 0x740518132800b) (w 0xc00780010212 0x2c41081008017 0x4002802d0346 0x14001800f0e3e))) (q (q (w 0x1fdc05484e2800b 0x40a98011021e 0x197a005c0070006 0x26443ec8079028a) (w 0xe40cd83570172 0x5941218155100a 0x1fc00580010422 0xc0078007000a)) (q (w 0x9040aa86448017 0x1c03f80a502ca 0x2c001800f000a 0x3600380308017) (w 0xeb2005c0050016 0x400d811d005e 0x382000c165000e 0x54061817f11d2)))) (q (q (w 0x1fc0b28001003e 0x14001800f000e 0x3b406440118016 0xc142848d01e2) (w 0x2403480190482 0x90447483570422 0x400a8183014a 0x2c008816500fe)) (w 0x1c001800f000a 0x1401b8005001a 0x2e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h79 h84 h86 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1412,(R u86 Z2795 86),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R Z1796 u97 97),(R u126 Z3220 126),(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2056,Z3922,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u126 Z2367 126),Z4110,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z172,Z1479,Z2897,Z172⟩,⟨(R u15 Z525 15),Z1888,(R u63 Z3271 63),(R u15 Z525 15)⟩,⟨Z791,(R u98 Z2154 98),Z3952,Z791⟩,⟨Z1182,(R u111 Z2463 111),Z4136,Z1182⟩⟩,⟨⟨(R u86 Z293 86),(R u86 Z1534 86),Z2965,(R u86 Z293 86)⟩,⟨Z605,Z1958,Z3582,Z605⟩,⟨(R Z825 u79 79),Z2223,Z4038,(R Z825 u79 79)⟩,⟨(R Z1233 u84 84),Z2636,(R Z1233 u84 84),(R Z1233 u84 84)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1656 u95 95) u128 128),(R u63 Z3037 63),(R Z348 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),Z2021,Z3866,(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,Z2257,Z4062,Z1023⟩,⟨(R (R Z1364 u31 31) u155 155),Z2732,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1427,(R u63 Z2814 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R u98 Z1828 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z455⟩,⟨Z777,Z2080,Z3928,Z777⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u126 Z2375 126),Z4115,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1496 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R (R Z191 u66 66) u84 84)⟩,⟨Z541,(R u34 Z1910 34),Z3317,Z541⟩,⟨Z796,(R u98 Z2161 98),Z3959,Z796⟩,⟨Z1192,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4153,Z1192⟩⟩,⟨⟨Z310,(R u126 (R u86 Z1541 86) 126),(R u126 Z2997 126),Z310⟩,⟨Z612,(R u111 Z1986 111),Z3635,Z612⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2230,Z4044,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1273,(R (R Z2646 u119 119) u123 123),Z1273,Z1273⟩⟩,⟨⟨Z384,(R u98 Z1736 98),(R Z3096 u188 188),Z384⟩,⟨Z671,Z2031,Z3900,Z671⟩,⟨(R u86 Z1053 86),Z2262,(R (R Z4069 u45 45) u109 109),(R u86 Z1053 86)⟩,⟨Z1370,(R (R Z2750 u119 119) u125 125),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1442 u84 84) u90 90),(R u63 Z2821 63),(R u65 Z118 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1839 98),(R u63 Z3232 63),(R (R Z510 u66 66) u90 90)⟩,⟨(R u15 Z781 15),(R (R Z2115 u97 97) u109 109),Z3934,(R u15 Z781 15)⟩,⟨Z1139,(R u127 (R u111 Z2425 111) 127),Z4122,Z1139⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R Z2938 u185 185),(R u65 Z232 65)⟩,⟨Z554,(R u98 Z1936 98),Z3328,Z554⟩,⟨Z816,(R (R Z2193 u47 47) u171 171),(R (R Z4024 u45 45) u109 109),Z816⟩,⟨(R u86 Z1212 86),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4158,(R u86 Z1212 86)⟩⟩,⟨⟨Z329,(R (R Z1628 u31 31) u160 160),(R u63 Z3023 63),Z329⟩,⟨Z616,(R u111 Z1999 111),Z3729,Z616⟩,⟨Z960,Z2240,Z4048,Z960⟩,⟨(R (R Z1282 u81 81) u90 90),Z2679,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z403,Z1763,Z3117,Z403⟩,⟨Z704,Z2044,Z3906,Z704⟩,⟨Z1064,Z2268,Z4075,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u126 Z2781 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1455,Z2869,(R u65 Z128 65)⟩,⟨(R u15 Z518 15),Z1852,(R u63 Z3241 63),(R u15 Z518 15)⟩,⟨(R u15 Z785 15),(R u98 Z2145 98),Z3944,(R u15 Z785 15)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2458 u47 47) u176 176),(R (R Z4129 u45 45) u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1525 u22 22) u62 62),(R (R Z2959 u123 123) u125 125),(R u65 Z239 65)⟩,⟨(R Z564 u79 79),(R u98 Z1943 98),Z3495,(R Z564 u79 79)⟩,⟨Z820,(R u111 Z2203 111),Z4030,Z820⟩,⟨(R u86 Z1222 86),(R Z2616 u179 179),Z4165,(R u86 Z1222 86)⟩⟩,⟨⟨Z336,Z1643,(R u63 Z3030 63),Z336⟩,⟨(R u15 Z620 15),Z2013,Z3813,(R u15 Z620 15)⟩,⟨(R (R Z964 u81 81) u84 84),Z2252,Z4056,(R (R Z964 u81 81) u84 84)⟩,⟨Z1341,(R (R Z2697 u84 84) u114 114),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z437 65),Z1791,(R (R Z3122 u123 123) u128 128),(R u65 Z437 65)⟩,⟨Z720,Z2052,Z3912,Z720⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2329,(R (R Z4104 u45 45) u109 109),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1399,(R u126 (R u86 Z2788 86) 126),Z1399,Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1413,(R u126 (R u86 Z2799 86) 126),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),(R u34 Z1800 34),(R u126 Z3221 126),(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2059,Z3923,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u126 Z2369 126),Z4111,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z174,Z1481,(R (R Z2906 u119 119) u128 128),Z174⟩,⟨(R u15 Z529 15),Z1894,(R u63 Z3272 63),(R u15 Z529 15)⟩,⟨Z792,(R u98 Z2157 98),Z3955,Z792⟩,⟨Z1187,(R u111 Z2465 111),Z4137,Z1187⟩⟩,⟨⟨Z300,(R u126 (R u86 Z1535 86) 126),(R (R Z2991 u50 50) u62 62),Z300⟩,⟨Z606,(R (R Z1982 u47 47) u167 167),Z3602,Z606⟩,⟨(R Z826 u79 79),Z2224,Z4039,(R Z826 u79 79)⟩,⟨Z1235,(R (R Z2641 u119 119) u123 123),Z1235,Z1235⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1657 u95 95) u128 128),Z3071,(R Z350 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z2025,Z3868,(R (R Z667 u79 79) u109 109)⟩,⟨Z1038,Z2258,Z4063,Z1038⟩,⟨(R (R Z1366 u31 31) u155 155),Z2745,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1430,(R u63 Z2815 63),(R u65 Z115 65)⟩,⟨Z486,(R u98 Z1836 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z486⟩,⟨(R u15 Z778 15),Z2093,Z3929,(R u15 Z778 15)⟩,⟨(R u86 Z1126 86),(R Z2377 u109 109),Z4118,(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),(R Z2911 u128 128),(R u65 Z225 65)⟩,⟨Z542,(R u34 Z1916 34),Z3324,Z542⟩,⟨Z797,(R u98 Z2163 98),Z4017,Z797⟩,⟨Z1202,Z2525,Z4154,Z1202⟩⟩,⟨⟨(R u15 Z314 15),(R u126 Z1542 126),(R u126 Z3003 126),(R u15 Z314 15)⟩,⟨Z613,Z1988,Z3637,Z613⟩,⟨Z917,Z2233,Z4045,Z917⟩,⟨Z1274,Z2647,Z1274,Z1274⟩⟩,⟨⟨Z400,(R u98 Z1739 98),Z3111,Z400⟩,⟨Z681,Z2040,Z3901,Z681⟩,⟨(R u86 Z1057 86),Z2265,Z4070,(R u86 Z1057 86)⟩,⟨Z1381,(R (R Z2752 u119 119) u125 125),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1444 u84 84) u90 90),(R u63 Z2823 63),(R u65 Z125 65)⟩,⟨Z512,(R u98 Z1840 98),(R u63 Z3234 63),Z512⟩,⟨(R u15 Z782 15),(R u34 Z2122 34),Z3936,(R u15 Z782 15)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u111 (R (R Z2430 u79 79) u109 109) 111),(R (R Z4124 u45 45) u109 109),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1501,Z2946,(R u65 Z233 65)⟩,⟨Z558,(R u98 Z1937 98),Z3488,Z558⟩,⟨Z817,(R (R Z2195 u47 47) u171 171),Z4025,Z817⟩,⟨Z1216,Z2594,Z4159,Z1216⟩⟩,⟨⟨Z330,(R (R Z1629 u31 31) u160 160),(R u63 Z3024 63),Z330⟩,⟨Z617,(R u111 Z2002 111),Z3745,Z617⟩,⟨Z961,Z2241,Z4050,Z961⟩,⟨(R (R Z1285 u81 81) u90 90),Z2681,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z404,Z1778,(R (R Z3118 u123 123) u128 128),Z404⟩,⟨Z706,Z2045,Z3907,Z706⟩,⟨Z1065,Z2269,Z4076,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),Z2782,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1457,(R Z2881 u184 184),(R u65 Z129 65)⟩,⟨(R u15 Z519 15),(R (R Z1877 u33 33) u45 45),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u15 Z519 15)⟩,⟨(R u15 Z786 15),(R u98 Z2148 98),Z3945,(R u15 Z786 15)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2459 u47 47) u176 176),(R (R Z4130 u45 45) u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z275,(R u86 Z1528 86),(R (R Z2960 u123 123) u125 125),Z275⟩,⟨Z565,(R u98 Z1948 98),Z3496,Z565⟩,⟨Z821,(R u111 Z2207 111),Z4032,Z821⟩,⟨(R u86 Z1223 86),Z2623,(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨Z342,Z1649,(R u63 Z3031 63),Z342⟩,⟨(R u15 Z621 15),Z2016,Z3823,(R u15 Z621 15)⟩,⟨(R (R Z966 u81 81) u84 84),Z2253,Z4059,(R (R Z966 u81 81) u84 84)⟩,⟨Z1350,(R (R Z2699 u84 84) u114 114),Z1350,Z1350⟩⟩,⟨⟨(R u65 Z440 65),Z1792,(R u63 Z3135 63),(R u65 Z440 65)⟩,⟨Z721,Z2053,Z3914,Z721⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2342,Z4105,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1400,(R u86 Z2789 86),Z1400,Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1418,(R u63 Z2808 63),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u34 Z1801 34),(R u126 Z3222 126),(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2063,Z3924,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u126 Z2371 126),Z4112,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z185,Z1490,(R (R Z2907 u119 119) u128 128),Z185⟩,⟨(R u15 Z530 15),(R (R Z1900 u97 97) u109 109),(R u63 Z3273 63),(R u15 Z530 15)⟩,⟨Z793,(R u98 Z2158 98),Z3956,Z793⟩,⟨Z1190,(R Z2487 u128 128),Z4138,Z1190⟩⟩,⟨⟨(R u15 Z308 15),(R u126 Z1536 126),(R u126 Z2992 126),(R u15 Z308 15)⟩,⟨Z608,(R (R Z1983 u47 47) u167 167),Z3613,Z608⟩,⟨(R Z827 u79 79),Z2228,(R (R Z4040 u45 45) u109 109),(R Z827 u79 79)⟩,⟨Z1248,(R (R Z2642 u119 119) u123 123),Z1248,Z1248⟩⟩,⟨⟨(R Z351 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3093 u188 188),(R Z351 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),Z2028,Z3895,(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 Z1051 86),Z2259,Z4067,(R u86 Z1051 86)⟩,⟨(R (R Z1367 u31 31) u155 155),(R (R Z2747 u119 119) u125 125),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1439,(R u63 Z2817 63),(R u65 Z116 65)⟩,⟨Z498,(R u98 Z1837 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z498⟩,⟨(R u15 Z779 15),Z2106,(R (R Z3930 u45 45) u109 109),(R u15 Z779 15)⟩,⟨Z1129,(R u127 (R u111 Z2414 111) 127),Z4120,Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R Z1498 u125 125),Z2912,(R u65 Z227 65)⟩,⟨Z546,(R u34 Z1922 34),Z3325,Z546⟩,⟨Z814,Z2166,Z4019,Z814⟩,⟨(R u86 Z1210 86),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4155,(R u86 Z1210 86)⟩⟩,⟨⟨(R u15 Z317 15),(R u126 (R u86 Z1546 86) 126),(R (R Z3015 u90 90) u114 114),(R u15 Z317 15)⟩,⟨Z614,(R u111 Z1989 111),Z3641,Z614⟩,⟨Z935,Z2235,Z4046,Z935⟩,⟨Z1277,Z2652,Z1277,Z1277⟩⟩,⟨⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3112,Z401⟩,⟨Z701,Z2041,Z3902,Z701⟩,⟨(R u86 Z1058 86),Z2266,Z4073,(R u86 Z1058 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2753,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1446 u84 84) u90 90),(R u63 Z2824 63),(R u65 Z126 65)⟩,⟨(R u15 Z513 15),(R u98 Z1841 98),(R u63 Z3237 63),(R u15 Z513 15)⟩,⟨(R u15 Z783 15),(R u34 Z2125 34),Z3937,(R u15 Z783 15)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2435,(R (R Z4127 u45 45) u109 109),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1503,Z2947,(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R u98 Z1938 98),Z3489,(R Z559 u79 79)⟩,⟨Z818,(R u111 Z2197 111),Z4028,Z818⟩,⟨Z1217,Z2613,Z4162,Z1217⟩⟩,⟨⟨Z332,(R (R Z1630 u31 31) u160 160),(R u63 Z3025 63),Z332⟩,⟨Z618,(R Z2007 u119 119),Z3756,Z618⟩,⟨Z962,Z2242,Z4053,Z962⟩,⟨(R (R Z1286 u81 81) u90 90),Z2690,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z405,Z1779,(R (R Z3119 u123 123) u128 128),Z405⟩,⟨Z713,Z2047,(R (R Z3908 u45 45) u109 109),Z713⟩,⟨Z1069,Z2271,Z4077,Z1069⟩,⟨Z1394,(R u86 Z2783 86),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1467,(R Z2883 u184 184),(R u65 Z130 65)⟩,⟨Z522,Z1881,(R u63 Z3269 63),Z522⟩,⟨(R u15 Z787 15),(R u98 Z2151 98),Z3946,(R u15 Z787 15)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2460 u47 47) u176 176),(R (R Z4131 u45 45) u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z281 86),Z1529,(R (R Z2961 u123 123) u125 125),(R u86 Z281 86)⟩,⟨Z597,(R u98 Z1949 98),Z3500,Z597⟩,⟨Z822,(R u111 Z2209 111),Z4034,Z822⟩,⟨(R u86 Z1224 86),Z2624,(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨Z345,(R (R Z1654 u95 95) u128 128),(R u63 Z3035 63),Z345⟩,⟨Z650,Z2019,Z3849,Z650⟩,⟨(R (R Z967 u81 81) u84 84),Z2254,Z4060,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1362 u31 31) u155 155),Z2700,(R (R Z1362 u31 31) u155 155),(R (R Z1362 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1794 u97 97),(R u63 Z3137 63),(R u65 Z443 65)⟩,⟨Z722,Z2054,Z3916,Z722⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2344,Z4108,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1401,(R u126 Z2793 126),Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1426,(R u63 Z2811 63),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2067,Z3925,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u126 Z2374 126),(R (R Z4114 u45 45) u109 109),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z531 15),(R (R Z1903 u97 97) u109 109),(R u63 Z3274 63),(R u15 Z531 15)⟩,⟨Z795,(R u98 Z2160 98),Z3957,Z795⟩,⟨Z1191,Z2488,Z4139,Z1191⟩⟩,⟨⟨(R u15 Z309 15),(R u86 Z1540 86),Z2994,(R u15 Z309 15)⟩,⟨Z610,(R (R Z1984 u47 47) u167 167),Z3632,Z610⟩,⟨(R Z828 u79 79),Z2229,Z4041,(R Z828 u79 79)⟩,⟨(R Z1260 u17 17),(R (R Z2645 u119 119) u123 123),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1735 98),(R Z3094 u188 188),(R Z352 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),Z2029,Z3896,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 Z1052 86),Z2261,Z4068,(R u86 Z1052 86)⟩,⟨Z1369,(R (R Z2748 u119 119) u125 125),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1441 u84 84) u90 90),(R u63 Z2820 63),(R u65 Z117 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1838 98),(R (R u126 Z3229 126) u128 128),(R (R Z509 u66 66) u90 90)⟩,⟨(R u15 Z780 15),(R (R Z2112 u97 97) u109 109),Z3931,(R u15 Z780 15)⟩,⟨Z1135,(R u127 (R u111 Z2416 111) 127),Z4121,Z1135⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),(R Z2934 u185 185),(R u65 Z231 65)⟩,⟨Z548,(R u98 Z1932 98),Z3327,Z548⟩,⟨Z815,Z2170,Z4022,Z815⟩,⟨(R u86 Z1211 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4156,(R u86 Z1211 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1606,(R u63 Z3019 63),(R u15 Z320 15)⟩,⟨Z615,(R u111 Z1993 111),Z3670,Z615⟩,⟨(R Z940 u17 17),Z2236,Z4047,(R Z940 u17 17)⟩,⟨Z1280,Z2678,Z1280,Z1280⟩⟩,⟨⟨Z402,Z1746,Z3113,Z402⟩,⟨Z702,Z2043,Z3903,Z702⟩,⟨Z1063,Z2267,Z4074,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z2778 u22 22) u50 50) u62 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1447,(R u63 Z2826 63),(R u65 Z127 65)⟩,⟨(R u15 Z517 15),Z1850,(R u63 Z3238 63),(R u15 Z517 15)⟩,⟨(R u15 Z784 15),(R u34 Z2128 34),Z3938,(R u15 Z784 15)⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2456 u47 47) u176 176),(R (R Z4128 u45 45) u109 109),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1512,Z2948,(R u65 Z238 65)⟩,⟨(R Z560 u79 79),(R u98 Z1942 98),Z3493,(R Z560 u79 79)⟩,⟨Z819,(R u111 Z2201 111),Z4029,Z819⟩,⟨Z1218,(R Z2615 u179 179),Z4163,Z1218⟩⟩,⟨⟨Z333,(R (R Z1631 u31 31) u160 160),(R u63 Z3029 63),Z333⟩,⟨(R u15 Z619 15),Z2011,Z3765,(R u15 Z619 15)⟩,⟨Z963,Z2247,(R (R Z4055 u45 45) u109 109),Z963⟩,⟨(R u18 Z1293 18),(R (R Z2696 u84 84) u114 114),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z434 65),Z1780,(R (R Z3120 u123 123) u128 128),(R u65 Z434 65)⟩,⟨Z718,Z2051,Z3909,Z718⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2275,Z4103,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1395,(R u126 Z2787 126),Z1395,Z1395⟩⟩⟩,⟨⟨⟨Z139,(R (R Z1470 u31 31) u157 157),(R Z2884 u184 184),Z139⟩,⟨(R u15 Z524 15),Z1882,(R u63 Z3270 63),(R u15 Z524 15)⟩,⟨Z790,(R u98 Z2152 98),(R (R Z3951 u45 45) u109 109),Z790⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2462 111),Z4135,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z287 86),(R u126 Z1530 126),(R (R Z2964 u123 123) u125 125),(R u86 Z287 86)⟩,⟨Z603,Z1955,Z3559,Z603⟩,⟨Z823,(R Z2220 u123 123),Z4035,Z823⟩,⟨Z1228,Z2630,Z1228,Z1228⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1655 u95 95) u128 128),(R u63 Z3036 63),(R Z347 u79 79)⟩,⟨Z652,Z2020,Z3854,Z652⟩,⟨(R u18 Z972 18),Z2255,Z4061,(R u18 Z972 18)⟩,⟨(R (R Z1363 u31 31) u155 155),Z2708,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1795 u97 97),(R u63 Z3139 63),(R u65 Z446 65)⟩,⟨Z723,Z2055,Z3918,Z723⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2354 u45 45) u62 62),Z4109,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1404,(R u126 (R u86 Z2794 86) 126),Z1404,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
