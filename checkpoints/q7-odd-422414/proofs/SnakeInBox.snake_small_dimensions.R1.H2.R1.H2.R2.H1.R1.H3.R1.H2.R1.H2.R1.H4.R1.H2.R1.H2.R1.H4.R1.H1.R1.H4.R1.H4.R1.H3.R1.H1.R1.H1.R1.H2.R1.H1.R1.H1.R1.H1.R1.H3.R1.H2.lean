import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751733905) (lf 68725718556701) (lf 105563585773596)) (node (lf 7674638247921714299016) (lf 106115288703129) (lf 67627146371115) (lf 113262583201856)) (node (lf 1286173) (lf 15638012103) (lf 68727597867123) (lf 1286173)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 909407) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 16308953267) (lf 6376054815) (lf 14362001438)) (node (lf 117110136283283) (lf 68723570745373) (lf 7584211047) (lf 138552290541646)) (node (lf 1318945) (lf 14832738507) (lf 8121147479) (lf 1318945)) (node (lf 11745468587) (lf 16443449557) (lf 3260709) (lf 11745468587))) (node (node (lf 10403029131) (lf 4353710855362368127014) (lf 16242204834) (lf 868387)) (node (lf 118209782161559) (lf 106115221553312) (lf 1974385) (lf 983146)) (node (lf 12953329821) (lf 131405532717255) (lf 4722911483303528562744) (lf 12953329821)) (node (lf 97318524510375) (lf 119311441649815) (lf 10939924496) (lf 97318524510375))) (node (node (lf 43433863553039) (lf 1107986675685277846) (lf 9076870068535266394278) (lf 11677810734)) (node (lf 119309428072601) (lf 113812943986823) (lf 67627817787443) (lf 119309428072601)) (node (lf 1417385) (lf 132505178595529) (lf 16980541676) (lf 1417385)) (node (lf 62126769446957) (lf 14564384969) (lf 95667712540696) (lf 62126769446957)))) (node (node (node (lf 1204363) (lf 7084346957107568115856) (lf 2072797) (lf 10469851164)) (node (lf 3422740499) (lf 864792845361676440) (lf 4501501008774590709802) (lf 131954281152576)) (node (lf 720662262378037388) (lf 15638143177) (lf 68727597867061) (lf 720662262378037388)) (node (lf 7046897705) (lf 16309215443) (lf 2023663) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 3825639475) (lf 14832771233) (lf 16107044894)) (node (lf 954862087250813074) (lf 4228309039) (lf 7449960527) (lf 133055269191766)) (node (lf 18144022437905) (lf 15906513101) (lf 7986896951) (lf 18144022437905)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3309875) (lf 1417261))) (node (node (lf 11476787339) (lf 101717107957927) (lf 1892455) (lf 16241680498)) (node (lf 963853893275631750) (lf 11953940565911115726914) (lf 4722875450107657584688) (lf 138554572243056)) (node (lf 12953329809) (lf 1071971074416656526) (lf 8389615723) (lf 12953329809)) (node (lf 96218744414351) (lf 135804116164759) (lf 113259361976336) (lf 96218744414351))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 9076870067985174806694) (lf 138550143057966)) (node (lf 7969822190145161576596) (lf 127008023109831) (lf 4501537041969656250418) (lf 7969822190145161576596)) (node (lf 1368103) (lf 132505178595473) (lf 1056891) (lf 1368103)) (node (lf 106114751783085) (lf 14564270233) (lf 113259898847256) (lf 106114751783085)))) (node (node (node (lf 1105927) (lf 11289650596080848748562) (lf 16980353181) (lf 138548935098396)) (node (lf 10403111059) (lf 1458330) (lf 139104396091565) (lf 16241279043)) (node (lf 990878240020267148) (lf 13893214411) (lf 139104664330421) (lf 990878240020267148)) (node (lf 15637749927) (lf 1089988771796639890) (lf 8658067521) (lf 15637749927))) (node (node (lf 110511187370119) (lf 12148170901) (lf 14765719712) (lf 11677319203)) (node (lf 47830836387863) (lf 4722659250934311747616) (lf 7449731119) (lf 16241279077)) (node (lf 35736342732825) (lf 4058707078566841499718) (lf 16577880295) (lf 35736342732825)) (node (lf 15906250925) (lf 4353854988144777773126) (lf 3342663) (lf 15906250925))) (node (node (lf 13624500363) (lf 135802102669479) (lf 4353927053985891008550) (lf 16912769148)) (node (lf 1253401) (lf 14228750536) (lf 132507057660081) (lf 1253401)) (node (lf 1368227) (lf 62127843434569) (lf 68727329235005) (lf 1368227)) (node (lf 1071953480082866342) (lf 1108004270019068054) (lf 131951059927056) (lf 1071953480082866342))) (node (node (lf 113811198713999) (lf 66524816023593) (lf 108807751456828358694338600) (lf 117659958689846)) (node (lf 17044376608779) (lf 1035945575865450695) (lf 135805995212979) (lf 17044376608779)) (node (lf 127005338443943) (lf 16174948553) (lf 1056831) (lf 127005338443943)) (node (lf 97318524493969) (lf 14832722075) (lf 131951596797976) (lf 97318524493969)))) (node (node (node (lf 11208302727) (lf 12148170899) (lf 14832738461) (lf 12214255646)) (node (lf 14161240211) (lf 35738221912093) (lf 131957301805228) (lf 13825294414)) (node (lf 3468267126628559306774) (lf 113263389532298) (lf 138554908508340) (lf 3468267126628559306774)) (node (lf 12416524425) (lf 14832804051) (lf 3285391) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 16443154581) (lf 63229100089443) (lf 12886237248)) (node (lf 100615582834835) (lf 106115221553312) (lf 16040911055) (lf 15436021862)) (node (lf 106113677893785) (lf 114912858300615) (lf 16577781943) (lf 106113677893785)) (node (lf 4058562945784431853606) (lf 119311441748167) (lf 3342697) (lf 4058562945784431853606))) (node (node (lf 918828892453707914) (lf 135801968418967) (lf 131407143526599) (lf 113261375242286)) (node (lf 101715631349911) (lf 56630151012359) (lf 1085498367919390896) (lf 101715631349911)) (node (lf 10773348927599370633250) (lf 14027448525) (lf 4722929499901061201980) (lf 10773348927599370633250)) (node (lf 1450033) (lf 66526426882073) (lf 85772107743256) (lf 1450033))) (node (node (lf 927820697673220230) (lf 101717107974297) (lf 131957033582760) (lf 131953610063926)) (node (lf 10537361547) (lf 7047028807) (lf 1108019665060905138) (lf 10537361547)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 1007679) (lf 127005875364007)) (node (lf 132503030849681) (lf 14765670554) (lf 10469228572) (lf 132503030849681))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 68725718491165) (lf 113260167282716)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 4501501009324950700106) (lf 117660629778496)) (node (lf 51131384569883) (lf 13490512009) (lf 66528306159701) (lf 51131384569883)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 909375) (lf 8486322021408760414342))) (node (node (lf 11208417415) (lf 133602945163411) (lf 6375989279) (lf 827422)) (node (lf 117108525703317) (lf 4362592311) (lf 7584211023) (lf 126458199326806)) (node (lf 18144022470681) (lf 15906480331) (lf 8121147447) (lf 18144022470681)) (node (lf 11611234443) (lf 16443482325) (lf 3309861) (lf 11611234443))) (node (node (lf 11476770955) (lf 4353710855362368126998) (lf 827491) (lf 1335402)) (node (lf 118209782145171) (lf 581699) (lf 4722875450107926216784) (lf 16912449642)) (node (lf 106113677861009) (lf 113813078204559) (lf 4722911483303528431672) (lf 106113677861009)) (node (lf 97318524510351) (lf 135804250415255) (lf 95667175669776) (lf 97318524510351))) (node (node (lf 25840603750411) (lf 1107986675685179542) (lf 8781695141208057757862) (lf 131953073193006)) (node (lf 119309428007049) (lf 127008023060679) (lf 4501537042520553046098) (lf 119309428007049)) (node (lf 1482921) (lf 114912858284177) (lf 16980541660) (lf 1482921)) (node (lf 62126769446953) (lf 14564384921) (lf 100065759117336) (lf 62126769446953)))) (node (node (node (lf 1335435) (lf 8855234388183685070992) (lf 1810589) (lf 131951865233436)) (node (lf 5570453523) (lf 12013887643) (lf 1941613) (lf 133053792796736)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 139104664576213) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 14430134419) (lf 2015470) (lf 11879653543))) (node (node (lf 22541666230281) (lf 7852171315) (lf 14564335777) (lf 16241279006)) (node (lf 954862087519248530) (lf 4228309023) (lf 7449960495) (lf 14362280022)) (node (lf 35736342749209) (lf 14027432077) (lf 7986798679) (lf 35736342749209)) (node (lf 11879686315) (lf 1761367) (lf 3350935) (lf 11879686315))) (node (node (lf 13624270987) (lf 101717107957911) (lf 4353927054535982596166) (lf 983075)) (node (lf 963870386017198226) (lf 1679561) (lf 132507192107217) (lf 16241328242)) (node (lf 864779649611399312) (lf 1071971074416623758) (lf 8255332459) (lf 864779649611399312)) (node (lf 131403384971431) (lf 135804116066455) (lf 117657408552976) (lf 131403384971431))) (node (node (lf 113809185431691) (lf 66524816023607) (lf 1908841) (lf 105565330604086)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 135806129692883) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 16174948557) (lf 1056887) (lf 56628540203047)) (node (lf 97318524526737) (lf 977398781112287384) (lf 117657945423896) (lf 97318524526737)))) (node (node (node (lf 2617434119) (lf 11289920812058490978322) (lf 16980353237) (lf 286750)) (node (lf 12013723795) (lf 1392794) (lf 132507057627309) (lf 16912449603)) (node (lf 990879889489035404) (lf 113813212455051) (lf 138554908754132) (lf 990879889489035404)) (node (lf 12416589993) (lf 1744981) (lf 8658034801) (lf 12416589993))) (node (node (lf 92919001391241) (lf 16443154611) (lf 14765654176) (lf 11678277678)) (node (lf 47832447000599) (lf 4722659250934311682080) (lf 16175194343) (lf 15435907174)) (node (lf 35736342732817) (lf 4058707078566841499662) (lf 16577880279) (lf 35736342732817)) (node (lf 1062946280693907596) (lf 4353854988144777773078) (lf 3293523) (lf 1062946280693907596))) (node (node (lf 112711552966797) (lf 135802102669463) (lf 135805324288199) (lf 100067235512366)) (node (lf 3246879176145877762056) (lf 1630279) (lf 132506789224625) (lf 3246879176145877762056)) (node (lf 1400995) (lf 44535523123217) (lf 68726792364093) (lf 1400995)) (node (lf 1071953480082866318) (lf 1108004270018969750) (lf 133050571571216) (lf 1071953480082866318))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 132506789404873) (lf 12214640694)) (node (lf 10537361555) (lf 963883583378350214) (lf 133605898215603) (lf 10537361555)) (node (lf 100616656707719) (lf 14027399313) (lf 1007735) (lf 100616656707719)) (node (lf 132503030849705) (lf 14161633435) (lf 133051108442136) (lf 132503030849705)))) (node (node (node (lf 13355786375) (lf 16308936883) (lf 16980353181) (lf 12885426206)) (node (lf 14161436819) (lf 68723839311917) (lf 138554371571884) (lf 131955220676686)) (node (lf 3468267126628559306766) (lf 1679437) (lf 2023543) (lf 3468267126628559306766)) (node (lf 15637881001) (lf 16443416787) (lf 3293443) (lf 15637881001))) (node (node (lf 900812294652559497) (lf 1098979476296319124) (lf 106993846205060452603936802) (lf 13825761358)) (node (lf 118207768879251) (lf 12953518256) (lf 16040911023) (lf 138553901154406)) (node (lf 10805813401) (lf 131405666967755) (lf 16577650871) (lf 10805813401)) (node (lf 4058562945784431853582) (lf 135804250415315) (lf 83572547584016) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 135801968320663) (lf 131407143526567) (lf 117659421818926)) (node (lf 119307817394327) (lf 98531217821732469624815622) (lf 1085498367650955440) (lf 119307817394327)) (node (lf 1384611) (lf 132505178595533) (lf 4722929499900524331068) (lf 1384611)) (node (lf 35737416622097) (lf 66526426767385) (lf 10200793112) (lf 35737416622097))) (node (node (lf 88520417992841) (lf 106115288719529) (lf 128108541313192) (lf 133053121708086)) (node (lf 1286299) (lf 7047094345) (lf 1099011914909499570) (lf 1286299)) (node (lf 127005338427527) (lf 1728595) (lf 974959) (lf 127005338427527)) (node (lf 106114751766673) (lf 14765605018) (lf 10940022812) (lf 106114751766673))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 1810645) (lf 117658213859356)) (node (lf 7674638256168252833928) (lf 864792845495992488) (lf 4501501009324950700074) (lf 126456722931776)) (node (lf 51131384602653) (lf 14564335817) (lf 66528306159669) (lf 51131384602653)) (node (lf 8486322024707295297670) (lf 16309199059) (lf 778303) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 16308920467) (lf 14832836817) (lf 15435874334)) (node (lf 810733705035423890) (lf 4362592303) (lf 7584210991) (lf 14362165334)) (node (lf 18144022470673) (lf 13758980237) (lf 7986896999) (lf 18144022470673)) (node (lf 11745452171) (lf 14832803989) (lf 3326245) (lf 11745452171))) (node (node (lf 13624254603) (lf 4353710855362368028694) (lf 860261) (lf 16107462768)) (node (lf 118209782145159) (lf 680003) (lf 4722875450107926216752) (lf 133057014022256)) (node (lf 10805780625) (lf 1071971074416656582) (lf 4722911483302723125304) (lf 10805780625)) (node (lf 131403519221931) (lf 135804116164807) (lf 100065222246416) (lf 131403519221931))) (node (node (lf 25840603750407) (lf 1107986125593821334) (lf 9076843046387410583718) (lf 133052584837166)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 4501537042520553046066) (lf 6789122479188201341064)) (node (lf 1482925) (lf 16174948559) (lf 16980476124) (lf 1482925)) (node (lf 62125695639569) (lf 119311441666201) (lf 105563317338136) (lf 62125695639569)))) (node (node (node (lf 1335443) (lf 8855301943827363070096) (lf 16980353237) (lf 133051376877596)) (node (lf 12013707411) (lf 11946770586) (lf 68727060930667) (lf 12885884992)) (node (lf 990879889489084564) (lf 8560262142083443769480) (lf 139104664576181) (lf 990879889489084564)) (node (lf 12416524455) (lf 133605092909203) (lf 8658067577) (lf 12416524455))) (node (node (lf 84122371432583) (lf 4094107701) (lf 14765719760) (lf 983070)) (node (lf 1237015) (lf 4228243487) (lf 7449927759) (lf 138552827412566)) (node (lf 35736342749201) (lf 15906611405) (lf 7986798647) (lf 35736342749201)) (node (lf 15906218155) (lf 52232775721031) (lf 3293509) (lf 15906218155))) (node (node (lf 11476885643) (lf 135802102669491) (lf 4353927054535982596134) (lf 1335416)) (node (lf 963870386017198214) (lf 1745097) (lf 132507192107185) (lf 138554706460786)) (node (lf 417827) (lf 1071970524325265550) (lf 2072701) (lf 417827)) (node (lf 131403384971407) (lf 1108004270019068102) (lf 126453501706256) (lf 131403384971407))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 66528037642343) (lf 12214362166)) (node (lf 1269787) (lf 127007486173319) (lf 135806129692851) (lf 1269787)) (node (lf 100617059377319) (lf 14027432081) (lf 1056879) (lf 100617059377319)) (node (lf 132503030849709) (lf 14832787659) (lf 126454038577176) (lf 132503030849709)))) (node (node (node (lf 9597689991) (lf 12282405043) (lf 14832803997) (lf 1335326)) (node (lf 14161207443) (lf 11946770586) (lf 139104127393965) (lf 117661569302606)) (node (lf 2287540397372235497486) (lf 13758980235) (lf 138554908754100) (lf 2287540397372235497486)) (node (lf 11879653513) (lf 6241820755) (lf 8658034753) (lf 11879653513))) (node (node (lf 110512261177481) (lf 12416622741) (lf 14497218720) (lf 12214255651)) (node (lf 47830836371475) (lf 4722659250934043246624) (lf 16175194319) (lf 131956831289446)) (node (lf 35736342700049) (lf 4058707078566841466894) (lf 16577880247) (lf 35736342700049)) (node (lf 1433647) (lf 4353854988144777674774) (lf 3318163) (lf 1433647))) (node (node (lf 918820095555379338) (lf 100617327796375) (lf 135805324288167) (lf 105564793733166)) (node (lf 88520954929301) (lf 56630151028807) (lf 1085498367919587536) (lf 88520954929301)) (node (lf 1466531) (lf 62127843434513) (lf 4722929499901061333084) (lf 1466531)) (node (lf 1071953480082833550) (lf 1108003719927611542) (lf 9664659472) (lf 1071953480082833550))) (node (node (lf 113811198697607) (lf 66524279021593) (lf 132506789404841) (lf 126456051843126)) (node (lf 10537361555) (lf 1035941177416278150) (lf 1108019665061036242) (lf 10537361555)) (node (lf 127005875314855) (lf 132505178546321) (lf 1007727) (lf 127005875314855)) (node (lf 106114751783057) (lf 14765670602) (lf 10201530392) (lf 106114751783057)))) (node (node (node (lf 10134610055) (lf 133602810945683) (lf 139103053717661) (lf 548894)) (node (lf 7748434236364146507923) (lf 68723839311901) (lf 1957999) (lf 133054732320846)) (node (lf 3468267126628559273998) (lf 7315497035) (lf 8121147507) (lf 3468267126628559273998)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 3326211) (lf 8560118009301034123400))) (node (node (lf 2885902347) (lf 1499191) (lf 15436898466) (lf 14362632278)) (node (lf 100615582834823) (lf 12953518240) (lf 16040714415) (lf 16107044970)) (node (lf 106113677893777) (lf 114912858300559) (lf 1112522164304265398) (lf 106113677893777)) (node (lf 4058562945784431820814) (lf 119311441748119) (lf 85771570872336) (lf 4058562945784431820814))) (node (node (lf 25840603766799) (lf 828762948696850582) (lf 135805189808295) (lf 11677769774)) (node (lf 119309428007063) (lf 118211393167559) (lf 1085497268139327664) (lf 119309428007063)) (node (lf 1417379) (lf 114912858316945) (lf 139104664527069) (lf 1417379)) (node (lf 62126769446959) (lf 14564384981) (lf 10200834072) (lf 62126769446959))) (node (node (lf 97317584773263) (lf 106115288719513) (lf 131957033337000) (lf 12214796342)) (node (lf 1269907) (lf 14027399367) (lf 1108019114164240562) (lf 1269907)) (node (lf 127005875298439) (lf 12470386349580669698066) (lf 974943) (lf 127005875298439)) (node (lf 132504104607917) (lf 14094516378) (lf 95667980976156) (lf 132504104607917))))) (node (node (node (node (lf 1335431) (lf 132504104607889) (lf 1810637) (lf 126454307012636)) (node (lf 1812127763) (lf 833265998702641304) (lf 4501501009324950503466) (lf 12885770304)) (node (lf 51131384569877) (lf 15638077641) (lf 68727597867093) (lf 51131384569877)) (node (lf 1384489) (lf 14295916691) (lf 4722915986902753198142) (lf 1384489))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 14832836769) (lf 868382)) (node (lf 954848893111279762) (lf 4362592287) (lf 7449960551) (lf 131955757547606)) (node (lf 35736342749213) (lf 14832771277) (lf 7986896983) (lf 35736342749213)) (node (lf 783720904639398026) (lf 16443416725) (lf 3277107) (lf 783720904639398026))) (node (node (lf 10403045515) (lf 4353710854812276670486) (lf 958565) (lf 16241279011)) (node (lf 819738705199775878) (lf 811075) (lf 4722875450107926020144) (lf 16107110512)) (node (lf 12953329817) (lf 936862535504150670) (lf 8389615731) (lf 12953329817)) (node (lf 97318524477583) (lf 118211661586583) (lf 105562780467216) (lf 97318524477583))) (node (node (lf 43433863667727) (lf 1515577) (lf 9076870068535266164902) (lf 11677925422)) (node (lf 7969714099905612644488) (lf 127007083520135) (lf 4501537042520552914994) (lf 7969714099905612644488)) (node (lf 98967590600866) (lf 14027448465) (lf 139104597410012) (lf 98967590600866)) (node (lf 62126769446929) (lf 14564368537) (lf 10201096216) (lf 62126769446929)))) (node (node (node (lf 89070240874630) (lf 1466419) (lf 16980353229) (lf 10469965852)) (node (lf 14161191059) (lf 1458346) (lf 139104396091597) (lf 138551351017536)) (node (lf 990879889489084556) (lf 1663051) (lf 134706483601589) (lf 990879889489084556)) (node (lf 11342766217) (lf 16309182611) (lf 8658067569) (lf 11342766217))) (node (node (lf 92919001325703) (lf 12416622771) (lf 120960776274080) (lf 16912449566)) (node (lf 30238650343447) (lf 1581121) (lf 7449927727) (lf 868453)) (node (lf 18143888220177) (lf 1695823) (lf 7986667575) (lf 18143888220177)) (node (lf 11879686285) (lf 48934106488855) (lf 3342661) (lf 11879686285))) (node (node (lf 13624369291) (lf 101717107859607) (lf 4353927054535982366758) (lf 16912449571)) (node (lf 963870385950048390) (lf 1745101) (lf 132507057856689) (lf 16912449656)) (node (lf 811043) (lf 1712209) (lf 68727731888189) (lf 811043)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 9664544784) (lf 792729753094504590))) (node (node (lf 113809185431687) (lf 66524816023605) (lf 66528037642281) (lf 113261912113206)) (node (lf 17044376608787) (lf 127008023044231) (lf 134706483585203) (lf 17044376608787)) (node (lf 96218610196615) (lf 132505178579089) (lf 1056863) (lf 96218610196615)) (node (lf 106114751783081) (lf 14832787611) (lf 10201415704) (lf 106114751783081)))) (node (node (node (lf 10134560903) (lf 100617462112403) (lf 16980353229) (lf 11677319198)) (node (lf 12013756563) (lf 68723839311925) (lf 138554573168844) (lf 126457662455886)) (node (lf 3468132018089646800910) (lf 13893197963) (lf 134706416484532) (lf 3468132018089646800910)) (node (lf 15637815465) (lf 14564368595) (lf 8657969217) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 16443187381) (lf 1859683) (lf 12215148598)) (node (lf 47832447049751) (lf 106115288670369) (lf 16175194287) (lf 133056342933606)) (node (lf 88521223381137) (lf 4058707078016750108686) (lf 16577781975) (lf 88521223381137)) (node (lf 61026184060943) (lf 4353854987594686316566) (lf 3342691) (lf 61026184060943))) (node (node (lf 918828891648401546) (lf 135801968418983) (lf 128108608413863) (lf 11677491246)) (node (lf 88520954929289) (lf 56630687948871) (lf 1085498367919587504) (lf 88520954929289)) (node (lf 1859747) (lf 62127843385361) (lf 4722929499901061333052) (lf 1859747)) (node (lf 1071952929991475342) (lf 1777753) (lf 138548129792016) (lf 1071952929991475342))) (node (node (lf 783705509597364358) (lf 106115288719541) (lf 132506789159081) (lf 12214681654)) (node (lf 10537361547) (lf 1035945575462789254) (lf 1108019665061036210) (lf 10537361547)) (node (lf 100617059360903) (lf 16174948497) (lf 1007711) (lf 100617059360903)) (node (lf 132504104607919) (lf 120960373571738) (lf 138548666662936) (lf 132504104607919)))) (node (node (node (lf 11208351879) (lf 12282388627) (lf 6376054863) (lf 13825064990)) (node (lf 99516071190675) (lf 68723570810909) (lf 7584211051) (lf 13825409102)) (node (lf 3468267126078467915790) (lf 14027432139) (lf 8121147495) (lf 3468267126078467915790)) (node (lf 1400875) (lf 14832836821) (lf 3350935) (lf 1400875))) (node (node (lf 9597722763) (lf 65424767508503) (lf 133056343859362) (lf 15436374118)) (node (lf 118207768879239) (lf 12953452704) (lf 1080995317645164718) (lf 16241279082)) (node (lf 10805813393) (lf 114912858267791) (lf 4722911483303528562776) (lf 10805813393)) (node (lf 4058562945234340462606) (lf 135804250415303) (lf 9663922192) (lf 4058562945234340462606))) (node (node (lf 43432789811215) (lf 1107986675685277862) (lf 9076870068535266394310) (lf 126455514972206)) (node (lf 119309428007061) (lf 127007486189767) (lf 1990771) (lf 119309428007061)) (node (lf 1482915) (lf 14027448521) (lf 139104597410012) (lf 1482915)) (node (lf 62125695688721) (lf 119311441764505) (lf 10939990040) (lf 62125695688721))) (node (node (lf 114909770817679) (lf 101717107875993) (lf 67627280850987) (lf 138550679928886)) (node (lf 1269899) (lf 14564270279) (lf 2007157) (lf 1269899)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 974911) (lf 6715398561535624495238)) (node (lf 132503030833297) (lf 1810525) (lf 100066027552796) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1952368c3890799 0x171a369c1df03ce 0x1b4e36985c303ba 0xd2236ac30505a1) (w 0x112a36bc34d05fa 0x1b4c26446d98a3e 0x1ad4252865e8db7 0x128425786628dbb)) (q (w 0x1740dd46dd8dba 0x1b860ed82b48dbf 0xb42371c1e70569 0x147c29f46e587ca) (w 0x9cc15a46e788da 0x1bae153811c8dd3 0x1132376c4a10b0d 0x64423e46ef82d2))) (q (q (w 0x1bce00e834a8de3 0xd2c37ac31f0da9 0xb44189800e8def 0xb42189c2dd05d6) (w 0x9821aec35d06c6 0x5dc13143638442 0x77415a46f9817a 0x19ac155861a8df7)) (q (w 0x147c29086a28dfb 0x127c25386b48dff 0x1ae429586aa8e03 0x148432d46ff8dfe) (w 0x14bc33e47038cce 0x148c33847058a42 0xd32382c7050d56 0x148c33a46f78dee)))) (q (q (q (w 0x14b435c47078a3e 0x1b6a383c7070cfa 0x89400746db88da 0x115c23d470982aa) (w 0x8dc28c470b8602 0x6e60ee81b88e1b 0x1c3e17e830507a5 0x1634388c46d0a89)) (q (w 0x2bc08e47138a3e 0x1c5e0d685608e2b 0x1bd238cc4090d1d 0x10c4219871b872e) (w 0x118238ec3fb07f2 0x14ec2c5471f82f2 0x1c8e14081668e43 0x10d2392c3e90869))) (q (q (w 0x14dc2c5472786ca 0x1cae31e800e8e53 0x10d2396c2030581 0x3e4007472f86e2) (w 0x194400740f981ea 0x1cce31c800e8e63 0x1694164859f0b5d 0x1cde1af82d08e6b)) (q (w 0x10c421a84170826 0x1cee17483448e73 0x10ca39bc4070e6d 0xf9c168841706b2) (w 0xb4239ec73907d2 0xafa39fc4170826 0x1c8a3a0c5650362 0xc441fd47238506))))) (q (q (q (q (w 0xf7c3724743881e 0xe2429983cc8dcb 0x1a0425e86548e8b 0x1d261ac82d08e8f) (w 0x1084356474b8d02 0x108434a474d8c5e 0x1084341474f8c3e 0x107c31047518c36)) (q (w 0x9823a7c74f0846 0x148c33747538a76 0x18dc00747558d3e 0x1d5e0f482be8c6f) (w 0x1a0c338826b0d55 0x1d6e0bc82648eb3 0x59a3aec40505a1 0x1d7e328866903d2))) (q (q (w 0x168410985990b4d 0x1d7c0f786688427 0x168631e81668b33 0x1c8c0a98155051d) (w 0x18f632881668b4f 0x194631085210c59 0x1864391c5230c59 0x18a4251861e8ebf)) (q (w 0x5642cf85a48ec3 0x169629a858a8b3f 0x924007804703ad 0x684149828f012e) (w 0x1d9615186188ec7 0xa3a3b3c0ff0525 0xa3a3b4c2bb0356 0xe2c1e8476b809a)))) (q (q (q (w 0x5440aa82648edb 0x1a3428e868a8edf 0x19ac291868c8ee3 0x1dd625e858a8ee7) (w 0x162a3bbc1f70575 0xdc439f4779893a 0x1a323bdc62f0c52 0x18b23bec5910b1a)) (q (w 0x1aaa3bfc61b0b2a 0xd9436447818b2a 0x165c34647838d42 0x7f415f47858b26) (w 0x1e2608e86168f0f 0x1e2e30b84210cb5 0xd2c1a2804b00ed 0xd1419082d08f1b))) (q (q (w 0x108c30b478f8866 0xc5c1fa47918cb2 0x18a424f86268f27 0x5e425d84668f2b) (w 0x1e660bc81d68f2f 0xd2c1a482f700a2 0x19a23cdc073097a 0x1b0a3cec5fd053a)) (q (w 0x1a023cfc609053a 0xa9430b47a18962 0xab432a47a38c36 0x7423d1c7a3054e) (w 0xd940f684d9035a 0x18b4211869e8f4b 0x18b421086aa8f4f 0x18ce319800e8f53)))))) (q (q (q (q (q (w 0x1dbe29d876f001d 0x3a3d5c3b50d05 0x10e4313463b8c76 0x8c405547ad8c56) (w 0x1cc0d281d28157 0x1ec615681bc8f5f 0x6021c1c38307a1 0xc1c23d418182a2)) (q (w 0x1af23d9c4d909ae 0x1aa23dac4a70942 0xa3a3dbc52b0a4a 0x87c13047b9842a) (w 0xc2426d47bb8172 0x12ac33147bd860a 0x127c33047bf8d7a 0x150a3dfc7bf094a))) (q (q (w 0xbb41a547c18a02 0x1f1614e82b08f87 0x1f1e0b08165050d 0x1f262c2856f0dc1) (w 0x12123e5c3d90a85 0xca424d47cd891a 0x136a3e7c4db09ae 0xb2c19487d188f6)) (q (w 0x130a3e9c7b30936 0x1f5e24687d588da 0xa123ecc37f079d 0xa42142c16102ca) (w 0xbac01447db843e 0x1f7e37283ce8fbb 0x15523f0c37b09c5 0xdfc16847e3891a)))) (q (q (q (w 0x1f9e0ef84c68fcb 0x1fa629b85330d6d 0x1fa435185310d51 0x16042b787d68fd3) (w 0x1fae11782908faf 0x15023f6c1930b41 0x140431647ef88d6 0x1fce2bb84e48fe3)) (q (w 0x146c3f9820f0521 0x4e415e47f38a02 0x1ae429b86aa8feb 0x1b0413586868fef) (w 0x1fc63f8862e8ff3 0x1fee36585330d55 0x1ff633885350d51 0x1ff429d85330cf5))) (q (q (w 0x1ffe17e82f68ffb 0x20060d381ab0575 0xd2a401c48d0ab5 0x9b41224805804a) (w 0xd343ff8348900f 0x202610782428fff 0xad2405c1690489 0x9ac2fa480d83b2)) (q (w 0x10e4244480f84d2 0x194c13586549023 0x20560b582449027 0xb4240bc26d0a85) (w 0x244007481986c2 0x5ac0df481b803a 0x207e13582b4903b 0xea410c02703a9))))) (q (q (q (q (w 0xefc014830b032a 0x2096135861a9047 0x10fe29a8539087d 0xff2413c73f07e9) (w 0x2072414c0fd0716 0xff2415c5850b02 0xe8428b482d81fa 0x20c60b581bc905f)) (q (w 0x90a419c0fd0525 0x2ec1e74835815e 0x8cc2b148378dca 0x20ee02482929073) (w 0xfe241ec4ff0ac5 0x6c40e9483f81fa 0x21062b28589035a 0x60c421c18b03a5))) (q (q (w 0x211e02681d6908b 0xe42424c48b0905 0x9ec15d484b8736 0x213e1b0834a909b) (w 0x1fea268c4d10931 0x15923fbc7f70872 0x83c12048518916 0x21561d1856490a7)) (q (w 0x10d439bc4050e6d 0xd9421648578862 0x216e235854490b3 0x21762c2856f0dc5) (w 0x67242fc1d9098d 0x1742430c3030602 0x1512431c66303b6 0x774431486587b2)))) (q (q (q (w 0x1b4c4314867836a 0x15f42b7871090c7 0x21ae0cf848690d3 0x158c436c4ff0a81) (w 0x21c6136868c90df 0x21ce25e84b90309 0xf8443ac31105a1 0xb4243cc3dd10ef)) (q (w 0xf541e882dd07ba 0x3c43ec38b10f7 0x21fe31c83170622 0x220606183170e65) (w 0x1d44440853b10fd 0x2206211861a90ff 0x21fe43f88838d02 0x22161f082dd07a5))) (q (q (w 0xf4c1ea839710ed 0x8c3a8853b004e 0x21de440868110fe 0xcbc1a3870f0e95) (w 0xf541cb801f10ee 0x1d4429d802707a6 0xff243fc8830046 0x123426348878712)) (q (w 0x12e4174834c9113 0x1cee25c873a9117 0x2236340835f0e95 0xee416884070859) (w 0xc32447c37f05ba 0x6440c782d107c2 0x12e41fd8181080e 0x223c1a3834500e6))))))) (q (q (q (q (q (q (w 0xee4216488f86fe 0x223c1f78047068e 0xe2c1bf8733111a 0xb74168488f8d02) (w 0x1e4c0238407068e 0x101c168489187fa 0xf74202842c9127 0x225e20383f4912b)) (q (w 0x224400780c310f6 0x10c2448c53b112a 0x3041fb80f90296 0x223443d83dd080a) (w 0x223c448835906ce 0x21dc43f88810d02 0x3e63a886390a76 0x150243bc40507e9))) (q (q (w 0x2246136887f88da 0x21de19788771119 0xb4244cc39f05a1 0xd1416e8895112e) (w 0x3e431c8185097a 0x225e3a888770e76 0x226e00f8027068d 0x21de4418877112e)) (q (w 0xd1244bc8850d01 0x1a04446889d85ba 0x21dc1bf8750913f 0x223444d888e9143) (w 0x228443b87510d02 0x225416848779102 0xce416e888f8622 0x61244ac8770ea2)))) (q (q (q (w 0x22544414185908a 0x1a041ee8874908b 0xe2c1e6861b0846 0x3c42288770ea2) (w 0x14dc31c88770096 0xf841e648958ea2 0x1d4429b88950716 0x21dc025800f108a)) (q (w 0xdcc03c48958c72 0x1d441f0830d067a 0x64443b804b108a 0x3e444a8183031e) (w 0xcf444748958c72 0x21dc3a884230d02 0xfe2447c8950c36 0xf7420283cf0122))) (q (q (w 0xe2c439834b111a 0x1d4430d84230d02 0x3c447884501f2 0x21cc1a548958c72) (w 0x18e42118681111a 0x21ce447884501f2 0x6162c485370309 0x21ce16688730c35)) (q (w 0xb441bf83dd0799 0x1d4431c8185062a 0x144447884501f2 0x61643b889510e6) (w 0x1d4444683dd0fb1 0xcbc0c28023108a 0x1c6e38d83d28fb3 0x1794346826d10d1))))) (q (q (q (q (w 0x1a1434483d707c6 0x162425c84b507a6 0x19ac3a887d90696 0x8c00f884501f2) (w 0x10b207cc883030a 0xefc19c82dd0eba 0xf7444641858622 0x1a040c283cf0696)) (q (w 0x6162c4861b0846 0x1a041a5837f1119 0x22040c283c50b12 0x13640cb847a830b) (w 0x6143a847d989aa 0x21161d082d0830b 0xb42439c33b0b15 0x223e1ee887787c2))) (q (q (w 0x99c13682630cd5 0x228617583d4912b 0xb42451c8690d11 0x10b41e9831f05fa) (w 0xf4c18587dc914b 0xe2c18982d10e66 0xc4418b863906fe 0xc440c280f910f6)) (q (w 0x201a0c2c8810d02 0x1d42189c5850afa 0x223c1e74185830a 0xd0c1f687510fbb) (w 0x1a12453c311030a 0x223c3a848119022 0xcf418888a7085a 0x5841444185830a)))) (q (q (q (w 0x22a619083f8914f 0x22ae19083ed0fb9 0x22320c2c1851105 0x22be21688ad9102) (w 0x228a458c37f0776 0xd1434284b5112a 0x186c21186810e76 0x1a342f283d701f2)) (q (w 0x61445883d307c6 0x6141fa837f115a 0x10e434340f98ea2 0x1a34342850109c6) (w 0xdec1c485370d16 0x101c44787dd07a6 0x3e42be85770e32 0x108c44b40f98ea2))) (q (q (w 0x101c168861b0ea2 0xee43a84895880a 0x61444a842d07ea 0x1014449489581f2) (w 0x228e2808540912f 0x1a043a882dd112d 0x1d42440c0f91102 0x2254440842d077e)) (q (w 0xf143a8488181f2 0x61607c818507ea 0x22341ac837f10f5 0x186c3a884230d02) (w 0x1d720c2c881030a 0x220417e8185064e 0x5ac22640f981f2 0x304186866b08d6)))))) (q (q (q (q (q (w 0x3c035814b01ae 0x7421a86870872 0xd1c34587470d0a 0xfb41c4889f0e76) (w 0xd7c16e83cd012a 0x18e42c0857d065e 0x1014168840b01f2 0x6164418407111e)) (q (w 0x1d2c1e2c311068d 0xf341f083dd111e 0x206c0488733004a 0xf323a5c6810c72) (w 0x223c21688818672 0x1d2c1fb88958622 0x3e430d84230d02 0x6141fc474b830a))) (q (q (w 0x227c02783f4913f 0x22ba3a5c1850e96 0x6143a583bd06fe 0x11b4262418581f2) (w 0xc4e0b583128e97 0x1a3438c83f10fe5 0x1a2c29b86850872 0x17923f9c1850a66)) (q (w 0x2443998313017e 0x2b418b87f307f2 0x14ec33580f90792 0x61429b86850d1a) (w 0x10a41a2489f8d0e 0x162442b889f07ea 0x6141e183c90796 0x206a441c88301f2)))) (q (q (q (w 0x206e1a683fd00e6 0x1ccc07d80bf0295 0x10b41fc83670122 0x206c18b86870fe6) (w 0x186c211868110ae 0xf241e188830caa 0x18e40c285890796 0x130a07cc75101f2)) (q (w 0xd7c3a44185891a 0x12d41b283448797 0x1d260c681808c73 0x1fce132875184c2) (w 0x150a2efc5df001d 0x220e27c881b89fe 0x3a44fc4bb0879 0x64c143415b82b6))) (q (q (w 0xb42456c2bf057a 0x88413248af86e2 0x10d419384309163 0xb2c16783eb1167) (w 0x22de23684c8916b 0x172c45cc1df0379 0x22f611082949177 0x10c239ac73502b1)) (q (w 0x102445fc433060a 0x17240ed86589183 0xbda461c863096a 0xd4168486190c2) (w 0xe2429983d0806b 0x231e1d184f4918b 0xf42464c4090ac5 0x1712465c3d505fe))))) (q (q (q (q (w 0x233e32988cd80ba 0x8ac270821302b1 0x8ae2bb81188427 0x462270c8a907f9) (w 0x13f2454c4210162 0x85c13048d18442 0x5241b6843291a7 0x235e28e858691ab)) (q (w 0x236618382fd08cd 0xfd446dc04f0631 0x16443e248dd87f2 0x8cc27785168f8b) (w 0x23862ca82b091bf 0x10b4218813f06f1 0x126a471c2cf059a 0x123424148e5865a))) (q (q (w 0xb42473c549093e 0x22ba474c3e907ce 0x6c447248af86d6 0xa3a475c4db09aa) (w 0x17c08d48ed8466 0x16ec09285d891df 0x23ce17483d491e3 0x210e25e884303ad)) (q (w 0x23d602780470691 0x1b7432f851f0b0d 0x23e611084f691ef 0x1baa47dc05f0239) (w 0x2dc08c48fd80be 0x11ac22548ff8556 0x240e0c581809203 0x22a2482c2d70769)))) (q (q (q (w 0x16bc164490781da 0x242615586528b5f 0x1b62373c6e70cc5 0x3042f046d988da) (w 0x20d615588349217 0x1e2239ec1470e79 0x185c3d1805f016e 0x4840a281470b86)) (q (w 0x197a486c6590862 0xb5c19846e78dce 0x243648685e0921f 0x24461e6802507a1) (w 0x244e1a480210689 0x205a48ac2670a81 0xd94489491787b2 0x246e0a382bc9233))) (q (q (w 0x24361eb83d91219 0x247648882f50799 0xbda48fc4ff0aa9 0x602490c3451226) (w 0x248e12f82610046 0x194a492c0b10769 0xfd2493c2ab0442 0x10b2494c32d0646)) (q (w 0x185a495c32d0652 0x5142f0492d8556 0x24c61aa84c2925f 0x1182499c27b04bd) (w 0xbb4234493582ea 0x117c3788468926f 0x9b40a385e08de3 0x46249cc6531026)))))))) (q (q (q (q (q (q (q (w 0x16b4164493b815e 0x13f411985188593 0x4c415845ad89ea 0x164c29f493d84e6) (w 0xcca49fc46d0a3e 0x3fc1fe494180be 0x251616b844a9287 0x1e8a4a3c3d90a7d)) (q (w 0x249c30b4949828e 0x24264848616924f 0x195440982731215 0xfd418783309217) (w 0x10cc1cf84348663 0x25360cd82ba9297 0x162a4a7c73f0abd 0xba41e649518a62))) (q (q (w 0x25560a487a292a7 0xad24abc6e70ccd 0x164c333495984d2 0x2ae04680aa92b7) (w 0x5fa21ec1570879 0x55c220417f82a2 0x89e0aa82268883 0x60a0d3c153034d)) (q (w 0x14e43cb418382a2 0x218e15788628f2f 0x227a21fc157087d 0x14d4468489f82ae) (w 0x23ce29b88f291a3 0x24b2458c5351161 0xabc3d1492d8552 0xb0e16182da92bb)))) (q (q (q (w 0x84216dc44508e1 0xb141be4211829a 0x53e0a7843a858b 0x230a1bec4bd0f5d) (w 0x54c400443b855e 0x1e9625a87a488e3 0x84a3d7c41511c5 0x128436d4213888e)) (q (w 0xf0e1e188228db7 0x23ba400c2ab0485 0x128426148238846 0x1d8e0ae87629187) (w 0x1e223d5c0f90f55 0x166c00048e38f16 0x62ce80008b37 0x16ca0acc5a302b1))) (q (q (w 0x16d42cd459d8b6a 0xb262da82c88b37 0x3a000c5ab0001 0x57c007415182a2) (w 0x55e0ab800e82bf 0x3a0a9c153001d 0x574007415582aa 0x168e30a800e82bb)) (q (w 0x3a2d5c63f001d 0x191400745b38c92 0x17ee2fd800e8b6b 0x3a30ac64d001d) (w 0x1704007463f8c86 0x1e0038166801f 0x59a005c00b02cd 0xb1c0a7400d801a))))) (q (q (q (q (w 0x644385414f8886 0xb1e1cd88de82cf 0x2462221c32909a1 0x108447f44d1896a) (w 0x5360a682128b83 0x1e6a109c5930db5 0x25242f046438006 0x163437388f707b2)) (q (w 0x12344a786688c8b 0x129c23684c30916 0x129c2c346498cc2 0x6c40b087d08c9b) (w 0x1c2e3ec86db8936 0x10b23cdc6490cc5 0xfd446e83a110e6 0xb441c2840509ea))) (q (q (w 0x1c0aa47d1887a 0xdac3cd48738016 0xd6425f479b869e 0x16742d448df86d6) (w 0x16a602681a68b3b 0x1fca3a4c74904c9 0xa423f9c005012a 0x237c2c548ef8132)) (q (w 0x23fe49c854291ef 0x16b2471c05f11c5 0xfd419189198aca 0x253e20382cf087a) (w 0xf5c30b80b70765 0x88432988f7085a 0x14ac1bd87d1080e 0x23de32f83890cb6)))) (q (q (q (w 0x1694329890d127d 0xdac1ac88df0cc6 0x98447f48df8cbe 0xf5c1f580e101b6) (w 0x13fc46f8433085a 0xb3c21e88f709ee 0xe2432d852b080e 0x199c32f87d1129e)) (q (w 0x1f444a783890f16 0xecc058861691bf 0xfac1c4891891ef 0x123c219842d028e) (w 0x19a432a866306d6 0x199c2c685950b26 0x1f4420382cf087a 0x256c33147d191be))) (q (q (w 0xc4449048df86d6 0x185c45485e091ff 0x24361098121028e 0x243442b83a10c91) (w 0xd3c1b283670cc6 0x199c299865b0cbe 0x13ec05988088c93 0x24e41f383a10bc2)) (q (w 0x10f4324894b085a 0x199c299865b0a36 0xfe449680ed11ba 0x194c1688405070a) (w 0x158a324c7d10a6a 0x163433488098a16 0x199c16884050c92 0x243624787d88c93)))))) (q (q (q (q (q (w 0x16342c986690cc6 0x1f44333858911be 0x13ac3cd48df8c92 0x101c333831f07ea) (w 0x170c05b88e28f37 0x4841f581450c2e 0x23fc219842d0cb2 0x237c20389090f36)) (q (w 0x194c32d8649059e 0x1f442c485350a66 0xe6446346498cbe 0x13dc1cd84fc8f37) (w 0x231e05b88008fa3 0x162a46fc7bf0b0d 0x12a42c348e38966 0x253e08d86169233))) (q (q (w 0x23724adc7030b0d 0x257e1688405065e 0x135426d81b10935 0x1984473866292c3) (w 0x259625c858a92c7 0x1924298895f0cb2 0x167a4afc2d1070a 0x1e7415949678536)) (q (w 0x246433049698da6 0x25b6471866292d7 0x1ba62f086d30dd1 0x10ca4a0c3551281) (w 0x10641b6896f827e 0x203640684d892e3 0x18ca4b9c4b312a1 0x25d6005800d000e)))) (q (q (q (w 0x1964254894112d9 0x25de09588a89283 0x5f445880ad022d 0x18cc2fe812500be) (w 0x3b407f80fb0c2e 0x23542e1890912f3 0x14c42c584b90cb2 0x101c1fa838f07f6)) (q (w 0x97c0be863292f7 0x25f6298822101fe 0x160c4bd830f0665 0x196430b805f06aa) (w 0x198c46a85c30972 0x257432a858b0966 0x25763248531080e 0x17c4bdc0b70239))) (q (q (w 0x185c2fe8653024a 0x257432480fb12f2 0xe3c32d85c312be 0xfd41fd86590712) (w 0x101c1b6831f06b2 0xc444a0497992be 0xfac1c483f5061e 0x23540a385c30c2e)) (q (w 0xb3c32485310cc2 0x2506203842d0866 0x1da4bfc5490b0d 0xd2448983fb008e) (w 0x25fc25486590622 0x19a42a488df0966 0x123c2b2497f8cc2 0xad41b188129303))))) (q (q (q (q (w 0x5144bf898110c6 0x1c0c1f580e101b6 0x257416786490a62 0x10b421981210cce) (w 0x25e44a08655080e 0x12cc406436392be 0x19a42d6843712c6 0x159432a81210a62)) (q (w 0xfd4139830f0646 0xd8c1f183890bc2 0x10cc21689410caa 0x257420382cf0c92) (w 0xd8e4bc866712be 0xfd2409c2210521 0x4844544941863e 0xbbc1ea495d8c2e))) (q (q (w 0xfd4188879092c7 0xd8c203878b0712 0x1634333436392be 0x25b24bcc66912bf) (w 0x192429886670b26 0x10e4271436386c6 0x25b613685408c93 0x25124bfc4b50b15)) (q (w 0x2c41d94983894e 0x158a4c3c3d9130b 0x1ba432a49898736 0x1cd2374c1410276) (w 0xf6447b446f88de 0x140437347358bc2 0x262e00f815091ef 0x1b9a4c6c51d0f81)))) (q (q (q (w 0x14e42c5498f8a72 0x12c31949918966 0x162c1a083cc9327 0xd061bf853b07ea) (w 0x19a446484ff0dcd 0xcec2c5853911ee 0x12e432246e787ea 0x19144c7858a8c8b)) (q (w 0xf6448485790a02 0x19a2322c9490bc2 0xe6c32288f79192 0xd0432d83d90dce) (w 0x17844aa842d06f2 0x199421889091292 0xd063ae82d106c6 0x1bc2322c501127d))) (q (q (w 0x197c25c853905da 0x199446e84410c8a 0x24b432986630cce 0x13c07e863311ee) (w 0xe5c1d083f507f2 0xb441b1834107ae 0x24721a0c6670eba 0xec2373c37f0a76)) (q (w 0xf6416b833106f6 0xd3c2f086e70cb6 0x10c421686591292 0xd8c332851d10b2) (w 0x24244c8865f0b06 0xd9448786588663 0x197c2c18433069e 0xfd418789091322))))))) (q (q (q (q (q (q (w 0x243e02f811691ef 0x198424584390905 0x243c32c84b50fb2 0x10ac2e186170162) (w 0x3b447b812112aa 0xfd41fc85e1061e 0xf741cb83e70cb6 0x24244c8865f0662)) (q (w 0xb442bc85830682 0xd8c33286670eba 0x19842a588de8663 0x199447bc51d0683) (w 0x152c2c3492d86c6 0xeca4cac661131f 0x13c319499786f6 0x24441fa83f90122))) (q (q (w 0x266e1bf899987a2 0xfcc47a89130c65 0xcc44968666933b 0x1cd60a38734925b) (w 0x1474330854b1231 0x216432c83630cca 0xcc4333892d0eba 0xd944ae84329233)) (q (w 0x178407688f711ba 0xe5c1f3865b07f2 0xb44198891907ba 0xd8c33286670eba) (w 0x8d410582ba8663 0x296052816302ca 0x11b4052886d0751 0x14ec048865f1272)))) (q (q (q (w 0x1e2c4cd87dd0a6e 0xce428e81470282 0xd9c42c866307ea 0x10c41fc8791085a) (w 0x20dc05f8632814b 0x2172319c78b0fba 0x195431985e104e6 0xce433185c3014a)) (q (w 0x13c3c8885906ce 0x48433283f507f2 0x1e2a052c42d0862 0x1e2a052c0a506fe) (w 0xd8c19880a507ba 0x296333875d05a2 0x1f12198c8d70ccd 0x11b446146339216))) (q (q (w 0x1f16058811c8ebb 0xfea47bc0ed07f1 0xc3c1fa490b81da 0x3b42e0491986f6) (w 0x1fce04d87f2925b 0x1ba609f81210dd1 0x1fd24aec93f0cbd 0x841ea499b84fa)) (q (w 0x2686251895a933f 0xafa4d1c43709c9 0x53c27249a5840e 0x136418384d6829f) (w 0x142c1c084f4934f 0x143427b49a98a66 0x26b619183189357 0x26be4ad84a90cc1))))) (q (q (q (q (w 0x1394271808b0589 0xbbc05f83d4858b 0x258e06289629363 0x26661c485331331) (w 0x15922dcc59f0b71 0x14043f149b387de 0x26de1198516936b 0x26e6234830108c1)) (q (w 0xa424ddc3230ac9 0x23424dec56309de 0x3ec14849bf887a 0x270e2a486609383) (w 0x271629b82ef07a5 0xa4a4e3c2e505a1 0x2641c849c981ee 0x22bc21949cb87f6))) (q (q (w 0xfa44c285e0939b 0xe441fa498587ae 0x27461848960939f 0xe44477c09b11dd) (w 0x25a64b4865493a7 0x1e762fe879d1279 0x24f614881ab0b51 0x17f432a813312d1)) (q (w 0x1e7449749698b86 0x19823cec65512d2 0x1b4c263892f891a 0x25a61b1834f06e6) (w 0x26ba374c6e90f39 0x10c23cec6691386 0x2924d7c9cd07ba 0x2756216837106d6)))) (q (q (q (w 0x19942a3851d12d5 0x10ba4b5c6670cd2 0x198c25189690dd2 0xf84334866713aa) (w 0x1ba63ce896b06c6 0x198c25189690869 0xd8c1f086690e5e 0x17f24b4c79d12d6)) (q (w 0xe2420583d10c66 0x14cc32a86690cce 0x1e744b5836307c2 0x18ce37489690242) (w 0xb2c259847312c1 0x25a61bd84e68dd3 0x14cc21a82fd0da1 0x1e744b5836307c2))) (q (q (w 0xf44056811c8da3 0x185c2e1805f0712 0xf8436881210292 0x18cc4b583630a66) (w 0x123c1a046338f3a 0x199428e86330aca 0xfea1a0c0a50cce 0x2404c86d18632)) (q (w 0xcbc3cec8dd0722 0x25ae1a082cd0596 0x199c332851d1329 0xf844ea86630946) (w 0x18cc204834112d6 0x14d4110825e8683 0xd8c460863292d7 0x261430b48c18682)))))) (q (q (q (q (q (w 0x196c38188dd06f6 0xb2c19789d507c2 0x2682381c34106c6 0x1c0c33183411332) (w 0x26541f0895a932b 0x198c251834106c6 0x25f425f495b8e06 0x24e42d282210522)) (q (w 0x195436982b504ce 0x23741bd838f0e6a 0x199c197842d06e6 0x4841a083630596) (w 0x15cc38186631182 0x266432d470392b6 0x2612381c3410e06 0x196c16588dd06f6))) (q (q (w 0x1c0c30b836307c2 0xd04197895b0ae6 0x1c0e43182b48683 0xd0631984090681) (w 0x2712319c2e507a5 0x23dc2e04863818a 0x1b5247bc37b1183 0xfd236ac39f064e)) (q (w 0x25c11349399396 0x9924adc28f0526 0xb3c052497d843e 0xe3c27e4985859a) (w 0x124c0ff84dc932b 0x268618286e89333 0xb424e5c4bf0b15 0x12442b04327864e)))) (q (q (q (w 0x275e110892293ab 0x10b24ecc003018d 0xba422f49db8812 0xbfc49049dd8972) (w 0x16c4a749df868a 0x27861888938929f 0x1bce17586f307a5 0x19324f1c2cf13c1)) (q (w 0x264c1a549e58a96 0x264e174873b0de6 0xe24a7c0ed129d 0xf4a01cc2c1032a) (w 0x254c1748993012a 0x279e02483489327 0x197a4cec0991339 0x7c0bf464d8c9a))) (q (q (w 0xc86190889893d3 0x1352416c38f1059 0xd6c40c49eb8646 0x22761b0889c9033) (w 0x1b6a4f6c3110e75 0x27ac4b046db8646 0x1b6e36d87d893d7 0x237a3ecc2250529)) (q (w 0x14fa4f7c65b0a4e 0x151c46f49f18a02 0x14541d449f38a4e 0x27de0be893693eb) (w 0x14dc1e9809512a5 0x24447949f985d2 0xc2437849fb8132 0x62c0bf49fd88be))))) (q (q (q (q (w 0x280619482d093ff 0x12624abc4ff12ad 0x26741fa4a03859e 0x25924cec3110e86) (w 0x255c2b14a058a62 0x147c3334957896a 0x127425c85870cbe 0x282628d858a940f)) (q (w 0x10ca505c7c50c2d 0x253c1fb4a0d8816 0xd141a481210772 0x223c20383110866) (w 0xd0432c89850796 0xfdc4f9865a87ef 0x2744052494f8cd2 0x27824f9c9850796))) (q (q (w 0x253c4f989e1880e 0xd0432c898507ee 0x2b43c443f789be 0xd2c1a288ab00b6) (w 0x19644c283cb05ba 0x101c05281210682 0x19a42a389ef129f 0xf2c1fb842d086a)) (q (w 0x27be1a08659130a 0x193633086e90c99 0x27bc4a7865b0a4e 0x10d42168407014a) (w 0x19644c283cb07ee 0xfde33485470682 0x237a4a7c1211415 0xd8c504864d1412)))) (q (q (q (w 0x26141e583f70cca 0x19a44e183410cb2 0x1936203893887ef 0xfdc3308549140d) (w 0xfde33483410cb2 0x237e1c482dd0799 0x19942a587bf0661 0x253c32d43318cc2)) (q (w 0x16c47485e1111e 0x267405282ff0696 0x10cc2168331096a 0x26141e583f70812) (w 0x1e22198c3410cb2 0x4842d286530166 0x17841f0865b0866 0xbfc1a5805b07d2))) (q (q (w 0x1024216833106c6 0x19644c283cb07ee 0x12e44ab43318682 0x102421683d70662) (w 0x19644c283cb07ee 0x14342b143318682 0xd8e1cb88dc8683 0xe421fbc48f05a2)) (q (w 0xfdc2b247898136 0xdec39a43f78812 0xb2c1f088dd0cb6 0x164c32a866307ee) (w 0x15ac21986670b2a 0xcc44af86690812 0xfdc2c986628e6b 0x19a439a83050cce))))))))) (q (q (q (q (q (q (q (q (w 0x23221fbc33112be 0x255e16887358742 0x10241b284b5133a 0x232423888ec92bf) (w 0x80c15b831712ea 0x1ef426a86390362 0x10cc4af830905fe 0x198c20484b506ca)) (q (w 0x16542c986690caa 0xcc41fb86670b1a 0x10b4204897887ef 0x17824afc3f70662) (w 0x185c02f8147129e 0x163433484090862 0x19642ca865507ee 0x164c33183770b86))) (q (q (w 0x253e198866712be 0x196c4bcc37f11b9 0x1024457836b129e 0x16342c986690cc6) (w 0x253e198895f0cce 0x198c4afc40910b1 0x199c2c685930cd2 0xcc619883f7129e)) (q (w 0x19921fbc1b10ac1 0x15c42634927924e 0x62c105494f8b06 0x270e06f8112933b) (w 0x11f24f7c19f0909 0x15a4f9c309032e 0x2540a84325864a 0x5ec21e4a078046)))) (q (q (q (w 0xbac1e94a0983aa 0x19dc254866e9417 0x1c141748706941f 0x284e0d282929423) (w 0xf4a50ac19f0375 0x9cc33e4a1787c6 0xf4c1cb86f69433 0x222250dc8a105d6)) (q (w 0x86c0034a1d893e 0x200e2a48802943f 0x288620c841505a1 0x288e006800b0c6d) (w 0x19da512c0fb0525 0x25cc2204a278952 0x71c2314a2988be 0x28a429886f70882))) (q (q (w 0x12ac25386530cea 0xb3424e86770f7a 0x289c33782ff0612 0x7c0e389fe944f) (w 0x127c5138678838f 0x252c3c749ff8cee 0x19bc4ff8874944f 0xe5c41f48758952)) (q (w 0x27fc513842710ea 0x12ac32980750c6e 0x12741a583450096 0x21d633b84a90cde) (w 0x13d2511c0071445 0x752513c3a1072e 0xd943374a2989a6 0x19dc24f86790952))))) (q (q (q (q (w 0x1154514487590ea 0x28ae039834c9453 0xd6c16883970f25 0x1cc1a486d513fe) (w 0x127c33b4a2d893a 0x28b65168a2f8cf2 0x28c6421818303ad 0x19da516c3171459)) (q (w 0x28b651686530956 0x23a433889250bc5 0x16042bd83d7111e 0xb422bdc87505a6) (w 0x15ec30c464d8c9a 0x19341c783f48af7 0x15ec1678311080e 0xbb431b82e913fe))) (q (q (w 0x21d433b84a70cea 0xe7c449457b945a 0xfec04c83f48c9b 0x224e0fc81d490eb) (w 0xfe22bdc57b141d 0xff2492c39f072e 0x2544ffc4e10632 0x10f427d853c941f)) (q (w 0x28ce10d828e945b 0x104407d89bd07f1 0x28de1b38432946b 0xafa51cc2810579) (w 0x8941484a3b83f6 0x28fe4b888e8947b 0x114e229830108f5 0x60a520c1b10ac9)))) (q (q (q (w 0x1ac31b4a438322 0x1c244ca4a4580de 0xa0c5114a478c6e 0xe6c28b4a498502) (w 0x21242b24a4b89d6 0x38c0cc803a9093 0xbac037834681c7 0x293e39f83f8949b)) (q (w 0x1b6a528c29d0bf1 0xd841a24a5393a2 0x295e119822694ab 0x122252cc46d0c59) (w 0x29760eb8a5b833e 0x297e1e68a0707a5 0x1eca530c39f07f1 0xfea531c16103da))) (q (q (w 0x29841684a6581fe 0x299e049815494c3 0xff41fd8399064d 0xd2a534c2fd064f) (w 0xbfc17a471b8e36 0x29ae1ea83d105eb 0xe2427e4a6d8716 0x13d411984fc94df)) (q (w 0x13845304a718712 0x29ce0bc826294c3 0x29d60a9815103ad 0x29de15b82b501f1) (w 0x117c234819102fd 0x1d263a4875282ff 0xbac450839707a5 0x15f42c2824494f3)))))) (q (q (q (q (q (w 0x29f6187848894f7 0x12e43e14a7f869a 0x2a0618484668f87 0xad2541c2e908d1) (w 0x29a41a44a858eb2 0xb8c1684a69869a 0x5fe174817e950f 0x2562544c46b0989)) (q (w 0x1c6c4794a8b83ba 0x113a38dc2e91116 0x7f415d4a8d82d6 0x113621c844c951f) (w 0x2a4653381530529 0x2a4e184830107a5 0x121a54ac4590879 0x8417a4a97891a))) (q (q (w 0x11a217ac3d507a2 0x298254cc01f0042 0x29861ea83d105c6 0x110254dc1dd0375) (w 0xba44798469071a 0xe441cc83fa953b 0x121a550c943153f 0x6c424c4487861e)) (q (w 0x238614e88e09547 0x213a552c2730bd5 0xd2a427c4b505c2 0x12d41b089610602) (w 0x10344c48a4e86c3 0x10541e54aa7859a 0x10d2554c431086a 0x2cc4034aab8796)))) (q (q (q (w 0x12e416f8a80900f 0x2ab60ed82b29503 0x1922557c4950ac9 0xbda558c5770afa) (w 0xbfc17b4ab38602 0x2ade21c84e4956b 0x16fa55cc5770afa 0x172255dc06100ce)) (q (w 0x2aee55d861f00ba 0x186255ec3550991 0x47255fc2ad0552 0x14bc1d94ac180ce) (w 0xe2427a4ac3816e 0x1a04033861a958b 0x249e1568926958f 0xa9c3d1874703a1))) (q (q (w 0x1c2d94ac9855a 0x7a40034acb8016 0x7a44394acd83de 0x1c2d14acf83de) (w 0xaac568c00d0016 0x51c15f4ad39446 0x54c0a881d095ab 0x168a56bc00b000e)) (q (w 0x125446e4ad981fa 0x744023898a95b7 0x342d1498b83a6 0x288c1558acd0016) (w 0xa0c140827d03d2 0x2afc4844ad595aa 0x2b5613e8ad5157f 0x2b5a56ec8331315))))) (q (q (q (q (w 0x2b741494ad7801a 0x2b5c570c1a115bf 0x1bf4153876495c7 0x2a6443f86248dfb) (w 0x28723b2c57f0ae2 0x268c3b24ae586aa 0x1d962bf85790a02 0x15942b083a30a2d)) (q (w 0x1d94574c62f15cf 0x88412681d70c56 0x1d8c1478177041e 0x7b4314862d04ce) (w 0x1d9656881ab0362 0x2b8a575c0fd0529 0x1fc42a047658eca 0x15c41108aed8c56))) (q (q (w 0x1502577c62d0afe 0x18aa578c57f0ae2 0x2bc427f87f109ee 0x2bce316846d15de) (w 0x1b446183550b7d 0x6c40e780470b46 0x187c2b885610916 0xa4c124886d0c4a)) (q (w 0x11b4579828f1066 0x12dc44f86250c52 0x1d942c484bd0976 0x15c43168ad10342) (w 0x9e43d182670afe 0x1d9656a86fd04fe 0x1c57ac00d0e65 0x21fa57bc1a1034a)))) (q (q (q (w 0x2a6257cc57f0ae2 0x12ec0eb87631346 0x15e43b1caf90d0a 0x83c34682670afe) (w 0x20cc4398249049a 0x2bdc14782210d16 0x1bf43d1827904fe 0x268e56a8765054e)) (q (w 0x1e8c25d83f71315 0x230a57dc2931066 0x122c03685c706aa 0x2b2402385610e66) (w 0x1a1423683f7039e 0x21cc4d184ff15f6 0xa3c41982930492 0x9fc57b868d0ae2))) (q (q (w 0xa9c3d186fd04f2 0x2bd2461cad50eca 0x262a4d1c0070016 0x1a24564c4b703da) (w 0x2bdc46188330526 0x1d9415389a30f46 0x2b5437e827904fe 0x2b243b186889187)) (q (w 0x934124868b0a02 0xa3c149820f0442 0x1a34133857f0af2 0x9fc4d187a315ee) (w 0x230c34786fd04f2 0x1d8e3b282a715aa 0x230e0bb80bd04c9 0x1d8a572c57115c9))))))) (q (q (q (q (q (q (w 0x9fc3d18af71066 0xa9c56a86fd04f2 0x12dc53147638eca 0x13dc3e8870c8ecb) (w 0x2b5625b81d094c7 0xff257ac4b70f9d 0x26e41794afb8136 0x1a1416b868295fb)) (q (w 0x64c0c681d095ff 0x2c0e128858a9603 0x6b442ac8550a2d 0x12dc24c4b058e2e) (w 0x158c2b081a7065a 0xfbc2b147178e2e 0x12443b24b07858e 0x2c260d082928ecb))) (q (q (w 0x73a585c22f051d 0x1452586c193031a 0x160c19a451590aa 0x1c4434448558b0a) (w 0x2a4e549847a961f 0x162a588c8af09b5 0x72c2c54b138976 0x2c5e299858a962b)) (q (w 0x1064219832b0225 0x2c6e1c68a6a9633 0x2c7629d817704c9 0x250a071c30b01c5) (w 0x89c14849438096 0x15c42a14b1f8fd6 0xf5c2a14b218afe 0x2c96259843c9647)))) (q (q (q (w 0x2c9e33882a90cb5 0x16142c183530669 0x2ca60e28b0a86a7 0x158c2b0832d0931) (w 0xaf2596c2371657 0x2cc62f18b2f8ec6 0x2cbe37e8b2f0bb5 0x1bf459782ab1661)) (q (w 0x3410c828c965f 0x2cc60e181e903de 0x2cce31b82ab0b45 0x28b259acb0b0579) (w 0x118c29e4b378a62 0xaac3144b398882 0xafc37e4b3b8cf2 0x2cfe57c8b3a967b))) (q (q (w 0x12125a0c3ff107d 0x14c421e4b43886e 0x26427d8b4589f2 0x3f41484b47947a) (w 0x7bc56982191693 0x2afc37e8b3d03d2 0x2d3615e86fc9697 0xd3c1aa87c30cdd)) (q (w 0x15c43898675098e 0x19d25a7c48d0b06 0x10d429b834f0faa 0xf5c1ec86710b16) (w 0x54c33b848d169e 0x15c458581a50386 0x99c5a58b2f0b06 0x171459481d90cfa))))) (q (q (q (q (w 0x1bf40fb8b3b03ea 0x2cac33f4b4f957e 0xaac55f81f7169e 0x1bf45a6823702ca) (w 0x2b4a5a6c6fd057e 0x2d3459e81e903de 0xaf259ec6fd157e 0x244c30f4b4d965a)) (q (w 0x13ea5a7c34f06aa 0x18ac5a18b5187de 0x15e42b883ff136a 0x2d0e313848d0b06) (w 0x189401482ed06f1 0xf0c38980cb116a 0x10cc45f83d701c6 0x1fac5a1858b0862))) (q (q (w 0x8dc117826701a2 0x7040e18b2f0c5a 0x67c0d28b4b02a6 0xaf45948b4d0c5e) (w 0x2cec0f481ef15a6 0x2afc37e81f503ee 0x244406340e3967a 0x38c14743c387a2)) (q (w 0x7bc56982bd045e 0x38e37e8abf03d2 0x2a64594c17b03a9 0x24c62468930965f) (w 0x38e37e80e3057d 0xdb61b6837305a1 0x2cf600e802303a9 0x2d0e0f981ed15a1)))) (q (q (q (w 0x18aa5a5c73f0ac9 0x1bc2d144e789ce 0x147c3164b5380d6 0x12bc0ee874a96ab) (w 0xb3445786e896af 0x2d565aa86248dd3 0x136426e84b308f5 0x2d6e1cd88dc96b3)) (q (w 0x2d7658585a90fd5 0x13925afc8af0859 0x12dc2c54b618f5a 0x8bc3bb8abe96c7) (w 0xdd41684b65842a 0x2da607d83f896cf 0x612225c5250895 0xc2423e4b6b8b1e))) (q (q (w 0xb2c23e4b6d8336 0x2dc60f284c496df 0xac06982750c59 0x161a015c107020a) (w 0xd643b187610e9e 0x23a43288433057a 0x189a069c3e3028e 0x167c2d78357143a)) (q (w 0xa7c06985db0056 0x184c20184010542 0x18a42c786230c3a 0xae2a783d707fe) (w 0x34e1b380710691 0x162082c4b509b5 0x20c040813d0086 0x74a021c2cb0606)))))) (q (q (q (q (q (w 0x196a040c58903d2 0x178429d866707b2 0x14ec2f541078ca6 0xf642f142758bc6) (w 0xc1c23e43038cfa 0x167e13d82c08a9f 0x1d8616682cf06f1 0x1e623b7c76f0e55)) (q (w 0x2c4c31247998976 0xf34180891c96e7 0x2dde21e84fc96eb 0x1bba5bcc1e90575) (w 0x1cba377c5830afe 0x2b425bdc2cb11d2 0x7525bec20303fa 0xd825bfc1970322))) (q (q (w 0x14cc53743618596 0x2e060f384c694df 0xaac3134b838b2e 0x24ee091893a970b) (w 0x11462c1857f08a1 0xa4414981a514cd 0x19c41518682970f 0x2e2e25d89509713)) (q (w 0x2e3610181fd1445 0xf2a5c7c40b0e39 0x10d25c8c43307ba 0x19c3374b93911e) (w 0x2e5e28882d0972b 0x110a5ccc3e10c99 0x11419244438362 0xc9629b89dc808b)))) (q (q (q (w 0x28e24eec27d1491 0x12f40694a398272 0x258e29c896281a7 0x28724ccc36f1331) (w 0x14cc5384a1d8b1e 0x21ce00688729493 0x2b0a401c58f1005 0x12e45414a718842)) (q (w 0x2b0e0628b1c9507 0x28a24ebc53513ad 0x10844bd4a29896e 0x2af62518abc92f7) (w 0x8aa58ec59316ad 0x16344c6422b8af2 0x26d62a589b4931b 0x1d22518c4bd1461))) (q (q (w 0xa8c54547498a76 0x5fe25c817e9517 0x2d3254dc2a51535 0x14bc48b4b4d82ca) (w 0x2d5e2c688d6922f 0x261a47fc2cb11fd 0x16442ac49878842 0x282644f8a088b23)) (q (w 0x6ea5cdc40d1011 0xa8c4ac4b9d854a 0x1f1621087c492b3 0xec25b5c49f16d5) (w 0xb541a94b9f883e 0x243e20f890e86a7 0x161a5d0c2a50df5 0x16544064ba38b1a))))) (q (q (q (q (w 0x32c00280cc974b 0x33629b89528197 0x2a0a44ec4b51139 0x14cc46f49538a6e) (w 0x25ee155897a91bf 0x26d2541c225168d 0x12e438d49b58b26 0x2a2e2cb8a8a8e37)) (q (w 0x2d5a0bfc53702fd 0x14844c34b478a8e 0x264e29b899296af 0x279254ec5371539) (w 0x165c5d049e58a4a 0x263e293898e9743 0xaea5d3c1ad0931 0x6840e08a23046e))) (q (q (w 0x28f2511c1711066 0xa3c026863701fa 0xd2a5d4c4ed0522 0x19bc5d482e106be) (w 0x1f1c15d4ba98b12 0x26de27689b69757 0x2eb63e8851909ed 0x16424cfc01d133d)) (q (w 0x128436c4591853a 0x9c22b8a428db3 0x2ebe13b82ba88af 0x9dc56b4bb195ae) (w 0x6b43d94bb384f6 0x9ec13b8974976b 0x2e7e16b8b9e976f 0x2ee635082d70d75)))) (q (q (q (w 0x2eee23089b908f9 0x97c00e80930b45 0x24125dec1d504c6 0x16fa482c5850afe) (w 0x3225dfc3550292 0x11b43674bc1803a 0x16e416d4bc38d76 0x16e61d380a885b7)) (q (w 0x162a5e2c1d91439 0x1cc2d14bc78e8e 0x1d44024bc980ea 0x14e45394bcb897a) (w 0x2f363f884e494e7 0x1b2a5e7c4290ac5 0x29d25e8c6b708da 0x2b340058bd3801a))) (q (q (w 0x16aa5eac1e903de 0x7a4566800b001a 0x2f5e342827703de 0x1c005800d0c29) (w 0x7a45edc27717b3 0x2bf42344bdd8326 0x1aa428086ac95fb 0x9dc13d8ae297bf)) (q (w 0x1ddc25b81f717c3 0x684564829297c7 0x206c2b14ac9800a 0x2f9e1cd83d097cb) (w 0x18825f4c4b715c1 0x14dc3f88beb922e 0x1ecc5c5858b0c56 0x18b425b81f70ae2)))))))) (q (q (q (q (q (q (q (w 0x15fc2b88aec97db 0xb2c23d8b8b0c5a 0x11ac0cd8bed0936 0x176c13386190f9e) (w 0x2f8c3b18be9096e 0x2322576c77703ee 0x66c56b8bed846e 0x23725f7c4b703ee)) (q (w 0x162c5f8c2371496 0x136c3bd83650ac6 0x12dc260848f17de 0x15343bb81f717d2) (w 0x1dec26c4be995da 0x2bb42a68be90aca 0x1dee25b81f70982 0x24c576c0910521))) (q (q (w 0x7dc3b182ba97d3 0x2fd60fb82be97e7 0x2ecc12781a115a9 0x2fde3bb81f7096e) (w 0x2fa45fb8bf3018d 0x2fde25b81f7167a 0x292c28587dd1671 0x2c4421485630b16)) (q (w 0x2bd426b84db0652 0x75401087770336 0x7dc0b1816102de 0x1f765fb8bf5096e) (w 0x12dc26d8bcf15e9 0x24ac24d4af5846e 0x19c44e287b31192 0xa1c11b83d70606)))) (q (q (q (w 0x15c457a846b0a8a 0x99c5fb8bf50afe 0x7dc56482870cfa 0x1f743bb8bf3096e) (w 0x126a3eec77b0556 0x1ecc23d82cb17de 0xd2a24dc4b703ee 0x15120b3c1d502ce)) (q (w 0x72454e86710606 0x136c235849b02ce 0x2fdc2bf857106ca 0x7dc33e826717e6) (w 0x1f740d28b33096e 0x1dec15587770342 0x136c0cd877682cf 0x12dc0fb816706ca))) (q (q (w 0x1ddc07e87ea82cf 0x52403c8b7f001a 0x1f745998bf5096e 0x63451181828937) (w 0x10a403c856303aa 0x136c3e782bb0292 0x2fd425b81f70936 0x1f740d28b330342)) (q (w 0x59e3bd82ab02ce 0x2cca24dc0470525 0x74c3ee849b1066 0x59e0b381f7096e) (w 0x1ddc3bdc249051d 0x1f760b381f715aa 0x1f740d08bb30eed 0x1f760b384b703ee))))) (q (q (q (q (w 0x25d65be82ad12e9 0x1ee42d4c5a90521 0x2d9455f8a2382ca 0x60412e4a9d8fba) (w 0x1592564c0050122 0x80c4264af58812 0x2df6060875296cb 0x1f740fe820312e9)) (q (w 0xab45684975953a 0x1e1c13d8bcf976e 0x2a743ee8abf0582 0x2f3c55f4bef92ea) (w 0xa3a54eca9d0fba 0x8845314bcf924e 0x2fde248856497e7 0x2fe65d681750879))) (q (q (w 0x2fee110853512d6 0x197a5fec9750575 0x19a25ffc625055a 0x2752600c62f055a) (w 0xa3a601c4910a2a 0x1364602c24d035a 0x301e25a836512fe 0x88431587ad1799)) (q (w 0x15e40d6828f041e 0x1f8446e4bcd8afe 0x15fc2bc842906d6 0x1f843f784dc8fc3) (w 0x2fcc31587ad0fe2 0x15c45e687b30b12 0x10f431682670afe 0x2a74603899117fe)))) (q (q (q (w 0x2afc4ba8bfd04f6 0x1f865f782ad0fba 0x2a743f0849115e9 0x1f7455f8bfd04f6) (w 0x2fcc45186648fc3 0xc2421684091802 0x13745ac858908d6 0x2644457843d0f66)) (q (w 0x25d42bf8571130a 0x2afc5fe827b04ce 0x228e3ee87e10cce 0x14044c88ab717fd) (w 0x1984600820f124e 0x228c0d68491051e 0x2a743f086170cce 0x1f7455f8bfd04f6))) (q (q (w 0x24aa3eec57f0af2 0x1f862bf85711646 0x150c2a083db08dd 0xa7c1edc57f0ae2) (w 0x15542ab84010806 0x198c2bc8661091a 0x19743188c010fba 0x2edc0d485710cae)) (q (w 0x11be0a085fd157e 0x67c21b87cd0cc1 0x249c29a828f14c6 0x92c14745fd8cca) (w 0x10d445980a50e1e 0xf5c1ec81070cb6 0x11bc15f81ab0a86 0x8f42bf8571176e)))))) (q (q (q (q (q (w 0xf32083c0d1157e 0x12e44c9446f87da 0xd5423686590cbe 0x123450e84c5069e) (w 0x196c2c185710cc2 0x195e0ec82ba8c63 0x2c841eb83d90c62 0x198c15e81490b86)) (q (w 0x41e0838c010fba 0x18c63b189490579 0x41e31881070bc1 0xaea318c3d91209) (w 0x199c083865d84ce 0x1f361aa8a1c8e1f 0x12e433088a38cb2 0x2afc29c86630b16))) (q (q (w 0xaf40a485c30fba 0x24bc262497583b2 0x11b40ec85830ae2 0x1c3c4ba866317fe) (w 0x1f74333810704ce 0x62c4b541079802 0x1234262470f93ae 0x25d65db82bc925f)) (q (w 0x199c0d58501179d 0x261615f82bd176e 0x281a4c9c5010ccd 0x9841478291009a) (w 0x249c29a896b09f2 0x13fc15b89930cca 0x185c08382bb130a 0x17f2493cabf1802)))) (q (q (q (w 0x41c49386670a02 0x2afc3318c010c2e 0x41e3ee85830af2 0x2f522fec2b717c1) (w 0xafc14789278386 0x14d45f9889f0bfa 0x2b2a2fec2770442 0x3430a87310a02)) (q (w 0x45a4c2c0070016 0xbd435589938162 0x83c21c84e906f6 0xa3c35c86c101da) (w 0x12f4149805b003a 0x7440e785890976 0x16142bf857902ee 0x6ca4ebc1a103d2))) (q (q (w 0x2c8624b8a9d80aa 0x2ede0d088330c29 0x11c3bdc77b039d 0x275e4eb85f4979b) (w 0x2f3e3b187f10a02 0x174c35f89310d39 0x1e45e786c517a2 0x160c2b884bb097a)) (q (w 0x7a40d0877b0fba 0x24c613b827b130a 0x2dc62c1857116e1 0x56416483570985) (w 0x1424283848d16e2 0x1b2c5e885d30d7e 0x15c436286910c8e 0x2eda1abc4470b06))))) (q (q (q (q (w 0x2c8418d83570a02 0x24c40e8817702f2 0x50409081a90fba 0x2c245e682bf0292) (w 0x17f44c281e90342 0xd5e083827704f6 0x2f0c35d844d0d85 0x12f40e8816902f2)) (q (w 0x113636685830afe 0xb240ac81e51579 0x1aec59083530636 0x144c584bb1786) (w 0x141422680790d42 0x1a4c36685d70a06 0xd5c36486cf0c9e 0x2c245e6877b00b6))) (q (q (w 0x68415f81410292 0x111c4c281a903d2 0x9ec13b87dd0ae2 0x10b20d4c1070bfa) (w 0x1f840d9832b1646 0x796203857f0ae2 0x4840f289d70c59 0x7960d081e9057e)) (q (w 0x1b143658bd10a81 0x262c25d8b2103ca 0x15fc2b88079000a 0x17f43b182670fba) (w 0x2c245e6877b0352 0xafc0a481410342 0x7420f2c10703d2 0x6840f284bd1606)))) (q (q (q (w 0x2eca0f2c10703d2 0x2be42da42c997ba 0x2c00686150b56 0x99c3ee831b800e) (w 0x7940d4827b04ee 0x2c006815686a7 0x5e45dd4357800e 0x41c3ee83530a72)) (q (w 0x9dc13d81e506ae 0xd4c25d831a86a7 0x9dc13d81a903ca 0x41e08387dd04ce) (w 0x13a20d4c21510e5 0x140436241e58872 0x70415d431b8d92 0x19da223c7b906a7))) (q (q (w 0x15e455b444d970a 0xaac2ff44e98afe 0x50437e45038bf2 0x504281450581c6) (w 0x1bf407182a10a0f 0x38c28386fc8543 0xfec0cf84868a0f 0x14262c185790526)) (q (w 0x2cc30f82d7076d 0x162c3108625097a 0x15fc27883891716 0x51c2ed8abf0b0a) (w 0x38c1bd86190dfa 0x15fc2bc820f09ce 0x131a273c37b0aa2 0x15c40ec81c5169e))))))) (q (q (q (q (q (q (w 0x1f7459d8abf0b06 0x1bf407181490b7e 0x99c1ed862c89e3 0xa7c15087dd1676) (w 0x18742a884010806 0x51c2ed86230c26 0x17f637e80e30a0e 0xa3c2fe84f10575)) (q (w 0x2ccc37e83f309ce 0x113428480ff01fa 0x21aa273c3ff0aa6 0x13c62a985830af2) (w 0xea418f83cb0631 0xac1198231085a 0xae1ff81d9159e 0xa3c01585fd0575))) (q (q (w 0x139c1fa830f09e2 0x5243ee8abf0b7e 0x142407f80fd0dfa 0xffc2a980e3089a) (w 0xb3c386402b8a0e 0xea61f9831909ea 0xfd41c489930ce1 0x19bc113805f0752)) (q (w 0x162425e889f1616 0x4842c28adf0576 0xaac07e80ff01c6 0x25a41fa44e7851e) (w 0x13c633d857f0af2 0x8418c8b6f1671 0x162c0eb853700ea 0x10e433a84bb02f6)))) (q (q (q (w 0x86c33d84f109ca 0x83c27381ef159e 0x15342bf8579051e 0x171407e80ff089a) (w 0x38c0a385e30292 0x15e424344e78556 0xe6c11d44f18b06 0x13ac28945fd873a)) (q (w 0xfd42fe80a70476 0x714566858b09e2 0x51c080854d056e 0x20841a640a7833e) (w 0xf6c33e44f180ea 0xa2c05382bb04ce 0x18d433985e309ce 0x2ccc01582ab0cda))) (q (q (w 0x2afc28480ff01fa 0xa7c15087dd1676 0x40c200840307fe 0x1bf40a385530aa2) (w 0xae28380e3089a 0x29e33d85010cf9 0x1534081c7f10c55 0xa7c15580a6853f)) (q (w 0x86c14fc555014f 0x123401585790ae2 0x1f7459d828f089a 0x210c56942a18dfa) (w 0x12f403a858b0102 0xea2040cabf0dfa 0x2b3c56f82bb0b12 0x89c5c5843d0102))))) (q (q (q (q (w 0xa4c07f8b330542 0x2afc2a6828f1066 0x26c14840818dfa 0xea60f782ba8543) (w 0x2040cf8a970899 0x1f7459d85830af2 0x187a040c30f0dfa 0x11321edc66f0556)) (q (w 0x2cec2bc85710fc6 0x139e37e802b0fba 0x2efc1aa82ab0b89 0x1bf43ee8b3b01c6) (w 0x1426246844c8a0f 0x188431287ad1289 0xaea2a8c5830afe 0x14242c1857110be))) (q (q (w 0x277a2a9c7dd1676 0x154c37e45fd8856 0x16242784553869e 0x2ccc48f8a8289e3) (w 0x154c15b837d09e2 0xac2bc85710a7a 0x2cec040850901c6 0x13c655f86fd0fba)) (q (w 0xa7a2a9c2ab0ce9 0x15c427886138a66 0x2cec284802b0af2 0x1892278c6fd0fba) (w 0x20b429e45538aa6 0x15e42b886128c3b 0xd240398b330c3a 0x142401584f11226)))) (q (q (q (w 0x1bf43ee8b3b0102 0xa42040c589157e 0xa7a278c0fd15f6 0x15e42b880810a62) (w 0x1f7459d85090056 0x2cc31840818dfa 0x176c30c862d0c42 0x184e3ea867c853f)) (q (w 0x2e2c2a9829f0556 0x141c27380a70a66 0x160c2b8808107b6 0x142407181470292) (w 0x2afc37e87dd1676 0x160c2b887d48103 0x19f437e87dd1676 0x1f5431644e78556))) (q (q (w 0x15c45c5855309ce 0x141c3ee8b3b0b06 0x52455f877507b6 0x142405386fd01c6) (w 0x1bf404087dd1676 0x15e42b885090aaa 0xac37e87dd1676 0x1f742848b3a8057)) (q (w 0x52428340818dfa 0x200a273c6fd01c6 0x3f414a809b1682 0x113401587dd1676) (w 0x12f40e980751666 0x141e55f86fd06fa 0x2cec226802b1005 0x253a284c6fd0fba)))))) (q (q (q (q (q (w 0x75c013834b069e 0xa4c07f8b3300ea 0x2043ee8b3b1066 0x2afc37e81d9097a) (w 0x14cc56245078a0e 0x160c2b884c28c3b 0x20437e87dd1676 0x296428383db09ce)) (q (w 0x188e37e87dd1676 0x14dc01089f31671 0x5ec2c5898b03ae 0x188c31284bb1716) (w 0x1bf43ee8abf085a 0x3fc599850907fe 0x2ce2284c29301fa 0x75c0f780210a9e))) (q (q (w 0x2e2c0bd858b1316 0xa7c2a946238976 0x51c1ed8abf0c46 0xa4c07e80ff1666) (w 0x1f7428380e30a12 0xe2448846238dfa 0x9b4578464f8a66 0x2cec053862d08da)) (q (w 0x1a4e30c86fd0fba 0x162c25d870d8aa6 0x14dc38647e1957e 0x10ac311864f0fc2) (w 0x3f407f8b330a12 0x1bf40a385db0526 0x17c42a450981c6 0x155a311c2ab0b8a)))) (q (q (q (w 0x19d45c5870d814e 0x15c4338862305ae 0x2040158abf0af2 0x1bf4071814909ce) (w 0x1424155850707b6 0x1f8625d87288c47 0x3be07880ef0001 0xf5c33d86450cf9)) (q (w 0x2b41ea83d30712 0xb642d780ef022e 0x4842c282d305aa 0x19cc31a87dd1676) (w 0x38c0a485c500be 0x1004201850707b6 0x140c31187e10aa6 0xaac33686fd144a))) (q (q (w 0x160c19a8abf0a12 0x171402f84e70b0a 0x141c1ed80e30292 0x3be28482ab0dfa) (w 0x188c07785330e19 0x20401585790ae2 0x1bf43ee8b3b1006 0x28b2077c44d0056)) (q (w 0x244c1a583f3077e 0x3f459980750f86 0xd3c0d283ff085a 0x3bc3ba828b097a) (w 0x5242e2835507b6 0x1bf43ee8b3b01c6 0x2ea41f540f1957e 0x144c599853300ea))))) (q (q (q (w 0x3c421683a101fa 0x15343ba880307fe 0x3bc22681a50056 0xf6c1a78147157e) (w 0x38c0a485c506aa 0x3c637e87dd1676 0x15e41ff848707f5 0x11340cf80810b06)) (q (w 0x2cec40180f101de 0x1bf4226802b0fba 0x15e42b8870c81df 0x154a078c0810056) (w 0x15c40788b8b0c26 0x2043ee8b3b0b06 0x3be55f86fd01de 0x38a078c0fb07f5))) (q (w 0x187216ac6fd028e 0x10f457c869309fe 0x9b431087e10aa6 0x1f7459d862d07b2) (w 0x1bf407782ab157e 0x5b3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(21,100063947251773),(26,954875282531164297),(28,60453412252694212653424774),(33,4219238909606520932819894937985166),(34,111611974123661),(64,100063947628607),(82,918844286824349742),(83,1089971173771354175),(85,116560246309013),(101,117659959230615),(102,1040450275608510671),(105,113813010899089),(113,12215124031),(119,100063947251766),(120,14765605021),(124,12885680192),(129,138554706403358),(130,1085495067505451184),(131,9298028309594803527726),(166,4538425991329451671570),(167,876498424405501562999670620210),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,1085473625283616831),(191,69823804979453883109982342),(192,1035923583082487942),(193,1035927981128999046),(194,38690238422653799192395856),(211,95669055742090),(212,100617327837352),(220,34156212980577554080808998),(227,100067437764751),(242,36876591447820373215297586),(264,1378131176279400466),(265,58034859457024725688836176),(275,1089971177462849682),(277,553960348433203222),(314,1112472676616028184),(322,105565532897453),(335,64684246648829264634830878),(336,14161232019),(353,12027736550504451858438),(354,836884343148369394202361643092),(355,16443400371),(356,71938207543549435904884856),(362,12215066687),(364,819723857631371289),(365,2434149150677748454006948261855266),(378,74357424376962983069401231),(385,819738701038542902),(393,36573806500493921026777110),(397,9298249016208954138736),(400,121510599155912),(402,1044962122311327951),(403,114912522731674),(408,95663820357678),(416,139104530170037),(425,869295894897713319),(427,124806650757288),(430,116562259992721),(432,1135039611141693582),(433,990911229328998604),(438,14228791441),(446,113811266068619),(449,9076770979996406825107),(468,106115221545129),(481,74356907868128917591359634),(482,936862535705477262),(485,14228791503),(493,113261912113215),(507,139104596926637),(541,8818327372738400362545),(542,1884387),(543,16577749175),(544,1982691),(545,15906513073),(547,7121271975400785174695),(549,4243246590093725286470),(552,463924642387058726),(553,135805324026024),(555,128106460790951),(567,9076793498544434143430),(568,869295894830604426),(589,11409678475),(616,132505044336775),(624,14094540954),(628,4280162597888548397106),(632,1654931),(642,12215099455),(650,134706416681140),(679,131957033410728),(680,73148498552786471627513886),(681,126456051843135),(701,119309226336310),(712,4612235521359776063517),(716,9298028306845622304814),(717,14942159955973048975366),(718,2777395),(719,869295345208991904),(720,963869287847886934),(721,80273610948638),(722,16309403831),(723,106115288629401),(724,97868213223595),(725,1035908187906162790),(726,9298267032263778271442),(727,15052993570294320398402),(729,1089951383434608754),(730,1080944184179867760),(732,1103480874954039442),(736,391843406298734618),(751,684627416971264024),(765,702641815480746012),(766,71939572746743123065520289),(778,80273610948728),(782,134156727894231),(792,36573806464478319221088278),(793,9076770979995601518727),(795,819735405792378934),(796,132505044336838),(797,927821796849270862),(798,1135006073687965820),(799,80273610948714),(801,64685206127272410331078795),(802,4612231017211802476632),(804,36876591452328371157786706),(806,14832836808),(807,133605160050823),(808,14362271774),(811,12953518129),(814,12953452601),(872,990905181410640010),(873,864786795631353905),(874,14832836817),(875,1071970524325290126),(876,544997684231815238),(877,76171219038348335122047176),(878,131956831797359),(879,33247747651866065744683025),(880,38688024583651682209234961),(881,38689795484596856347164689),(882,119311441690777),(883,69521204589672051770982583),(884,138554640228553),(885,3468280637427441385486),(886,38690127764709004070862910),(887,752158319288533055),(888,74357793415438794904633542),(889,74357719529374510963351687),(890,119311240405195),(891,8781627576767011668110),(892,9076626847213594812551),(893,38689795484596856347287584),(894,12886392895),(895,15436791927),(896,131956831281259),(897,594263812443374558039622746144),(898,14362787959),(899,15436529783),(900,133602676392070),(901,76171219038348335122055368),(903,8966153548904489427118),(904,38690090871220856651710520),(905,4612231016111619637304),(906,28412044404924499361996814),(907,1139544862183743626),(908,121508920787008),(909,9076838533990414729358),(910,14765260954),(911,74357719601440902302064815),(912,15973671095),(913,7986405406),(914,114362699481241),(915,132505648357536),(916,15973802199),(917,963850593868234838),(918,1085473625417785504),(919,132505648308384),(920,1134987379708313724),(921,864771402066083904),(922,16980320469),(923,14832771279),(924,139102718124192),(925,1040449725382910154),(926,139102114029721),(927,16980353224),(928,1139531664957218976),(929,139102114128026),(930,133605160050886),(931,1076465869292830766),(932,69521167552049472674644102),(933,38690090848701209583083568),(934,138552827412575),(935,14362984543),(936,609136019315345003808002588806),(937,968375087236792470),(938,113261912449102),(939,106114617548960),(940,963875885588070457),(941,9076838516396282732694),(942,4722911480554212614224),(943,12214788126),(944,1080981022584717456),(945,12416393279),(946,1139543212312354989),(947,1392779),(948,106115221569709),(949,11946647691),(950,1108004270018576531),(951,6752183951195412414550),(952,133053792837696),(953,105565331054656),(954,16510476463),(955,132504104665263),(956,2015343),(957,6826119562773111586958),(958,12885958781),(959,12885958686),(960,117656401920065),(961,1135022013384884302),(962,12885958769),(963,132504104575136),(964,1089988771796639923),(965,117659421892654),(966,71938761044959085263454342),(967,71938908623420224114835616),(968,113261375381550),(969,120960373612683),(970,16107036702),(971,1044962120432017583),(972,1040432130981970062),(973,1108019114164330709),(974,8929215041255417430220),(975,1134992875118403645),(976,927847083804196911),(977,12886327359),(978,1085481321395232934),(979,13825409119),(980,14362280031),(981,64684615430580104554086422),(982,133047819984926),(983,1080982672120594589),(984,4058499894839288782862),(985,8892402629997126615208),(986,16107036775),(987,133055269232743),(988,12282405034),(989,1107986675685073043),(990,1085498366644265136),(991,16107552879),(992,38690238458686994794610744),(993,1040445877024571527),(994,3210012709596625575950),(995,101717040799896),(996,3505174138770073845777),(997,38690090871222504845148185),(998,4612194984014454849553),(999,9298244511517264707756),(1000,1108019114164265138),(1001,76171219038348332974309544),(1002,38690090848701209583083600),(1003,37783396483988588099002448),(1004,133602072543379),(1005,12282183827),(1006,16174817343),(1007,7933045819780329840790),(1008,15503909039),(1009,38690238463189494776291420),(1010,118211661627592),(1011,38689795687284129957011473),(1012,135797337276502),(1013,12416622746),(1014,7896039728446677811286),(1015,8596759265629327753272),(1016,138546317778974),(1017,9076834028190153687187),(1018,106115221397657),(1019,1112455085839638614),(1020,105560230273079),(1021,135797740027990),(1022,135797337145398),(1023,71939572733228475556675718),(1024,4353683833214512390166),(1025,563012083009683516),(1026,8781587041617827709063),(1027,36574359866791184122036249),(1028,139104530170069),(1029,6161743979463638966294),(1030,4888650045273050192476414616731680),(1031,83567246254135),(1032,4665429614691450528371359934316586),(1033,16308953242),(1034,35667111987164711735386134),(1035,38690090871222504912248857),(1036,132505379938511),(1037,9039481123398356762680),(1038,33249260347934903093248014),(1039,38690090632502035633012768),(1041,2914864804417272758289),(1042,864757652734271518),(1043,139102315430088),(1044,14430060691),(1045,3800457151388492054542),(1046,16309108883),(1047,134706416525492),(1048,33249260347934903160397838),(1049,1392787),(1050,4353683833214512390169),(1051,7933045819780329840787),(1052,139102986346675),(1053,10335936651),(1054,16980344949),(1055,14765670547),(1056,9335165011363018154126),(1057,932341341543014542),(1058,134704738697416),(1059,8781438400290404548747),(1060,76472675207517362363056202),(1061,1103514963975757970),(1062,106115154444457),(1063,1085481323139809415),(1064,16980344941),(1065,6604465837232668205094),(1067,14497210528),(1068,132505916866767),(1069,8596759265629327523896),(1070,4169392038360845123601),(1072,569517102945257209550647640198),(1073,1040450275608289415),(1074,38690090871215907775381529),(1075,1080943079768596527),(1076,4464621029226829250616),(1078,9039481123398356893752),(1079,76472675234545008179478584),(1080,864726316652879897),(1081,98968060395688),(1082,14765605011),(1083,119311441756364),(1084,119311441715403),(1085,9076766473647598174358),(1086,9076766471998128963731),(1087,38690090871222506590363704),(1088,74356907868128919403749579),(1089,4990074464832576766290177739653176),(1090,1108003719726309526),(1091,133605092835482),(1092,38690238422653799192199216),(1093,1040449725315760270),(1094,954878032853188672),(1095,14564384972),(1096,316949224417054773988259455001),(1097,8892402596457726746766),(1098,9076788994394715447499),(1099,1810632),(1100,121510599164104),(1101,936862535503896711),(1102,1085485721589465289),(1103,16040878255),(1104,9076766473647597731975),(1105,510083889070924893639913357329),(1106,74357055446587857687896214),(1107,864792845361717400),(1108,3210012709596625584153),(1109,995413728773587094),(1110,869294795721539736),(1111,16174973137),(1112,133602945056918),(1113,14497194144),(1114,117661502800024),(1115,38690090848701209247350832),(1116,34156212967058508257304590),(1117,4340792216068984735397028978540558),(1118,133602945089690),(1119,14765596832),(1120,8117513196186397573151),(1121,9076622340865188372615),(1122,133605160050838),(1123,4353823445353052389407),(1124,2072820),(1125,1108003719927636118),(1126,6715263390866586460175),(1127,6715398548333900587023),(1128,133605831098551),(1129,9076626847213997441171),(1130,120960037953681),(1131,38690127778220902934364222),(1132,9076870067984033980582),(1133,113263389532315),(1134,120960373604556),(1135,1094493471136932041),(1136,37783396267791063818960925),(1137,16510755047),(1138,138554371711148),(1139,563012083009732682),(1140,14564294809),(1141,9298244511517265076432),(1142,16443154602),(1143,1728659),(1144,5756068777307792465944),(1145,1040449725517127830),(1146,1071971074416271499),(1147,8116959251233207746591),(1148,1108019665061036215),(1149,28412671625748202878320657),(1150,28412671639259001760432145),(1151,8781686124661746294989),(1152,8596714223584733315142),(1153,1035925232752582790),(1154,3800425643785434161174),(1155,5718882510104550432793),(1156,100067235586094),(1157,14765604891),(1158,76473450493251992415740104),(1159,26297051306314062910111761),(1160,1108004270019068039),(1162,6825871834553210798184),(1163,4722911482202070376473),(1164,14764630091),(1165,12953518233),(1166,74357424381469331744735432),(1168,71939572733229025648525512),(1169,74357424237336549335089320),(1170,14564368538),(1171,8781519472781755277483),(1172,15906521293),(1173,15906570445),(1174,698105774689484831),(1175,38690238422653799192395824),(1177,9076667379610442604710),(1178,74357719601440902302064809),(1179,74357719596934552620417159),(1180,1089992070465749194),(1181,28412044404923949471973401),(1182,97868414566571),(1183,544999334170386520),(1184,120960373629133),(1185,14094033035),(1186,35667370430758769427931215),(1187,38690090871222505986252825),(1188,95668317397055),(1189,14295892128),(1190,128106058088617),(1192,16309403879),(1193,1040455773166624934),(1194,95668317331519),(1195,139102785208520),(1196,4722659247085215547417),(1197,133053122248874),(1198,69519654639778162639831086),(1199,139104395919567),(1200,9298244511517264969932),(1201,1040449725516931207),(1202,16510673103),(1203,1012672734756945604285477224482),(1205,133603012305062),(1206,38690090871222505985990681),(1207,120960238985361),(1208,13758603409),(1209,16309428455),(1210,7121267466852751376430),(1211,3210026236888182112281),(1212,990910129817370828),(1213,391843406298734606),(1214,1107986124788383891),(1215,16510755023),(1216,139104395952333),(1217,35667259750294327170621519),(1218,9298248983227028275317),(1219,4464643538428000198681),(1220,139102986608851),(1221,8781442908838840983698),(1222,563016481593032760),(1223,38689869474259875979255870),(1224,16175128759),(1226,1108019114163978387),(1227,7785057475544413298710),(1228,1085495067303846033),(1229,106115154288793),(1230,8855234388183685062800),(1231,1108003719927160967),(1232,1135039612752437449),(1233,864790096045736000),(1234,132504104468625),(1235,1085498367919333552),(1236,1139544311555875029),(1237,9335160520411197120690),(1238,130305953980554),(1239,132505916858528),(1240,9076838533990616080519),(1241,139104060334235),(1242,4612231017211802509404),(1243,135806129438899),(1244,9076870067985174831270),(1245,139102986543307),(1246,1139544311153189018),(1247,133606099534007),(1248,1458333),(1249,66498926798986497085350028),(1250,1040450275608019079),(1251,968390481809039495),(1252,11409793163),(1253,1108017465165201582),(1254,132505916833952),(1255,8929215041255417397394),(1256,76171219038341188296474825),(1257,133055269994707),(1258,139104597450925),(1260,819738705199775883),(1261,16980312272),(1262,869296444452053046),(1263,71939572746743123132670154),(1264,1089988771796607181),(1265,1089992070465708237),(1266,4722884455657577889854),(1267,8781587041621250498699),(1268,819750800968704143),(1269,9298244511517264969931),(1270,1040449725382910157),(1271,6309335972843594014818),(1272,38690238458686994794741848),(1274,623994927929458630678025765012),(1275,74357719596934552620556423),(1276,1040450275608486035),(1277,1040449725315375251),(1278,74357793415438794904772806),(1279,115462546604170),(1280,130306356682952),(1281,131957301878956),(1282,16309346511),(1283,116009685147786),(1284,1022413884181561479),(1285,9076770979996004171911),(1286,13959954589),(1287,927826195768303754),(1288,113812809629815),(1289,11745312907),(1290,6309281903255759478798),(1291,1108003719121936534),(1292,819690870134980633),(1293,74357719524866509396623495),(1294,563012083009585200),(1295,1094473127285817479),(1296,14832697501),(1297,100617462104238),(1298,1392797),(1299,1108019114164297941),(1300,74660061741312600339505294),(1301,8781582535272575656075),(1303,131953610055734),(1304,69520872399639044158505094),(1305,16308936874),(1306,16980533405),(1307,120960171901073),(1308,106115020071065),(1309,106114483224721),(1310,16308715667),(1311,119307548958865),(1312,139102986313901),(1313,1049465169229701254),(1314,7637771781922016583734),(1315,74357904041833097692495926),(1316,133605831139509),(1317,135806129430708),(1318,7933036814230610911367),(1319,139102315413658),(1320,702630265709109278),(1321,623994626362149566267948368075),(1322,8892402614052329169094),(1323,1103514961828012178),(1325,6309335972843526832202),(1326,4827646814858508382819339622694986),(1327,9076770979995400331402),(1328,9076838533990616088726),(1329,9298267032263778050226),(1330,14765605003),(1331,98416425255046),(1332,1071970524324905102),(1333,74357424376962983069401222),(1334,74357424376960780288024710),(1335,133605831139506),(1336,396364601467789343),(1337,1040432681274695830),(1338,8781438389294415822982),(1339,3752684056113453086895302924173344),(1340,9076766475296865173639),(1341,427872754617073686),(1342,7489927593560938135594),(1343,4827726052692429204073966564294698),(1344,9076838535089926774950),(1346,4340911079167390603044076376162336),(1347,1040449725651321031),(1348,8596759261230744305712),(1349,4169256924873861890073),(1350,35667370430758767548620847),(1351,132504104665261),(1352,693637365541978246),(1353,9076847549436543697046),(1354,16040878279),(1356,9076870067985174356103),(1357,4169459592354651783182),(1358,584369360253532965990552436874),(1359,8929188018007714250898),(1360,8929188013056690634891),(1361,131957301805233),(1362,7895891077217273782329),(1363,16980287642),(1364,118761148645533),(1365,118761484574880),(1366,38688024583653881232490513),(1367,139102986543277),(1368,4280162597888548659282),(1369,1049465171377447046),(1370,1035947225669755014),(1371,36876591452328371157786674),(1372,4280162597888548659250),(1373,113259361722383),(1375,12215238719),(1376,28412671625756449282711574),(1377,968374537145409671),(1379,927847080649941007),(1380,569508035411287266775788642451),(1381,8929034874177625145458),(1382,869293696008708231),(1383,7121253958802984001682),(1384,98967590600734),(1385,819754099772031039),(1386,1085464278964977830),(1387,8781460923787441963176),(1388,85221413273630),(1389,9335119975369093529773),(1390,1071953480082866331),(1391,130853696299178),(1392,130853696299181),(1393,1071955679173271720),(1394,37783101309046415134425105),(1395,139104463192244),(1396,1090000864276348958),(1397,11946770579),(1398,11946614931),(1399,76169078950254127834660894),(1400,544999333566079032),(1401,5111776354930610179450870729998366),(1402,2072812),(1403,7084360468456138932288),(1406,609138438938087858917432672390),(1407,8486466149785069477952),(1408,1071958427885191337),(1409,130854300344487),(1410,1139543758712709291),(1411,139102382350491),(1413,12416622762),(1414,833262149740863630),(1415,4868253712541577358988259659087928),(1416,1085498367650988208),(1417,16510673071),(1418,135251675668647),(1419,16309403863),(1420,112710680551572),(1421,609139950058419345058776113286),(1422,4464621031976145002543),(1423,1089972826864304274),(1425,8006463455270622101560),(1426,16175194339),(1427,963870387493060671),(1428,8781690607368437612679),(1429,139104597442732),(1430,1139542659536691372),(1431,74357719596934550540116103),(1432,7121240445803534901391),(1433,819735405792378943),(1434,106115020177568),(1435,74660172466803693088850098),(1437,131953610063935),(1438,1071953480082710663),(1439,72542264336719914258128952),(1440,14094065757),(1441,1085466478122491934),(1442,1099011914976608434),(1443,4612231017211601076286),(1444,1458323),(1445,16980476104),(1446,1139542660073562272),(1448,9003105606939358675099),(1449,932325396946477086),(1450,15436013598),(1451,544983389170819097),(1452,8892393607402695819432),(1453,1103502869280702668),(1454,101716973699244),(1455,132505916866772),(1456,599199855605576381422065041438),(1457,16510754991),(1458,132504104657065),(1459,1085484072456257681),(1460,14765670557),(1461,563012083009781840),(1462,131957033476281),(1463,131957033377960),(1465,135251675103262),(1466,74357535124984718876623054),(1467,1108019114432676018),(1468,106115221545133),(1469,132504641339545),(1470,968375087236792473),(1471,1071984816164249742),(1472,38689795687284129957158929),(1473,4169459615996366561297),(1475,96217603432582),(1476,963875885588070463),(1477,16309346479),(1478,8892199938323725557814),(1479,10738704538),(1480,990911229463224480),(1481,118211460300960),(1482,7600878243190485016591),(1483,1139545409590984885),(1484,14832836823),(1485,16980533461),(1486,4058576456583313965070),(1487,4353895520541424107599),(1488,508942495779250208),(1489,37783433413511580320776254),(1490,4888650045273050160951217225138208),(1491,131957301805227),(1493,869294795453210776),(1494,9298267032263778009266),(1495,106115154485424),(1496,71938207534538388359446696),(1498,72846562317885176452309160),(1500,9298194954321929101383),(1501,74357793415438794904371366),(1502,4990062077574350768635548357705758),(1503,7121168354119737008158),(1504,963853893275631759),(1506,797205861105492048),(1507,1107991066684424238),(1508,932341339932188702),(1509,936862533691826311),(1510,55919571458237330120466571),(1512,1089997561312190569),(1513,589313866818858806467603021958),(1514,8781519472781755277454),(1515,69520060747404500412448832),(1516,98967590600824),(1517,7121276478999808508024),(1518,7121276479000144109688),(1519,9298249001915302977622),(1521,132504104657071),(1522,76472675234545008179347512),(1523,9076901584935491117206),(1524,1237139),(1525,64682254260864860769468441),(1526,16980058293),(1528,9113795075281329422521),(1529,9298267032263778050231),(1530,132504104591520),(1531,139104395952301),(1532,623996137703679835766047187111),(1533,9298253489026417197225),(1537,1139543762806407341),(1538,1112519412505043117),(1539,8892262990367977504941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15145c5846d0aa5 0xb6431680a704da 0x15fc2bc85710aae 0xac37e87dd1676) (w 0x3bc1558abf0102 0xac16a85da8057 0x200a015c0ef0556 0x3fc14a4081853a)) (q (w 0x3be29a8102814f 0x40e3dd86f90b45 0xb560fd82010351 0xa3216cc221051d) (w 0x8c13040f381e6 0x982146c22112d6 0x100601181730352 0x100e3ee8b430f45))) (q (q (w 0x244226c0470b45 0x1eb42424487803a 0x189c24685830af2 0x1fc2281c62f09cf) (w 0x15fc2b885431192 0x141e11b862d04ce 0x18aa284c23709ed 0xf6429a85078a0e)) (q (w 0x18843b185db0c5a 0x1e8c0d08ad10a76 0x1c4431445138dfa 0x15c4242848b09ae) (w 0x16242c1857f0af2 0x64c31287ad0c4e 0x14d429c82670336 0x176c29d862107b2)))) (q (q (q (w 0x140a2abc62d0ec6 0x2b440d685150ac2 0x144c3ee82770c52 0x14e429a86250aae) (w 0x5945964513833e 0x248414f83da8aaf 0x145c29885330aa6 0xca4191832d0ac6)) (q (w 0x162424c82cb059e 0x18bc37e8abf02ce 0x11b443246138056 0x14c429985530c42) (w 0x18b430985610a2a 0x18bc2ab8ae302c2 0xac0b38b3b056e 0x15c437e8abf01c6))) (q (q (w 0x1d8c2ed82670afe 0x144c14745158b12 0x162c289c515049a 0x154e0d68af48a2b) (w 0xf441ea82ff1131 0x12e427486248c27 0x20bc0a4842d0ec2 0x232427f85170aba)) (q (w 0x2b9c10781b1057e 0x154c16c828f0c56 0x9dc56887dd0c4e 0x24ac24b46238a2a) (w 0x1040d944978fba 0x218c21885a3056e 0xf6431083d7092e 0x110457986250a86))))) (q (q (q (q (w 0x176c133857f0ae2 0x1f7431485130ec6 0x1fc441982930c5a 0x1f2a24bc2d90c56) (w 0x176c133857f0ae2 0x2c8c1e845438ec6 0x125c1f785430c42 0xa3c315824b0fe2)) (q (w 0x15fc2b882d90526 0x125e316851304ce 0x12342c185790909 0x28722a1c7dd0c52) (w 0x189425c861f177e 0x10dc5f987ad0c6b 0x25542df81df0a86 0x6ac30b82bf0c4e))) (q (q (w 0x18bc24b819f0342 0x18a456885150c46 0x125e28987dd04ee 0x992242c4390909) (w 0x1e8c289828f162a 0x8541444543892e 0x141a311c4970ec6 0x176c568862d07b2)) (q (w 0x265c27c45078ec6 0x18b431083d90a0e 0x2b442d182371586 0x6840d28091015a) (w 0x188c14782910a86 0x16142bf84970f46 0x125e28987630bb6 0x168c56186310c41)))) (q (q (q (w 0xa441328091015a 0x63428987630bb6 0x187c25d86250c5a 0x9ec3d18515097a) (w 0x13fc5784507892e 0x6942838aef0e2e 0x12ec312846d04ce 0x145425b86290c5a)) (q (w 0x141e24b827b0f46 0x1264578832d1079 0x141c57982d915ce 0x5840b1851304ce) (w 0x12ec312846d113e 0x145425b86290c5a 0x125e24b827b0f46 0x1d8c14f877507b5))) (q (q (w 0xa7e24b8abf0a26 0xb2c11b8ba70ac1 0xf6e0cd847d050e 0x2afc289829f16e5) (w 0xe244cf429f892e 0x73c11380471666 0x2c2c149828f1066 0x1bf407182b7157e)) (q (w 0x145621383c28a0f 0x159424c8323110d 0x144c3b18b1f0a2a 0x38c015862f053e) (w 0x125c37e8abf02ce 0x2b9c50185168a2b 0x89428a45439656 0x1f1c595828b058e)))))) (q (q (q (q (q (w 0x59c015862f0ec6 0x145624b86fd157e 0x10f444f82ef08cd 0x3f455f8b3314de) (w 0xf6c0d285150522 0x1d8c289829f0a0e 0x2afc0b3802b0c5e 0x150a14fc4970dfa)) (q (w 0x1f1c595829f046e 0x1bf455f81670ec6 0xa7e24b802b0c5e 0x6343e38b2d050d) (w 0x59c317829f07b7 0x125c37e8abf0056 0x13fc59f429f8ec6 0x18bc5bc81671656))) (q (q (w 0x1bf455f829f0056 0x2eec29b8bea88cf 0x15c413684670c4a 0x7140e0862d0c32) (w 0x2cac286844109fe 0x7bc5bc8ad302ce 0xa7c015862f0576 0x176a233cabf0dfa)) (q (w 0x1bf40718467028e 0x119c4768b2a88cf 0x7bc5bc8ad302ce 0xa7c015862f0576) (w 0x2d820b3cabf0dfa 0xb64315857f0af2 0x7c00e826288cf 0x141e1708346892f)))) (q (q (q (w 0x168a289c17703ad 0x24414a451581fe 0x18c610f8aea8c47 0x74226466d82ce) (w 0x19ce24b85a2889b 0x1a4e2a181b115cd 0xa3c107846702cd 0x1be60ef85be88cf)) (q (w 0xa7c3cc844d14e5 0x19ca386c66d02ce 0x19ce0b3829f008e 0x11942ed846b128d) (w 0x31401280bd0c42 0x15fc2b8817d04c6 0x189429c862d053e 0x2ba2233c16708ce))) (q (q (w 0x1452388c48b091a 0x1104336829308ce 0xaea233c16705b2 0xa3c10a829f0d26) (w 0xb6431584670fe2 0x188228ac4c102ce 0x5dc12a8a6b1306 0x1a4c583861f039e)) (q (w 0x15fc2c484bd0ce6 0x11b426082150cda 0xa3c3d686270c5a 0x14543d1870d0c4a) (w 0x18ac23387f10526 0x262a339c16705b2 0x14543d186730d26 0x854149866d0982))))) (q (q (q (q (w 0x18ac23387f1051e 0x262a233c16705b2 0x1f7420187a3096e 0xa4c10a84670c52) (w 0x119e0b3866d051e 0x98401180910b45 0xa7c026828b04be 0xa4428ac46702ce)) (q (w 0xb544ce466d8b12 0x1e8c3ee82bb0356 0x139c31a42d58396 0x18a415e819f0c5e) (w 0xa7c15d87dd03b2 0x19b4110862708ce 0x854110854302ce 0xaec0d587dd02ce))) (q (q (w 0x139e233866d053e 0x18840ce82d71201 0x187c06280170f5a 0x12f45c381a90c4a) (w 0x1e8c0d081c50976 0x88416a826309ce 0x15fc2c485150cda 0x119c0b3829f0b06)) (q (w 0x97c5bf81a8802f 0x168a16ac177092e 0x59c14f82d50fb6 0x1e8c0d281a1002e) (w 0x59a16ac51508ce 0x2bba273c5150fb6 0x18b423682730d26 0x75410a84030c52)))) (q (q (q (w 0x168c0bb849704be 0xb5438f862509ce 0x59c14f81030bb6 0x11040d2861b002e) (w 0x140a081c4670f46 0x6840cf86290a86 0x59c29c862508ce 0x75400a819c85ab)) (q (w 0x95c2d182d50806 0xa7c10a821f0352 0x6940d0801702ce 0x121c12e401588ce) (w 0x119c0b3829f0392 0xc3c1a6861e8807 0x15e41da848905ae 0x67c2c285830afe))) (q (q (w 0xf64243c01708ce 0x2b401280bd0bb6 0x59c14f817704ba 0x2b64273c7a30c4e) (w 0xa442018467034a 0x188431680150f46 0x14e431287ad0a76 0x563d181670206)) (q (w 0x168c04886ef04b9 0xa7c148840309ce 0x119c3d181a502ce 0x100e235862d0c4a) (w 0x2dfc03a85510c3d 0x100c10f81a90b46 0x18843d6801508d6 0x40c29c853b0c4a))))))) (q (q (q (q (q (q (w 0x6940d0801702ce 0x263200ac4670f46 0x30c3a9410387b2 0x5e45038b768807) (w 0x88429a896b04c2 0xa7c3d181a5002a 0x162a00ac46702ce 0x16940b344e7802e)) (q (w 0x7040d34515802e 0x119c14f82bb0356 0x1eb42434551802a 0x2f42ed83d90c4e) (w 0x24422685a3004a 0x189431686210522 0x97429c853b015a 0xa7c28a855104be))) (q (q (w 0x684238444d82ce 0x119c00a829f0352 0x2ef2243c167089a 0x5c14f8acf05aa) (w 0x85411080150fba 0x87c2d1848702e6 0x5840d38167089a 0xd2216ac467090e)) (q (w 0xb540248051002e 0x6a2226c34f08ce 0x14e4130826302ea 0xa7c5df82bc890f) (w 0x145600a87dd0c52 0x154615e81430191 0x113628a844d0c3d 0x59c14f84870ffd)))) (q (q (q (w 0x1440d18003002e 0x154423382d50092 0x240018015053e 0x2874313404985aa) (w 0x1242df81df089a 0x18a40d286170756 0x119c16a80150fba 0x88410a85428093)) (q (w 0x59c024862f0522 0x119c16a804d0346 0xa42024c0150fba 0xa7e23382d5009a) (w 0x14e42a185030c49 0x543ee8629033e 0x85411082d50346 0x2bf2243c46702ce))) (q (q (w 0x1d74312450382ea 0x113400b85710a06 0x85438884410352 0x121c31382210c52) (w 0xc0d183ab053e 0x119c00a87dd05aa 0x139a00ac04902ce 0x59c00a86210a76)) (q (w 0xf6449f40158c5a 0x18bc2c6862c802f 0xa7e32286288093 0xb560b980c504c5) (w 0x113631284a70c4d 0xb02233c2d70c3d 0x1392243c283028e 0x12ec0d344e58a8e))))) (q (q (q (q (w 0x14444344e7835a 0x10842ed4503809a 0x102c2ec45158bd6 0xf341f683448aa3) (w 0x7453382908c2f 0xd2c45583f1062e 0xb4428a82dd068a 0x17d231ac407080a)) (q (w 0x18d425a85f1136a 0xb743a285f30bde 0xb442fb8515111e 0xffc20284070812) (w 0x14042c846358e6e 0x17a421185da8cdb 0x177a31ac6350ce7 0x1bbe003800b001a))) (q (q (w 0x3400580070c7d 0x3400381528e1b 0x9ec1ab8bac8e23 0x2c003863a8ebb) (w 0x85c12f4761801a 0x12bc25586b2842f 0x1bd637a89388f77 0x17aa410c52d0d6d)) (q (w 0x113a41ec0b7015e 0x15a227c16b0a5a 0x106089810d0082 0x20f42f180b10ce1) (w 0x436005800e80af 0x1ec242ac00d1595 0x5ac35c485f82d6 0xda4082486b8cfa)))) (q (q (q (w 0x138430983f89133 0xc143a248ab8712 0x108c19b490185fa 0x244e05b8244866f) (w 0x26aa48fc5351265 0x5ac40349218436 0x24ce20082629263 0x251e05d80bf02a5)) (q (w 0x524a7c05d0dd5 0xab400a42a7854e 0x219c369868892ab 0x12c425586988da7) (w 0x165c2ca86c690cf 0x260e20c88e892d3 0xafa4c6c3e30c0a 0x68c16c499383ea))) (q (q (w 0x267604983d0932f 0xcd24ebc89f034d 0x229a4f9c2d7095a 0xd5444448a782ca) (w 0x280e0bd84629113 0x1aaa516c16f03a9 0x1743104a598b1a 0xa5e14b89669507)) (q (w 0xa4249bc17b126d 0x2dfc5dd49678432 0xe3c41f4a9788c2 0x2b1603787c2957b) (w 0x74a565c0710e9d 0xc5c5034ad380e6 0x1ac18b834895b3 0x2c04585828895c7)))))) (q (q (q (q (q (w 0x7cc0f685a095d3 0x2bce1b3843495df 0x10541b64a3f947e 0x23a420ac4350862) (w 0x172c3028af992e2 0x17ac090812d024e 0x129c3524afb8256 0x2c2614185a095fb)) (q (w 0x215a590c35911fd 0x2782591c14711d2 0xd6447449e1859e 0x7a411785a09667) (w 0x2ce615f82bd03de 0x290a59fc8e90861 0x2bf43514a43803e 0x2d3e19488e895fb))) (q (q (w 0x10b25b0c5970569 0xf9c1b64b718796 0x246a5b9c4310866 0x128c2634b778502) (w 0x2ea625586a4970b 0x13643de832d05a1 0x2ede20288ae9767 0x161a5dec2071131)) (q (w 0x18c2cd4bbf9752 0xddc4b7406380ca 0x166e02b862080cb 0x2eca51bc149146d) (w 0x2d3c2b24bb3873e 0x2d3e20484330862 0x10c25e1c36509b5 0x298c1304bcf8e7e)))) (q (q (q (w 0x14d43bc4be18a6a 0xdbe1b78b6697d7 0x2d2a5b3c2370ac1 0x14743544bef934e) (w 0x2ffe05c872a97fb 0x24d629c819b1269 0xdd6239837509b5 0x10b24b7c40b12dd)) (q (w 0x11dc1684c0191d2 0x265611189949813 0x18825b9c14516e5 0x1aca605c68315f6) (w 0xac23dac7010f6a 0x12a434e4c0d84d6 0x149c3654c0f8d7e 0x6843e74c118a42))) (q (q (w 0x30560ed881e9827 0x22624e4c1a51391 0x23842fc4c1788ea 0x30660d6829291c3) (w 0x75260dc4ab131d 0x25ec33b4c1d80ea 0x2ca603a8b28983f 0x2e0e24f848d1705)) (q (w 0x1afa610c0731085 0x231a611c5490a8e 0x309610788c78a5e 0x75a613c06712f5) (w 0x127c34d4c2980ea 0xaac33f4c2b8952 0xa4a015c02b02ce 0x1a5a0b3c2bb0356))))) (q (q (q (q (w 0x19fa616c4b1095e 0x14ac33a4c2f8a92 0x2e5430c4c318a5e 0x203c50c85e2972b) (w 0x203c43885e49433 0x15c05985da901f 0xa942f040b38756 0x2c38848718bca)) (q (w 0x30ce25788308e23 0x9c4137829902b1 0x5660ee86fb0566 0x20ca137c26b0df5) (w 0x9c61138009034e 0xa6634c854b0d39 0x1a6a2d4c5a9051d 0x171237dc4b1094a))) (q (q (w 0x26b261ac5d504d6 0x6a42d449ad80a2 0x30e60a8825e986f 0x1aa261dc3a70155) (w 0x30343164c3d8a8e 0xb5c5464c0d8c32 0x2e760cf8b9c951b 0x43261fc1a90521)) (q (w 0x21ca086c007001a 0x55461c4c418466 0x310e28e869c9873 0x305a137c59504dd) (w 0xcc0724c17840a 0x31162a5862a8067 0x2ff66088bfd0d55 0x55a608c0b90b45)))) (q (q (q (w 0x1af2623c43d02fa 0x1a7a624c6c90a92 0x19c2625c66f04d6 0x313661886a30a5a) (w 0x2c003800d0bf5 0x1a8c29386b6989f 0xa9415947b78f6e 0x1c00685b498a3)) (q (w 0x6ac388400d8016 0x14a4292867498a7 0x3154410867a98ab 0x150c10188729043) (w 0x1aa42a586a498af 0x316e2a586c298b3 0x18a262ec1651655 0x152431746f98df2))) (q (q (w 0x5941054c5f8c4e 0x28743144c6182c6 0x14345954c638c5e 0x178c29685ec98cb) (w 0x7ec1008bda98cf 0x1f125edc2bf057a 0x31143134c6980ce 0x31ae388828e988b)) (q (w 0xd9426c4c6d8352 0x31c629085a098df 0x2152396c27b0e59 0xe940544c73968e) (w 0xae2084c109021e 0x1743e242b983f6 0x31d64aa8586874b 0x22c2601c1651805)))))))) (q (q (q (q (q (q (q (w 0x316c3664c77803a 0x316e2c38c239846 0xa3a63cc53912c9 0x300c61b4c7b974e) (w 0xa44553878898fb 0x104607d841116d2 0x28723c4ca270b59 0x21cc3ae4c7f83be)) (q (w 0xf4a3aec2770a6a 0x4f451d4c8193fa 0x14d45fc891e827b 0x116c21e4bf982c6) (w 0x9844588bf31907 0x2f62642c2210a6a 0x1ada639c63d18e6 0x31ca643c51d0a3e))) (q (q (w 0x1494365413d827a 0x174c28e85d49913 0x1a8c5ef893e9917 0x1b245a386c4991b) (w 0x32061748c80991f 0x153c0668ad90e75 0x2eec174832513fa 0x2b6629d86aa93fb)) (q (w 0x321e6438c890d71 0x1192511c2151445 0xbbc4e28c8996da 0x87c12481a30ede) (w 0x1b1a648c2910526 0x321c2c34c8f991e 0x1b1428e86c69927 0x310e621869e992b)))) (q (q (q (w 0x1b1464bc5250d69 0x326e17483d29933 0x1d2643980070e91 0x2caa63ecb6518f9) (w 0x62c15d43f787ee 0x1bda64ec25f1246 0x2d6a64fc2e90972 0x158c2b28517092a)) (q (w 0x20bc5f3851696b7 0x26ce0d689b297cf 0x2f9c650c6130ac5 0x329623a87ce9947) (w 0xa42653c1610406 0x88416c88d11366 0x32a60d8820a9367 0x234a655c8d70d99))) (q (q (w 0xc6c55b48d38172 0x324a55bc6c50d7a 0x308c63a4c9392aa 0x288c22d8bac995b) (w 0x14e4110896b0b4a 0x5d40cb8460995f 0x48415e44618a72 0x80c5478c369963)) (q (w 0x14ac3534c378576 0x5743ae4cb38d6a 0x18434f475d84f6 0x6d43694cb58baa) (w 0x2ce11e80b28da7 0x1c7a38dc5370e35 0x107c4f9471f8976 0xdd62598374883f))))) (q (q (q (q (w 0x24ea4f9c4bd1851 0x14bc489493b8556 0x1f2e29087ca9227 0x1d2a455c5331155) (w 0xa94370474b8b26 0x10e17e80429853 0xb6a083c955020d 0x25c56442db888a)) (q (w 0x201e2918806888b 0x2be251fc137147d 0xa9460a4137826e 0x2be61548c329593) (w 0x2a324a7c12d129d 0xaa41374a8d895a 0x298629b8a6084df 0x2b0240fc2a3103d))) (q (q (w 0xaa41234ac18846 0x30ce25a8c6e982b 0x2fea637c3f10525 0x147c55b4bfb82c6) (w 0x303600a8c0c956f 0xa320acc59702b1 0x14d447c428d8a6a 0x1c7e29c871e91f3)) (q (w 0x2c4a489c2ab1225 0x12843a54cb78a72 0x2fce29a8bf28e97 0x2a32564c5951591) (w 0x9dc2234a8d8a56 0x207e2ca881e888f 0x320265cc2ad1581 0x312455b4c818a6e)))) (q (q (q (w 0x5661528158956f 0x2a824fec53713f9 0x2adc35a4cbb8096 0xb3c3684ab78d8e) (w 0x1b464ff83910732 0x6c40d38c57051d 0x1c420d8ca2315ce 0x21cc6354cbd835a)) (q (w 0x158c4c08b9698d7 0x31845d74b978e7e 0x172c29085d4997f 0x31c66388bd89983) (w 0x167a661c1ab034d 0x9dc15e459f8402 0x331e1f78612998b 0x32b2664c48b0e95))) (q (q (w 0x32b60da87bf17fa 0x18ac2e983a50be5 0x187c63c86249997 0x17341d285ec999b) (w 0x12bc66687790a72 0x17da666c9550962 0x151c31785d7074a 0x2ff44aa8ccd18ea)) (q (w 0x2efa1d2c9551996 0xe9435686a90a8e 0x5240a38bfd12aa 0x119c31243a58242) (w 0x2efe62f8c7488cf 0x88414880ed0455 0x17dc2a485ee8457 0x173a666c0b11997)))))) (q (q (q (q (q (w 0x8aa667c5d70a92 0x51c5df8c75199a 0x1a92115c121074a 0x1ab463a8bbf8a92) (w 0x8ae1d28beb0456 0x32125f5c1df0f99 0x17408e85a5015a 0x52411586511982)) (q (w 0x8ae4aa8121074a 0x32f40d68c571099 0xe9657382930522 0x162c426c24d051d) (w 0x23741b2833b174e 0x24ac21683f50576 0x3fc417884b0362 0x2b9c20480fd1192))) (q (q (w 0x6d40d8ca23074a 0x154c0d34c578456 0xb64660c291009a 0x315c0da8ccd8442) (w 0x18420f422b8456 0x2784551856498af 0x77c3d84aa38812 0x12343a547b180ba)) (q (w 0x10d44a583ea99a3 0x2f643e585a09297 0x9dc0fe86ef130a 0x1cb415e82bf04ce) (w 0x3ce10f80f2930b 0x176a669c1290b79 0x48c30848f191e2 0x48c3054cd58c5e)))) (q (q (q (w 0x1bd42194cd78c52 0x336647484348deb 0x334a66dc27718e5 0x2732669c8f10246) (w 0xaf266ec43107ce 0x8ac4c24cdf84fa 0x8ac15e4985995a 0x158a4c2c98504fa)) (q (w 0x32b62048431105e 0x33866628693057d 0x8ac4c28cc51959 0x32b61aa841e930b) (w 0x338e35283d90bdd 0x8ac672c27b0579 0xafc0d58c6c99cf 0x1d02674ccc505b2))) (q (q (w 0x339c6744ceb8812 0x10ca115c9850456 0x119432f49858812 0x83c06484e9004a) (w 0x97c1318949043e 0xcc433386610a02 0x16640c581970cca 0x110413d816303de)) (q (w 0x62e13d822b0576 0x199c3308cd10cbd 0x7640f785990cc6 0x1234242419782c6) (w 0x14e40cb82ba89d3 0x62e13d822b0316 0x2eea0cbc0bd04b9 0x252629c81790976))))) (q (q (q (q (w 0x197c2f08501002d 0x198c33386690cb6 0x287435d40178cca 0x22de5e5834f116e) (w 0x1234350890f0bad 0x222434b4ce78e96 0x22dc67386bb0b9a 0x222664680ad0f6a)) (q (w 0x10e44878a7f0d35 0x1ad436286a70ba2 0x2b43da8c231112 0x19143594889804a) (w 0x222435f86bd0d86 0x17b466885f69113 0x1ab466886a2916f 0x17c245bc8b707b2))) (q (q (w 0x338c45b86a707b2 0x3f412e80c91112 0x7040e281c301da 0x6a41478291033e) (w 0x5415d8b7903b2 0x161c1158017020e 0x5240c5812117fa 0x22260a387b51846)) (q (w 0x2de40d489ef051d 0x16c3bd48b7891a 0x41c66d811d0342 0x10e405888b7056e) (w 0x1b0435c85f50c5a 0x1b2c35586cf0d8e 0x48411580171112 0x1ed461181470316)))) (q (q (q (w 0x170c63c88a29113 0xaec0ec86610cd2 0x25241988663020e 0x8ac0a488890882) (w 0x129c35b418b8316 0x17c3e248898d7e 0x18bc2eb85f70d42 0x2f8c19848a38d5a)) (q (w 0x62e115818b0fba 0x1c4a00bc22b002d 0x1bbc00685a107b2 0x9dc5ee8bd70b32) (w 0x7bc15782bd04ce 0x62c115801703d2 0x22fc1ff89b4802f 0x198c3338669014a))) (q (q (w 0x5c65b86610cca 0x337c0c5822b116a 0x5e0c582bf0316 0x5c3c38bf512e9) (w 0x248a00bc22b0316 0x14d40838bfb195e 0x25aa0c5c3310442 0x227c5f98bad088e)) (q (w 0x14d42d282210316 0x248a00bc0170456 0x8845f984b717f2 0x62e29a843d0b4a) (w 0x324a2ccc05d0b9d 0x11b449748b79846 0x199c334865f0cc2 0x248e0ec88b70cc6))))))) (q (q (q (q (q (q (w 0x22da497ccd70be1 0x1efc49148b78f7e 0xcc408382ba9247 0x175245bc923116e) (w 0x288c5d649238252 0x17324a4c221087a 0x22da4bac6b503be 0x22de00b853b1292)) (q (w 0x7144f7c1a9051d 0x5c29d858b03de 0x139253fc8b716f2 0xaea272c5010872) (w 0x1ed42c3810714fe 0x2eb253fcc871846 0x8844b581cb0f72 0x10f453f8bf30b4a))) (q (q (w 0x22de00b853b116e 0x254c640819113f9 0x187a4fec4b9064a 0x189c37c85bf0f9a) (w 0x215253fcabb023a 0x288c07f816711ae 0x98c0be876f02ea 0x1d4c10f83ab0a76)) (q (w 0x25540a48a7f015a 0x11044fe8c230242 0x59e3df8017116e 0x5242e1865715c9) (w 0x59c33083310cb2 0x5c45b844113fa 0x19a428e8c7482cf 0x1efc61181670d9a)))) (q (q (q (w 0x310c5f586be82cf 0x52462d851d1916 0x5d622089fd12aa 0x32aa083c1070661) (w 0x59c083895502ea 0x1efc00b88b71846 0x325463a866282cf 0x32dc61187bf02ce)) (q (w 0x265c3ae4167916e 0x3140618bad06ae 0x32145fc8a23195e 0x14ec2d282210976) (w 0xd5e1c483f482eb 0x16fc30f835518c5 0x59a2e1c6270df2 0x59e00b88b702ea))) (q (q (w 0x48c3064657857a 0x170c31446598be6 0x310c3e686be8b87 0x76462d851d1916) (w 0x3b46484661857e 0x175c47d8823015a 0x323c330863d0d42 0x14ec1d585c319a6)) (q (w 0x1efc13d827d04ee 0x27f432b810712aa 0x5c45b81670882 0x170c51d8c728b87) (w 0x59c3df810712aa 0x5d432b827b04ee 0x5c3f088b7002e 0x3ec0844167916e))))) (q (q (q (q (w 0x82c0d781ab01e6 0xafc13d82771336 0x255409e8141057a 0xaf413b827b020e) (w 0x5c0ba87bf0282 0x2a1a079c167116e 0x3ca083c3d31166 0x3ce45b80170fc2)) (q (w 0x524084cbeb0ba9 0x424360413d8d3e 0x2f6c34f86670d8e 0x110436089fd027a) (w 0x22dc36786670d8e 0x5c0ba80f3002e 0x5c45b87e1116e 0x42629d897e81e7))) (q (q (w 0x3cc64387dd18b5 0x264400b853b0ef2 0x2644079818b01e6 0x12a434b401781e6) (w 0x9f443285e081e7 0x288c34982bb04ce 0x197c333866308da 0x321c00b822b0cb6)) (q (w 0x92c5838ca2827b 0xaec24a8cbd051e 0x150c573869302c2 0x59e29d8a23074a) (w 0x69a09ec017027a 0xa44026843d1366 0x4f40bac22105b2 0x5d463e413d802e)))) (q (q (q (w 0x1ee209ec017027a 0x15920bac693038a 0x10243ce818b9252 0x974048884b1546) (w 0x6a414884470a22 0x7a40f7869307ee 0x82e00b813d056e 0x162c25e840916b5)) (q (w 0x2b9c6368cbd109a 0x82c15d8baf04f6 0xbd2105c13d002e 0xa3c3bd824b160e) (w 0x9ec57383a5197a 0x12f40ba82bb175e 0x33820bac53b0b16 0x5c09e81750416))) (q (q (w 0x12dc3b28bb082eb 0x31b2105cb6503ee 0x26ac0e581a1123e 0x169411082d9087a) (w 0x4f410581750a6a 0x4bc2df413d802e 0x4be66988f10bf2 0x1bbc627812315a1)) (q (w 0x15920bac12f03f6 0x59c0d8422b9992 0xfd200bc017199a 0x110c2b2427d8812) (w 0xbd620d8433057e 0x4f429c8b13002d 0x5e09e853911c6 0x257209ec21f0805)))))) (q (q (q (q (q (w 0x198c33386650a02 0x100e0488b86874b 0x68438845c38192 0x197e061876c8caf) (w 0x88429a87511161 0x55c5f98c388cc3 0x1d444be46ef8a6a 0x299c5764751843e)) (q (w 0x87c5a4475d8e66 0x29e0d280a68edb 0x1de614981a3187d 0x54a3bdcb9d0529) (w 0x21961498291043e 0x16d245bc0c117fd 0x238e07f88d781fa 0xd32478c58904c5))) (q (q (w 0xe0427c491f897a 0x265e061897c92bb 0x266e343854b0d15 0x1a1a4cac5351329) (w 0x279a4d9c685094e 0x129c31f49e780a2 0x12d41a64a7f8b56 0x2b9648682d09547)) (q (w 0x14d411187f309f9 0xb3c1ad8ae48fe7 0x7cc0b681d086b7 0x284c4324aed896e) (w 0x197e29d865e9427 0x2e1e16685890db5 0x1aca5cecaff0d01 0x30f435640f381e6)))) (q (q (q (w 0x17bc2a585f2975f 0x1adc2a586b29763 0x2f6e40c834497af 0x3cc25384ad0d31) (w 0x644481810481e7 0x24404b844504ba 0x13c02387fe888b 0x25c04c84fc9207)) (q (w 0x2f761c488d08133 0xd2a5f5c39705a1 0xda45714bf986d2 0xc3c19b4ae3896a) (w 0x1cc44387fe866f 0x30c4554bfb862e 0x189c21086a497ff 0x30fe19d842c987b))) (q (q (w 0x215c2198a270795 0x310e668874c90af 0xbd2627ca7d14d1 0xeb422542f58282) (w 0x112e29f83ad8b02 0x18ac3d681b10fe2 0x1894236857d0ade 0x18a43d4874f18f2)) (q (w 0x33344a4453f8842 0x25263a78c790eea 0x2ae4133820f1939 0x1aa4353846d0a82) (w 0x6c429f8bdf0d46 0x15bc3ba8c791292 0x25fc61e87a90afa 0x3841f549498e9e))))) (q (q (q (q (w 0xf2c42b8507085a 0x204c3e883ef07e6 0x1d3c146822111a2 0x1ea4204822a81c3) (w 0x18a40ee86250457 0x1e2c3a7897f0842 0x774621894901f2 0x1ea421086290c4a)) (q (w 0x3e43a7897f187a 0x2e821f9c78b1292 0x84a283c8e9154a 0x84e216834f06ce) (w 0x188457d85070812 0x1ea407c878b13c2 0x123458e4aa58e9e 0x1a8c3538aa50e9a))) (q (q (w 0x1ea407083f387e6 0x3e43a7897f187a 0x38621e878b1292 0x1892552cbf30519) (w 0x2fce210862919a2 0x1d3c63c877501c1 0x30f41f987a881c3 0x22c44a480f912fe)) (q (w 0x1d43c5801f003a 0x2a621f9c74f01c2 0x22c422083f30972 0x1d3c070801f003a) (w 0x18a40ee822a81c3 0x310c21080f90f16 0x18a431280f903ba 0x30f43d484210a7e)))) (q (q (q (w 0x1e2c07085390a6a 0x2bec28382128457 0x14d420481b101f2 0x1e2c3a785891642) (w 0x38429c86a30c42 0x6c611586a70f52 0x22c162859d0421 0x2ae44da8229072a)) (q (w 0x1d345ef854109c6 0x1a9c21c846d0362 0x15bc11587fd0d46 0x1ea411e85770afa) (w 0x38429c8535187a 0x160420488488117 0x1d3c268830f0aee 0x27ac235844a8363))) (q (q (w 0x18ac3d681b101de 0x15f42b784210c4a 0x14d42c48c3d0f52 0x1d3c1b284d10a72) (w 0x2a3c0fe8c068423 0x3e2109ca23000e 0x102c30282130b22 0x11dc1848b5f07fe)) (q (w 0x1c2c4f58bdf170e 0x1a8c21c81b10e9a 0x13441b282110ffa 0x1ea411e85770116) (w 0x16245908535187a 0x22e3a780e10a72 0x1a9a0d8c53917e5 0x6c43fe86a309d2))))))))) (q (q (q (q (q (q (q (q (w 0x16045d38af50e9a 0x30f43d4823d0aee 0x27cc0cf85391642 0x16240bb81d503b2) (w 0x1d3c045807501c2 0x8465cb80068363 0xd9442781f30e16 0x27cc0ea81a10362)) (q (w 0x2c84045817700ea 0x1d3c07085890a72 0x271a070cbdd0117 0x223c48883d306fe) (w 0x189421186968363 0x8a609585e88427 0x1dd452681670295 0x2c1c56141678a76))) (q (q (w 0xfec07d8167097e 0xca419183e30866 0x6c42b289291256 0x31429d84090b16) (w 0x59e21e80e10116 0x1aea115c3a50cd1 0x2adc43486b70f82 0x1b2a162c57d0ade)) (q (w 0xb1435c86c103ca 0x125c1328267041e 0xd6418883471136 0x3842bb857d111e) (w 0x22841bd8167087a 0x31417583d307ae 0x2ada0f2c08b0a76 0x98c107826710d2)))) (q (q (q (w 0xf5c4e581771586 0x84c3d380c50a76 0x18a4211869a858b 0x4bc05580e6872b) (w 0xc7c1b6832701f6 0xb3c1658121085e 0x64c32b40ab880e 0x29da073c1d503ae)) (q (w 0xfec14581cf03b2 0x2ac4e588b3114a 0x6c132826304ce 0xb141e980270042) (w 0x7940d882cf080e 0x14ec2c2856f02ce 0x10f4070808b018a 0x2ae084808a8037))) (q (q (w 0x9ec5ac84930e91 0x24ca084c2cb056e 0x14ec5118109151e 0x23843174109818a) (w 0x1a7427286a082cf 0x3ec0b384230d32 0x64c26e832307f6 0x83c10a82890336)) (q (w 0x15f42c2826504c6 0x9cc203898106d6 0x59e3d3867301f2 0x6bc0f2c0fb0221) (w 0x266405484dd0296 0x1d4c20082150926 0xb3c062853b000a 0xa240d38b0a835f))))) (q (q (q (q (w 0x5cc54981af114e 0x384001810902ce 0xf8c1b58213087a 0x101c4e6812116be) (w 0x14ec06281b1059e 0x2d8c00d80ab0116 0x6e045853b0036 0x11942598b6d11e1)) (q (w 0xbbc1c4844108d2 0x6c0be896310c6 0x6e04580c50a76 0xfa432680db10ad) (w 0x36439c8a628117 0x2ae29a824b01ba 0x22c21684091759 0x9540b187d10796))) (q (q (w 0x324055896b0302 0x22e29a801b0fe6 0x2ae25e890317f5 0x10f429a87750115) (w 0x1cc43f1863e8117 0x3662bb856f0b6a 0x14d43ba801b0cc1 0x16b2045c74f0116)) (q (w 0x18ea06ec409080a 0x1a82070c5a30846 0x2f72084c62f0846 0x2572045c08b087a) (w 0x12c1a541678a16 0x189414f862a8303 0x6c632286a8835f 0xa7e39584210b45)))) (q (q (q (w 0xb1635184210c49 0xc9e35384210c51 0x6be31083d9035d 0x6bc21089b50d51) (w 0x102431a874d0f52 0x25405c83f907fe 0xa7c193808b0122 0x1d420d7cc3d0036)) (q (w 0xeb449f43a58036 0x18ac3d687f1075b 0xfce3d4842108da 0xe963a787750749) (w 0x18ac3d680ef0759 0x2d02077c46d0842 0x2f7c55889b506f6 0x3be3a680ef0d52))) (q (q (w 0x87c14a8ba715e9 0x22c3a789e101fa 0x239a1d6c01b053e 0xeb407744018872) (w 0x30f40d783a50f52 0xa7c19382c50116 0x212c2b140ef8036 0x2407f8aa0835f)) (q (w 0x1d3c1d6c317074b 0xff2077c08b01de 0x554147442f953e 0x21ea225c01b02a6) (w 0xe2c43a8a6b0622 0x6c204844b0186 0x2dc2225c0ef0a76 0x11961fa837f077a)))))) (q (q (q (q (q (w 0x1dbc232830f0801 0xeac28080d907fe 0x6c31f85b50e62 0x119644083f481b3) (w 0x16ac07080d90c29 0x3bc045801b0b66 0xc4443e40d98896 0x112c5cc88748897)) (q (w 0x30c1c5865f14d6 0x3bc29d801b01b2 0x112e18b8a6481b3 0x5945ad44e38812) (w 0x139620485650932 0x1394274c31514c9 0x22c06c84e30812 0x112e22580d889c7))) (q (q (w 0xde23c80370619 0xf341a383ef1075 0xf2c168888f05ba 0xc5c07780d90a76) (w 0x112c202840701b2 0x141e18a83f48897 0x1a7229fc3bd111e 0x108c34c45918846)) (q (w 0x1644315459d8c4e 0x18ee3eb859c8b23 0x1e9a32bc37f1239 0x84c216834f0c76) (w 0x14fc334c109072a 0x112c27180d901de 0x1e9c2808ab081b3 0x6c06c8a6b06f6)))) (q (q (q (w 0x138c08480ef0a76 0x84c2ce808b0b22 0x26d43d340d98896 0x22c2c880d907fe) (w 0xe5427181090b3a 0x10e436c408b8896 0x15dc2c0848281b3 0x59441788c881df)) (q (w 0x10242b284990897 0xc8c49c448393c2 0x169421744e3859e 0x6c14f831711ea) (w 0x10be04584b506ca 0x11ec492819b0889 0x1f444c87bd15ca 0x111625a834b0f1a))) (q (q (w 0x2b2c10584110295 0x265455a834b088a 0x216421988e9087a 0x12d447f801b0812) (w 0x82e217808b06ca 0x12d447f8a530bf9 0x25fc045444586ca 0x10cc4e8864c8a7f)) (q (w 0xd9425a88ff0e4e 0x1f4c0d68c6e8bfb 0x1dc52a807d1866 0x25841b08ab308ee) (w 0x111442c840505a2 0xd9425a88ff0bfa 0x82c21780090036 0x2f8c04546978116))))) (q (q (q (q (w 0x27c38847278d2e 0x87c14a809d0342 0xfc4393814b0172 0x11dc5658a5507da) (w 0x6c4b083611566 0x1014168840b085e 0x82c2fe844510b2 0x12d434b836511fe)) (q (w 0xf84572409d8116 0xee41fa409f87ba 0xb74237420b8c72 0x27a217c2d1113a) (w 0x14fa04fc4b506ca 0x27aa04ec09d0a76 0x12d44ef86db0612 0x14fe04e874e88df))) (q (q (w 0x1a5e29d80c314d9 0x38421684e9111d 0x14fc04e801b0d2e 0xa541078ab88e4f) (w 0x1d461bd8ab08e93 0x3fc3a4805107fa 0x102408487a70a02 0x16745ee85910e4e)) (q (w 0x384109808b164a 0x6c04e853f0d2e 0x1c9e29f853b0b16 0x274457888f0cad) (w 0xdac1b8853f0a76 0x31e4045c08b0e4e 0xfea29fc74f013b 0x254a393c31711ea)))) (q (q (q (w 0xba44fc8a5f02ae 0xd2c02588790e93 0x6c25c873b05d2 0x1d4e29f808b0a72) (w 0x3843b7c38b107d 0x1fce44787ad89d2 0x6c29f8753085a 0xee422086f09093)) (q (w 0x141c46e48578712 0x21ee4da859c8a0f 0x1d142c887a7072a 0x42444782d105c6) (w 0xffc2048407080a 0x1d4c29f808b1092 0x1d4e4c8808a8a7f 0x108c2df453f8a7e))) (q (q (w 0xdb43f388498b92 0x1674283848d06fe 0x197c3f080e10f22 0x22c2c0856f0856) (w 0x6c3a7853f069e 0x1f9e0848753072a 0x6c3a787f30861 0x214426347e78fce)) (q (w 0x77c1a785810ade 0x141c1bf836d1092 0x14fc215865f01c2 0x1e443a983950036) (w 0x22c3a787e70fc2 0x223c19485648037 0x1f9c00d84310117 0x1e9a00dc74f0a7e))))))) (q (q (q (q (q (q (w 0xb44480859110f6 0x102420384050212 0x1d3c1ca801b07fe 0xf2a00dc7530a7e) (w 0x10842e540e186fe 0x14fe19381df0df2 0x33200dc09d0035 0x108c337409d8702)) (q (w 0x19ca211c01b0c32 0xf8c3d38501102e 0x1f04084465f87ae 0x15f42b789810df3) (w 0x9b444783d70b22 0x1e9c21683e30ce6 0x1be23a9c4230e9e 0x9b41eb857d0ade))) (q (q (w 0x1e9c3a783e30ce6 0x52407c46f98846 0x69c583828e8f83 0x215c25d84e90fcf) (w 0x1594191892907f6 0x16443a986f90896 0x1d3c216888f07c2 0x1d4c43483948df3)) (q (w 0xf8c339826d07ae 0x108c3a787a7085a 0x1bc237cc6f90426 0x1d3c16587ad05de) (w 0x1eb643f82128de3 0x13923f9c94111b9 0x197a272c5651256 0x108c3a7857d0ade)))) (q (q (q (w 0xb8c183845e8cbf 0x22bc3a786f105a2 0x12ec63f87908de3 0xdb4424834f0de2) (w 0x197c33488af072a 0x11042ce85910a9a 0x1d3c3f9837f115e 0x22c272465f8df2)) (q (w 0xdfc457865f0212 0x197e37c874f0fe6 0x9ac339814701f1 0xe52334c42304da) (w 0x10b43a983d70c8a 0x14dc10987a70b22 0xe52339c74f0cbe 0x1fcc31d837f115e))) (q (q (w 0x84c3d38673069e 0x18ee3a7865f0a6e 0x223c2b283bb1251 0xdfc45784e48ce7) (w 0x424339842d0fe6 0x13963a7865f0c76 0x82a31dc0af0229 0x2bc189420b90f2)) (q (w 0x1b1418d86488cbf 0x15dc2be86b50d7a 0x12340ef874a8637 0x19dc33a8a450b8a) (w 0x189431d85ec8c93 0x191632286738b0a 0x19142f9865f0c55 0x6c18d86490ce6))))) (q (q (q (q (w 0xc6e02d844113fa 0x19f4316863b0be9 0x17da31dc01b0b0a 0x18bc33f86bb0cbe) (w 0x484115863b0636 0xd1c25e805b0866 0xdec1dc80ed068a 0x21e443a83f507f6)) (q (w 0x27f41f183d70036 0x82e272820b0882 0xd1c25e80470fcd 0xfd41fd83b9068a) (w 0x1394105844b10f2 0x1084338420b885a 0x27c2115c01b0c32 0x18aa18dc57d0ade))) (q (q (w 0xc6c3f483b98842 0x11243e1846b1532 0xf5c25a844512c2 0xc6e14f84410e9a) (w 0x1e2c231853f1511 0x2b141768075003e 0x16042b784b90f86 0x30f4193848d0882)) (q (w 0xb141f981b0888b 0xa7c18d8327088a 0x1d344f087a907ae 0x13943c984330416) (w 0xe5c4e941b1907e 0x8420d8c20b0362 0x7c231847308ea 0x84625a87c305da)))) (q (q (q (w 0x6c108853d12fd 0x6c4241844b0882 0xa7a108c4e50416 0x12d43938211107e) (w 0x139410581b10906 0xc6e29e87748423 0x71c03e84630f1a 0xc2417f87bd0696)) (q (w 0xe5c1c883eb000a 0x120c21984b50422 0x6c47484410362 0x10b4272820b13c2) (w 0x19ec20086748363 0x6c33c86770cfe 0x161402e8114838f 0x45452e8662822b))) (q (q (w 0x1af431485d10872 0x4562bb85810d6a 0x752105c9751439 0x1acc10580a5178a) (w 0x10e4077420b8ade 0x25b42f740ef891a 0x15bc105846d01de 0xd3c08a85010afa)) (q (w 0xd641af836706ca 0xc4c52e80a4822b 0x1b0c35d85f70872 0x15dc2c0856f022a) (w 0x1b32052c35906be 0x1b145e886bf030a 0x31c01181c7014a 0xd3c00d85810ade)))))) (q (q (q (q (q (w 0xb42052c0ad06ca 0x2fc06a815f13ea 0x1b043fb88e681ab 0x35405286c70d9e) (w 0xce41e683cf0122 0x3b4187833d0676 0xd7c3c983f907ea 0x4841ac888f0756)) (q (w 0x6c41b2844113fa 0x13940d880e109ca 0x6c41ac888f0862 0x2eac24c40a589ca) (w 0x3560a585650886 0x18dc518826b0e05 0x1cf405f894701f2 0x16142b78b6901aa))) (q (q (w 0x10c409083670036 0xd641b28793019a 0xce41e78091067a 0xdfc1fc808b07ea) (w 0x13940d880a50796 0x2fc5b480d4822b 0xf3c04881150c2a 0x1e4c1fc83f50672)) (q (w 0x22c21883cb06fe 0xd9c1b2801b014a 0x29627281b106b2 0x14fc2358a030f15) (w 0x16042b78a1d0986 0xee208ac327091a 0x6163a68bdf0a02 0xce408ac115053d)))) (q (q (q (w 0xd3c3c983f5107e 0x29461e844106ce 0x139425c81b106ca 0xce41d2829e8417) (w 0x82c1c3811505da 0xf2c1b3834f0972 0x6c41b28c3d0882 0x45627280a5075a)) (q (w 0x1aa407789191561 0x6c41b2832707e6 0x1ea40c2874d09ca 0xb12077c0a5187a) (w 0x2943a680ef022a 0x172c21085be81df 0x3e4135885c822b 0x6c20880d50e7a))) (q (q (w 0x454193822b06b2 0x1ce409087a906ce 0xd9407780a50906 0xe52052c4e50362) (w 0xfd418788e712e6 0x10dc21e80a50712 0x42446e82cf0b5a 0x2941c485330b3a)) (q (w 0x35443c842c81ab 0x356052838907ea 0x3543f9887908c9 0x294299838907ea) (w 0x3e40a3851481ab 0x3be115826d04d6 0x3543a78a050149 0x14fc58e87c08363))))) (q (q (q (q (w 0x1c4c193420b864e 0x3bc0d882c508de 0x1d343d4874f0866 0x2a020d8c3d701aa) (w 0x8462be85851016 0x162c29887d70589 0xc9c1c283f50676 0x6c41a783650796)) (q (w 0x1ea461e874f014a 0xb120d8c0d50e9a 0xcec2c585310faa 0xd3c1e5838507ea) (w 0x2942c0856f085a 0x2164193848d0f52 0x30f43a6874f0362 0x19a440d40d581aa))) (q (q (w 0x10b4219855f07ae 0x1e9c46e87f31252 0xe2406a857d0ade 0xe241fa8895014a) (w 0x1d3a0d8c0a50a66 0x2cc2cd431392fe 0x15f42b78be48673 0x10cc077842d07ae)) (q (w 0xcee0d887a901aa 0xcec19ecb9b0795 0x29406a81b10e9e 0x10d433487a6814b) (w 0x6c64da839481ab 0x167405283ff0dd2 0x5ac3c8433b8212 0x2b44b08a7b096e)))) (q (q (q (w 0x108c204861316ea 0x84c0528407111e 0xffc4da83950ea2 0x29420481090a02) (w 0x23aa1acc59d0426 0x2942be856f0fde 0xcec1ac85890362 0x102408483ff0a02)) (q (w 0x101c2ce840505a2 0x3542c887a7014a 0x3560528407111e 0x10142038b99085d) (w 0x19ec4da86768363 0x3e413586790cfe 0xd1c00e80c7028e 0x22141e6838b07da))) (q (q (w 0x223c21a82d105ba 0x10241ff801b0362 0x3540528405080e 0xf841df878e8363) (w 0x1da1acc589084e 0x18d21dcc1490eee 0x9ac13986370176 0xf3c00e83b901f2)) (q (w 0x22741a583ed062e 0x99c052801b05ba 0x101c204870b086a 0x2c8c07c43bf814a) (w 0x71c136826b0c6a 0xb4416e8345061e 0x102429b8589080a 0x14dc1ac83bf080e)))))))) (q (q (q (q (q (q (q (w 0x29420281b10b12 0xa7462841b181aa 0x15bc367860f0cce 0x5140a380f90876) (w 0x12f41a3801d018e 0xf3430b838b07da 0x6c16882dd110a 0x354197840b0812)) (q (w 0x101443b84350242 0xda0e3c0a5080e 0x52403b83b90752 0x7430a80bb101e) (w 0xd2c1f68317079e 0x19f416882dd068a 0x10d40e385890a6e 0x101c00d81b110ee))) (q (q (w 0x99c06a80a5080a 0x71e5cc80a48363 0x51c07c843b0569 0xd1c00e80c7028a) (w 0x185c1c583ed097a 0xb4416e8885079a 0x101c00d85850ade 0x4840d8832f080a)) (q (w 0x29406a81c7086a 0x1f1c15b87d28363 0x294204801b0772 0x136460c87d286b3) (w 0x10241ac814b00fa 0xea62c480a50816 0x10d41d488371521 0x27ac23b83f10a6e)))) (q (q (q (w 0xf3c1a5801d0812 0xc5c0e382dd07da 0x101420382d1113a 0x3540d88589014a) (w 0x7bc0cc82ba8753 0xee44a6830c8773 0x52403b803703de 0x69c1494037886a)) (q (w 0x1ec186847902c2 0x102c01b814b00e2 0x101420382d1086a 0xd2c00e80a507e2) (w 0xde2c48345062e 0x35c0ad84790619 0x7401b83cf106e 0xfb418b834b079e))) (q (q (w 0x101416882dd068a 0x6c429b85890752 0x101c0e380d5086a 0xe2406e4037814a) (w 0x2c5a03dc0a50a66 0x35601b807b164a 0x3541ca86d90f4d 0x84c169807b086e)) (q (w 0xb44447874505c6 0xdc0528405080e 0x223c46f82d080f7 0x1014203803700f6) (w 0xaf407c4037814a 0x1ee214826704d6 0x1ec3d6833b0b21 0x15f42b787a70a02))))) (q (q (q (q (w 0x102408484230b22 0x101c16888af072a 0x1cdc01b80a5080a 0xb4203dc037014a) (w 0x101c01b807b1202 0x18d201bc0a5080a 0x15bc1eb88e9102e 0x294203822b0afa)) (q (w 0x10842fc407b806e 0xdc052840b0c0a 0x35e01b831281ab 0x29439b80ef0869) (w 0xb1206ec0370e9e 0x6142be856f10fe 0xdc19380a50812 0x11043f7845e81df))) (q (q (w 0x37407784b905be 0x15bc0c2807b01ae 0xb443a784090afa 0xdc0528405080e) (w 0x3be19c824480f7 0x1ee01b807b0f51 0x30f437487e3064d 0x15bc3d4853d030a)) (q (w 0x1d341ff801b0aee 0x101420382d10812 0x1ee03d8037014a 0x9b406e88e90c69) (w 0xdc11580a5080e 0x4264d0846e81bb 0xc9c10888690589 0xf5c47483390212)))) (q (q (q (w 0x1cdc204822b0036 0x101420382d10e9e 0xdc3d480dd014a 0x1ec502874e8213) (w 0x113c3c54185806e 0xb4c170829f0156 0xb443a7822b0b02 0x1ec0528405080e)) (q (w 0xdc19382c508da 0x1e2c10588308157 0xd1c25e805b086a 0xfb41c780ab068a) (w 0x614162843d0b5a 0x16042c28c3d091a 0x10243a6822b080a 0x1ec3a780a50e6e))) (q (q (w 0x35c19381090f52 0x20b405540d7806e 0xa1c238410980f6 0x1c2410d8b2300ea) (w 0xa7427d829301f2 0x15bc2aa855b09fe 0x1d341ff801b0aee 0x1ec298843d01aa)) (q (w 0xfc41f6847706c2 0x23ac1808639062e 0x1cdc20480d70b12 0x294202840705a2) (w 0x1c4200dc0370e9e 0xa44149821b03fa 0xdc3a6829d01f2 0x1ec06a80a50812)))))) (q (q (q (q (q (w 0xd640fe8a1e81ab 0x13ec18b83611646 0x136406a855909fe 0x11dc1f8801b0916) (w 0x15bc2fe874d07fe 0xc0431c83ed0aee 0x1cdc204858911d6 0x1d3c202840705a2)) (q (w 0x14c421e80a5006e 0x21ca0c2c07b01ae 0x1d40f6829f043a 0x61407c87c90f16) (w 0x3542ac84ff09f6 0x122c26c807d022a 0xfb41f883170036 0x48418084770c72))) (q (q (w 0x15bc2fe88eb06c2 0x10243a683ff0aee 0x101c168874f0e6e 0x1ea406e80a5080a) (w 0x14c421e80370b12 0x28f200dc07b01ae 0x14c4055810907e2 0x6c3d4807b01ae)) (q (w 0x1e2a055c0a5006e 0x1c240cf80751056 0x155427f84fb0526 0xfb41f8831700b6) (w 0x123405583450696 0x30f421e801b064e 0x8ac1ff85770ade 0x29439b84090e9a)))) (q (q (q (w 0x14c416285890e9e 0x6e01b807b01ae 0xde167838511b9 0x1ee0a8815b1775) (w 0xad2052c3ed0859 0x2a1c3a240ab9432 0x35e0d28a3081ab 0x13e206ec2fd0799)) (q (w 0x6c2c340f9966e 0x456407866a8213 0x6162c9858d0d91 0x6c661584a30d79) (w 0xf4a0e3c26d0bdd 0x1b1a105c021003a 0x16f2108c58d0b1e 0x186a109c12d024e))) (q (q (w 0x87630085e50246 0x1a62115c12b0bb1 0x10d214fcc2b0362 0x14b433c42c586e6) (w 0x14b42e2430d8d6a 0x6160c286ce8627 0x1ad2115c1270455 0x14b408443278a3e)) (q (w 0xd160a284348677 0x165434f435986e6 0x25a434443958d02 0x6c08c43a98f0a) (w 0xc9e19386c68233 0x1a6a1dcc0c50c65 0x18a21dfc69f0b26 0x13721e6c62d0b26))))) (q (q (q (q (w 0x52416243d383fa 0xfce0578118858b 0x2e92200c3e10e7d 0x1654347442184d6) (w 0x17e2211c77d0d9e 0x18ba098c5db0262 0x8ac098442f94a2 0x1b4c0dd4131843a)) (q (w 0x49c347421d9576 0x8440c2422b8c22 0x84609183f2830b 0x1b2433f8a8b0bed) (w 0x5ac2e243f38d1e 0x68443944378b9a 0x26741e1443b8436 0x12cc0b08ca4888b))) (q (q (w 0x119605f89c4889f 0x10ee149843b0521 0x22c208dc01b0235 0x28b2237c17d018a) (w 0x5ec234447183e6 0x46a23cc4bb05de 0x6940a9448381da 0x1ad40b586788987)) (q (w 0x145600d893a89cb 0x23f229fc0670235 0x6c38a45558036 0x17e409985be8ab3) (w 0x2cac1fb8baa8267 0x186441185c48ab7 0x7dc57085a68adf 0x13416c45778eee)))) (q (q (q (w 0x84c099457d9026 0x148c29486ca8267 0x19ec28e867c8427 0x12a436045818426) (w 0x30c0a945858d3e 0x161e29d82651586 0xec208ec01b0239 0x6c08b43b18036)) (q (w 0x47e00d811e822f 0xeda1dac01b0769 0x6c1d943b78036 0xcce00d83328767) (w 0x1baa19ac01b0669 0x6c5a345918036 0x167600d8ba28b37 0x2792198c01b0661))) (q (q (w 0x6c4c745bd8036 0x17f600d8c1a8bf3 0x23ea309c01b129d 0x6c37646178036) (w 0x18d600d8c8e8c67 0x75a00bc01b002d 0x87c12a8155003a 0x144e00e85128037)) (q (w 0x186231dc4a70211 0x305219cc0570672 0xdec1d9464582d6 0xf4e24983d28c93) (w 0x171a249c3390239 0x239426e465f8252 0xeda331c1610326 0x231c30f466785ae))))))) (q (q (w 0x19d2334c6950cde 0x19ce3518625118e 0x1b662ed88c70bc5 0xc3c19946eb8bd6) (w 0x60a378c3f50ddb 0x290c0e94183803e 0x17408e46f995aa 0x1c2e54185ca8e07)) (q (w 0x1832389c81d0c49 0xe640834715826e 0x15fc2b582b4820f 0x17c094811c8e73) (w 0x1d3644b84308e7b 0x10c23a7c7e10661 0x3b408c47518816 0x1df602d811c8ea7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,1080962878159519856),(7,657604719695413264),(10,516126),(11,12953510016),(13,71937838581641965567402122),(21,16912924735),(25,55616823422429918951276689),(26,954875282531164297),(27,133605428469966),(28,60453412252694212653424774),(32,66498447125093785481150608),(33,497712046973484638866670493838),(34,111611974123661),(36,16912490526),(43,963870386016215063),(49,122406174417886809864421391),(50,132505916383377),(61,609139043659274607855133606022),(64,4612194984015327404061),(69,1139531666568175825),(76,1108019114163789971),(78,8966158070098450620623),(79,9335137995265630986447),(82,118761417474251),(83,11946811531),(85,55011733179160525745291296),(89,83568722632727),(101,117659959230615),(102,1040450275608510671),(105,113813010899089),(106,8966158070098450612428),(107,69520872399639042279432326),(108,4464630041924447559750),(110,9076770979996205981897),(112,118211661668559),(113,12215124031),(115,8781483443984602022030),(119,529893348547276880536626716710),(120,14765605021),(121,15436726383),(124,9003105600341550743730),(129,4612231017210057261081),(130,1085495067505451184),(131,609136322948923616396003508374),(132,576527830432464958),(134,810742502202146832),(138,864791194214334521),(139,144132232251097102),(140,279240771163602966),(141,279240771163602958),(142,279240771163570190),(143,279240221072211982),(151,85772108693537),(152,105563586494497),(153,85771571175457),(155,10537345169),(158,118209849516179),(166,4538425991329451671570),(167,876498424405501562999670620210),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,8194393095520625958989047787683869),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,9335160520410459185330),(186,58337312421501896609693729),(191,69823804979453883109982342),(192,8781587041621317828747),(193,1035927981128999055),(194,16913399937),(197,139102986584269),(203,6789226075724599992455),(211,95669055742090),(212,100617327837352),(215,9335142493367498858642),(216,131955220668495),(220,34156212980577554080808998),(227,684613670927802423),(242,120956816359564),(261,1108004270018519175),(264,2287643980163866378265),(265,16241319991),(267,9076626847213997572243),(270,594273485620890988482186829866),(275,1089971177462849682),(276,7600743148397011410975),(277,9298023790048297885727),(311,4464621008333423632416),(312,8929043885775664824492),(314,1112472676616028184),(318,16980263114),(322,105565532897453),(326,133603012305031),(331,123617277192009961460531234),(332,133054732394574),(335,16107815023),(336,14161232019),(339,532543),(348,869295894763405457),(353,12027736550504451858438),(354,118760746262673),(355,16443400371),(356,71938207543549435904884856),(362,9076766459352336113799),(364,16308953258),(365,297137347494716228791800496162),(378,16980123805),(385,819738701038542902),(390,1080990366620901488),(393,819734305005428752),(397,8929260077251355394223),(400,121510599155912),(402,1044962122311327951),(403,131956831346800),(408,11677450286),(409,495439944778072078),(410,495439944778039310),(411,7489873533320495882254),(412,117659959230487),(413,4722915982504236662839),(414,139104530079951),(416,139104530170037),(418,118761215697041),(425,869295894897713319),(427,133605428486346),(428,118760745934993),(429,76473450493251992348631240),(430,116562259992721),(432,1135039611141693582),(433,990911229328998604),(438,14228791441),(439,132505379938449),(442,1085494517279621265),(446,113811266068619),(449,9076770979996406825107),(458,113262583619662),(466,133055269912715),(468,16107700353),(470,133055269953675),(472,531473140380483654),(473,531473140380483606),(474,531473140380385302),(475,531472590289027094),(476,9076770979995601789063),(479,131955220815950),(481,74356907868128917591359634),(482,936862535705477262),(485,14228791503),(486,16107184158),(489,8892375593004522021037),(493,9335133466924642787480),(505,623994322433377999307495825440),(507,139104597442737),(512,139103053750487),(513,96217402073222),(520,139104463011997),(522,118757994504337),(527,463918595744325646),(528,4888650045273050160951217225130016),(529,16913006721),(535,1134992872366907422),(539,8486322008206566809616),(541,133602408202394),(542,1884387),(543,16577749175),(544,1982691),(545,15906513073),(546,74356907868128917591580824),(547,869295345544585383),(549,139104463036589),(550,15435948062),(551,1135039612752101545),(552,463924642387058726),(553,135805324026024),(555,128106460790951),(560,8781690634856765464745),(562,1040450275608043655),(563,1035941169831927838),(567,1094501717473943687),(568,8892402596457928048775),(572,9076838540038265757831),(577,698092029250625550),(578,36876480744838482845556778),(579,106114684625049),(585,64684246648806721492082702),(587,1107986675684991111),(589,11409678475),(609,96218744242310),(616,132505044336775),(624,14094540954),(625,1090001416717254861),(626,8855473083357954695207),(627,1076490618572988554),(628,14765629579),(632,1654931),(641,133605092581515),(642,12215099455),(643,120960373604491),(644,9076892583231780987058),(649,8781474434036232544391),(650,247715023881977881),(671,2914864812663677116442),(673,1139543762739298476),(679,131957033410728),(680,121506235645976),(681,16979959979),(682,2914878315216154837009),(683,139104328556725),(684,2287643980713756401678),(685,9335151511560460353688),(695,55011437810577314846867482),(699,1085498365033439385),(701,119309226336310),(702,16308953227),(704,16241836151),(706,13825409135),(707,64986515114354248252702858),(712,292751570045681678),(716,648576623611994127),(717,563016481593212990),(718,4612235524110300332094),(719,869295344739156113),(720,963869287847886934),(721,80273610948638),(722,16309403831),(723,106115288629401),(724,11946803372),(725,1035908187906162790),(726,9298267032263778271442),(727,15052993570294320398402),(729,1089951383434608754),(730,1080944184179867760),(732,1103480874954039442),(734,576523981403512894),(736,391843406298734618),(737,963866537726500998),(751,684627416971264024),(764,4722884457307113709630),(765,702641815480746012),(766,4722884455656503885871),(777,292759816382890001),(778,80273610948728),(779,2914864804417272725521),(782,134156727894231),(785,97867944616083),(792,12282314899),(793,4722915986902954598462),(794,9298249016208350101566),(795,819735405792378934),(796,132505044336838),(797,4722915986902551945278),(798,1135006073687965820),(799,80273610948714),(801,64685206127272410331078795),(802,4353895502396998934550),(804,950324398467506198),(806,14832836808),(807,133605160050823),(808,14362271774),(811,74357424381469331946062024),(812,8928926776787827171359),(814,12953452601),(815,7084198277837396107289),(816,8966153548354129412230),(817,76171219011321789555351721),(819,4353895519991332724758),(820,7896134305131719491634),(822,37783433413509929845137437),(825,8486466144289054720050),(841,1139543762739298481),(843,8486470661088258187398),(872,8929188015255713890442),(873,1080969473349263407),(874,14832836817),(875,1071970524325290126),(876,6715299437806151417880),(877,76171219038348335122047176),(878,131956831797359),(879,33247747651866065744683025),(880,38688024583651682209234961),(881,38689795484596856347164689),(882,119311441690777),(883,69521204589672051770982583),(884,138554640228553),(885,7896026202246511738904),(886,914291202865094670),(887,9298253488474178011270),(888,8117513208832459399182),(889,74357719529374510963351687),(890,8929215042904819138720),(891,8781627576767011668110),(892,596759038619039029267589882026),(893,131955220668463),(894,12886392895),(895,15436791927),(896,131956831281259),(897,2287607951916737413137),(898,14362787959),(899,15436529783),(900,133602676392070),(901,963849490866233359),(902,98967590600810),(903,8966153548904489427118),(904,98967590625448),(905,569485665818958317716733411342),(906,1089955232194904092),(907,1139544862183743626),(908,121508920787008),(909,1040449725315334286),(910,14765260954),(911,1044962122311065775),(912,15973671095),(913,7986405406),(914,114362699481241),(915,1071977671553573003),(916,15973802199),(917,963850593868234838),(918,1085473625350676640),(919,132505648308384),(920,1134987379708313724),(921,864771402066083904),(922,16980320469),(923,14832771279),(924,535964093543481376),(925,1040449725382910154),(926,2914864803867114258449),(927,16980353224),(928,1139531664957218976),(929,139102114128026),(930,133605160050886),(931,1076465869292830766),(932,74357461274957478961954950),(933,544997684567400496),(934,14497153184),(935,127008021921838),(936,14496825501),(937,698092029250625558),(938,113261912449102),(939,106114617548960),(940,963875885588070457),(941,9076838516396282732694),(942,864774150845153344),(943,12214788126),(944,927840490828922958),(945,12416393279),(946,1139543212312354989),(947,1392779),(948,106115221569709),(949,11946647691),(950,1499283),(951,14765711507),(952,133053792837696),(953,105565331054656),(954,16510476463),(955,132504104665263),(956,100616589492363),(957,53802881065457397176590350),(958,644048833722179606),(959,12885958686),(960,117656401920065),(961,1135022013384884302),(963,132504104575136),(964,9298267032263778312402),(966,71938761044959085263454342),(969,120960373612683),(970,16107036702),(971,1044962120432017583),(972,1040432130981970062),(973,1108019114164330709),(974,8929215041255417430220),(975,1134992875118403645),(976,927847083804196911),(977,12886327359),(978,1085481321395232934),(981,64684615430580104554086422),(983,1080982672120594589),(984,4169459582458443063313),(985,8892402629997126615208),(986,16108011631),(987,133056343752823),(988,12282405034),(989,15435948079),(990,1085498366644265136),(991,16107552879),(993,1040445877024571527),(994,3210012709596625575950),(995,101717040799896),(997,4722911482202070384665),(998,4612194984014454849553),(999,9298244511517264707756),(1000,1108019114164265138),(1001,76171219038348332974309544),(1004,133602072543379),(1005,12282183827),(1006,16174817343),(1007,7933045819780329840790),(1008,15503909039),(1010,118211661627592),(1012,135797337276502),(1013,12416622746),(1014,7896039728446677811286),(1015,8596759265629327753272),(1016,138546317778974),(1018,106115221397657),(1020,105560230273079),(1021,135797740027990),(1022,135797337145398),(1023,71939572733228475556675718),(1024,4353683833214512390166),(1025,563012083009683516),(1026,8781587041617827709063),(1027,4464503913093844484121),(1028,139104530170069),(1030,4888650045273050192476414616731680),(1032,4665429614691450528371359934316586),(1033,16308953242),(1034,35667111987164711735386134),(1035,38690090871222504912248857),(1036,132505379938511),(1039,544971292731113504),(1040,133056343490679),(1041,2914864804417272758289),(1042,864757652734271518),(1043,139102315430088),(1044,14430060691),(1047,134706416525492),(1049,1392787),(1050,4353683833214512390169),(1052,139102986346675),(1053,10335936651),(1054,963853886832238615),(1055,14765670547),(1056,9335165011363018154126),(1057,932341341543014542),(1058,134704738697416),(1059,8781438400290404548747),(1061,1103514963975757970),(1062,135802102669482),(1063,1085481323139809415),(1064,16980344941),(1065,6604465837232668205094),(1066,1089970077414260850),(1068,132505916866767),(1069,8596759265629327523896),(1071,33249260316405857410867214),(1072,569517102945257209550647640198),(1073,1040450275608289415),(1074,100615649837190),(1075,13825335343),(1077,1035927977906790439),(1078,9039481123398356893752),(1079,76472675234545008179478584),(1080,864786796167815192),(1081,98968060395688),(1082,14765605011),(1084,119311441715403),(1089,4990074464832576766290177739653176),(1090,1108003719726309526),(1091,133605092835482),(1092,133056342933615),(1093,1040449725315760270),(1094,954878032853188672),(1095,14564384972),(1096,316949224417054773988259455001),(1097,8892402596457726746766),(1099,1810632),(1102,1085485721589465289),(1103,16040878255),(1105,623986464931924225894860177440),(1107,105565532823704),(1108,3210012709596625584153),(1109,133605092442262),(1110,869294795721539736),(1111,16174973137),(1112,133602945056918),(1114,117661502800024),(1115,6752197464743073595478),(1116,34156212967058508257304590),(1117,4340792216068984735397028978540558),(1118,133602945089690),(1119,14765596832),(1120,8117513196186397573151),(1121,9076622340865188372615),(1122,133605160050838),(1123,391843957598208031),(1124,2072820),(1125,1108003719927636118),(1126,6715263390866586460175),(1127,6715398548333900587023),(1128,133605831098551),(1129,9076626847213997465747),(1130,120960037953681),(1131,1080949131982192752),(1132,9076870067984033980582),(1133,113263389532315),(1134,120960373604556),(1135,1094493471136932041),(1137,131951798304880),(1138,138554371711148),(1140,14564294809),(1142,16443154602),(1143,1728659),(1144,1076461478293586070),(1145,1040449725517127830),(1147,8116959251233207746591),(1148,134156727894199),(1151,8781686124661746294989),(1152,133605092892873),(1153,71939572733228472402534534),(1154,3800425643785434161174),(1155,5718882510104550432793),(1156,100067235586094),(1157,14765604891),(1158,76473450493251992415740104),(1159,26297051306314062910111761),(1160,1108004270019068039),(1161,391843957598109727),(1162,6825871834553210798184),(1163,4722911482202070376473),(1165,12953518233),(1166,74357424381469331744735432),(1167,932356186829086862),(1168,1139545961964257461),(1169,648584319253864473),(1171,8781519472781755277483),(1172,15906521293),(1173,15906570445),(1174,698105774689484831),(1175,1080949682677350433),(1176,299617156619161784526542594073),(1178,8781690634856899731625),(1179,74357719596934552620490887),(1182,97868414566571),(1183,544999334170386520),(1185,14094033035),(1186,35667370430758769427931215),(1189,963884682889658520),(1190,128106058088617),(1192,16309403879),(1193,1040455773166624934),(1194,516143),(1195,139102785208520),(1196,4722659247085215547417),(1197,133053122248874),(1199,139104395919567),(1202,16510673103),(1203,12147966099),(1205,133603012305062),(1207,13959930001),(1208,13758603409),(1209,16309428455),(1211,3210026236888182112281),(1212,990910129817370828),(1213,391843406298734606),(1214,1107986124788383891),(1215,16510755023),(1216,139104395952333),(1217,121510598779033),(1218,16980246688),(1219,4464643538428000198681),(1220,139102986608851),(1221,8781442908838840983698),(1222,995414824928854044),(1224,16175128759),(1225,106114617442449),(1227,1108003718115410067),(1229,133053792870464),(1231,1108003719927160967),(1233,864790096045736000),(1234,132504104468625),(1235,1085498367919333552),(1236,1139544311555875029),(1237,9335160520411197120690),(1238,130305953980587),(1239,132505916858528),(1240,9076838533990616080519),(1241,126456723005504),(1243,135806129438899),(1244,9076870067985174831270),(1245,139102986543307),(1246,1139544311153189018),(1247,133606099534007),(1248,1458333),(1249,66498926798986497085350028),(1250,1040450275608019079),(1252,11745337483),(1254,132505916833952),(1255,8929215041255417397394),(1258,139104597450925),(1259,1076485117055426698),(1260,819738705199775883),(1261,16980312272),(1262,869296444452053046),(1263,71939572746743123132670154),(1264,133055269953741),(1265,1089992070465708237),(1267,1071971074416402571),(1268,819750800968704143),(1270,1040449725382910157),(1271,100616858058920),(1273,932341341542989959),(1275,74357719596934552620556423),(1277,1040449725315375251),(1278,1080990919330291919),(1279,115462546604170),(1280,130306356682952),(1282,16309346511),(1283,116009685147786),(1284,1022413884181561479),(1285,9076770979996004171911),(1286,13959954589),(1287,927826195768303754),(1288,113812809629815),(1289,100617059254406),(1290,6309281903255759478798),(1291,1108003719121936534),(1292,100065759207481),(1293,74357719524866509396623495),(1294,563012083009585200),(1296,14832697501),(1297,12282405038),(1298,1392797),(1299,1108019114164297941),(1300,74660061741312600339505294),(1301,8781582535272575656075),(1302,8781442908838773768327),(1303,131953610055734),(1304,69520872399639044158505094),(1305,16308936874),(1306,16980533405),(1307,120960172171409),(1308,106115020071065),(1309,106114483224721),(1310,16308715667),(1311,113809990819985),(1312,139102986313901),(1315,74357904041833097692495926),(1316,133605831139509),(1317,135806129430708),(1319,139102315413658),(1323,1103514961828012178),(1324,117656402239574),(1325,6309335972843526832202),(1327,9076770979995400331402),(1328,1040449725516693654),(1331,98416425255046),(1332,1071970524324905102),(1335,133605831139506),(1336,396364601467789343),(1337,1040432681274695830),(1338,8781438389294415822982),(1340,9076766475296865173639),(1342,7489927593560938135594),(1343,1035908187906162799),(1344,9076838535089926774950),(1346,4340911079167390603044076376162336),(1349,4169256924873861890073),(1350,3837386685927263756335),(1351,132504104665261),(1354,16040878279),(1355,609139043659274607857079992462),(1356,9076870067985174356103),(1357,4169459592354651783182),(1358,584369360253532965990552436874),(1361,1085481323207377038),(1362,1135040711928242311),(1363,16980287642),(1364,118761148645533),(1365,118761484574880),(1366,38688024583653881232490513),(1367,139102986543277),(1370,1035947225669755014),(1373,113259361722383),(1374,16309256339),(1375,12215238719),(1376,2914864812663677116438),(1377,968374537145409671),(1379,927847080649941007),(1380,4464404830053214715921),(1382,869293696008708231),(1383,7121253958802984001682),(1384,98967590600734),(1385,8781582520977380950155),(1386,1085464278964977830),(1387,8781460923787441963176),(1388,135801967935574),(1389,9335119975369093529773),(1390,1071953480082866331),(1391,130853696299178),(1392,130853696299181),(1393,132505043869835),(1394,76473450493251992684200136),(1395,139104463192244),(1396,8781514971930772717720),(1397,11946770579),(1398,1085468127255675049),(1399,8892294512816187367510),(1400,544999333566079032),(1401,118761148645521),(1402,2072812),(1403,7084360468456138932288),(1404,463901001410535438),(1406,126458199400534),(1407,8486466149785069477952),(1408,1071958427885191337),(1409,130854300344487),(1410,1139543758712709291),(1411,139102382350491),(1412,64684652625860011387723862),(1413,12416622762),(1414,833262149740863630),(1415,4868253712541577358988259659087928),(1416,1085498367650988208),(1417,16510673071),(1418,135251675668647),(1419,16309403863),(1420,112710680551572),(1421,609139950058419345058776113286),(1422,4464621031976145002543),(1423,1089972826864304274),(1424,1071983169514365133),(1425,113813145264281),(1426,16175194339),(1427,963870387493060671),(1428,8781690624410935222407),(1429,139104597442732),(1430,1139542659536691372),(1431,74357719596934550540116103),(1432,7121240445803534901391),(1433,119311039062169),(1434,106115020177568),(1436,7896075756693806645334),(1437,131953610063935),(1438,1071953480082710663),(1439,120959970574489),(1441,1085466478122491934),(1442,1099011914976608434),(1444,1458323),(1445,16980476104),(1446,1139542660073562272),(1447,16979853465),(1448,9003105606939358675099),(1449,932325396946477086),(1450,15436013598),(1451,544983389170819097),(1452,8892393607402695819432),(1454,101716973699244),(1455,132505916866772),(1456,4169256928722756698144),(1457,16510754991),(1458,132504104657065),(1459,139104060121269),(1460,14765670557),(1461,563012083009781840),(1463,131957033377960),(1464,120960776306895),(1465,14765203601),(1467,12953493657),(1468,106115221545133),(1469,132504641339545),(1470,968375087236792473),(1471,1071984816164249742),(1472,38689795687284129957158929),(1473,4612194984014522097681),(1474,4722875449006535335984),(1476,963875885588070463),(1477,16309346479),(1478,8892199938323725557814),(1479,10738704538),(1480,990911229463224480),(1481,118211460300960),(1482,927841582420713487),(1483,139104395788469),(1484,14832836823),(1485,16980533461),(1486,8486466157489234174016),(1487,4353895520541424107599),(1488,508942495779250208),(1490,4888650045273050160951217225138208),(1491,131957301805227),(1492,117655193960495),(1493,869294795453210776),(1494,9298267032263778009266),(1495,1135040161366630486),(1496,133051108515864),(1497,8892402621749917253808),(1498,72846562317885176452309160),(1499,16175046865),(1500,9298194954321929101383),(1502,1085495067438227601),(1503,117656133787734),(1504,963853893275631759),(1505,1085498367650947248),(1507,1107991066684424238),(1508,932341339932188702),(1509,936862533691826311),(1510,55919571458237330120466571),(1511,139102718066848),(1512,1089997561312190569),(1513,589313866818858806467603021958),(1514,8781519472781755277454),(1515,133056343007334),(1516,98967590600824),(1517,8892402616801443791046),(1519,9298249001915302977622),(1520,9298253512116161364118),(1523,9076901599229142007958),(1524,1237139),(1525,119311173255368),(1526,16980058293),(1527,1139543212849725616),(1528,9113795075281329422521),(1530,132504104591520),(1531,139104395952301),(1532,8892402614052060274830),(1534,16242098295),(1535,1094492919233200275),(1536,120960239370393),(1537,139104463233197),(1538,1112519412505043117),(1539,8892262990367977504941),(1540,1085495617529675945),(1541,117660629778465),(1542,6715191339320734908446),(1543,133054732320879),(1544,6752197464743073595422),(1545,76171219038349432485961899),(1547,1085494517682217105),(1550,8781582520977380917383),(1551,6715092272221681606670),(1552,932341341543014539),(1553,16913416315),(1554,806192165813674015),(1555,3210089283435748392991),(1556,4722659247634904252433),(1558,126457662529583),(1559,1135007169910759478),(1560,126456051982423),(1562,819734301381173264),(1563,1085473625417900206),(1564,9076626847211648532614),(1565,134702188167317),(1567,1076481271717814475),(1568,134702188298408),(1570,16241352734),(1571,1022417731935420554),(1572,138554572234864),(1573,927841584031473721),(1574,126458199982199),(1575,4827726039394245188313045642526762),(1576,4722659249833994739744),(1577,98967926169768),(1578,126456051982451),(1579,3800421136337515962385),(1580,133055269265494),(1582,139104597442741),(1583,16912441374),(1584,1080963428250927248),(1586,1139544312495120556),(1587,1035927980054863896),(1588,26297051441430848226975769),(1589,12081004712),(1592,963869287847886967),(1595,1094475325906215047),(1596,15503843511),(1597,131957301805234),(1601,16040878247),(1603,16242229367),(1604,609139043400997667880750751910),(1605,133050571612176),(1610,133057014063216),(1611,1080990362393010288),(1612,1090003066655006832),(1613,9076838534540707881110),(1615,8523373161384681005198),(1616,76473634987706081072480406),(1619,9298244511517197738153),(1620,8855504605810728960144),(1622,4169428079254035374094),(1624,12953518113),(1625,1080990368768385136),(1626,927820696128970767),(1627,15503646895),(1628,355810211233259542),(1629,8929187986667874672779),(1630,130304208887976),(1631,8855306450726129352848),(1632,139100167717035),(1633,97318457401482),(1634,106115154485408),(1635,9076793497993939738774),(1637,138548666654744),(1639,138548129783824),(1642,1134992876326101017),(1644,114362900807833),(1646,132505916407961),(1650,106115154387104),(1653,139101174341792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e643c2c05b0b21 0x1e3e205860c8f17 0x10b42b2892b06f1 0xb8c174873f1322) (w 0x3041f18a170d9a 0x146c306814b053a 0x2ff400b868b190e 0xde6109867b0ad6)) (q (w 0x24d2370c12d0dc1 0x99445381a90882 0x1e460bc84bb14e6 0x30c2d981a50f15) (w 0xcc43c880ad018a 0x146c2f982730dc2 0x4b464386cb0afe 0x15ac5fe80170d16))) (q (q (w 0x1b8631582130cf6 0x16cc07381a50935 0x5e4539897d04f2 0x3041f189c50976) (w 0x321c28d82130cf6 0x2ab4332449b97fa 0x1b8409d83790936 0x1a2c645812d0afe)) (q (w 0x84c33d856b002e 0x41c1e843798c56 0x41e06083e30862 0xde408386e11915) (w 0x19ec5fe8c870a36 0x51408343798426 0x19ec5fe8c870a36 0xd2a083c3790426)))) (q (q (q (w 0x264433d437980d6 0x1d3a24dcc870426 0x4ac643857f1742 0x5c34582730c56) (w 0x84c33d856b17fa 0xd4416146e18d96 0x41c37085f28587 0x10d2083c49b0d8a)) (q (w 0x30c1c143519766 0x126e0628a0a8707 0x44219ac0670669 0x24064408f811e) (w 0xf400046e18006 0x6f40dd80870026 0x60338ac10236 0x422009c18905b5))) (q (q (w 0x41c084403d894a 0x6262588108810f 0x6ee141828110a9 0x422019c03310a9) (w 0xb1451041bd8b26 0x164c04342db8862 0x2da23a7c6cb0d8a 0x1e2e1b686d5072e)) (q (w 0x484506812105b6 0x174c094862a85b7 0x1b2a16dc5f305b6 0x196431547918b26) (w 0x225c21942db85b6 0x1e9e0de86ca8cb3 0x18323d4c49f0211 0x7ec58c85d3024a))))) (q (q (q (q (w 0x37c47481bb0242 0x18ac09082bf05b6 0x4943c747ad9962 0x10c415f81fb0ba6) (w 0x48465881bb0f5a 0x1c520fdc62b05b6 0x7ec345862b024e 0x174c096862a85b7)) (q (w 0xb6e0fd868b05b6 0xb6c2f9812b0c55 0xe420fdc1fb0d16 0xa865b480fb0542) (w 0xfd216dc9bb111d 0xd3c2164337866e 0xc7400085ae8e2b 0xccc26484c705f2))) (q (q (w 0xe4c1cb8715066a 0x15d40ee81fb00ce 0x1a4432385690af2 0xe842b142f98d62) (w 0xcd64448108863b 0x1a221c9c0b10b21 0x12dc34285af995a 0x15c458747158976)) (q (w 0x162a3c7c2670afe 0xb4c01487ad84a6 0x1a04427803b076a 0x3b407e890f0e66) (w 0x7e42e381290fd6 0x12dc0eb81d5034a 0x15fc0b1868d0f1e 0x2c43d186850dfa)))) (q (q (q (w 0xee30d87630bca 0xec07389050e8d 0x2c434287a312aa 0xee30d87630bca) (w 0xec3c7c3d90d19 0x265a01dc7630bca 0x24fc34447c18a76 0x1cc0aa47c98a02)) (q (w 0x87c31147d593e6 0x1f5e5ce83b48c47 0xed23f1c1290bc9 0x32dc57f43b587b2) (w 0x87c311825c8fcf 0x5b44f98c210e66 0x313a3f9c6fd0f46 0x1fde145815500ea))) (q (q (w 0x160c2bc825d043e 0x6940cf86fd02da 0x1c62405c7a3097a 0x1a340f983d90f92) (w 0xfe429c868510c2 0x2e404a825f0bca 0x943998a6701fa 0x1e8c0b6896b0d16)) (q (w 0x1a123e4c6830dfa 0x1f24539880b0872 0x1bf40b6896b0d16 0x11a23e4c7a3034a) (w 0x24c3fb480b8a72 0x160c2bc825f04c6 0x10e425e81a5033e 0x1e8c0b6896b0d16)))))) (q (q (q (q (q (w 0x29f448f47f78dfa 0x1e8c2c1857900ea 0x203c5a48732901f 0x1e8c0d2819f04b2) (w 0x654014480f8dfa 0x87c0aa8075145a 0x10e43fb880f04ba 0x12f43e4880b0d0a)) (q (w 0x25ac22086870d16 0x1e8c0d286fd02da 0x87c14586d0832b 0x17941ec87aa8f93) (w 0x1a0c37e857f017a 0x3f450747f7815a 0x203c3fb8732901f 0x1f9c3e4825d0d1a))) (q (q (w 0x25ac0d281950d02 0x65637e87a302da 0x2f42f2878f0f55 0x1a043f386830afe) (w 0x2b43d186fd0fe6 0x171c02f87148f1f 0x75c0e781f10f57 0x1e3c39980ff1976)) (q (w 0x5b44b5861b0c46 0x6543f986810d06 0x1a320f8c7a30dfa 0x7c4539868501b2) (w 0x1fcc34486810fce 0x1a2c343819515da 0x1bf43d1816d12d6 0x1bf407f8a1281b3)))) (q (q (q (w 0x4f439987a3032b 0x5b429d8263018a 0x36637e80d90f46 0x1de20cac0030329) (w 0x7c606c86fd01fe 0x25ac0bc8a07137d 0x4f406287328ef3 0x7b42d785c6827b)) (q (w 0x75c0e8805b00da 0x6a40aa868315ee 0x97429d8215043e 0x7c406c826311e2) (w 0x1bf43d18a730d0a 0x1ccc07e8a128b5f 0x1e8c0f885af02ee 0x7ac3d545af8dfa))) (q (q (w 0x6a43e48513039e 0x5dc00e86830c36 0x1bf4197880f0e66 0xed434645138f46) (w 0x144c12f8539173a 0x1ccc0bb80bd0bca 0x1de409e8683101e 0xcbc0f885af015a)) (q (w 0x36437e87a30afe 0x202c1878810827b 0x1d4012819f123e 0x160c2bc817713e6) (w 0x255409e87470d02 0x1de422086870d16 0x144e3ae87a30dfa 0x75c12d8955178d))))) (q (q (q (q (w 0x1e8c28981a500e6 0x4f43a386810dfa 0x87c0a8425b92aa 0x144e131826102ee) (w 0x87c0aa825713e5 0x5dc07e815084af 0x1a0412b825d052a 0x96c0f88513027a)) (q (w 0x20fa12bc6fd0f46 0xd2c39b888d070e 0x7240a8845105a6 0x10e412e816902ee) (w 0x95c0d086870352 0x7c428985350d16 0x1d1c12d8a730d0a 0x255406c813d0d02))) (q (q (w 0x2c3a06cc6fd0f46 0x1fac4d1819b1786 0x99c2bf857101fa 0x1a341ec88a70b12) (w 0xec0e187630bca 0x364128853b0d06 0x1bf429c86850f46 0x186c058857f0fae)) (q (w 0x1d8c2f2868d07b2 0x1bf429c853b0d06 0x1d8c2c48ae901b2 0x1f5a09ec7a301b2) (w 0xf6409e873300ea 0x1a0c34680b10076 0x15fc29c853b04a2 0x179437e87a30c36)))) (q (q (q (w 0x1e8a09ec0d90ec6 0x5dc0a88aeb162a 0x1bf43d1813d04ca 0x1e8c38a858a827b) (w 0x1d403686810b8e 0x9343d1803b00b6 0x87c0aa80d90492 0x4f41268b130dfa)) (q (w 0x7c63d186fd01b2 0x15142368b630d11 0x99c3d1857f0ae2 0x1a3a12bc68d01b2) (w 0x2c3457887170a02 0x1a345f3828908da 0x1a240f8868304ce 0x2c4c34280e7096e))) (q (q (w 0x1d8c10a824d0492 0x88434587a301b2 0x95a124c6fd027a 0x1a0c124820b07ae) (w 0x554589868503e2 0x1e8c09e821f049a 0x1e8c0ca80d90dfa 0x1bf406c87ad027b)) (q (w 0xeac5e0803a832b 0x1bf409e824f0ec6 0x1e8c0ca84bb01b2 0x31405387328077) (w 0x4f4125824f0f82 0x7c63d180d90dfa 0x1a0c370880f0075 0x4f40ca84bd03e2))))))) (q (q (q (q (q (q (w 0xee3d180d90ec6 0x171a06cc3eb1255 0x15c4451413d8c2e 0x2c0038bd2832b) (w 0x82e2b8861683e3 0x926211895f0751 0x46212bcb0b12b5 0xce41db425b8672)) (q (w 0x52c219445185a6 0xfa42118409060a 0x2a40f245138492 0x82403b8163000a) (w 0x2f642ca89a28153 0x3d404783f883cb 0x7cc03a81e502be 0x10241f485130152))) (q (q (w 0xbfc16686f70f7a 0x13542488045062e 0x108c18284b50612 0x12d45ed82490752) (w 0x92416682ff0752 0x9241888956811f 0x792047c423011e 0x21d40ae815b02be)) (q (w 0xd9420484d10e4e 0x108c04783a9096a 0xfac03e8c9e811f 0xb2c167848f16b2) (w 0x1f437b40a9982e 0xb441ba82ff01eb 0xea4054831d0972 0x10cc0a2842d0846)))) (q (q (q (w 0xc7421140a9811e 0x3d43de4209885a 0x27c10483eb05fe 0x10b421183a9096a) (w 0x2a40478433028a 0x23e1b3808e813f 0x27a054c7810d05 0x23e04784230812)) (q (w 0x27e0d380510749 0x237207ac39f06c5 0x8261b58425011e 0x926212842b1399) (w 0x82612483970411 0x13ec27c843f01f1 0x23c16780f481f3 0x45650c811481eb))) (q (q (w 0x223c124c4090f39 0x2602182c08f0846 0x108c1828309882e 0x1654342430581ea) (w 0x1f143bf43758d72 0xe962b28422873f 0x23c1ca80670efd 0x4842b8839e887f)) (q (w 0x223c05482090866 0x123c21f88e90bea 0x15c41988423074a 0x1794563839e887f) (w 0x15c4198843f0b2a 0x8242198121011e 0x123c44780a911d2 0xdd2104c423074a))))) (q (q (q (q (w 0x3e41bd8b8b173e 0x7cc0f2850d1072 0x2a410484b70f7a 0x1244247888f05a2) (w 0x3d41eb856b074a 0xc1404783950846 0x24a2054c4230812 0x2a41d440f58c92)) (q (w 0x106c09f84308153 0x826058820a83cb 0x2f3a105c05f0dd9 0xc7c46e43058e5e) (w 0xe7e24788dc86eb 0x171a1d2c40916bd 0x120a21fc5d50b2a 0xc142b8877f0242))) (q (q (w 0x13461d484230152 0x134426ac6ed07f5 0xc14214834f0ada 0x276c1d484230152) (w 0x276a182c4230152 0xc1402f843f06ee 0xea405484230efe 0x2a404783948153)) (q (w 0x2a602e811a811f 0x422182c7bb0211 0xc141984395811e 0x108e2a581088753) (w 0x2b82153c2a70075 0x42221fc4b703da 0x4ac4ac42a38546 0x144e625868089a3)))) (q (q (q (w 0x180a2a2c58f0211 0xa9c0844595824e 0x300c35645af811e 0x19262c9858d0d4e) (w 0x1b861b484b509b1 0x46a376c7050211 0x1faa37ec6210e16 0x1884091860501f6)) (q (w 0x48415e82810bd6 0x168410082be8e2b 0x302c0908a3b0e2a 0xcac4e187f48e2b) (w 0x484474898d0866 0x4b434187510202 0x1c542e581210c42 0x181409286208203))) (q (q (w 0x40638a85cb0202 0x4042f581290c41 0x3372080c7150b96 0x46a195cb7b1442) (w 0x1c56080860580b6 0x1c5e23a84b309b5 0x1ce2393c7591741 0xffc040423f847e)) (q (w 0x1ce65c583308e5f 0x1d760d081e915bd 0x1452010c02105e5 0x152408442f381da) (w 0x15162a485448eff 0x164c37647818d5a 0x1a942a4849f0d56 0x2c9a3c7c6ad0056)))))) (q (q (q (q (q (w 0x40424947a39716 0x285414944938c42 0x172c0ef811b01da 0x1a5403384930286) (w 0x404310858b0972 0x2e2c32d86a5093e 0x1bf23d5c7a30a62 0x1d5c149865b01da)) (q (w 0x8dc2d08c531476 0xafc15e83f70326 0x1e3c3d181010f56 0x2e8439c46fd8982) (w 0x1d6434187a30202 0x2e2408446fd8dfa 0x60c0e847398e0a 0x774268418383a6))) (q (q (w 0x1e3e0808ba083a7 0xaf23d1cc590211 0x196c38587ab8292 0x1eb439386828f5b) (w 0x2be2393c65b0202 0x196c338868303ba 0x1c9c45d87270f56 0x1294593867102d6)) (q (w 0x28544ad47278cb6 0x1c2c0ef82bb18c2 0x129459384c10b96 0x1c9c35186fd0cb6) (w 0x26c11347ad8f56 0x2c9c38287a28f93 0x196c3d6808f094a 0x1c9e39386a30dfa)))) (q (q (q (w 0x1cfc1acc3e906b1 0x1e3c32d47a396e6 0x28ea3c7c72704ce 0x95a3d6c5a70286) (w 0x1c2c45c47d7960a 0x3bc25287ad0b96 0x19c437e86a302d6 0x99c32d8b270e0a)) (q (w 0x3be3c786830e4e 0x3bc12b87c7013d 0x1f5c2d347e78e4e 0x1c9c07787e70502) (w 0x1bb2077c78f0d06 0x196c2528727964e 0x129607786ad0b1e 0x12922c7c2811611))) (q (q (w 0x3be07786ad177e 0x78c0f0814d0a81 0x224355846d056a 0x90412286a30202) (w 0x1d6435184a10212 0x1c1433886a90dfa 0x2263418b89011e 0x5363528c590f51)) (q (w 0x1c140478b8909be 0x5ec4f940898112 0x152c24f86ec83c3 0x164c35541e38d4a) (w 0x129615586208483 0x12940f1478f8ce2 0x1fb20f1c6710482 0xaf415f8757169a))))) (q (q (q (q (w 0xdc45f82d0894b 0x1f9e51b814911aa 0x22422a2c49f0a89 0x156c35584ff0b26) (w 0x17ac37e86a30982 0x1e3c0a385450d5a 0x1a940f186a90112 0x10ca2a2c6710e0a)) (q (w 0x287411b834f16a2 0x64c0ec86ad18a6 0xafc2528291051e 0x10f42a28b39057a) (w 0x1a940f186a90dfa 0x22604480ef0982 0x1c520f1c11b0c41 0x19c431082ab01da))) (q (q (w 0x7bc48a82ba894b 0x14342c9846d0e22 0x1c1459586ab09fe 0x68437e86a30982) (w 0x1c143c080ef051e 0x188415586a5093e 0x2b3c0e745458ce2 0x151414580970436)) (q (w 0x1294044816901de 0x906120814c8113 0x19c431082ab0112 0x20d42f540898e0a) (w 0x7bc15d82670b1e 0x83c38286710876 0x22414981a10522 0x150a044c62101de)))) (q (q (q (w 0x684077cb2b0466 0x1c140448240894b 0x102443740898f1e 0x127c08485490d5a) (w 0x53437e86a308da 0x1c14044808f1712 0x22604487590d56 0x53608080ed03c5)) (q (w 0x118a044c0890d49 0x78e0ea8105067e 0x1684577847502e2 0x23b42b04241896e) (w 0x19c4080881e867f 0x163e5b38ae68a8b 0x1aa43518afd0909 0x4222f5cc590d4a))) (q (q (w 0x2f0a37ecc590fba 0x8dc2b1873f08e6 0x12a434a87158482 0x163c24585eb0dfa) (w 0x17ae15d8adf033e 0x15143418c0303ee 0x1a9c35284b70e0a 0x12dc38a45458112)) (q (w 0x1a5237ec1f70576 0x172c08086fd0c2e 0x7dc15f86210292 0x1bf424286a28dfb) (w 0x163c0cf83390916 0x7dc2bb82bb15be 0x15b42b8808f0c92 0x316435284b70d52)))))))) (q (q (q (q (q (q (q (w 0x17aa242c0890d4e 0x1a9425b87051806 0x15140ec80890d4e 0xa1438a4577890a) (w 0xa1604486a7096e 0x86428880a10475 0x135c40c84910482 0x5ec22a872b020a)) (q (w 0xa42050c37d096e 0x1cac10c8105829a 0x68402d80750482 0xa140508ad503aa) (w 0x25941be8b89096e 0x15140ec80890d4e 0x82050c577090a 0x1c5c0ea846305fa))) (q (q (w 0x8625b847502e2 0x1a540a6c4a90211 0x316435287050142 0x2862bb8b89090a) (w 0x2e240508afd0211 0x316438284850aee 0x2a1434140a18d56 0x90625b8ade8477)) (q (w 0x7640fb881f0d05 0x22435386710202 0x1a9c25b8adf050b 0x24543bb42fd8112) (w 0x16c0158104890b 0x75422a8964820b 0x2ca43958219020a 0x41604486a7096e)))) (q (q (q (w 0x412195c13b0655 0x168425b87cf034a 0x68404486a7089e 0x12a42428738820b) (w 0x1f3c23581050d2a 0x1a9417e81a1050a 0x1c14355858d17be 0x1ab404486a7096e)) (q (w 0x1f3a082c0a1175e 0x163425b81a10fde 0x1f3a142c1f70d5a 0x12dc0c186f902c2) (w 0x197414242fd83ee 0x1a9c38281f705fa 0x2bf439c42858112 0xa1417ec6ad0b1a))) (q (q (w 0x1aac08280a1175e 0x1ab428086aa820b 0x110435480a1020a 0x41656485ca8143) (w 0x196c5d480a10e4d 0x422142cc590142 0x1c2c24944558956 0x2c9c5bb8b5d0f56)) (q (w 0x1ab460180a10cb6 0x23c04486a714b2 0x13458f4485850a 0x80c0d382bb0012) (w 0x300c24285a112b6 0xa140478a590d5a 0x28604486a70142 0x19c3858bbd0d29))))) (q (q (q (q (w 0x2c9c32d86210926 0x80c15d819b0506 0x2022142c0890d4e 0x12dc26d8b110852) (w 0x80c15d819b057e 0x1a9c05085a1050a 0x51c3e342858112 0x1a9c3c38a8f090b)) (q (w 0xfbc07c44938112 0x1434148856309af 0x28424982850436 0x86c26b843a850b) (w 0x1ef45af443b82c6 0x123c2ae849385a2 0x12dc2868aef0a16 0x23242868aef17de))) (q (q (w 0x22435384b70142 0x20341b7810489af 0xdbc26d41058202 0x2b2415a85cb03b2) (w 0x123c168847706df 0x142c3558759020a 0x22435386710202 0x1a0c5c4808f0142)) (q (w 0x151626b865b050a 0xb4423b810106dd 0x196c2b08563065a 0x162a1b7c563081a) (w 0x9ac1b745778ff6 0x2e2434184df0aee 0x1a9c0508285011e 0x16842a286710112)))) (q (q (q (w 0x86c2d4436f89ae 0xdbe26b80a106de 0x16a22a2c2850eb1 0x2e24382867110a6) (w 0x12cc351816b0a8a 0x19c426b865b06de 0xdbe14280890d4e 0x135e14883ef09f9)) (q (w 0x2c94351816b10a6 0x1d6408285890966 0x1594285865b0d56 0xdbc24889d5087e) (w 0x22435387050ce2 0x1a0c5c4808f0142 0x152422a4105850a 0xdbe593865b050b))) (q (q (w 0x296438282850d49 0x1f4a2a2c1050d5a 0x10fc0cd85779716 0x2c9c0fb8777096e) (w 0x28404486a71712 0x16862a2858f820a 0xcc425b843f0aed 0x1a9c08280a10b42)) (q (w 0xbf2050c58f0112 0x11d435581050eee 0x2840cd80890d4e 0x2964257810885fb) (w 0x1c142c781050d5a 0x11d435182fd0cb6 0x2efc05080890d4e 0x8ea050c1050d5a)))))) (q (q (q (q (q (w 0x7642d0833103ee 0x2964080858f0142 0x22435381050d5a 0x1a0c40f86aa8143) (w 0x1a9c338810103ee 0x29641b781d90112 0x1a9438281050d5a 0x19c415485448477)) (q (w 0x12dc609824085fb 0x1a9c08280a10483 0xbf432d823b0112 0x28614087768113) (w 0x19f42c684090cfd 0x1ef40fb85a8820b 0x21641d082d1136e 0x123c248808f0b12))) (q (q (w 0x4142b185930cf2 0x8ee33e858d0cfe 0x2e340fb88390b51 0x2fc415d42fd8922) (w 0x4142b1823b05fa 0x19e42c6867f091e 0x2bd4047867d0b26 0x41633e858d0cfe)) (q (w 0x8ee168889706c5 0xbf61c58389044d 0xafc15e819318a5 0x10fe447885886df) (w 0x118a2a2c1210235 0x15de2c485310882 0xe52238c58908e1 0xbfc190458f855e)))) (q (q (q (w 0x1cf22d0c3490696 0x23a2e5c5710162 0x1f1435345eb857a 0xfe416382908c93) (w 0x1d6a32dc4090ac6 0x3fc2da465d8a72 0x1a8e3da81088ce3 0x19c237ec1771425)) (q (w 0xa3c0bb86fd012e 0x1dac46b46718342 0x1bf40b686710352 0xd4c318467182ee) (w 0x75c0238cba86a7 0x22c413188f10a76 0x18c60d280090ce2 0x326437ec4230d79))) (q (q (w 0x22c4362849d0976 0x4b415a470b8ce2 0x76456785d10d12 0x1c2c0eb81d100d2) (w 0x85431482670012 0x694318884d04ca 0x2f34149470b8ce2 0x854385808f159e)) (q (w 0x24338884d04ca 0xa9a318c631034a 0x18c4385c571002e 0x97442682648c63) (w 0xc64583827c8e2b 0x3424a81ad0526 0x93413d8ae70eea 0x22c400b81850576))))) (q (q (q (q (w 0x85410f8acf0c62 0x1ed4211424d8ce2 0x9f664c86c50d7a 0x1c2c33888b114e6) (w 0x108a24ac24d011e 0x39c03a86bd053e 0x16d410a870b0d8a 0x9340478631043e)) (q (w 0x19c44588c95092a 0x108c24e86fc8847 0x19c445886c5192a 0x936126808f0e16) (w 0x32211c6710e2a 0x150a24ac27904fe 0x1ed431a86318aae 0x197412e84230342))) (q (q (w 0x19c4458870b049a 0x108e13d85ae849b 0x69458680470529 0xdec4c386a68c6b) (w 0x152c36284fd14de 0x12ec44f83270846 0x18a435e86c704a6 0x39a129c24d0496)) (q (w 0xa9c05682530efa 0x1a242f886290256 0x94e126824f04f6 0x2c0402d85870c91) (w 0x18d4129849d01ce 0x1a2431482a70256 0x92c127800d04f6 0x94e24a85f1049a)))) (q (q (q (w 0x2c2a193c12b0239 0x241c3f54423834a 0x1a9c31482a70256 0x1a242118b0b0b0e) (w 0x92c127825304ee 0x94e24a85f1049a 0x92c12981a1051d 0x11c00d4253849a)) (q (w 0x16ba00dc25503ae 0xa3c02381cf159e 0xa9c13e44238526 0x740e78acd011e) (w 0x1af42a5842314ce 0x325400d849d0976 0xa4c10a82550d8a 0x934311828f05b2))) (q (q (w 0x9560d287788037 0x16d42c380b90b85 0x6940e4801d14ce 0x1bdc5b840b9849a) (w 0x82428884090d36 0x4840c285d11656 0xaf45ea801703ea 0x2f401285f10b5e)) (q (w 0x1a9c3da80910b6a 0x14ec29c82590522 0x32540d286290342 0x94c12a86c50a96) (w 0x6c05c86bd049a 0x11843da85ae8413 0x87c10a81a9159e 0x6840ea820904be))))))) (q (q (q (q (q (q (w 0x1b142a58441192a 0x1af4126825304aa 0x16ba05cc01b0172 0x5dc3da85b506a6) (w 0x32540d280b902f2 0x94c12a86c50a96 0x2e600d86bd049a 0x299c14580c50da1)) (q (w 0x12f40e5825f043e 0x69412a80b90b12 0x6e129824d0036 0x2e606180c50b69) (w 0xa9c04787950211 0x2dcc1ac864c8397 0x7ec4bd420995e6 0x1b2a126c67b0c56))) (q (q (w 0x94e33d868b04de 0x104212cc3891041 0x13b4148425f946a 0x58424887b284fb) (w 0xb9e173846286a7 0x10462dd826d0ba9 0x24a446e8365174d 0x10242b2828f085a)) (q (w 0x118629281068847 0x2b405b871b0d51 0x16be05b83b6892b 0x522e1c58d0d95) (w 0xfc02c46238556 0x208a041c083010a 0xb142e9862b03f6 0x1a741bf888f05a2)))) (q (q (q (w 0x5c33d463581da 0xfea324c5710c46 0x128c32486350416 0xb14362834f0ba6) (w 0x223c1688b5f085a 0xdfc31584090d3a 0x102449585648417 0x5c28a867a8c6b)) (q (w 0x50407685930c1a 0x17cc4c283fb0d8a 0x22c16d86cb0612 0x1024315863507c6) (w 0x102410583f485b7 0xb6c46d463585b6 0x82c1fc46358c6a 0x82e20482db0c6a))) (q (q (w 0x2407e88ef13fd 0x7f4101885485b7 0xc601880ea8c6b 0x174a326c5371935) (w 0x125435b46718292 0x1bf605e88b6892b 0xdba264cbd10991 0x20d238ac2bd045e)) (q (w 0x120c3bd471784d2 0x1c9e0ee85750af2 0x2eca39cc5691851 0xab408e473d8daa) (w 0x1d6e0f688728eb3 0x1dae10a8aed15aa 0x87236ec6dd0211 0x151c2f9421d854e))))) (q (q (q (q (w 0x105c55747798bee 0x424152803a882f 0x68c3b342a5811e 0x1dee43382a48ecf) (w 0x18ca3c0c51d0211 0xbec00946338a3e 0x6343f587108027 0x47e311811e85f7)) (q (w 0xeb23c7c31714e9 0xc48147ab89be 0x1343cc89028f67 0xfc42b247bd897a) (w 0x945e5891f0886 0x694119815f0522 0x12f40eb81d518ba 0x1cc31b47cf97d2))) (q (q (w 0x7543e78bd48fdb 0x1d8c1ed47cf897a 0x2caa1edc1c10576 0x20cc56f8acf0466) (w 0x1d743ee83db051e 0x1fb21edc2a70056 0x12f44f981d71066 0xd242218b4a8fdb)) (q (w 0xc8c5d346d78dae 0xa4436b83f10aca 0x2cac0ea8bd50466 0x1ff21f8c4bd0eba) (w 0x19f42a184df0f96 0x99c3b185570bc6 0x13fc1f881c30576 0x162c1ed87ed1656)))) (q (q (q (w 0xac3ae87dd0ae2 0xab432984bd054e 0x54155866f0556 0xf6e2b882a7002e) (w 0xd361a6831f0695 0xfc6006859317b1 0x5242cf8cc51476 0x2f642c6863c8aaf)) (q (w 0x170e2e186cc8b3f 0x11ea31eca9900ed 0x1b5e1a5830118f2 0x10241a18a370f19) (w 0x11ec51b863c8ec7 0x18e418084530e7e 0x1c00586d70ec6 0x11045e184d90922))) (q (q (w 0x9dc25a83650b4a 0xadc4c2430184f6 0x2612180c3650602 0x163434f445386ca) (w 0x1a8431ec0170c73 0x1e94128897e8daf 0x7dc13b827b15ae 0x1c41a54251896e)) (q (w 0x70c3e7825c8ec7 0x6a45ec828f088e 0x12f43ae82bb03de 0x5c0c2801b0b26) (w 0x164c25e875d0592 0x6e00d8017077e 0x16942c58c0515cd 0x112c61f83f48593)))))) (q (q (q (q (q (w 0xb641498b070812 0xfc41648553051e 0x6142ab8cbf04f6 0x1c3c349444b802e) (w 0xefc2258c790576 0x61400d8557197e 0x1ddc61b801b802e 0xb2435043bf8036)) (q (w 0x12dc128863d0ec2 0x94613d82770036 0x6c60183010ec1 0xefc128827b04ee) (w 0x167c15b8c0684a3 0x1b5c00b827b04ee 0x94600d83bf04a2 0x1d82164ccc50b3d))) (q (q (w 0x1e1c1648cc508a6 0x6c00b82510e5a 0x2eb4660828e84a3 0x16945b18b251446) (w 0x6c12885350442 0x124426b856484a3 0x22c2164c2210a6a 0x31da180c027004a)) (q (w 0x8a430f43bf803e 0xb645f481528453 0x227c22d86608897 0x2fa413288130132) (w 0x116e1108535000a 0x8841328c830b49 0x159455245578a6a 0xb6465e88d107de)))) (q (q (q (w 0x8dc132818d1026 0x88429a826109ee 0x13dc07f815089ef 0x99440985a508b6) (w 0x99611085350aae 0x1a5227bc7030b8d 0x1d1c30f85e912ee 0x9441ed81b5097a)) (q (w 0x2f440980ed0b4a 0x9942be844b018a 0x8840b085a88aaf 0xa244eb85088c7b) (w 0x155c31e8289914e 0xb64225828d017a 0x8842d282650afa 0x2322132c2510a6a))) (q (q (w 0x2a9c14882150a2e 0x31a2284c8131846 0x103c4f145578af2 0xb405485d28c7b) (w 0x2f40fd857901d6 0x2e8413382730be6 0x21042a1402d83f6 0x162c016833100ea)) (q (w 0x3b42d98c45187e 0xe845278827107e 0x158c28883a70736 0x308c1d685790d8a) (w 0x1b2c19782511336 0x56a016c2cd0756 0x20fc0b681f3183a 0x12dc288839b10aa))))) (q (q (q (q (w 0x16cc03a884e874f 0x26dc168829101fa 0x198420683a68cc3 0xe9e5b183ad0c7a) (w 0x260446e839b0f39 0x174c4118c44881b 0x269c14881f901da 0xe8c39f855d136e)) (q (w 0xe9c14c840d0d2b 0x15e44c8853b0eca 0x12dc6118b6303f6 0x308c2bc8694874f) (w 0x14545d84695896e 0x311430680310daf 0x13407680fb0b66 0x23b411c829105a2))) (q (q (w 0xf241dd838b046e 0x103452582c70736 0xa6434a898111ba 0x19ec6118b6303f6) (w 0x279c4764031874e 0x12dc28b88190cc2 0x210423881f08473 0x20fc3c985b300ea)) (q (w 0x260411c85110736 0x8e21d3c4b716c6 0xc41d383a3081e 0x308c2b18c2316c6) (w 0x3112018cc230812 0xa6436880ed0a7e 0x8e600280030af2 0x1cd40758c3b0ac5)))) (q (q (q (w 0x67423b82d10e7e 0x9fc01780bd04ba 0x15cc2b4885a805f 0xbc5d882731786) (w 0x27c4f782390c7a 0x14ec1a9899b04be 0x15a42c58991002e 0x15e401883311846)) (q (w 0x5cc04f89ee833b 0x26440ce853b06a6 0x6760188c230b16 0x27bc1848173005d) (w 0x97c1ec809f0be6 0x264429d87fd06a6 0xc4611819d0b16 0x107a017c6cb047a))) (q (q (w 0x10b402e8299069e 0x1e8c47485d312be 0x10242bc80310662 0x1f6c0ad419d9846) (w 0xa6445483ad01da 0x31140ce8bb10aae 0x2f5c2bc80310662 0x27c18489ef1322)) (q (w 0x264429d87fd06a6 0x8f40fd802f0b16 0x89a017c0311846 0xfe447782911072) (w 0x3fc60181a6813f 0x5944ad4239813e 0x16a4119895a84bf 0x2c421a9c25f0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x8e41a943a79812 0xbc0188c230812 0x15e42ac867a805f 0x1f143fe423983f6) (w 0x19c2c58239047a 0xc40fd85790662 0x1ff41c9899a86a7 0x162c11c823d002e)) (q (w 0x19ea11cc1fb0ad2 0x266c42a87b909a2 0x81c0ff82051986 0x8e402e85d315c6) (w 0xcc42b483530532 0xc401781d90af2 0x1743d185d283ff 0xc42bc83311846))) (q (q (w 0x1fa2102c1ff0be6 0x15d42c5824d10be 0xbc0ec85790662 0xbe33d82050062) (w 0x2f5c20489810339 0x8f44c8858b0ffa 0x308c0ff85f3005e 0x223c5af402f8c56)) (q (w 0x7fe07f85b2833b 0x1cfc4c08beb066d 0xb3412442058aea 0x308c10282398596) (w 0xc41988c4500ce 0xa6462c82d70af2 0xbc2598bd7096a 0x12d411c8c228063)))) (q (q (q (w 0x132c2164205805e 0x81439f840d0abe 0xbc25a8c230062 0x26043f288dc8063) (w 0x10240ce42058e7e 0x81416582cd033b 0x308c0178031096a 0xc620483f8805f)) (q (w 0x158c2b28a5718f5 0x97c24c42058596 0x10241024239974e 0x8f4611802f000a) (w 0x7641a784c8840b 0x12f40ea834b1016 0x15d42b4817700ea 0xe4e2048c2286a7))) (q (q (w 0x46408d80b500c5 0x1a44323857902b2 0x1b2c01786c50d62 0x18c1a9833080c7) (w 0xfe4170860d01da 0x266c1c9879d0542 0x15a462c8391002e 0xbc36284410af2)) (q (w 0xb34165800503f6 0xee2031c2050cf6 0x19ec031853b111e 0x18e31582cb040a) (w 0x14527884b0acd 0x2d661180630e7e 0x56607685c11889 0x7ec0178239016a))))) (q (q (q (q (w 0x1b4205acc590cf6 0x7ec05a89e302b2 0x18c39f80050006 0x2d662c867b1846) (w 0x1cfc01782390ac9 0xf120accc2300c6 0xa642e9835d05d6 0xb3c02d806700ba)) (q (w 0xa862b28c22840b 0x7ec0ac82050235 0x31142bc8331016a 0xc8c150415981da) (w 0x293c1fd837f05a2 0x308c031873f02b2 0x2f444364159816a 0x1b2c13587e10ac6))) (q (q (w 0xbc36285730ad2 0x19ec61180630e7e 0xa864cd8159016a 0xd4e39f85170ac5) (w 0x1d41758311123d 0xe4410582a08723 0x2d60ac80b51846 0xbc05a82391695)) (q (w 0x29e205acc2300c6 0x31620acc53b018a 0xb44016c159005a 0xa86611873f005e) (w 0x1cfc150839113c5 0xa8605a8c2300c6 0x2b0c10a82cf06a5 0xd4e05a8c2300c6)))) (q (q (q (w 0xd4c1d6c4e30ac9 0xd4e61180630e7e 0xb4446e837f035d 0x308c031873f000a) (w 0x138a0d7c3530542 0x6c2b2832f0416 0x308c031873f005e 0x3224131401b816a)) (q (w 0x12fc431817d05de 0x82e29d80c50b16 0xeb2131c0670e4d 0x1cfc01784410416) (w 0x6bc05a8c2300c6 0x81458387268417 0x1d0c1888827188a 0xbc362820b13c6))) (q (q (w 0x308c031873f03f6 0x266c2bc81af0662 0xbe4622401b8036 0xcc4362829911ba) (w 0x266c1688579035e 0x18c39f801b002e 0x15a405a8c23005e 0x2d400d82d1005a)) (q (w 0xbc61180630e7e 0xb63b685b28037 0x1442b182c70529 0x3fc20483f907f6) (w 0x2d607f850880c7 0x7fa0d7c01b005a 0x6bc12941ff81fa 0x7ec01786c5055e)))))) (q (q (q (q (q (w 0x8643eb82ba835f 0x16cc01681a71986 0x1a2c1488293036a 0x6c0ff8c23035e) (w 0x14420483fa805b 0x7fc6118293005a 0x1294148402d8036 0x7fc01683310526)) (q (w 0xbc61185790036 0xb61bf819c8037 0x3b42bc88a91761 0x65a017cc59188a) (w 0x5dc561802f04f2 0x3f431f81650b52 0x6c2a5829101fe 0x5cc13f825c832f))) (q (q (w 0x32f457341af817a 0x18fc14781af03ff 0x6be14880ff01fa 0x7fe61181ff051d) (w 0x5cc2d48587005d 0x18fc14781ff02c2 0x6bc14880ff01fa 0x308c00d854b032e)) (q (w 0x314017850882e7 0x2f9c4948ca0832f 0x14240178b070a76 0x5cc10a8c2315ce) (w 0x103c663402f832e 0x2f5c0f3874a832f 0x23744af8c790d7a 0xb1c41786c10b9e)))) (q (q (q (w 0x23243d184e30916 0x152c61184090aca 0xbc0b982150036 0x65c5f38562835f) (w 0x2f428481af0a76 0x5cc10a8c23005e 0xbc05a863e805f 0x6c2a58173043e)) (q (w 0x2d62b48016805f 0x1c740b9c0fb0c11 0x48462281270812 0x308c05a899b005e) (w 0x1bd2017c01b0a96 0x10c44c283a10116 0x19dc1f186d68117 0x3ec30480ed005e))) (q (q (w 0x2d6622801b0a96 0x65e1b6836712f1 0x6be1e782eb11b9 0x6bc1bf8b5f0471) (w 0x10b40cb814b017e 0xabc01780b51256 0x3f407f863f01f6 0x152c2b1808b0aca)) (q (w 0x3162045cc230036 0xbc33b808b0b82 0x3ec304812701da 0x22e622801b0a96) (w 0x1f7a05ac4b517b5 0x2dc2f7808905ca 0x46433b80ad015e 0x22c207873f07de))))) (q (q (q (q (w 0x3114304863f024e 0x3b407e80fb01fe 0x6c2a58c230af2 0xe4c04f408b805e) (w 0x22e0178c230116 0x27e14887c907f1 0x145c417839b0845 0x158c4ad809f0516)) (q (w 0x173c4118298813f 0x311431f84e30722 0x3fc11c81f50242 0xaec15e80ed01fa) (w 0x8dc14885a90eee 0x158c04f81650466 0xbc61185790aca 0x6c2a5808b0d0e))) (q (q (w 0x169200dcc230812 0x14d413b82790512 0x6c16c857d02c6 0x14d412a8260805f) (w 0x27e4bb86268117 0xb642d4802f0115 0x1a92017c1650036 0x1a1c2c385ef013e)) (q (w 0x1c3413d816d04fe 0xbc2bc81a10116 0x204c07682d90afa 0x25dc343408b8036) (w 0x5c2f780ed0af2 0x189c06280bd0d4a 0x15f440985690896 0x19c2a2409f8036)))) (q (q (q (w 0x2fe2bc825106de 0x1af403386e10d31 0x15d42bc81b9037e 0x5ca0cbc7390b9e) (w 0x1a1c1338197024e 0x67c40980ed017e 0x22c40b4857d1986 0x16a416c81ad013e)) (q (w 0xbc2bc808b0662 0x982017c6270036 0x15f4017828d0896 0x112a017c01b0a6a) (w 0x14d4130808b8afa 0x6a04fc01b051a 0x335445440bf85b2 0x317c35685f701f6))) (q (q (w 0x31401785490af2 0x1262017c0ed017a 0x1e5c2b384cf16de 0x69c21e843b1412) (w 0x58c0b2850d1356 0xefc18080030a6a 0x71407341738036 0xca41f5842c832f)) (q (w 0xfbc2b284990596 0x75446887d1096e 0x14d40d381971412 0xefc001809f049e) (w 0xbc0b980bd0036 0x229a017c0bf018a 0x27c2b4802f002e 0x22c00d8813017a))))))) (q (q (q (q (q (q (w 0x10f45f0402f8036 0x3fc07e815102fa 0x6c01788131162 0x2fe5d086288117) (w 0xfbc16c8cbd0ac9 0x3f462388d11242 0x634409853501fe 0x27c00d802f1162)) (q (w 0x15cc1d9402f8116 0x27e1bc878c8117 0x26120a8c37b11b9 0x4942e341738242) (w 0x5f609986010c36 0x23242b2850b1401 0x48400d8409117e 0x264c097417382e6))) (q (q (w 0x6ac07d82810b52 0xafc148828f06de 0x18ba0cbc121057a 0x4dc2eb41af824e) (w 0x317c095812d0bee 0x5cc34781af0c22 0x3ec5c741af832e 0x317a0dfc1210373)) (q (w 0x1a1c0df8609024e 0x65c0b981af0a92 0x18fc2a4873082e7 0x6be3ee82a6832f) (w 0xcbc0d841c59676 0x7fe48483308363 0x11e2102c0bd1821 0x14ec24d420b8a6e)))) (q (q (q (w 0x93e2598ca68467 0x28aa129c27911a5 0x1434b4255897a 0xa2629d83b884c3) (w 0xe0a14cc4b51785 0x12e459442a18a76 0xbe619684e285cb 0x4c2180c7930a0d)) (q (w 0x24407417582ea 0x8260a282088653 0x462196c90507b5 0x12dc37c43538556) (w 0xe0e0cd866286f3 0x2d721c8c2ad0e05 0x165c0e9439382ca 0x87637d821c83a7))) (q (q (w 0x27a1d0c0470f79 0x12d41ad409f8006 0xaae1558ac086b7 0x2010c1f30041) (w 0x1cfc37840018962 0xabc04782b2875b 0x59e29981668773 0x1d221ddc5930c65)) (q (w 0x4b42aa43c58a6e 0xe8600183a0881b 0x1f5a000c2ad0001 0xf8c32742ad82ca) (w 0x10ee177843c8847 0x14cc1c48a6f07aa 0x170408c8089015a 0x5cc017801b0af2))))) (q (q (q (q (w 0x3b401786770897 0x11c607f80fd032e 0x11c42a4844b0cfd 0x3f40cb80ed005e) (w 0xa04003447181fe 0x30bc33b42818506 0x11c623882908507 0x11de27e827d09f5)) (q (w 0x11e625e80751459 0x126e2b98569102d 0x129636085490d9d 0x3172238c47118bd) (w 0xdbc2d4850d03ee 0x6c14782bf0356 0xfbc5a244bf88e2 0x1326148856316a2))) (q (q (w 0xaec5c584850b51 0x6c21e84bf005e 0x330c4eb8926890b 0xa4402684850356) (w 0x6c264850d051e 0x32c01441ab88e2 0xb2c140819905e2 0x7340b784990576)) (q (w 0x16a425b84bd159a 0x162c0d68cbd09ce 0x135c04c856502a6 0xa44026802f0356) (w 0xeac264850d051e 0xfd20b7c01b08e2 0xb2c1f541ab935a 0x2c441e58499085a)))) (q (q (q (w 0xaec2d3819b0356 0x6b465e85a903de 0x142c286828f0aca 0x13240b784eb0b12) (w 0x102400d84710756 0x170433e416f88e2 0xa060a382868357 0x22e47b80b70115)) (q (w 0xa42242c1731181 0x11c42b184bf87de 0x12ec33386b88997 0x138e05b837b0b16) (w 0x13ac27187750d3d 0x17d43d185d489c7 0x1b1c39381d300ba 0xcc4275858b096a))) (q (q (w 0x19f40b7868d09c6 0x15cc0b9862d005e 0x11c400d84cb0af2 0xcc4613867c83a7) (w 0x74c34f44e78af2 0x19f426584e309ce 0xbc00d85730c5a 0x98c33741d382e6)) (q (w 0x19aa265ca710cf2 0x132e26584e394e2 0xbc33e84850c59 0x121623881d30e7e) (w 0x11c4273c40911b9 0xcbc24282cb03a6 0x13f4502843c890b 0x74c242869f0036)))))) (q (q (q (q (q (w 0x1214496827c890b 0x74c316867d01f2 0xeac0b9802f0036 0x9f6207818a83a7) (w 0xb2c273448585a2 0x11c4285832f090a 0x121600d83ab01f2 0x1212273c8250c31)) (q (w 0x3b414844bf897e 0x141e0b985c109d7 0x2dcc18f890b0add 0xec41eb8303085a) (w 0x2e2c26583308a13 0xcbc265c57912e6 0x1e8c20685c48a7f 0x19ac29f8303075e))) (q (q (w 0xb4428482d70cea 0xbc2b985790a0e 0xdec0b7847102e6 0x12fc00d8485070a) (w 0xb5c2658674875f 0x5cc00d85730762 0xbc242837b065e 0x1b8c33c44cb82de)) (q (w 0xc0c3d18b5f0b8a 0x15a433584cb07ae 0x11c40b9802f0af2 0x6c242838502de) (w 0x15cc1db44cb897e 0x132c05b848506f6 0x2e2c15583308a0f 0x2bfc20685cc8557)))) (q (q (q (w 0xeac21683730556 0x141c16b83d7016e 0x5bc0b9801b0af2 0x29c426583af097e) (w 0xaae242837b0996 0x2aec10e84810665 0x2e2c2df833106aa 0x15d42bc86290f46)) (q (w 0x2604474421d865e 0x119c10e833396be 0x15cc1d980b30762 0x2ce1c2837b065e) (w 0x1e8c31486e30b7d 0xf5c1ec85db16be 0x186430d86270166 0xbc2bc85690556))) (q (q (w 0x74c0b7847102e6 0x12fc00d8485070a 0x208c07684d48167 0xd5402f85750af2) (w 0x8741998678843b 0x1e8c1358115186a 0x12141c2847102e6 0x139c08a84bf0036)) (q (w 0xbc0b781d30166 0x2dc3d1813c843b 0x454273821d0cd6 0x5cc01785790166) (w 0x2ce0e9816f08e2 0x23da09ec33d0859 0x5bc017866b02e6 0x11c42a68718843b))))) (q (q (q (q (w 0x87610e82ab82de 0x8740b7802f09c5 0x8741eb813c843b 0x11c400d86810556) (w 0x2d8210ec0b302de 0x4f423842ab83ce 0x1a6a199c01b07ae 0xdc45785c90556)) (q (w 0x17a4625842d0f46 0x15e41eb83d90666 0x11c40b9802f0036 0x87610e80b303a6) (w 0x5cc017808b0cdd 0x3e2045c21d0166 0x11c400d850b070a 0x23a412d40f98756))) (q (q (w 0xfd41fc831101da 0xd1c076860484b7 0x15c47483110e86 0xdec1d883b305a6) (w 0xeac2b9857904b6 0x874045813d0796 0x11c40b9802f0036 0x15e238840901f2)) (q (w 0x52c17f8b530ded 0x22e59088e905a2 0x12f425a80bf0661 0x2af44c28a050116) (w 0x2704204813d0796 0x15c30d84e70c3e 0x6c2bc80b301f2 0xeac2388173005e)))) (q (q (q (w 0x220a02bc1d302de 0x14cc2b985690712 0x6c01780570112 0xc5404881568117) (w 0xb8c06a8a4f104e 0x193c3a283d1087a 0x11c40b3838914de 0xbc02b80890a66)) (q (w 0x22c1eb80b38036 0x1dbc4d881568117 0xf94372873f09d2 0xe2453780b3087a) (w 0x2242998471022a 0xabc00d802f00ae 0x12f458b408b8116 0x28e409c836e817f))) (q (q (w 0x59e3e3876881f3 0x16a41b783d501b6 0x162c589828f08b2 0x1434537843d0166) (w 0x224299838909f2 0x11c400d802f00ae 0x3f422587328167 0x19ac148861b01fe)) (q (w 0x22e045802f0166 0x18b434f82630d8d 0x2e2c4b289730662 0x29bc21e80b30d1a) (w 0x22429981730af2 0x22c00d802f00ae 0xc64f8a5e805f 0x5fc4a98a9905d2)))))))) (q (q (q (q (q (q (w 0xbe275802e8117 0xb22059c1410861 0x2f6206dcc03087a 0x7f42cf416f9446) (w 0x61415e82bf04ee 0x16245da884c82e7 0x6cc07f805483a7 0x16340ca40558526)) (q (w 0xa243b3815c832b 0x51c0a48427032a 0x2d940b9859f0242 0xb440c28251065e) (w 0x102400b8407080a 0x9441978a2305b6 0xa244a286aa8367 0x15423581a302a6))) (q (q (w 0x15b42b5825109ba 0x101c20282d10816 0x7f42138149176e 0x5c0c28b6502e6) (w 0x172c35540558812 0xa3c1f7824b07a2 0x74c02a81ad0526 0x7f42fa80490baa)) (q (w 0x51c0a48427151e 0x10e45b281730b3e 0xb6c28c88f90d96 0x1b04128832f1446) (w 0xb44374843d0d72 0x6140d98407080a 0x1dda02ac0170812 0x1f4c0d68ad51606)))) (q (q (q (w 0x225c1d386e9134e 0x12dc0fb8407080a 0x5c204818500aa 0x51c0a4819480ab) (w 0x2d8c0b741738242 0x5242ea85cb15b2 0x9440a385f50092 0x30e20b7c017030a)) (q (w 0x65613d84e905aa 0x65423d83d302dd 0x2b64216888f07c2 0x17542e586ab04c2) (w 0x51c2fa80490292 0x5c0c2899100aa 0x195a0b7c251065e 0x5bc45783710856))) (q (q (w 0x26442e586ab15b2 0x17d40c28251065e 0x175400b8049028e 0xcbc11d416f8292) (w 0xb3c45f843104a2 0x5c0c2816f139a 0x26440c2416f80aa 0x1b9c0b941a3802e)) (q (w 0xcbc5af8431059a 0x172c2fb41b384a2 0x26bc4e686ad07ce 0x74c1bb85d683a7) (w 0xf4c2cf41d38866 0x2d8c0ca847b1446 0x14ec130888f07c2 0x1240e981730856))))) (q (q (q (q (w 0x5bc2c681a30366 0x5c128832f030a 0x1434388416f80aa 0x6a4016884b051e) (w 0x36c5b2848f073e 0x158c128832f1322 0x196c07e80550aca 0xb1c46e40db82de)) (q (w 0xfc465e8417051e 0x158c00b8251065e 0x36c0b780550aca 0x26b42c389ce82e7) (w 0x111c28887b90a1a 0x9441978cbf042a 0x1a4a0cac5650ac6 0x9ec0ad82bb051a))) (q (q (w 0x3f406d819502e6 0x1540b7865b01fe 0x17542c985d081b7 0x36e0a480da82e7) (w 0x26144e6836b06c5 0x65467283f0832b 0xcbc3a08431198a 0x1540b7801704a2)) (q (w 0x16342ea401781b6 0x1bfc08440558bae 0x183c2c9860a81b7 0x1860308cac82df) (w 0x656312852b0c41 0x68e06280c302b9 0xaa0d9c4bd15a5 0x74e15380170ac6)))) (q (q (q (w 0x173210ec83910e5 0x89427e423b8626 0x32e2125c533071a 0x139c3164251815e) (w 0x98641a85f084b7 0x98e15380170055 0x186c31481e70b7d 0x9ee0f9875a84ef)) (q (w 0xa2621e84f30199 0x4220ebc7d503ad 0xce465c428d9366 0x176c139862c8557) (w 0xb561338b7d0593 0xb7440c81811139 0xeec3164181896a 0xa4a171c6250c52))) (q (q (w 0xd6444b4313839a 0x6e4098431596e6 0xd8e00b88ac8667 0x4221cfc0150211) (w 0xd6419043a78036 0x34e0698af316e6 0x1e02190c3590cb1 0xddc3d743af8036)) (q (w 0x22fc42243b186da 0xec20f2c41b03ca 0x25c45c9888f06ce 0x9b448d85da8763) (w 0x18b430c826704b6 0xece2368a8c84b7 0x29021ddc92b0931 0x1e1c0b943d38812)))))) (q (q (q (q (w 0x49430443d99476 0xd404143e58b9e 0xed431040358402 0x1712041c3390bb6) (w 0x36a100c66b025a 0xa9c0ae8c7902b2 0x5c047806311ba 0xb1c419801b082e)) (q (w 0x145c2b281ad051e 0x1ed20acc1650ac6 0x12440ac829f18f2 0xd545c241598aca) (w 0x5662048158858f 0x5660ac855305b1 0xf121daca1d0c21 0x1bcc39d834b0096))) (q (q (w 0x8a434043f58a6e 0x321c58d86fe8453 0x15240a6440d8a36 0x6c10d802e829b) (w 0x88c048865c888f 0x88e20e88088123 0x10761c48533133d 0x1862225c40b0261)) (q (w 0xcac3f142018402 0xcac2dd44598b8e 0x116622c812b025a 0x1a0c00b85210d19) (w 0x127c3434467802e 0x12e429c89f688e3 0x110400d828d08f7 0xf6c399846704ca)))) (q (q (w 0xa3600b808f065e 0x1fac07d81330569 0x5c047826701ce 0x2f2a073c1d503b2) (w 0x854106825d06ca 0x27cc0d0801702c6 0x5dc25e807503aa 0x7c40f986a28267)) (q (w 0x5c04783db0266 0x1d40ea89f30342 0x110423d801b097a 0x39c0bb832f04ca) (w 0x12f403a817707b6 0xe7865e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1012658830855564870146263875615),(3,98967590600839),(5,98967590600843),(6,1080962878159519856),(7,657604719695413264),(9,297137347494756763937762803746),(10,516126),(11,1581239),(13,1982587),(16,72846304045474638944657577),(21,16912924735),(22,1139543211306016972),(23,1458299),(24,16980263066),(25,40212879281571180919325734689263722610),(26,4300385880692834866341770484220049),(27,133605428469966),(28,60453412252694212653424774),(29,12885426239),(30,4722915986902954262575),(32,66498447125093785481150608),(33,497712046973484638866670493838),(34,111611974123661),(36,16912490526),(42,138548129832976),(43,11946385495),(48,4169428079254035619857),(49,2072715),(50,132505916383377),(61,609139043659274607855133606022),(64,4612194984015327404061),(65,64684246648839162856783902),(67,8928800659505587011646),(68,14362787926),(69,4990062091780815744758509366329518),(71,1572993),(72,8966158051953823932563),(76,1108019114163789971),(78,8966158070098450620623),(79,8781587041620982087819),(80,1085473625216508057),(82,118761417474251),(83,11946811531),(84,2287607951916737445905),(85,55011733179160525745291296),(89,120960776151197),(90,1085484072322023622),(92,8855405529915917942896),(95,133605092876463),(101,117659959230615),(102,1040450275608510671),(105,932341340871794833),(106,8966158070098450612428),(107,69520872399639042279432326),(108,8744720577820576252056),(109,8486466114603583389758),(110,9076770979996205981897),(112,118211661668559),(113,12215124031),(115,62568663461597146174636097),(119,1139543762739290284),(120,14765605021),(121,15436726383),(122,8744679993739030749206),(124,106114348982425),(128,14362001441),(129,4612231017210057261081),(130,135801900900406),(131,16241320050),(132,576527830432464958),(134,810742502202146832),(138,105565331324985),(139,144132232251097102),(140,279240771163602966),(141,279240771163602958),(142,279240771163570190),(143,247715023680618510),(151,85772108693537),(152,105563586494497),(155,10537345169),(158,1139544311153230031),(166,4722929497701433860158),(167,876498424405501562999670620210),(168,120960105152595),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,16980041901),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,869294795587428504),(183,131951865372700),(185,131951060066320),(186,6641625096038930120737),(190,105563586428961),(191,69823804979453883109982342),(192,8892299034010014261387),(193,71939572589096243238879400),(194,16913399937),(196,4722915986900672561199),(197,139102986584269),(202,126458199466014),(203,1134987379708313723),(206,1139543211306025164),(209,968374536809668746),(211,95669055742090),(212,100617327837352),(213,6715155322616464793626),(215,1974335),(216,16107036751),(217,932341891634380939),(220,1310877),(221,8929093428119875035250),(222,4501550554418812665918),(223,1286177),(226,12214730815),(227,684613670927802423),(229,1080969471873433630),(233,16376365119),(235,71938724025357503626002578),(240,1040445325121503367),(241,4888650044064973364520012540666022),(242,9335155995366663626897),(248,8781460923237484789902),(253,16241279009),(255,12215238702),(256,864791193677381665),(258,824242854582894622),(260,13892788369),(261,1040455773166362759),(264,2287643980163866378265),(265,16241319991),(267,9076626847213997572243),(270,1139531664017686696),(273,139104530112669),(275,1089971177462849682),(276,927847086555775009),(277,9298023790048297885727),(281,972895730905047175),(284,1090003067125465270),(285,1035927979517992976),(287,4390617853758443618327),(288,1135039612819210415),(292,9335142490068829716684),(293,133605831139475),(294,1089971173032910862),(295,1135039612752240809),(296,2914833287466285522969),(297,1107986125795041427),(298,932356186829086859),(299,133053323591850),(300,1035946125956661367),(301,12214280222),(303,133053122191530),(304,594257162392063923203955114015),(305,2064447),(306,16308953166),(311,4464621008333423632416),(312,8929043885775664824492),(314,1112472676616028184),(315,1080969473349263390),(317,1085466478256726191),(318,16980263117),(320,7121276478450589565089),(321,138550679920694),(322,4722929497701433720879),(324,8966140055699941089459),(326,7896138809285666750528),(331,123617277192009961460531234),(332,132506722099376),(335,16107815023),(336,972895731307700371),(337,4722915986902752960567),(338,864758206584176687),(339,1572927),(341,64684246648816068347559967),(342,1139543759048327341),(348,869295894763405457),(353,807171061531995197648639942662),(354,118760746262673),(355,4722875449006467973137),(356,83567246254110),(362,7932924208287813410846),(364,16308953258),(365,1687699),(369,1080990362593902622),(370,1040445325188653191),(371,71939646596776409353732231),(377,698088180892803097),(378,16980123805),(380,133056813514957),(381,833260500540514458),(382,968389930576674995),(384,14765670539),(385,819738701038542902),(386,8486078801736825815087),(388,16980517069),(390,1080990366620901488),(393,131403384832143),(394,1253521),(397,8929260077251355394223),(398,139102986641621),(400,114359947960465),(402,1044962122311327951),(403,2398355969803246813198),(404,13825663123),(405,16174522521),(406,463919145969770518),(408,11677450286),(409,105563854929953),(410,73148498165486801895964734),(411,66498668206754957038444558),(412,117659959230487),(413,4722915982504236662839),(414,139104530079951),(415,139104060088490),(416,139104530170037),(418,118761215697041),(422,1071970524526592142),(424,8892402621749313011872),(425,247715573772009494),(427,133605428486346),(428,13490135185),(429,9335137995264959815880),(430,116562259992721),(432,1135039611141693582),(433,106114952986776),(438,14228791441),(439,106114953076896),(442,990907380769865931),(444,72846377850447738093035690),(446,113811266068619),(449,9298244502169805332649),(456,211686776753012753),(457,12416622766),(458,864758206584176702),(463,576527830432464926),(464,7896138809287613046923),(466,139104395919572),(467,1089941486487584830),(468,8486285970618488635454),(470,76472306623916657294827534),(471,8928800658955898306622),(472,118208238690449),(473,36574175471421786570547247),(474,76168082528838222520647708),(475,531472590289027094),(476,292768064666468384),(477,131957301903532),(479,133602944868487),(481,74356907868128917591359634),(482,8523368657784717525126),(485,14228791503),(486,16107184158),(489,16979992749),(492,869289846576783376),(493,639039),(498,702640713820807199),(504,1080962878159519873),(505,623994322433377999307495825440),(506,71939609635728220680216774),(507,139104597442737),(512,139103053750487),(513,96217402073222),(518,8486430097902870249591),(520,684626312023171088),(522,118757994504337),(523,16980222125),(526,133605092352135),(527,463918595744325646),(528,4888650045273050160951217225130016),(529,133605092434055),(535,1134992872366907422),(539,8486322008206566809616),(541,124808999788679),(542,1884387),(543,1085488470905446604),(544,1982691),(545,15906513073),(546,74356907868128917591580824),(547,1482875),(549,121508921016353),(550,15435948062),(551,1135039612752101545),(552,64684873973262700233023570),(553,139104395845792),(554,4722915986902551609391),(555,128106460790951),(556,8892195420977785741343),(557,133606703292563),(560,16241320039),(562,1040450275608043655),(567,1094501717473943687),(568,105560700477504),(571,1094498968359288986),(572,932341891634372743),(573,1040455772629557383),(577,698092029250625550),(579,106114684625049),(585,8892402621199825862832),(586,599225546164677893480784322583),(587,1107986675684991111),(589,4538444041465041969177),(594,16912441464),(609,96218744242310),(612,139104597467314),(616,4722659247085215539225),(619,1108019114164330674),(624,14094540954),(626,8855473083357954695207),(629,1458203),(632,1654931),(635,475412498776554642663943692310),(641,133605092581515),(642,12215099455),(649,927847088569040953),(650,247715023881977881),(673,1139543762739298476),(679,131957033410728),(680,121506235645976),(685,9335151511560460353688),(699,1112516666813104294),(701,119309226336310),(702,16308953227),(704,16241836151),(706,13825409135),(711,549504033107746878),(712,292751570045681678),(714,7600761162795520892959),(716,648576623611994127),(717,563016481593212990),(718,4612235524110300332094),(719,1135006073687965825),(720,8781645593914367402126),(721,80273610948638),(722,16309403831),(723,106115288629401),(724,11946803372),(725,1035908187906162790),(726,9298267032263778271442),(727,4353823459647710224415),(729,1089951383434608754),(730,1080944184179867760),(732,1103480874954039442),(734,576523981403512894),(736,391843406298734618),(737,138554706501746),(751,684627416971264024),(757,12349341825),(764,4722884457307113709630),(765,702641815480746012),(766,4722884455656503885871),(777,292759816382890001),(778,80273610948728),(779,2914864804417272725521),(782,134156727894231),(785,516151),(792,1139543762739339436),(794,8929309605300572397682),(795,819735405792378934),(796,113258355728462),(797,4722915986902551945278),(799,80273610948714),(801,64685206127272410331078795),(802,4353895502396998934550),(804,133053859905599),(806,1040450275608486038),(807,133605160050823),(808,14362271774),(813,2072730),(814,1040432131183337622),(815,7084198277837396107289),(820,7896134305131719491634),(822,37783433413509929845137437),(824,1089977223501201424),(825,8486466144289054720050),(849,8855473053671812415550),(872,8929188015255713890442),(873,1080969473349263407),(874,14832836817),(876,6715299437806151417880),(877,76171219038348335122047176),(878,72544035462848368971006014),(879,33247747651866065744683025),(882,119311441690777),(884,138554640228553),(885,7896026202246511738904),(886,7896026189056801882174),(887,9298253488474178011270),(891,8781627576767011668110),(893,131955220668463),(894,824242854582894678),(895,15436791927),(896,131956831281259),(897,2287607951916737413137),(898,14362787959),(899,15436529783),(900,133602676392070),(901,1499199),(904,98967590625448),(905,569485665818958317716733411342),(906,106114885968032),(907,4353724365611158724633),(909,1040449725315334286),(911,1044962122311065775),(912,15973671095),(913,7986405406),(914,114362699481241),(916,15973802199),(917,963850593868234838),(919,8154023892662631276573),(921,864771402066083904),(923,14832771279),(925,1040449725382910154),(926,1085498366912831664),(927,16980353224),(930,133605160050886),(933,544997684567400496),(934,14497153184),(935,8929305062663852507198),(936,14496825501),(937,698092029250625558),(938,113261912449102),(939,106114617548960),(940,211686776753012750),(942,130854837149869),(943,12214788126),(945,8781587041620982096017),(949,8892154900677848809638),(951,14765711507),(952,133053792837696),(953,105565331054656),(954,16510476463),(955,132504104665263),(956,1135040157205880856),(957,927847084542836783),(958,644048833722179606),(959,4722929497701635416126),(961,1135022013384884302),(962,644050482989621270),(963,132504104575136),(964,9298267032263778312402),(965,119311038652561),(967,71938724133443893072085126),(968,133049564938353),(970,16107036702),(972,1040432130981970062),(973,1108019114164330709),(975,1134992875118403645),(976,927847083804196911),(977,16979796113),(979,73144513623726485977022526),(980,4722915986902954631230),(981,117661636845683),(982,106115288473745),(984,4169459582458443063313),(985,8781686124661678760075),(986,16108011631),(987,133056343752823),(989,15435948079),(991,16107552879),(992,118209782268051),(993,1040445877024571527),(994,3210012709596625575950),(995,101717040799896),(998,4612194984014454849553),(1004,133602072543379),(1008,15503909039),(1011,133605428306065),(1016,138546317778974),(1020,105560230273079),(1023,71939572733228475556675718),(1024,4353683833214512390166),(1025,563012083009683516),(1026,8781587041617827709063),(1027,4464503913093844484121),(1033,16308953242),(1034,35667111987164711735386134),(1036,132505379938511),(1039,544971292731113504),(1041,2914864804417272758289),(1043,139102315430088),(1044,14430060691),(1047,134706416525492),(1049,1392787),(1050,4353683833214512390169),(1053,10335936651),(1054,963853886832238615),(1055,14765670547),(1057,932341341543014542),(1059,8781438400290404548747),(1063,1085481323139809415),(1064,16980344941),(1066,1089970077414260850),(1068,132505916866767),(1073,1040450275608289415),(1074,100615649837190),(1075,13825335343),(1077,1035927977906790439),(1080,864786796167815192),(1084,119311441715403),(1090,1108003719726309526),(1091,133605092835482),(1092,133056342933615),(1093,1040449725315760270),(1095,14564384972),(1097,8892402596457726746766),(1099,1810632),(1103,16040878255),(1109,133605092442262),(1110,869294795721539736),(1111,16174973137),(1114,117661502800024),(1118,133602945089690),(1119,14765596832),(1120,8117513196186397573151),(1121,9076622340865188372615),(1122,133605160050838),(1123,391843957598208031),(1124,2072820),(1125,1108003719927636118),(1126,6715263390866586460175),(1127,6715398548333900587023),(1130,120960037953681),(1132,9076870067984033980582),(1134,120960373604556),(1135,1094493471136932041),(1137,131951798304880),(1138,138554371711148),(1140,14564294809),(1142,16443154602),(1145,1040449725517127830),(1151,8781686124661746294989),(1152,133605092892873),(1158,76473450493251992415740104),(1159,26297051306314062910111761),(1160,1108004270019068039),(1161,391843957598109727),(1163,4722911482202070376473),(1165,12953518233),(1166,74357424381469331744735432),(1167,932356186829086862),(1168,1139545961964257461),(1169,648584319253864473),(1172,15906521293),(1173,15906570445),(1175,1080949682677350433),(1176,299617156619161784526542594073),(1179,74357719596934552620490887),(1182,97868414566571),(1183,544999334170386520),(1185,14094033035),(1189,963884682889658520),(1190,128106058088617),(1192,16309403879),(1193,1040455773166624934),(1197,133053122248874),(1199,139104395919567),(1202,16510673103),(1203,12147966099),(1207,13959930001),(1208,13758603409),(1209,16309428455),(1212,990910129817370828),(1213,391843406298734606),(1214,1107986124788383891),(1216,139104395952333),(1217,121510598779033),(1218,16980246688),(1220,139102986608851),(1221,8781442908838840983698),(1224,16175128759),(1225,106114617442449),(1234,132504104468625),(1236,1139544311555875029),(1239,132505916858528),(1244,9076870067985174831270),(1245,139102986543307),(1246,1139544311153189018),(1248,1458333),(1252,11745337483),(1260,819738705199775883),(1261,16980312272),(1262,869296444452053046),(1263,71939572746743123132670154),(1264,133055269953741),(1268,819750800968704143),(1270,1040449725382910157),(1273,932341341542989959),(1277,1040449725315375251),(1278,1080990919330291919),(1279,115462546604170),(1282,16309346511),(1283,116009685147786),(1286,13959954589),(1288,113812809629815),(1289,100617059254406),(1293,74357719524866509396623495),(1294,563012083009585200),(1296,14832697501),(1298,1392797),(1299,1108019114164297941),(1300,74660061741312600339505294),(1303,131953610055734),(1304,69520872399639044158505094),(1305,16308936874),(1307,120960172171409),(1308,106115020071065),(1309,106114483224721),(1310,16308715667),(1311,113809990819985),(1315,74357904041833097692495926),(1316,133605831139509),(1317,135806129430708),(1325,6309335972843526832202),(1328,1040449725516693654),(1331,98416425255046),(1332,1071970524324905102),(1335,133605831139506),(1336,396364601467789343),(1337,1040432681274695830),(1338,8781438389294415822982),(1343,1035908187906162799),(1344,9076838535089926774950),(1349,4169256924873861890073),(1351,132504104665261),(1354,16040878279),(1355,609139043659274607857079992462),(1357,4169459592354651783182),(1358,584369360253532965990552436874),(1361,1085481323207377038),(1362,1135040711928242311),(1364,118761148645533),(1365,118761484574880),(1370,1035947225669755014),(1373,113259361722383),(1374,16309256339),(1375,12215238719),(1377,968374537145409671),(1380,4464404830053214715921),(1382,869293696008708231),(1383,7121253958802984001682),(1384,98967590600734),(1389,9335119975369093529773),(1390,1071953480082866331),(1391,130853696299178),(1393,132505043869835),(1394,76473450493251992684200136),(1401,118761148645521),(1402,2072812),(1404,463901001410535438),(1408,1071958427885191337),(1411,139102382350491),(1413,12416622762),(1416,1085498367650988208),(1419,16309403863),(1420,112710680551572),(1422,4464621031976145002543),(1424,1071983169514365133),(1425,113813145264281),(1426,16175194339),(1429,139104597442732),(1430,1139542659536691372),(1431,74357719596934550540116103),(1432,7121240445803534901391),(1433,119311039062169),(1434,106115020177568),(1438,1071953480082710663),(1439,120959970574489),(1441,1085466478122491934),(1444,1458323),(1445,16980476104),(1446,1139542660073562272),(1447,16979853465),(1450,15436013598),(1451,544983389170819097),(1455,132505916866772),(1456,4169256928722756698144),(1457,16510754991),(1460,14765670557),(1461,563012083009781840),(1464,120960776306895),(1465,14765203601),(1467,12953493657),(1468,106115221545133),(1469,132504641339545),(1471,1071984816164249742),(1472,38689795687284129957158929),(1473,4612194984014522097681),(1474,4722875449006535335984),(1477,16309346479),(1480,990911229463224480),(1481,118211460300960),(1482,927841582420713487),(1483,139104395788469),(1484,14832836823),(1485,16980533461),(1488,508942495779250208),(1490,4888650045273050160951217225138208),(1493,869294795453210776),(1494,9298267032263778009266),(1499,16175046865),(1500,9298194954321929101383),(1508,932341339932188702),(1516,98967590600824),(1524,1237139),(1526,16980058293),(1530,132504104591520),(1531,139104395952301),(1532,8892402614052060274830),(1534,16242098295),(1535,1094492919233200275),(1536,120960239370393),(1542,6715191339320734908446),(1543,133054732320879),(1551,6715092272221681606670),(1552,932341341543014539),(1554,806192165813674015),(1556,4722659247634904252433),(1558,126457662529583),(1560,126456051982423),(1564,9076626847211648532614),(1568,134702188298408),(1572,138554572234864),(1574,126458199982199),(1576,4722659249833994739744),(1578,126456051982451),(1579,3800421136337515962385),(1583,16912441374),(1586,1139544312495120556),(1587,1035927980054863896),(1589,12081004712),(1592,963869287847886967),(1596,15503843511),(1603,16242229367),(1611,1080990362393010288),(1620,8855504605810728960144),(1624,12953518113),(1625,1080990368768385136),(1626,927820696128970767),(1627,15503646895),(1628,355810211233259542),(1637,138548666654744),(1639,138548129783824),(1642,1134992876326101017),(1644,114362900807833),(1646,132505916407961),(1653,139101174341792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110400d847b0609 0xcc41328017011e 0xcbc1ed828d01ce 0xf6c1b486a281cf) (w 0x11ec00d8017011e 0x4ce19782650882 0xd2c01388930751 0x5c04783db096a)) (q (w 0x6c220847b00de 0xf6c351832f04ca 0x4cc00d8017011e 0x994220847b0f6e) (w 0x31e43db4027865e 0xcbc132802701ce 0x18aa013c0050006 0x4ac316406f8232))) (q (q (w 0x7440240e78bea 0x5de19782648267 0xba062c0c51435 0x6a182c01b0442) (w 0x1cc06b417782ee 0x49c2fd40d78006 0xd643a643a98e66 0xcee250833a88cf)) (q (w 0x10c2240c7891221 0x286a242c4331666 0x254c0bf89e90046 0x37606e891c8923) (w 0x1e62045c4b90115 0x4fc1d844bf834a 0x132e0968b608763 0x21c26ac649054d)))) (q (q (q (w 0x199425586be810f 0x21e00d808689c7 0x2be424a44e389c6 0x5c33d84d5023a) (w 0x1b2a24ac1df00ba 0x17cc41a84e784da 0x5c33d8107028e 0x17ca274c62b041e)) (q (w 0xb0413381bb106a 0x125436286350f0e 0x7ec00b867b020e 0x17cc07c8292892b) (w 0x13ce09281290c1a 0x94600b82510cf5 0x394074830b0071 0x1b1400d81bc8073))) (q (q (w 0xe40dd87870d96 0x12c427982510be6 0x1dc27484950d3a 0x199426a81070ba6) (w 0x24002862b041e 0x23410c8093012e 0x50c51d81ba8073 0x25c15c8032812f)) (q (w 0x41c12140338286 0x17cc27380af09aa 0x86404680390066 0x83c00b867b0126) (w 0x17433840338c56 0x2bc15e8121023a 0x18ac33d866509aa 0x5c0198227045e))))) (q (q (q (q (w 0xe45bb85f28073 0xce00b8033044e 0x50c51d81bb0579 0x24e09280a88073) (w 0x135404980390ba5 0x3e44ad40398cca 0x5c01c860d1472 0xe6315803309d6)) (q (w 0x18aa04bc0330521 0x183404b80ed0422 0x5c33d84d51382 0xce01c85f30066) (w 0xe65bd889719b9 0x25e00d84d50e9d 0x138a054c3510865 0x224a019c033011e))) (q (q (w 0x7cc0f140e9896e 0x1b1207cc47502e2 0x127c099846309a6 0x1afc2208c0f1112) (w 0xcc59e8023004a 0x1354076806e8287 0x69414980ad03f6 0x303c043406f8066)) (q (w 0x1bc20185b28377 0x12740a1406f8066 0x78e043814380de 0x7dc108c7910d89) (w 0x842128c033167a 0xcc0f18251096e 0x6c0a1839500de 0x1ada037c4d5020e)))) (q (q (q (w 0x21520a1c0330fc2 0x127c36280f903da 0x12ec22086bf181e 0x51c24241e38066) (w 0xae62d0843484a3 0xcd626a81070669 0xd460d0815904bd 0x1d8a126c05b0499)) (q (w 0x14e44be4403897a 0x115c1a5447582f2 0x125626d845783aa 0x50a028c05114d1) (w 0x1b2a0a1c6a90892 0x93422b44218842 0xdf41b285b308ea 0x50c037829905ca))) (q (q (w 0x163a037c0330976 0x6c172c4d5020e 0x1be0378c0f06fb 0x1bc22bc7a90d89) (w 0x1afc00d84d5020e 0x244a037c2af011e 0x18ac0b482bb04ce 0x1a2c00b867b0286)) (q (w 0x9340ea447580de 0x1a2c0a1801708ea 0x1be01984bb00de 0x6c26a81070f4d) (w 0x1afc0fb86c5093e 0x21a126c03300de 0x138e1268475811e 0x1b3418488e912bd)))))) (q (q (q (q (q (w 0x1b14126868b053a 0x183460786bf093e 0x7ec26a814b0566 0x934345808f03b2) (w 0x138c24f86c503f2 0x139e03780330d7e 0x139c09d84d10be5 0x934345808f03b2)) (q (w 0x2e92273c62b00de 0x190c2d9821704ce 0x11ec4dc84cf0d96 0x19ec29c81790e3e) (w 0x303c362836509ce 0x1354271849f03c6 0xeac01984bb03f6 0x1bc35f84410286))) (q (q (w 0x252a10bc24d0d16 0x1354083845706ca 0x1afc00d81430756 0x26e410b824d011e) (w 0x110425d81790a72 0x23c0dd44578066 0x190c2d941bb849a 0x78c362825306ca)) (q (w 0x11ec22b84e3093e 0x14e40bc89b90376 0x50c1d580330976 0x50e03786bf0882) (w 0x114c21988e50841 0x303c362816506ca 0x7ec26a849f03c6 0x1bc35f80330976)))) (q (q (q (w 0x19ec10b824d0d16 0x93404781090286 0x1be26a81070036 0x1b1450e8b4b0d99) (w 0x110c172868b03ee 0x1afc00d803303b2 0xd9446e4143869e 0x145c24c839b0377)) (q (w 0xd442b1892b046e 0x170c01982bb0aca 0x50c214842b010e 0x41c1ca8143057e) (w 0x1252083c01b09aa 0xc745724143896e 0x1bc39e80870b86 0xdf434581f7096e))) (q (q (w 0x23920f1c1070066 0x6b40f1842d0e7e 0x7dc26d84d906f2 0xcc25b837d0d16) (w 0x25c083823d00de 0x41e0a38cd8812f 0x10b41f0831b0491 0x8f403780330812)) (q (w 0xce2e182cd0596 0x25c01983710421 0xce0378889010e 0x5c047806f0669) (w 0x21e019867b02ee 0xcc33d801708e9 0x1adc043869d095a 0xb2c486403380de))))) (q (q (q (q (w 0xd9c01b836c80df 0x10b2040c08107fe 0x1952040c0810e5e 0x1c0a043c017196e) (w 0xee01d85c70252 0xd5a04bc0170ab5 0x17a41f0873f10f2 0x17dc2a4859c835b)) (q (w 0x17bc25383db035a 0x6b62fa85ed0a3e 0x17d428f83db0379 0xd6c2cd85f6837b) (w 0x78e2f685f5094e 0x6c0f181bd0be1 0x17b425381ad0066 0x17a41ed888f07c2))) (q (q (w 0xf2c44789ed0bde 0x178a0d6c3dd0bd2 0x178443882a9002e 0x148c3bf41bd8fc2) (w 0x178c0f1c5930952 0x77c16341fb802e 0x159446a848b0b76 0x17bc0fd85f70e7e)) (q (w 0x17d42f885930bc2 0x77400085b083f7 0x8461d780328003 0xe241d682c3066d) (w 0x4c403380010422 0xeac2f385dd0bb6 0x17942c985ef0952 0x177c0d38011144a)))) (q (q (q (w 0x1cfc20b82db00c6 0x17c42f0832f0bea 0x14dc2c584b303f6 0x6b422481bd0fc2) (w 0x166a000c3e1111e 0x15f42ef40118952 0x44019846f08b6 0x42fb81e30bc6)) (q (w 0x17d42c584b30be2 0x6f429b85ef035a 0x6b40a685ee8003 0x17b42fa85930a3e) (w 0xbf40c540118002 0x223c01784470442 0x17dc08483e10e7e 0x6b42f784a90022))) (q (q (w 0x17d42f885930a3e 0x178a008c0010bda 0x44031c6230e16 0x12a403181088023) (w 0x17c42c9851f035a 0x17b4008801b0bea 0x2602008c5ef0002 0x21c4084414d8e7e)) (q (w 0x223c1f0814c8317 0x12a40c5414d8022 0x17bc2a485ed0a3e 0x2d8c2fa85f70b1a) (w 0xa8c2f1418b8a76 0x147c25485e50316 0x16342f785490bda 0x4220c5c5f50bee))))))) (q (q (q (q (q (q (w 0x69e00b85e30c46 0x147c0d684a90316 0x152400880010bda 0x5342fb858d0bde) (w 0x16340d340018bea 0x129c2a485f50a3e 0x462fb85ed0bde 0x5362f088710509)) (q (w 0x147c2f784a70efd 0x17dc2fa858d0bda 0x188c13a8b628317 0x17bc008814d0316) (w 0x147c2fb858d0756 0x372008c5ed0bea 0x21642168b5f0702 0xb340c0414d8a66))) (q (q (w 0x62e17483f48303 0x225a0d3c4b306ca 0x4008842d0dd2 0x69c44b8978835b) (w 0xdc445780010022 0x532008c1ad06d6 0x400889730812 0x41d28010834f)) (q (w 0x6f61bf83ac835b 0x104c42c82cf12f1 0x460008011035a 0xca0d6caf90bd9) (w 0x240444b41e3910e 0x85e24f85ee83f7 0x23c11ec063074d 0x17b425085330a36)))) (q (q (q (w 0x92600885f10a6e 0x442f888030bdd 0x1542126c5f707fe 0x17942fb824d053a) (w 0x262406e424d8812 0x6f403383310fc2 0xdb41b985e90946 0x18c00885f106ce)) (q (w 0x10b41a782490bb6 0x2e020dec001049a 0x10b42dd834f10a2 0x9342f2808f037a) (w 0x400885f1042e 0x18c10b8394837b 0x319a10bc0110be2 0x17a413283cb013a))) (q (q (w 0x2042ec409d8002 0x179400885f10762 0x17bc00081bd0bee 0x16ec0f38b848103) (w 0x2742f7848d0102 0x179404780110be2 0x85c216834f0bee 0x412681bd1996)) (q (w 0x77425f83308103 0xa8414e85df0566 0xec41b6807f0bb2 0x218c2f78b830b76) (w 0x118410985ed0bc6 0xd3c09082170102 0x1794047842d0862 0x17dc00885f100c6))))) (q (q (q (q (w 0x412681bd1996 0x206076865a80ff 0x17dc17a85d90126 0x17bc03f8063143a) (w 0x24e00885f103be 0xd542f484b90359 0x178c02e81df0126 0x162c00885f1002e)) (q (w 0x2c1c0b3409380fe 0x1dbc49584990786 0x17dc57a865b0812 0x17a4236835516d6) (w 0xcc43f087750bda 0x442f880010126 0x17bc03f801700c6 0x164c11e40638bea))) (q (q (w 0x1fc00b85e30a46 0x14dc2f684a10a66 0x18c00885f10bea 0x524162874c8023) (w 0x603f800100c7 0x42dd80110bb5 0x4625c818a8003 0xca03fc2af0549)) (q (w 0x1f84010409394de 0xab4143854301f2 0x2c4204ec4bb0882 0x8dc28582870336) (w 0xa2c15d80170992 0xb2c06c418b95be 0x48408b40d98932 0xce4076805b057e)))) (q (q (q (w 0xf341cf4117802e 0x5c38281170f2a 0x62c56f828b005e 0x13b42c54117962e) (w 0x6bc3e2418b9656 0x22410786d90316 0x99c15f8121162e 0x90a0c5c0170576)) (q (w 0x83c0c58619002a 0x99c02d81170522 0xce415d875d0e0a 0x132200acb17002e) (w 0x6341458c6b0a1a 0x540ea411785f6 0xaec3ae8adf022e 0x20e041862c802b))) (q (q (w 0x171208bc08905ae 0x1b408b8835121e 0xce436c86730cd2 0x3b4023820f0e12) (w 0x2240e68313051e 0x12ec62684bd0242 0x126416582f0822f 0x135c0ad85650052)) (q (w 0x2484635828b0132 0xc0c19687c48317 0x22436c8673106a 0x19ba0d6c339189a) (w 0x231c0dec5c500be 0x5c0908089035a 0xb4c17880430106 0xa4410787090052)))))) (q (q (q (q (q (w 0xafc13380cb0316 0x6342d38017189a 0x16244908c6b0332 0x45c0e781a50576) (w 0x99c2d38c6b031a 0x12dc25e82bf0576 0x12ec44f85891242 0x13bc2b14029802e)) (q (w 0x2b6c2b2404387de 0x15742078a9c8107 0x10c27a80ff0106 0xa3c3e387ad0272) (w 0x227c01481a10526 0xaec00b8589097a 0x169c00a4029857e 0x5615d80290eba))) (q (q (w 0x7bc0f48c6518d5 0x2caa00ac01503ee 0x36457a402983ee 0x7dc5a681470087) (w 0x7bc63580290a22 0x169c5f6809c8053 0x5401482bb002e 0x20c29e8b628107)) (q (w 0x5c01482bb0c62 0x68412f4029802a 0x5600b80150052 0x2eaa014c16506c5) (w 0x58400b85651952 0x5401481490812 0x20e0a38cea8053 0x20c01487c7151d)))) (q (q (q (w 0x1f142f14029802e 0x2afc0908089119e 0x912041c017002a 0x5ac08e805d0822) (w 0x20d410785a8813b 0x27435c85ed04da 0x48438280290106 0xce400a8abf03fe)) (q (w 0x96c40a4083802e 0xce404186190c4a 0x1c1400a81ff157e 0xe4c4564083802e) (w 0x5400b8083057a 0xaf459688ac8107 0x5c0418149134a 0x3bc2d440838052))) (q (q (w 0x366204821c813b 0x5401485a902c6 0x5c4b985a904e2 0x20e0418029002a) (w 0x2cac04e850b0085 0x10e00a80830052 0x31ac2d4828b067d 0x246a041c203099a)) (q (w 0xa601480430b4e 0x86c0c983d318d5 0xa3c15e82bf04ae 0x10e0cf808f002e) (w 0x6144478407135d 0x2cd4047409d8086 0x80c1c182c081df 0x6143c380ef0b3e))))) (q (q (q (q (w 0x10c0cf8425011e 0x32d420f86b8822f 0x315c35d41398d3e 0x15409c858d0f06) (w 0xa64219834f06ee 0x167c12782030336 0x2240c284c10f0e 0x45c077808f002e)) (q (w 0x17ac0cf8043013a 0x3be31c86a0813b 0x27421a8bb70861 0x1c0a021c043030a) (w 0x2bc000409d8ae2 0x19f209cc339022f 0x23c00b86790b26 0x62c09c809c8317))) (q (q (w 0x51c0a48173079a 0x10c090808f002e 0x17dc2c685f4813b 0x20c6c08f028e) (w 0x1d4c1494199828e 0x67c02181210ae2 0x2a3c04182ba835b 0x1374247819c8107)) (q (w 0x95c0cec9a9115e 0xadc58582870336 0xa4c2c58b250106 0x4142c6867f0052) (w 0x23c00b81470cfa 0x22405781988107 0x27404181ad016e 0x5c0da819f0086)))) (q (q (q (w 0x2c940ce4083811e 0x95c1438b170336 0x51c00b82b71616 0x362082c08f0052) (w 0x41454782bb0406 0x2740478049051e 0x10e041819f0086 0x23c10181fd01b1)) (q (w 0x80c117859e8107 0x19f204ec08f03fa 0x2bc06cc67f0b1a 0x63402480550722) (w 0xaf404780170242 0x23c1038083013a 0x15c42b686de8107 0x52436f8172813b))) (q (q (w 0x41604785710ada 0x64c1f886df07b1 0xf3408282bd045e 0x10c04785710ada) (w 0x9c2041c08303b2 0x8bc0478017055a 0x2740ef8260820b 0x15ac1e6818b02e6)) (q (w 0x5240a382670086 0x69c375409d811e 0x15ac41a871282e7 0x208a0c9c5710ada) (w 0x171409085710102 0x23c00b86190292 0x2aec0b981930cde 0x25cc143819b0532)))))))) (q (q (q (q (q (q (q (w 0x51c0a48105013a 0xafc15d8267045e 0x10c0da808f002e 0x362021c083041e) (w 0x15ac024818d106a 0xaec133808f002e 0x10c0478083057e 0x5c06c4043841e)) (q (w 0xd941a44081811e 0x10e40194083896a 0x23c58b8028813b 0xafc14082ba81b3) (w 0xca082c08f002e 0x24f4147417392a2 0x5940b08104831b 0x6d402185a9031a))) (q (q (w 0x4162c985f08087 0x59610383770151 0xe2082c1050be9 0x6ec11c418d828e) (w 0x20bc52582cf085a 0x5c06c858b0a2e 0xaec2b182370aca 0xc8c1ab40d9811e)) (q (w 0x36425b84990a86 0x542b28563046e 0x5c15f81470f8e 0x15c402183310576) (w 0xa4200ac409011e 0x5bc1fb8c4105e6 0x62c5a683cd0282 0x7bc1f88b77020a)))) (q (q (q (w 0xcc400a81f703d2 0x5604785710086 0x61206cc1171079 0x10c198801517ea) (w 0x50a082c08f0ae2 0x16c02f80ef06ca 0x540c281f7002e 0x23c2b880430662)) (q (w 0x4840a48055023a 0x23c04080d9020a 0x23c0c68571002a 0x540248015030a) (w 0x10e5c58032802b 0x952024c0150dd9 0x27ec1748615009e 0x29bc04e848880ab))) (q (q (w 0x1b0421e802f094e 0xc3c35c819f0516 0x2061758075123e 0xf6c360801b0c75) (w 0x1d450d8533065e 0x27cc0118015097a 0x20638386b90102 0x312047c0150211)) (q (w 0x1d4040809d8a76 0x34c2ea4081897a 0x48409181250bea 0x1aac0d580c58c1e) (w 0x15431680f70742 0x15607681e10c2a 0x1ecc30a80270355 0x15425e80ed0756))))) (q (q (q (q (w 0xcc2de86c081b3 0xcbc1ed80d704ca 0x1aaa077c0150d72 0x3bc30a808101b2) (w 0x474316405580aa 0x4b419783db00b6 0x12f40e88b310d1a 0x308403a861501fa)) (q (w 0x210c03885d50c5a 0x1ae425083a681b3 0x1b1c3ec832f07b6 0x3f425e81d103e6) (w 0x210c61080750c2a 0x23cc35540ef802a 0x19f414a80b70136 0x36405680ef14e6))) (q (q (w 0x3f431684bd1602 0x308442180750c2a 0x3ac27086e481b3 0x2dc05786ab0bea) (w 0x299c123808d0136 0xcbc1ed8295041e 0x5a431684bd1602 0x1d430a80fd031e)) (q (w 0x5b433e8c211086 0x31402a408d81b2 0x3ae419805481b3 0x4a434681f50ba9) (w 0x6407285f501ce 0x3144e486150046 0x8bc11880eb0242 0x75c4c5808d17b2)))) (q (q (q (w 0x20cc25e8293051e 0x175409680548033 0x643ae81eb0d1a 0x12f441982931316) (w 0x134c2a740198c5a 0x321a02ac45f0696 0xa22046c8bd0f32 0x31c1a680550dca)) (q (w 0x1c14508871b052a 0x6cc04680d70b02 0xc0048c2100e6 0x15600c851b097a) (w 0x16040f087d90c29 0x31602a80190e0e 0x1d40bc87c10c29 0x22f40468bfd190e))) (q (q (w 0x15600c8055018a 0x2060f080810dfd 0x185407b80d90c59 0x6402a80fd0102) (w 0x1854061840c8033 0x321c37f82211586 0xefc30a40558e0e 0x132c36340818122)) (q (w 0x18b4133876b0baa 0x185424b8ac300da 0x7640408bfd0f82 0x1e640bc808703a2) (w 0x12ec2bf851b036a 0x20600c80ff00aa 0x1540408b8b0b01 0x156149801901fe)))))) (q (q (q (q (q (w 0x188c15380170cf9 0xbc384801a8103 0xca043c009000a 0xe3c355808d8bf2) (w 0x2407e89ff0716 0x542c280810d82 0x1b403486148123 0x4940dc860e80d3)) (q (w 0x30e2ea862d0242 0x1e2062c1410371 0x35e20e83891286 0x7340a981c3165d) (w 0x146c02a8c87034a 0x35c00d81090882 0x24403485850102 0x2343604055802a))) (q (q (w 0x15435585850102 0x204c33e408d802a 0x2342418617016e 0x175406180550d56) (w 0x20402d809100d2 0x160202ac69f0c5a 0x1bfa034cbfd0f82 0x1a405f8705196e)) (q (w 0x1d430a80190392 0x47a034c05500e6 0x99433e80b709d6 0x1aac112832f0c5a) (w 0x1d430a805b017e 0x1c42046c05500e6 0x87c12e827f04f2 0x2dc058867d0bea)))) (q (q (q (w 0x18ec35c4091815a 0x1b0404886ab12a6 0x7240d0862d0102 0x1d430a80870032) (w 0x1104034805500e6 0x1a32034c015011a 0x474090812d057e 0x1c40e185d500d2)) (q (w 0x20431680550032 0x1654340401980b6 0x5f4233813080ab 0xdb419040698242) (w 0x1a41f3817d0242 0x540c440698262 0x1a842a486988103 0x2462a486b2811b))) (q (q (w 0x2c604682d71772 0x2fe2df812b0b75 0x2fc09a812d0bb5 0x30e00a80da817f) (w 0xca06bc3890065 0x14cc01940d98a6a 0x39610d803281b7 0xca073c50f0065)) (q (w 0x137c28b40eb89f6 0x3de384803281df 0xad2082c4df0881 0x137c1134109802a) (w 0x47e00a8540822f 0xca09ac3810065 0xe3c0194143870a 0x5a61c680328293))))) (q (q (q (q (w 0x131a0b6c4ef0065 0x54262416f802a 0x616298803282f3 0xca0c4c4df0a79) (w 0x54158418b8442 0x64e26f8770831f 0xca0ccc4df105d 0x1694019419b8b5a)) (q (w 0x67e5cd8032833b 0x245a0d3c9a90065 0x1e6c01941ab802a 0x6ce3a28032835b) (w 0xca0ddc9bd0065 0x237c01941c9944e 0x73e5248032839b 0x16f20ebca470065))) (q (q (w 0x28f401941e9802a 0x7d65d6803283d7 0xca0fec64f0065 0xb6401941ff8c3a) (w 0x81e26f85428407 0xca109cb170065 0x140c0194217940a 0x87645580328437)) (q (w 0xca110c4df13c1 0x542fe4225957a 0x8be00a8c0c844f 0x2ff2118c0151851) (w 0x54628423d89be 0x91626f895a8487 0xbe2124c4df190d 0x2a94019424d89be)))) (q (q (q (w 0x94e3778032849f 0xca12dcbff0065 0x137c2c040998132 0x2ae00a80aa84bb) (w 0xca01bc0370065 0x354019425f86ae 0x98626f86d081ab 0x134212bc4df04ad)) (q (w 0x1f9c019426d802a 0x9d6409803284e3 0x8e213cc0150509 0x994019423989be) (w 0x4f609e803284cb 0x1de200dc4df0035 0x11dc019427f89be 0xa161a080328503))) (q (q (w 0xca125c24b0065 0x28cc01942238446 0xa2600a833a850f 0x1b7201ec0150079) (w 0x5422a42a1802a 0xaa621180328547 0xca156c8c50065 0xcf401942b18902)) (q (w 0x137c00a82108567 0x5360a68032802b 0x18c2019c1fb0065 0x130c14941fb89be) (w 0x6c047421183d6 0xade62a808e856b 0x47a161c0d713fd 0x12ec54b411f8a02))))))) (q (q (q (q (q (q (w 0x160c2558330858f 0x5bc0098178859b 0x5be3df808e8027 0x19f4200859b0cfd) (w 0x109c07141798af6 0xa415340e382f2 0x14dc16341798056 0x70c0e0874b0cea)) (q (w 0x8dc08282bb03b2 0x15940cc848b11da 0x6bc0e282a703a6 0x5e40718abf0056) (w 0x15ec15a402b8cfa 0xdd2015c25d0056 0x1862071c25f01ae 0x1e8c2f185ff0246))) (q (q (w 0x25c40f285628333 0x66620481210332 0xaf447480df1631 0x80409485e30862) (w 0x171420481210c32 0x49430c41c18332 0x6642e281c10bfe 0x178c5b985c48333)) (q (w 0x17fc30c8123024a 0x48436a84668383 0x48c2f181250b8a 0x4942e281c10642) (w 0x17fc30c81230bc6 0x4de09b81238242 0x27740898053167d 0x14e09181211962)))) (q (q (q (w 0xd3c0f38a1d0ced 0x19ac19584330cf2 0x66433f812100a6 0x14e09b85c50246) (w 0x14e029840b0245 0x44e09181210ea1 0xb040ec87cd0ced 0x19fc090811301be)) (q (w 0x19e410080530332 0x48c09b85c50656 0x48421940df8cde 0x48c02980a30796) (w 0x1c94510411381be 0x28c09083cb0226 0x14e06f812300a6 0x178c335812b0c31))) (q (q (w 0x14e09180c500a6 0x28343c5813f0829 0x2d5c30c40a3827e 0x2242058b6906f6) (w 0x2dc206fc5e30cfa 0x2da4078837f10f2 0x2e4405940f18816 0x3c406f40b38282)) (q (w 0x10641af8b9281bf 0x2ce0a080b31442 0x1382078c2310ca5 0x14c44780d70906) (w 0xb2c0a841138056 0x44c04483eb16ae 0x102c33e85e3006e 0x37c28286190056))))) (q (q (q (q (w 0xdc02f8618806f 0x37c33780a30b8a 0xadc2538676806f 0x17e00d86750a0a) (w 0x44e00d8505011d 0xac21a813b01bd 0x44e12e81128247 0x12c432987e100bd)) (q (w 0x185a02fc1130cde 0xcac02f81378672 0x28c2e2850500a6 0x44c33784a30cf2) (w 0xd94091405f8c32 0x17e0898a2f00be 0x4ec24289831551 0x38c21640df81be))) (q (q (w 0x1864029813681c7 0x5343f080f08227 0x19bc205811300a6 0x141406f8037022a) (w 0x19ac05185c500be 0xde0dc813b0282 0x4ec28280530155 0x6e40a0866b03ce)) (q (w 0x28c2e280370cf2 0x17e257808e806f 0x58425b81a10305 0x223c13e819a8147) (w 0x2ae06d81c901ae 0x37e07f81d703fa 0x35c0d684090335 0x86c14940f181b6)))) (q (q (q (w 0x3c406f83f88227 0x46206fc0d701b6 0x10c55f40f180a6 0xbbc1ea80ad01e2) (w 0x3b406f80db087a 0x3c606b861907f2 0x13c07882250c6d 0x2e6406b825f07f2)) (q (w 0x6cc54a8212809f 0x3152027c0df009e 0x24da045c2b50116 0x102c5b440df8976) (w 0x5f4083812e81e3 0x4de16686268247 0x50619787ab04c9 0xf6c0bb844d011d))) (q (q (w 0x1420a6c195065e 0x2f243cc82050742 0x1460a684b9012a 0x144064c0270191) (w 0xf6c0478137012a 0x1463288177065e 0x4de0c0889716bd 0x5dc19783db05c5)) (q (w 0x168c09b83cb0022 0x1441de80950466 0x9dc1648b60826f 0x18a42168367017e) (w 0xf6c09b839910b2 0x30400b861b065e 0xd1a028c051077a 0xd1a09bc06b06ba)))))) (q (q (q (q (q (w 0xc9c2ef414d86ce 0x53402d806b0e66 0x254056832f07b6 0x3041de8233002e) (w 0x68c10681d080d7 0x1cc503815302b6 0x8cc00b8095097a 0x484555414d877a)) (q (w 0x2d40a683310eb2 0xef4056832f07b6 0x2d602d805100d6 0x474090810b02f9) (w 0xcbc1ed8047007e 0x1440358017015a 0x2d41cc839d00b6 0x1ccc05f8590807f))) (q (q (w 0x254056805b007e 0x3041de8233002e 0x3a01fc05100d6 0x11e00b87330c26) (w 0x184c2dd82730ba9 0xcbc1ed80bf0212 0x1b4c0608051015a 0xec2f240b5802e)) (q (w 0x2a8c48f8331016a 0xcbc1ed806b007e 0x3040288017015a 0xcc418b80468077) (w 0xfe19783db097a 0x13dc3098317001d 0x11e00b832f07b6 0x1ae05f865f0001)))) (q (q (q (w 0x30401d8017008e 0x25402883bd0466 0x1e3c1984047815a 0xfc19783db008e) (w 0x1441de82330076 0x1cca01fc0ad012a 0xfc02d804b0b22 0x5c04a80ad00d6)) (q (w 0x3041de823300a2 0x149401e403f8076 0xda419881350172 0xf6c1a58a7506ba) (w 0xf142d58177065e 0x11e04a83bd0466 0x12d41988ba10171 0x4ac3c28047097a))) (q (q (w 0xcbc1ed87330bbe 0x14400b8095015a 0xfc06083bd0466 0xfe01d831704ce) (w 0xfc61c83170075 0x2541de82330792 0xec04a80c88077 0xcbc1ed805e807f)) (q (w 0x11e2d5852b02ee 0xcbc1ed877d14e9 0x12c02383308097 0xf6c01f80bd0dfa) (w 0x14404a80ad065e 0xfc24e80c2807f 0xec0bb832f07b6 0x23640a182d0807f))))) (q (q (q (q (w 0x11a4099834d020a 0x55c023c01d0972 0xfc25c853908d2 0x25ba01fca07012a) (w 0x12e09880bf06ce 0x2f41d48a3f001d 0xa3401f812d0096 0xec0288017012a)) (q (w 0x166201dc03b0282 0x50201fc331059a 0xeda025c03b078e 0x574395815b18e2) (w 0x12c169837b02be 0x25401d83c7004a 0xd94099403b815a 0x50a025c49d0f6a))) (q (q (w 0xcbc1ed83cb056a 0xfb41888c0080a3 0x940658051068e 0x33c0258705003a) (w 0x5ba025c03b012a 0xd9423e801b16fe 0x1f0c2bb818506be 0x1c1402584b9008e)) (q (w 0x94011832f07b6 0xec04a80cf003a 0x9662f808e8047 0x17ea023c16b0f61) (w 0x4b409287330166 0x1c45e4800f023a 0xcbc1ed805b003a 0x12e0118095015a)))) (q (q (q (w 0x12f402580e10695 0xd1a025c023078e 0x1461bf83cb014a 0x31c03b83670689) (w 0x2540258051003a 0x8c1e383bd0076 0xf6c04580d6803b 0x127401d83c9065e)) (q (w 0x741e3809f087a 0xe6401183bd0022 0x38401183bd085a 0x1cc02840118046) (w 0xef41e3801d0022 0x2a2c34340118046 0x312414185491996 0x964626401d87e6))) (q (q (w 0xee117861a8047 0x12e1e083df0ded 0x193202fc7290051 0x422035c0cd0022) (w 0x1b5439d4077836e 0x4ec2dc408b80d6 0x1a3a052c10f0222 0x2d60958cd5018a)) (q (w 0x17942e381290c35 0x235444740bd817e 0x2d605a862e817f 0x5ba060c7070549) (w 0x5c55f40c3836a 0x95c0d081fa818f 0x32613181af002e 0x3245bc83bb15e9))))))))) (q (q (q (q (q (q (q (q (w 0x5c13186230056 0x5e2063c0c7035e 0x31c00b8623009e 0x32604780c7854e) (w 0x10e452d40cb81e6 0x1742066c1eb1066 0x18a44978125062a 0x2e453040cf8c16)) (q (w 0x96a05cc6a70716 0x3f4659830d192e 0x149c05c867881c3 0x38407e80090a52) (w 0x5244b289fe8173 0x38428d80fd0012 0x38604780b98172 0x3f400280f70521))) (q (q (w 0x31c0b740058012 0x253423140098172 0x12f40b881d50686 0x1ed4066410983de) (w 0x1af418781090d6a 0x2425e875d001a 0x41410c801b07fa 0x26002809b01fa)) (q (w 0x1433680f10c15 0x1b1c364883f07fe 0x87c11c801b0ac2 0x1a2407e800509c2) (w 0x2dc2004c09b0012 0xe1c1f68a7107ae 0x29a2006c6a706f6 0x7a435a40cd87da)))) (q (q (q (w 0x31c00286bd18f2 0x42400686788213 0x3341fd86290716 0x3607e84bd00b6) (w 0x1af40638701011d 0x26c05c81770cba 0x2704067408f812a 0x34047867912f6)) (q (w 0xe2c353809b0c52 0x2e4017816e801b 0x36063800d0136 0x3ba047c7b50191) (w 0x2d2400482190746 0x16006883f000a 0x1434d81b101c1 0x24c2002c087018e))) (q (q (w 0x31c1504009818e 0x2560638118801b 0xee204dc0bb07a1 0x31c08e40b9818e) (w 0x336063811a8177 0x91a070c0c7031d 0x31c19840ef818e 0x42e06388068213)) (q (w 0x185a087c0c7044d 0x31c13c4111818e 0x46e06382888233 0xa8a01ec0c70079) (w 0x31c040411d818e 0x5606380148103 0x92096c0c70569 0x31c0244025818e))))) (q (q (q (q (w 0xfe063803e8093 0x30a03bc0c700ed 0xa7c06440c3818e 0x4ce00285b4818f) (w 0x44a09ac49d0191 0x872089c13311c6 0x14542f8413391c6 0x44c00b86790552)) (q (w 0x18a407d80ed0c16 0x7f45cc83f88277 0x44e089813b01ae 0x32e409dc2110211) (w 0x225c0fe81cd0d36 0x182c09383f91732 0x44c34480d701e2 0x50407680948283))) (q (q (w 0x182c0898689024e 0x18a405680d701e2 0xf5421d80aa812b 0x35c04a8133055a) (w 0x14bc077409581b6 0x3c625a80f88157 0x59a004c51f0011 0x58401a40f9802e)) (q (w 0x44e06d82b0806b 0x992093c75f0395 0x11640be4133865e 0x5363dd80c88283) (w 0xc5c07f883b14d1 0x12f45344151896a 0x924006415380e6 0x225a006c08b02ee)))) (q (q (q (w 0x544006408b910a 0x1eac07f831707f6 0xc5c07f81530266 0x4ce12480c8801b) (w 0x4840be80d30261 0xc0268a3081a7 0x3403983171116 0x1cc18b84bd14d2)) (q (w 0x11744238a68809b 0x1cc02687ff04aa 0x1dd425e83170006 0x1ce24f80c8809b) (w 0x4c63ca80b7145d 0x54618b840507f5 0x83c02e84370155 0xa0c02b897b016e))) (q (q (w 0x5f404480c918be 0x44204840b0116 0x12e41fe83fb0046 0x5441e583490b12) (w 0x3418b80830f7e 0x322055c04d0212 0x127409641518a92 0x3453484b90046)) (q (w 0xd1a0a9c31707fa 0x2220adcab50daa 0x22c1a3810708a2 0x440118737080e) (w 0xfec2c484b906f6 0x3418b8a6907fa 0x56c57940118156 0x12e40f1800307f6)))))) (q (q (q (q (q (w 0xc5c008815314d2 0xb1400e80c88047 0x424011812106b2 0x30c40268ae30f7e) (w 0xfec0ad800d0112 0x12e40f1800305ee 0xff40a1813714d2 0x102418b801102a6)) (q (w 0x3641d831707f6 0x94439b8407020d 0x1cdc20381228023 0x464313401d8816) (w 0x3607f800c8047 0x332026c0d707f1 0x1944064408b80b6 0x41e43380c88157))) (q (q (w 0x3ba036c06d01d1 0x14b406440e9816e 0x4de65b81088247 0x4b20a9c36f0489) (w 0x1bec064415b8a52 0x59e090899282c3 0x8d458c840b0081 0xaf40f7810d0083)) (q (w 0x4843ab8129057e 0x4360b3812f0002 0xaf40f7804115a1 0x4bc0868757057e) (w 0x322020c12102ce 0xf84162410d805e 0x225c05f84308253 0x4ba05fc1290242)))) (q (q (q (w 0x18b2094c0bf0816 0x148c0b041679246 0x58400d825e82c3 0x26bc447831f02ce) (w 0x2cc09484310866 0x10408480bf025e 0x5c02981210002 0x45bb81528003)) (q (w 0x10c2020c121002e 0xce1f184350066 0x609080010082 0x10638d804b00d5) (w 0x12e0ab815503e9 0xb42059c43d0335 0x8ac31740bf9196 0x54e0fc81088253))) (q (q (w 0x55600083b100d1 0x4840aa81b902f9 0x2d8c08440018002 0x586079812c82ab) (w 0x4220b3c0af0175 0x684084416f8eba 0x5e611e80c882e3 0x40a0c0cc25005d)) (q (w 0x1dc05d41038592 0x7b4051407784d2 0x16fc03086248147 0x1b2424f86c28307) (w 0x16c5fc803e831f 0x8a41958054832b 0x66608e868680ab 0x44635081110bad))))) (q (q (q (q (w 0x5e20cdc4bb0211 0x127c363417993fa 0x10c08441a18d82 0x101c5cc80d48087) (w 0xacc4c240d5880a 0x6be12e812c8347 0x3540d8c87904bd 0x6c06341b380d6)) (q (w 0x70e12480ca8383 0x4220e2c7b50259 0x22fc4a541c9896e 0x1e8c1d8813f06da) (w 0x1b6c041413f8836 0x20e1b28361096a 0x4220e5c2090281 0x71c36041cd8fc2))) (q (q (w 0x28dc1b382b8838f 0x5c383407180e2 0x1ddc08441d18192 0x75e092860683a7) (w 0x1ea0f1c7750211 0x1d4084407b82ae 0x5ee0bd810880eb 0x4220eac1d50211)) (q (w 0x7dc08441e583e6 0x6960d2810883cf 0x4220f4c1ef0211 0x210c08441eb897a) (w 0x7be514810883db 0x5fa0f9ca750211 0x2b3c084417f836a 0x7de566810883eb)))) (q (q (q (w 0x4220fccb430211 0x230c08441fb9316 0x806561810883fb 0x422102cbc90211) (w 0x2b74084420d96fe 0x86e50981088423 0x422113c9930211 0xde4084420b8416)) (q (w 0x7c60f881088453 0x16a2050c0a10211 0x84084422b836a 0x8be12081088043) (w 0x4220f0c1e10211 0x6d404f40a7814e 0x8c623c8108813f 0x1242119c27b0211))) (q (q (w 0x3c40844235836a 0x6600c810881e3 0x42211bc4c30211 0x28c08440df81be) (w 0xfe0da803e8147 0x42211ccbf50211 0x1b408440d381a6 0x6560da819480db)) (q (w 0x4220dac4030211 0x4080407180e2 0x42623886888203 0x4e246829b0025) (w 0x2a2016c02d11b9 0x2a60e4837702a6 0xfe20bec32b02f9 0x474313423d8286))))))) (q (q (q (q (q (q (w 0x4e11680128483 0x712116c2130051 0x7b40f8424598aa 0x1c1c04741ed83d6) (w 0x3dc0a4828083e3 0x9ac34740f7846e 0x44c02541498a92 0x36c06b824b039e)) (q (w 0x1cfc4dd88268097 0xc0205fc8cb017e 0x36c0258519035a 0x12e0e781ff01ae) (w 0x1d404e4113887a 0x8c204ec1eb004e 0x23fc16841ad83ca 0x72403a8819109e))) (q (q (w 0x50c07380ea839f 0x24c0d681cf000e 0x7b404581f8800f 0x3cc0038a7e8117) (w 0x29c01780fd0192 0x29e21e80a3052a 0x39e12483050191 0x69418c84f104c1)) (q (w 0xc140e140eb8612 0x186440f861a8287 0x70e38380ca835b 0x225c16e8be9079d) (w 0xe2c414876f10f2 0x7e60c481e2839f 0x73e1498237039e 0x62443c82eb00a1)))) (q (q (q (w 0x14603a803103c6 0x29a40288083011d 0x7ac00d81cf00ea 0x1c1c0b040518e0e) (w 0xd2a028c051011f 0x73e1e582d105c2 0x73a0f1c4050479 0x84c07b8b2100ea)) (q (w 0x7ac0068293087a 0xc405940f783c6 0xc60f180d701b6 0xa0a059c0510275) (w 0x6ea09dcc5f12f6 0xa0a0ddc9ff0812 0x70c62f80b10b5e 0xc404487070376))) (q (q (w 0x2cc00189ff06f6 0xa62001c05101ee 0x2ddc0fb40318452 0x19fc14e80b880a3) (w 0xde33580370bfe 0xd2a058c1ad0c59 0x2ce0f5807505d6 0x2cc05cc0fd046d)) (q (w 0x9140aa83650312 0x1c1c00d80cb0006 0x16c06682048167 0x10fc01641ad83da) (w 0x7c40aa83090312 0x57a016c01b0812 0x28c041808b00ea 0x1c1c0f58211038a))))) (q (q (q (q (w 0x2cc07e80ff01da 0x1c1c065802d0006 0xbc0f8402d8036 0x8da059c0030516) (w 0xa2c0b880fd000e 0x10f401680030166 0xbfc0da814a800f 0x68c168813d11d2)) (q (w 0x67c11682b30812 0x5bc0d640b383d6 0xa0a0b7c1eb050e 0x49a0c4c0c90b82) (w 0x2cc0b7818918be 0x3f41098b210112 0xc076870701f6 0x1ed400381eb005a))) (q (q (w 0x22c07280a68167 0x1c05980a30062 0xb400180ed0e0e 0x3342e081bc800f) (w 0x1c1c145810c8063 0x28e001800701e6 0x159412f832311b9 0x2ce06b804b0812)) (q (w 0x5b4093c92911b9 0x5be20488c90aca 0x3cc383810d821a 0x3cc38381888347) (w 0x152434740f38112 0x5260a487f88313 0x2cc0d180ed01e5 0xc0168007087a)))) (q (q (q (w 0x18a462f811a8167 0x68c05986250c32 0x8ca003c02d000e 0x28c053821101ca) (w 0xc38380070392 0x40fc4007805a 0x4ba016c0f7000e 0x459080fb1646)) (q (w 0x1c60f5812100e2 0x1c4051c0fb00d1 0x2f2016c007005a 0x1c609080a902fa) (w 0x4ba047c02d011d 0x8dc15f822700a2 0x14607e80fb0242 0xafa016c02d0385))) (q (q (w 0xa1c016802f03ea 0x1c09080fd00a2 0xc0518003011e 0x27410d4003800e) (w 0x9d400181430006 0x3640fe40078006 0xb3c495824d07d6 0x8dc24c82010596)) (q (w 0x5c400180fd15ea 0xa016c0070516 0x94a028c7b501ce 0x14406c824f0132) (w 0x69421e8003005a 0x274065402d800e 0x146c18280fd046e 0xc016800702aa)))))) (q (q (q (q (q (w 0xb40288202805b 0xb414740518006 0x87c11981fa811f 0x1440e4808f042a) (w 0xe0038003005a 0x1e09081b901a5 0x118c183820d08f9 0x5ec17680750696)) (q (w 0x58c2a78576805b 0x5ec17680750f86 0x37c0018237022e 0x1460828003046e) (w 0x121c24f81c71001 0x86438881e9000a 0x28bc3ca813100a2 0x83c4fe8089035e))) (q (q (w 0x41400181710522 0x97400d80c704ba 0x81a047c0030086 0x5c414880510432) (w 0xa5c2db814e8133 0x140432086af01c2 0x4240c7849f04d6 0x140d78a2f0342)) (q (w 0x86438881870132 0x83c001844900a2 0x974047829102e2 0x6c12e80c70036) (w 0x1400380c6800b 0x10c047825d0036 0xd2a002c2930006 0x1d406f846303de)))) (q (q (q (w 0x1e0cd817b05da 0x1c440038967046d 0x5c4002800301e2 0x7942274051820a) (w 0x8dc105826080eb 0x23e08281a50006 0xb9a04cc1110c5d 0x734075409d88e6)) (q (w 0x29e02880050006 0x1d43888219011d 0xc0288291014e 0x10c1498171000a) (w 0x66c01640058006 0x1408280030172 0x14145802f018e 0x47c04c402d84ba))) (q (q (w 0x99c19c846b0032 0x74c050822f03aa 0x2e5c036825d03ce 0x1c10580210e22) (w 0x8dc0bd809d02e2 0xb4082800501fa 0xea00cc0030336 0x64018861b085e)) (q (w 0x2240108711172e 0x82c003809d00da 0x3ec07e823702f6 0x5c407680030336) (w 0x1e0168105000a 0x48400cc23900e1 0xc021802d000e 0x18fc03985b4800f))))) (q (q (q (q (w 0x31c00d825d03c2 0x1400180fd01fe 0x8600d825d000e 0xc0cd807903e5) (w 0x57c0ae808a805b 0x66c07e80ff0422 0x1400181e101da 0x2c201dc0070042)) (q (w 0xb410580890062 0x8440ec81e702a6 0x3b40cd80fd01fe 0xc0038021000a) (w 0x82002c03b020a 0x10c00281210032 0xe00181370006 0x1e62a8005829a))) (q (q (w 0x2d4094832b04fd 0x6c00340198a8e 0x9b410485ee800f 0x6dc433803f0d0e) (w 0x86001815b0956 0x1c010813500bd 0xa010c5290036 0x14a4016c01b0186)) (q (w 0x254c00f817e8063 0x2dc2f780890082 0x12ac43380bb015e 0x8401884b302b6) (w 0x90408280070006 0x8600d80030a52 0x19dc12e811d0005 0xa010c0210036)))) (q (q (q (w 0xf4001403b9972 0x14a408380028083 0x64411a40438036 0x12e429b8953064a) (w 0x21641cb88c080a3 0x1ba4110889705a2 0xc08280510112 0x1c02180210062)) (q (w 0x8e011862e8063 0x8400185290062 0x19bc12e80808063 0xc433f85470006) (w 0x43c33b40218042 0xac010806b0112 0x1e00180070062 0x77412180131741))) (q (q (w 0x5600a86c68027 0x860ac81a90455 0x5c34081930101 0xae003801b0006) (w 0x5640108163040d 0x8400986ce8043 0x32428e86c10c96 0x1124015801b0df6)) (q (w 0x1bec0998003000e 0x52009c01b0006 0x4e00980030df6 0x4c00ac991000d) (w 0x4c12481608027 0x6e00688648027 0x4c0bb810502f1 0x4c0bb8133000e)))))))) (q (q (q (q (q (q (w 0x5dc0998015000e 0x1a00ac0070026 0x8600a849d0e42 0x3400d80fd0c7d) (w 0x542558021004e 0x1e00380130006 0x4840148b4f0665 0x175a009c0070002)) (q (w 0x70200ac5f7062a 0x6e00381010a4e 0x4e00980190191 0x40429380030f42) (w 0x1c545124019800e 0x59409740219382 0x48400c80210072 0x6600d84b3000e))) (q (q (w 0x12c408085270025 0x1c00c82af00aa 0x4b2009c0030036 0x30b400381010a4e) (w 0xb2009c0030026 0x6600381010a4e 0xda40e5844b0865 0x6400381210282)) (q (w 0x74219401b8026 0x12d400d836502ca 0x1c09080130032 0x18b408185da8027) (w 0x2f403284090c5e 0x186c00c80690656 0x6e00980070202 0x176a00cc019031a)))) (q (q (q (w 0x18b43f880190356 0x6c00b802900a6 0x1c00081010026 0x2f4111813e800f) (w 0x9d2009c00700d2 0x19c00380cd01da 0x6600382650006 0x6e2978b950175)) (q (w 0x276200ec08d0191 0x9e10e82c30652 0x15c665820f0e2d 0x32e4046807e8057) (w 0x9a016c00310ce 0x322013c35301da 0xa0c06440319996 0x14608c862e8087))) (q (q (w 0x1a0401dc1390075 0xec02740558cd6 0x4e4013405f800e 0x9e003805f0cde) (w 0xb403f816f00ad 0xc433800700aa 0x6c01383390112 0xc01380890672)) (q (w 0x1a1c0a8868e8037 0x9e297800310ce 0x4c013812b0061 0x6c08080530a5e) (w 0x43200dc00310ce 0x940018867000e 0x6c3af800310ce 0x9e59280928037))))) (q (q (q (q (w 0xb600d80010031 0x1c0c580270339 0xb6016861a804f 0x640c582d51741) (w 0x40038027012a 0x6c01680278006 0xc60038274805b 0x6c01880a30031)) (q (w 0x6c182802d0156 0x13200dc00310ce 0x42a016c00701aa 0x19e42f886c709ca) (w 0x1a14004868c8063 0x4545d085e50cd6 0x1c10940098112 0x10044dd873a809b))) (q (q (w 0x6c03582b3111e 0x48c3424055800e 0x6c422240578cd6 0xf401780d70812) (w 0xc04a80550e0e 0x36c00d832f04ca 0x12d4026403d800e 0x1ea01ec01b007a)) (q (w 0x27c1a58225003e 0x276c1f582df1502 0x12e4159819f0812 0x6c0038003030a) (w 0x24018401f807a 0xf40448003003e 0x1c00d832f04ca 0x12d400381728013)))) (q (q (q (w 0x158a00fc0090036 0x11407d8285014a 0xbfc1a5807d0296 0xfac5fb8493044a) (w 0x257c0cf840913be 0xacc0378453007a 0x7c00d84b5000e 0x19da004c0130012)) (q (w 0x4e25585ef00ee 0xc0cc85490d0d 0x994004868f0ee6 0x7e003801b065e) (w 0xc600381b30035 0x10c001802b00fd 0x99400480310112 0x7c003801b065e))) (q (q (w 0x9940d987048057 0xc600d8007065e 0x17bc33b819502cd 0x1c197826505d2) (w 0xf600184ab0972 0x30c01e83390025 0xc018802b0aea 0x7c00d832f04ca)) (q (w 0x1d7c0284013800e 0x2400180130c4e 0x1c00d832f04ca 0x4c00481128027) (w 0x60403f402b800e 0xcbc13287070006 0xac0448043000e 0x1c1c00f81150012)))))) (q (q (q (q (q (w 0x6c19782650026 0x2bc03b402b800e 0xac25786750bda 0x994009801f0006) (w 0xae003801b065e 0xc662f82410005 0x99400987070056 0x24003801b065e)) (q (w 0x17bc25580488027 0x400480031996 0x1c00d832f04ca 0x8c009801f0256) (w 0x2400980010e0a 0x6c19782650006 0x1c10b4009800e 0x35c20481268027))) (q (q (w 0x24003802915ea 0x7e04886ba8037 0xea00ec7550039 0x5c00e8009002e) (w 0x2400188670036 0x19bc02782aa803b 0x240018017003a 0x1d7c012401d800e)) (q (w 0x6c0048017003a 0x4c00dc00310ce 0xc43580ee8027 0x17b200ec0170e0e) (w 0x83c00e849b127e 0x69c06b80bf015a 0x8b42c48029087a 0xf5c01780070012)))) (q (q (q (w 0x2542c480d70786 0x5c014843d0496 0x12d4009809709fe 0x2400d8007045a) (w 0x24116849d03a2 0x8aa00ec0070026 0x8e004800301f2 0x7433a893f0cf9)) (q (w 0x8c0b683c307ae 0x10f4125809709fe 0xa42c484b5012a 0x2400b8007045a) (w 0x7a00dc0130036 0x332c057820f0c8a 0xc2b98c5f005e 0x1200ec01b0026))) (q (q (w 0x2400b80130e0e 0x6c1418005803a 0x12bc0648009002e 0x4c38380050cea) (w 0x1600480170006 0x2c0ba80590109 0xdb416880350616 0x28ec0318001116a)) (q (w 0x140908021025e 0x39411540018012 0x28ec13884050002 0x1c0018021025e) (w 0x600480050242 0x36c00081690135 0x3a40444005800e 0x2e11f85908013))))) (q (q (q (q (w 0x4e252826f1891 0x129200dc513118d 0x1dec001401d8292 0x186439180308043) (w 0x1c04082648047 0x6cc07140258006 0x1024000800707c6 0x1c10b816e8057)) (q (w 0x3742164031805e 0xf8c06d80d716e2 0x2401ac001000e 0x1a14204819f02d6) (w 0x15cc00380030cd6 0x26018802f041e 0xf5c47480f515e9 0x2dc65c801b027a))) (q (q (w 0xbc10785730006 0x67c01a80890002 0x6e2048031000e 0xc58e847f1535) (w 0xd6c0b740358aea 0x19e45af88e907d2 0x233433e8675006a 0x10240cf801b0cee)) (q (w 0x1e8c01780070006 0x2600480310002 0x65a00dc1890d0d 0x1c01682a901fe) (w 0x1e7a017c0870002 0x184c19580150a92 0x22405b80e10026 0x344001801d005e)))) (q (q (q (w 0x2400d82830002 0x16c041808c8027 0x312405b897b1972 0x740258ba10112) (w 0xa0c00d8013087a 0x2600380030012 0x1e8c2df8ac90c59 0x2430d861918be)) (q (w 0x3a004c0010006 0xacc02d805d0f86 0x2dc01080bb001a 0x43d180090006) (w 0x2240038409044a 0x19da006c02b0e0a 0xac382800d023a 0x302006c0090006))) (w 0x24001800d0f76 0x16fc0ed80b0801b 0xc3d1800d0c36 0xd8002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,46),(2,14497276051),(3,115),(4,105565331087392),(5,35967941457989170121400334),(6,139101107306528),(8,13893116057),(11,1581239),(12,12281184287),(15,138553901146214),(17,16912924702),(18,12281921654),(19,14429904961),(20,16980295873),(22,15503909018),(25,118208238657650),(27,9298023804337251549216),(28,16174547097),(31,648579372391063567),(32,8188248177),(35,34156213151710491630100497),(37,138553633464434),(41,12214255649),(43,8486367065098595188800),(48,4169428079254035619857),(52,12886179873),(68,14362787926),(70,138552290533454),(97,131949583581231),(98,1581213),(100,8188248174),(103,131951865233441),(131,113257885909039),(157,9297978735907599286286),(171,124804368777350),(193,69518547799088997847130142),(194,16577781874),(198,16174817433),(223,1286177),(235,8486204891525571403793),(285,1035927979517992976),(314,12282183794),(321,138550679920694),(386,1499259),(394,1253521),(473,36574175471421786570547247),(474,76168082528838222520647708),(498,702640713820807199),(562,1040450275608043655),(808,14362271774),(898,14362787959),(989,15435948079),(1202,16510673103),(1224,16175128759),(1373,113259361722383),(1450,15436013598),(1551,6715092272221681606670),(1572,138554572234864),(1583,16912441374),(1639,138548129783824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1401680ff02ad 0x1c1f1804b08ca 0x2406140058002 0x40a280390006) (w 0x12ac01f8c1e801f 0x224382800f0192 0x340048003000a 0x3e18a8000800b)) (q (w 0x143dd800900ad 0x2c01b40138006 0x32411d805d03b6 0x34004800f0026) (w 0x8c00180050f76 0x6fc0344005801a 0x2600c8005800a 0x2403480fb04e9))) (q (q (w 0x102004c007000a 0x264431480270ca2 0x2430d8005060a 0x2c5aa80248017) (w 0x1600283050012 0x12004c0610c05 0x11c141400b818a 0x333c62f801f1892)) (q (w 0x3600280170006 0x6144b28abb0275 0xcc04480290006 0x400b8147062a) (w 0x6340068007000a 0x51c18a80330052 0x15d40028001000e 0x77c1da83e4801b)))) (q (q (q (w 0x333c62f812506aa 0xc0c28965011a 0x51c18a80330052 0x2c00680cf000e) (w 0x3e0008005031a 0x1722009c1d70b99 0xcc04485d50766 0x40038147062a)) (q (w 0x560018005002e 0xc00a81250011 0x1c0a380330112 0x634067801700a6) (w 0xc54006800f0026 0x26002800b0002 0x4600280110001 0x3c00481830c3d))) (q (q (w 0x634001800d019e 0xc5401980890016 0x5c0008007028e 0x440838011000a) (w 0x1c00180330e0a 0x40028147002e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h79 h93 h94 h95 h97 h109 h111 h112 h114 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1225,Z2348,Z3946⟩,⟨Z402,Z1432,Z2720,Z4067⟩,⟨Z671,(R u98 Z1828 98),Z2966,Z671⟩,⟨Z966,Z2093,(R u63 Z3244 63),Z966⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1274 93),(R u63 Z2401 63),(R Z3970 u79 79)⟩,⟨Z495,Z1520,(R u63 Z2811 63),Z4113⟩,⟨Z777,(R u98 Z1936 98),(R u63 Z3024 63),Z777⟩,⟨(R u93 Z1051 93),(R u98 Z2157 98),Z3493,(R u93 Z1051 93)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1363 u155 155),(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z4007 u117 117)⟩,⟨Z548,(R (R Z1657 u95 95) u128 128),Z2859,(R (R Z4160 u117 117) u124 124)⟩,⟨(R u112 Z819 112),Z1996,(R Z3093 u188 188),(R u112 Z819 112)⟩,⟨Z1156,Z2205,Z3899,Z1156⟩⟩,⟨⟨Z310,(R Z1390 u95 95),Z2642,(R Z4029 u117 117)⟩,⟨Z610,Z1779,Z2919,Z610⟩,⟨(R u82 Z906 82),Z2043,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u82 Z906 82)⟩,⟨Z1197,(R u112 Z2254 112),Z3922,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1229,(R u112 (R u109 Z2358 109) 112),(R Z3956 u117 117)⟩,⟨(R u1 Z420 1),(R Z1446 u124 124),(R Z2726 u181 181),Z4075⟩,⟨(R Z718 u94 94),(R u98 Z1839 98),Z2978,(R Z718 u94 94)⟩,⟨(R u18 Z985 18),(R u109 Z2102 109),(R u127 Z3257 127),(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R u18 Z1290 18),(R u112 Z2476 112),(R Z3977 u79 79)⟩,⟨(R Z509 u66 66),(R u63 Z1571 63),(R u63 Z2820 63),Z4121⟩,⟨Z782,(R u98 Z1943 98),(R u63 Z3031 63),Z782⟩,⟨Z1076,Z2166,Z3560,Z1076⟩⟩,⟨⟨(R u65 Z232 65),Z1369,Z2594,Z4012⟩,⟨(R Z560 u79 79),(R u34 (R Z1729 u2 2) 34),(R Z2884 u184 184),Z4164⟩,⟨(R u112 Z823 112),(R Z2008 u111 111),(R u63 Z3126 63),(R u112 Z823 112)⟩,⟨Z1167,Z2212,Z3906,Z1167⟩⟩,⟨⟨Z329,Z1400,Z2646,Z4033⟩,⟨Z614,Z1789,(R Z2938 u185 185),Z614⟩,⟨Z917,Z2047,(R u63 Z3232 63),Z917⟩,⟨Z1210,(R u112 Z2267 112),Z3928,Z1210⟩⟩⟩,⟨⟨⟨Z88,(R Z1256 u29 29),(R u109 Z2365 109),Z3960⟩,⟨(R u65 Z443 65),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2794,Z4097⟩,⟨(R Z722 u94 94),(R u109 Z1880 109),Z3010,(R Z722 u94 94)⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),(R u63 Z3268 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z176,(R u82 Z1322 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3981⟩,⟨Z519,(R Z1629 u160 160),(R u63 Z2826 63),Z4147⟩,⟨Z789,(R Z1979 u167 167),(R u127 Z3055 127),Z789⟩,⟨(R u82 Z1115 82),(R Z2191 u171 171),Z3651,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1376,(R Z2620 u179 179),Z4016⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2901,Z565⟩,⟨(R u82 (R u65 Z859 65) 82),Z2017,Z3196,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1177 u95 95),(R Z2219 u111 111),Z3914,(R Z1177 u95 95)⟩⟩,⟨⟨Z336,Z1412,Z2671,Z4039⟩,⟨Z620,(R Z1793 u97 97),Z2954,Z620⟩,⟨Z950,(R u112 Z2054 112),(R u63 Z3236 63),Z950⟩,⟨Z1214,(R u109 Z2311 109),Z3936,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u93 Z1267 93),(R u112 Z2370 112),(R Z3964 u79 79)⟩,⟨(R u65 Z450 65),Z1514,(R (R Z2802 u114 114) u117 117),(R Z4109 u117 117)⟩,⟨(R Z747 u143 143),(R (R Z1901 u97 97) u117 117),(R (R Z3017 u114 114) u124 124),(R Z747 u143 143)⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),Z3324,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1334 82),Z2499,Z3988⟩,⟨Z541,(R (R Z1653 u94 94) u95 95),(R u127 Z2849 127),(R Z4156 u124 124)⟩,⟨Z815,Z1985,(R u127 Z3062 127),Z815⟩,⟨(R Z1151 u151 151),Z2198,Z3800,(R Z1151 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1383,Z2632,Z4022⟩,⟨Z597,Z1765,(R Z2909 u128 128),Z597⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2039 112),(R Z3200 u190 190),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2233,Z3918,Z1182⟩⟩,⟨⟨(R Z348 u79 79),Z1423,(R (R Z2695 u114 114) u124 124),Z4046⟩,⟨(R u109 Z653 109),(R u34 Z1802 34),(R Z2961 u125 125),(R u109 Z653 109)⟩,⟨Z961,Z2060,(R u63 Z3240 63),Z961⟩,⟨Z1218,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3940 u79 79),Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,Z2349,Z3949⟩,⟨Z404,Z1437,(R Z2721 u181 181),Z4068⟩,⟨Z681,(R u98 Z1829 98),Z2968,Z681⟩,⟨Z967,Z2094,(R u63 Z3245 63),Z967⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R u63 Z2402 63),(R Z3973 u79 79)⟩,⟨Z498,(R u63 Z1560 63),(R u63 Z2814 63),Z4118⟩,⟨Z778,(R u98 Z1937 98),(R u63 Z3025 63),Z778⟩,⟨(R u93 Z1057 93),(R u98 Z2160 98),Z3495,(R u93 Z1057 93)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1364 u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4008 u117 117)⟩,⟨Z554,(R u34 (R u1 Z1663 1) 34),(R Z2880 u184 184),(R Z4161 u117 117)⟩,⟨Z820,Z1997,(R Z3094 u188 188),Z820⟩,⟨Z1158,Z2206,Z3900,Z1158⟩⟩,⟨⟨Z314,(R Z1392 u95 95),Z2643,Z4030⟩,⟨Z611,Z1780,(R Z2933 u185 185),Z611⟩,⟨(R u82 Z907 82),Z2044,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u82 Z907 82)⟩,⟨Z1200,(R u112 Z2256 112),Z3923,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1231,(R u112 (R u109 Z2359 109) 112),Z3957⟩,⟨(R u1 Z426 1),(R u93 Z1490 93),Z2753,Z4076⟩,⟨Z719,(R u98 Z1840 98),Z2997,Z719⟩,⟨(R u82 Z997 82),(R u109 Z2103 109),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z158,(R u18 Z1297 18),(R u112 Z2479 112),(R Z3978 u79 79)⟩,⟨(R Z510 u66 66),(R u63 Z1572 63),(R u63 Z2821 63),(R Z4122 u124 124)⟩,⟨Z783,(R u98 Z1944 98),(R u63 Z3035 63),Z783⟩,⟨(R u82 Z1103 82),Z2170,Z3613,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R Z2615 u179 179),(R Z4013 u124 124)⟩,⟨(R Z561 u79 79),(R u98 Z1735 98),Z2888,(R Z4165 u124 124)⟩,⟨(R Z824 u79 79),(R Z2009 u111 111),(R u63 Z3135 63),(R Z824 u79 79)⟩,⟨Z1168,Z2216,Z3907,Z1168⟩⟩,⟨⟨Z330,Z1401,Z2647,Z4035⟩,⟨Z615,Z1790,Z2941,Z615⟩,⟨Z935,(R u112 Z2051 112),(R u63 Z3233 63),Z935⟩,⟨Z1211,(R Z2273 u124 124),Z3929,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1260 u29 29),(R u112 Z2367 112),(R Z3961 u79 79)⟩,⟨(R u65 Z446 65),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2795,Z4101⟩,⟨(R Z723 u94 94),Z1882,(R (R Z3012 u114 114) u124 124),(R Z723 u94 94)⟩,⟨(R u82 Z1007 82),Z2117,(R u63 Z3269 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3982⟩,⟨Z522,(R Z1630 u160 160),(R u127 Z2837 127),(R Z4153 u117 117)⟩,⟨Z791,(R Z1982 u167 167),(R u127 Z3056 127),Z791⟩,⟨(R Z1126 u94 94),(R Z2193 u171 171),Z3704,(R Z1126 u94 94)⟩⟩,⟨⟨Z293,Z1377,Z2628,Z4017⟩,⟨(R Z591 u140 140),Z1746,Z2904,(R Z591 u140 140)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2018,Z3197,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1179 u95 95),(R Z2221 u111 111),Z3915,(R Z1179 u95 95)⟩⟩,⟨⟨Z342,Z1413,Z2679,Z4042⟩,⟨(R u93 Z650 93),(R Z1794 u97 97),Z2958,(R u93 Z650 93)⟩,⟨Z951,(R u112 Z2055 112),(R u63 Z3237 63),Z951⟩,⟨Z1215,(R u109 Z2320 109),Z3937,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u93 Z1268 93),(R u112 Z2371 112),(R Z3966 u79 79)⟩,⟨(R u65 Z452 65),Z1515,(R (R Z2804 u114 114) u117 117),Z4110⟩,⟨(R Z748 u143 143),Z1905,Z3018,(R Z748 u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3325,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1337 u94 94),Z2511,Z3994⟩,⟨Z542,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2850 127),Z4157⟩,⟨(R u112 Z816 112),Z1987,(R u127 Z3063 127),(R u112 Z816 112)⟩,⟨(R Z1153 u151 151),Z2199,Z3895,(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1387,Z2633,Z4023⟩,⟨Z598,Z1770,(R Z2910 u128 128),Z598⟩,⟨(R u82 Z901 82),Z2040,(R Z3201 u190 190),(R u82 Z901 82)⟩,⟨Z1190,Z2243,(R Z3919 u79 79),Z1190⟩⟩,⟨⟨Z384,Z1425,(R (R Z2697 u114 114) u124 124),Z4047⟩,⟨(R u109 (R u93 Z654 93) 109),(R u34 Z1811 34),(R Z2963 u125 125),(R u109 (R u93 Z654 93) 109)⟩,⟨Z962,Z2064,(R u63 Z3241 63),Z962⟩,⟨Z1222,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3942,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,(R u112 (R u109 Z2356 109) 112),Z3950⟩,⟨Z405,(R Z1442 u124 124),(R Z2722 u181 181),Z4073⟩,⟨Z687,(R u98 Z1836 98),Z2969,Z687⟩,⟨Z969,(R u109 Z2096 109),(R u63 Z3246 63),Z969⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1280 93),(R u112 Z2472 112),(R Z3975 u79 79)⟩,⟨(R Z506 u66 66),(R u63 Z1562 63),(R u63 Z2815 63),(R Z4119 u117 117)⟩,⟨Z779,(R u98 Z1938 98),(R u63 Z3029 63),Z779⟩,⟨(R u93 Z1063 93),(R u98 Z2161 98),Z3496,(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1366 u155 155),(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨Z558,(R u34 (R u1 Z1668 1) 34),(R Z2881 u184 184),Z4162⟩,⟨(R u112 Z821 112),(R Z2005 u111 111),(R Z3096 u188 188),(R u112 Z821 112)⟩,⟨Z1159,Z2210,Z3901,Z1159⟩⟩,⟨⟨Z317,(R Z1393 u95 95),Z2644,Z4031⟩,⟨Z612,Z1781,(R Z2934 u185 185),Z612⟩,⟨(R u82 Z910 82),(R u112 Z2045 112),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u82 Z910 82)⟩,⟨Z1201,Z2258,Z3925,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1234,(R u109 Z2361 109),Z3958⟩,⟨(R u65 Z440 65),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2755,(R Z4077 u124 124)⟩,⟨(R Z720 u94 94),Z1850,Z2998,(R Z720 u94 94)⟩,⟨(R u82 Z998 82),Z2106,(R u63 Z3265 63),(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R u18 Z1299 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3979 u79 79) u124 124)⟩,⟨Z512,(R u63 Z1573 63),(R u63 Z2823 63),Z4123⟩,⟨Z785,(R u98 Z1948 98),(R u63 Z3036 63),Z785⟩,⟨(R u82 Z1109 82),Z2175,Z3639,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1371,(R Z2616 u179 179),(R Z4014 u124 124)⟩,⟨(R Z563 u79 79),(R u98 Z1736 98),Z2889,Z4166⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2010 u111 111),Z3177,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1171,(R Z2217 u111 111),Z3912,Z1171⟩⟩,⟨⟨Z332,Z1404,Z2652,Z4036⟩,⟨Z618,Z1791,Z2942,Z618⟩,⟨Z948,(R u112 Z2052 112),(R u63 Z3234 63),Z948⟩,⟨Z1212,(R u109 Z2307 109),Z3934,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u93 Z1262 93),(R u112 Z2368 112),(R Z3962 u79 79)⟩,⟨(R u65 Z447 65),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2799,Z4103⟩,⟨(R Z745 u143 143),(R u109 Z1887 109),(R (R Z3013 u114 114) u124 124),(R Z745 u143 143)⟩,⟨(R u82 Z1008 82),(R u34 Z2122 34),(R u63 Z3271 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z186,(R u82 Z1328 82),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3983⟩,⟨Z525,(R Z1631 u160 160),(R u127 Z2840 127),Z4154⟩,⟨Z794,(R Z1983 u167 167),(R u127 Z3057 127),Z794⟩,⟨Z1129,(R Z2195 u171 171),Z3756,Z1129⟩⟩,⟨⟨(R Z295 u66 66),Z1381,Z2629,Z4019⟩,⟨Z592,Z1752,(R Z2906 u128 128),Z592⟩,⟨(R u82 (R u65 Z864 65) 82),Z2021,(R Z3198 u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1180 u95 95),(R Z2222 u111 111),(R Z3916 u124 124),(R Z1180 u95 95)⟩⟩,⟨⟨Z345,Z1414,Z2680,Z4044⟩,⟨(R u109 Z651 109),(R Z1795 u97 97),(R Z2959 u125 125),(R u109 Z651 109)⟩,⟨Z952,Z2056,(R u63 Z3238 63),Z952⟩,⟨Z1216,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3938 u124 124),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1271,Z2374,(R Z3967 u79 79)⟩,⟨Z455,Z1516,Z2806,Z4111⟩,⟨(R Z749 u143 143),(R u34 Z1911 34),(R u63 Z3019 63),(R Z749 u143 143)⟩,⟨Z1021,(R u98 Z2152 98),Z3327,Z1021⟩⟩,⟨⟨(R u1 Z211 1),Z1341,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3996⟩,⟨Z546,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2852 127),(R Z4158 u117 117)⟩,⟨Z817,Z1988,(R Z3068 u124 124),Z817⟩,⟨(R Z1154 u151 151),Z2200,Z3896,(R Z1154 u151 151)⟩⟩,⟨⟨Z308,(R Z1388 u95 95),Z2640,Z4026⟩,⟨Z601,Z1777,(R Z2911 u128 128),Z601⟩,⟨(R u82 Z902 82),Z2041,Z3220,(R u82 Z902 82)⟩,⟨Z1191,(R u112 Z2250 112),Z3920,Z1191⟩⟩,⟨⟨Z387,Z1426,(R (R Z2699 u114 114) u124 124),(R Z4048 u124 124)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u98 Z1826 98),(R Z2964 u125 125),(R u109 (R u93 Z663 93) 109)⟩,⟨Z963,(R Z2086 u45 45),(R u63 Z3242 63),Z963⟩,⟨Z1223,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3943,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1228,(R u112 (R u109 Z2357 109) 112),Z3955⟩,⟨(R u1 Z417 1),(R Z1444 u124 124),(R Z2724 u181 181),(R Z4074 u117 117)⟩,⟨Z690,(R u98 Z1837 98),Z2977,Z690⟩,⟨Z970,(R u109 Z2097 109),(R (R u63 Z3247 63) u191 191),Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u112 Z2474 112),(R (R Z3976 u79 79) u117 117)⟩,⟨(R Z507 u66 66),(R u63 Z1563 63),(R u63 Z2817 63),Z4120⟩,⟨Z780,(R u98 Z1942 98),(R u63 Z3030 63),Z780⟩,⟨(R Z1072 u117 117),(R u98 Z2163 98),Z3559,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1367 u155 155),(R u34 (R u18 Z2561 18) 34),Z4011⟩,⟨(R Z559 u79 79),(R u34 (R u1 Z1669 1) 34),(R Z2883 u184 184),(R Z4163 u124 124)⟩,⟨(R u112 Z822 112),(R Z2006 u111 111),(R u63 Z3125 63),(R u112 Z822 112)⟩,⟨Z1161,Z2211,Z3903,Z1161⟩⟩,⟨⟨Z320,Z1394,Z2645,(R Z4032 u124 124)⟩,⟨Z613,Z1782,(R Z2935 u185 185),Z613⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 Z2046 112),(R (R Z3228 u94 94) u125 125),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1202,(R u112 Z2262 112),Z3926,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1235,(R u109 Z2363 109),(R Z3959 u124 124)⟩,⟨(R u65 Z441 65),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2793,Z4078⟩,⟨(R Z721 u94 94),Z1852,Z3001,(R Z721 u94 94)⟩,⟨(R u82 Z999 82),(R u109 Z2109 109),(R u63 Z3266 63),(R u82 Z999 82)⟩⟩,⟨⟨Z175,(R u82 Z1316 82),(R u112 (R Z2483 u111 111) 112),(R Z3980 u79 79)⟩,⟨Z518,Z1606,(R u63 Z2824 63),(R Z4143 u117 117)⟩,⟨Z788,Z1958,(R u63 Z3037 63),Z788⟩,⟨(R u82 Z1114 82),Z2179,Z3641,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1375,(R Z2619 u179 179),Z4015⟩,⟨(R Z564 u79 79),(R u98 Z1739 98),Z2898,(R Z4167 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,Z3187,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1176 u95 95),(R Z2218 u111 111),(R Z3913 u117 117),(R Z1176 u95 95)⟩⟩,⟨⟨Z333,Z1407,Z2665,Z4038⟩,⟨Z619,Z1792,Z2948,Z619⟩,⟨Z949,Z2053,(R u63 Z3235 63),Z949⟩,⟨Z1213,(R u109 Z2309 109),(R Z3935 u117 117),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1264,(R u112 Z2369 112),(R Z3963 u79 79)⟩,⟨(R u65 Z449 65),Z1513,(R (R Z2800 u114 114) u117 117),Z4108⟩,⟨(R Z746 u143 143),(R u109 Z1893 109),(R (R Z3015 u114 114) u124 124),(R Z746 u143 143)⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),(R u63 Z3273 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1329 82),Z2488,Z3984⟩,⟨Z531,Z1649,(R u127 Z2841 127),Z4155⟩,⟨Z814,(R Z1984 u167 167),(R u127 Z3061 127),Z814⟩,⟨Z1139,(R Z2196 u171 171),Z3774,Z1139⟩⟩,⟨⟨(R Z296 u66 66),Z1382,Z2630,Z4020⟩,⟨Z596,Z1763,(R Z2907 u128 128),Z596⟩,⟨(R u82 (R u65 Z866 65) 82),Z2030,(R Z3199 u190 190),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1181 u95 95),Z2223,Z3917,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z347 u79 79),Z1421,Z2692,(R Z4045 u117 117)⟩,⟨(R u93 Z652 93),(R Z1796 u97 97),(R Z2960 u125 125),(R u93 Z652 93)⟩,⟨Z960,(R u112 Z2057 112),(R u63 Z3239 63),Z960⟩,⟨Z1217,(R (R u109 Z2324 109) u111 111),Z3939,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u93 Z1273 93),(R u63 Z2399 63),(R Z3969 u79 79)⟩,⟨Z488,Z1519,(R u63 Z2808 63),(R Z4112 u124 124)⟩,⟨(R Z750 u143 143),(R u98 Z1932 98),(R u63 Z3023 63),(R Z750 u143 143)⟩,⟨Z1023,(R u98 Z2154 98),Z3328,Z1023⟩⟩,⟨⟨(R u65 Z221 65),Z1351,(R (R Z2538 u97 97) u114 114),Z4006⟩,⟨Z547,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2855 u117 117),(R Z4159 u117 117)⟩,⟨(R u112 Z818 112),Z1991,(R Z3092 u188 188),(R u112 Z818 112)⟩,⟨(R Z1155 u151 151),Z2204,(R Z3897 u79 79),(R Z1155 u151 151)⟩⟩,⟨⟨Z309,(R Z1389 u95 95),Z2641,Z4028⟩,⟨Z607,Z1778,Z2912,Z607⟩,⟨(R u82 Z903 82),(R u112 Z2042 112),(R (R Z3224 u125 125) u128 128),(R u82 Z903 82)⟩,⟨Z1192,Z2253,Z3921,Z1192⟩⟩,⟨⟨Z388,Z1428,Z2709,Z4049⟩,⟨(R u109 (R u93 Z664 93) 109),(R u98 Z1827 98),Z2965,(R u109 (R u93 Z664 93) 109)⟩,⟨Z964,(R u109 Z2091 109),(R u63 Z3243 63),Z964⟩,⟨Z1224,Z2329,Z3944,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
