import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2576111 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159127523406) (lf 155655) (lf 155655)) (lf 129204361732267) (lf 53331750363153) (lf 70926621024345)) (node (lf 25840603766799) (lf 63225878437907) (lf 1117015867454554312) (lf 3211609)) (node (lf 3246771085906328846344) (lf 12550840477) (lf 63229100089443) (lf 113260167282716)) (node (lf 123708011454609) (lf 14564335817) (lf 1062978719843958954) (lf 128654538260526))) (node (node (node (lf 13355786375) (lf 16643981398) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 63228026216531) (lf 8255332411)) (node (lf 1187857) (lf 7852204085) (lf 51133398294557) (lf 3277185)) (node (lf 50029859676187) (lf 70373106647072) (lf 65427989127239) (lf 1597470)) (node (lf 1876137) (lf 129206509461643) (lf 1076488969238724782) (lf 12214730806))) (node (node (node (lf 110512261243017) (lf 15435874405) (lf 110512261243017) (lf 110512261243017)) (lf 792729753094504590) (lf 16443449557) (lf 1949918)) (node (lf 10403094675) (lf 12282380454) (lf 6510338135) (lf 126453501706256)) (node (lf 14832345237) (lf 1679561) (lf 1071984270166769830) (lf 12483584058)) (node (lf 100616656707719) (lf 14027432077) (lf 134706483716307) (lf 136351925076026))) (node (node (node (lf 7453250302387237781643) (lf 136355146301546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 66526963769431) (lf 3326245)) (node (lf 117110136316053) (lf 66524816023577) (lf 4722803383716452892704) (lf 10201284632)) (node (lf 35736342732817) (lf 127007486189767) (lf 1925227) (lf 16241279011)) (node (lf 11879653513) (lf 8191291231262545068174) (lf 16712114389) (lf 704579)))) (node (node (node (node (lf 1335431) (lf 128656685744206) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 101553310987325458780586000) (lf 4722911483303528562744)) (node (lf 25840603750407) (lf 133602945179827) (lf 1117015867454455960) (lf 3260771)) (node (lf 88520954929289) (lf 1532061) (lf 8634112179769926238370) (lf 15369207836)) (node (lf 319523) (lf 14564270217) (lf 13429734148748914294828) (lf 102266795671606))) (node (node (node (lf 11208417415) (lf 15435874394) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 133604958691475) (lf 16443613405)) (node (lf 114908697043081) (lf 1482901) (lf 12839352759550854397980) (lf 9663922192)) (node (lf 102814874558603) (lf 581699) (lf 531481937547378726) (lf 15033171998)) (node (lf 1026919682631073954) (lf 1679437) (lf 62129454063665) (lf 12482797626))) (node (node (node (lf 1138699) (lf 917605) (lf 1138699) (lf 1138699)) (lf 1071952929991475342) (lf 16443416725) (lf 8657969249)) (node (lf 12013723795) (lf 100617260679318) (lf 6376087631) (lf 136349106503696)) (node (lf 18144022470673) (lf 1876173) (lf 62129454243913) (lf 13825761358)) (node (lf 127005875364007) (lf 1695823) (lf 134156727894226) (lf 12885606464))) (node (node (lf 42333143965709) (lf 106114751766673) (lf 66526426882073) (lf 3350935)) (node (lf 30238650343447) (lf 67074169126954) (lf 123710025179345) (lf 126454038577176)) (node (lf 53328528744465) (lf 927851487757353094) (lf 549498535348355114) (lf 100067235512366)) (node (lf 1400875) (lf 8781650092016033906830) (lf 8121147507) (lf 15033983072)))) (node (node (node (node (lf 1597579) (lf 737366) (lf 1597579) (lf 1597579)) (lf 8633913991695816810658) (lf 114912858284177) (lf 136905574121688)) (node (lf 96216999387271) (lf 133603213631667) (lf 4501428942933745877066) (lf 3244397)) (node (lf 720660063086346376) (lf 1581229) (lf 860261) (lf 133051376877596)) (node (lf 1368227) (lf 50033081294923) (lf 15906480301) (lf 113261912113206))) (node (node (node (lf 1122313) (lf 16643981402) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 5973385299) (lf 16376496348)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 15101305037) (lf 102264245534736)) (node (lf 144131132739452940) (lf 1630403) (lf 128108608643271) (lf 15704342558)) (node (lf 30239724199943) (lf 7315529805) (lf 576522881958805552) (lf 12482986042))) (node (node (node (lf 11476770955) (lf 16643981413) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 65426781003847) (lf 3162371)) (node (lf 14161436819) (lf 35737953558553) (lf 6375989279) (lf 95667712540696)) (node (lf 35736342749209) (lf 47834058006599) (lf 136904835915977) (lf 15033172003)) (node (lf 8486285992611741450374) (lf 423382350740111374) (lf 2007157) (lf 15369502784))) (node (node (lf 112709673787531) (lf 864788446778294416) (lf 103972048106303450790821912) (lf 3260741)) (node (lf 47832447049751) (lf 12550824107) (lf 123709890961569) (lf 136349643374616)) (node (lf 106113677893785) (lf 5436416071) (lf 130307900334283) (lf 13087653934)) (node (lf 58826892337163) (lf 44535523123217) (lf 7986896999) (lf 15705071722)))) (node (node (node (node (lf 2582715319200744800263) (lf 15435874390) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1417261) (lf 941365585509941392) (lf 16712007896)) (node (lf 113811198697607) (lf 8929061901273753084066) (lf 1810525) (lf 3309941)) (node (lf 972865490711134344) (lf 864793395117523100) (lf 1908965) (lf 12214255646)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 16040943791) (lf 12214640694))) (node (node (node (lf 92919001325703) (lf 128657893703776) (lf 92919001325703) (lf 92919001325703)) (lf 26391433494542) (lf 14832804051) (lf 1007735)) (node (lf 7674638256168252833928) (lf 531455546046595094) (lf 14832738461) (lf 9664380944)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 131407143526567) (lf 11677319203)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 4501537042520553046098) (lf 126456320278586))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 4353854987594686316566) (lf 3293453)) (node (lf 86321931657363) (lf 35737953542169) (lf 4722803383716721393744) (lf 10201096216)) (node (lf 53330676293663) (lf 56630151012359) (lf 1117020816129425608) (lf 15436374118)) (node (lf 3825606697) (lf 113813078204559) (lf 136905641320629) (lf 133053792796736))) (node (node (lf 774704907479523466) (lf 63225878454323) (lf 136904298930377) (lf 3244369)) (node (lf 100065759912082) (lf 12953542837) (lf 1013431976714698912) (lf 100066027552796)) (node (lf 123708011454621) (lf 14027399367) (lf 129207851638955) (lf 123156980039726)) (node (lf 58827831861259) (lf 62128917192781) (lf 7986798647) (lf 16643981379))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825253454) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 62127843385361) (lf 70926621024313)) (node (lf 43432789811215) (lf 92487031301390908245950482) (lf 1008925627771322520) (lf 3244381)) (node (lf 3246879176145877778452) (lf 1532085) (lf 106994141352965631956762658) (lf 10469687324)) (node (lf 864779649611399312) (lf 15638077641) (lf 1071985919098699946) (lf 11677859886))) (node (node (node (lf 10134610055) (lf 15033172058) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 50033618214931) (lf 8255266907)) (node (lf 44531361882121) (lf 1482931) (lf 51133398229021) (lf 3309953)) (node (lf 50031738724379) (lf 576496490189815840) (lf 65427989127207) (lf 13825064990)) (node (lf 1482925) (lf 927853687049044106) (lf 62129722695761) (lf 133053121708086))) (node (node (node (lf 756688309946753158) (lf 15436914790) (lf 756688309946753158) (lf 756688309946753158)) (lf 1071953480082866342) (lf 14564368533) (lf 8658034801)) (node (lf 12013707411) (lf 12282380438) (lf 6510338127) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 1745097) (lf 1071983720075411622) (lf 12885426211)) (node (lf 127005875314855) (lf 15906611405) (lf 134706483716275) (lf 12885450816))) (node (node (node (lf 1155085) (lf 16241279088) (lf 1155085) (lf 1155085)) (lf 106114751783081) (lf 53332287348761) (lf 3211559)) (node (lf 954862087519248530) (lf 1531963) (lf 123710025212121) (lf 123155503644696)) (node (lf 53328528777233) (lf 113812943986823) (lf 58830516477995) (lf 16241680498)) (node (lf 15637815465) (lf 8781587041621250719886) (lf 16712114357) (lf 1597526)))) (node (node (node (node (lf 1597575) (lf 13825343566) (lf 1597575) (lf 1597575)) (lf 129204361715851) (lf 123709085573325) (lf 4722911483303528431672)) (node (lf 43433863667727) (lf 133603213615283) (lf 67626206978131) (lf 3309923)) (node (lf 119307817394327) (lf 12953493661) (lf 8929260084949279064226) (lf 126454307012636)) (node (lf 352291) (lf 15638012041) (lf 15906726093) (lf 105565330604086))) (node (node (node (lf 13355901063) (lf 15704342618) (lf 13355901063) (lf 13355901063)) (lf 1417357) (lf 116562394103954) (lf 2007277)) (node (lf 114910844559497) (lf 2007221) (lf 12839366271999003951132) (lf 10939924496)) (node (lf 85772310036618) (lf 614467) (lf 531481937547149350) (lf 827422)) (node (lf 1368103) (lf 5436448843) (lf 576522881959002192) (lf 13087752250))) (node (node (node (lf 2730307288387953983499) (lf 1876080) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 1450033) (lf 9003002018649834406036) (lf 8657969217)) (node (lf 14161207443) (lf 35737953558581) (lf 6376087583) (lf 85772107743256)) (node (lf 35736342749213) (lf 1876181) (lf 62129454243881) (lf 704547)) (node (lf 127005338427527) (lf 44535523139655) (lf 134156727894194) (lf 12885639232))) (node (node (lf 9887797121270329483274) (lf 106114751733905) (lf 66526963769429) (lf 3178821)) (node (lf 47830836387863) (lf 67074169126938) (lf 123710025179297) (lf 128653061865496)) (node (lf 53330676293657) (lf 1035937878814244998) (lf 549497984988561450) (lf 102266258800686)) (node (lf 32438747504683) (lf 1712209) (lf 8121147495) (lf 1876163)))) (node (node (node (node (lf 1335443) (lf 15033172054) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 123709085573265) (lf 16712106216)) (node (lf 113809185431687) (lf 133602945163411) (lf 4501428942933745877018) (lf 3260781)) (node (lf 7969714099905612644488) (lf 1581213) (lf 893029) (lf 136349911810076)) (node (lf 1400995) (lf 58829979623499) (lf 1067481769849749676) (lf 12214517814))) (node (node (node (lf 13745036271623) (lf 15033213024) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 6241820755) (lf 1056891)) (node (lf 7674638247921714299016) (lf 65424767508531) (lf 123709890863261) (lf 105562780467216)) (node (lf 3394345040695296950284) (lf 1663171) (lf 128108608643239) (lf 917534)) (node (lf 56628540203047) (lf 7315628109) (lf 576522881690370096) (lf 123157785346106))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 62126769446959) (lf 4353854988144777773126) (lf 3187075)) (node (lf 15944596496403) (lf 66524816023607) (lf 15101321423) (lf 100065759117336)) (node (lf 53328528793625) (lf 56630687899719) (lf 136904835915945) (lf 15033720928)) (node (lf 8486322021408760414342) (lf 423381800648753166) (lf 13724904574675183108148) (lf 126456722931776))) (node (node (lf 112710479093899) (lf 1466419) (lf 136904298930389) (lf 3293509)) (node (lf 100615582834835) (lf 12550824091) (lf 123709622460577) (lf 10469228572)) (node (lf 123705863938201) (lf 7047028807) (lf 130307900334251) (lf 113261375242286)) (node (lf 32438747488267) (lf 62128917192783) (lf 7986896983) (lf 917571)))) (node (node (node (node (lf 9597689991) (lf 15704342614) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 1008921229187940496) (lf 136905574121688)) (node (lf 783705509597364358) (lf 8929043885775664726162) (lf 53332555817045) (lf 3252619)) (node (lf 972865490711117960) (lf 1581121) (lf 1941733) (lf 12482723870)) (node (lf 1384611) (lf 129206509478091) (lf 16040911055) (lf 15369420854))) (node (node (node (lf 92919001391241) (lf 15033303136) (lf 92919001391241) (lf 92919001391241)) (lf 25841342136334) (lf 16443416787) (lf 1007711)) (node (lf 1204243) (lf 531454995955236886) (lf 1008927826794610844) (lf 9664413712)) (node (lf 121506572230805) (lf 1646787) (lf 1071984270166999238) (lf 11678277678)) (node (lf 100617059377319) (lf 13758980237) (lf 4501537042520553046066) (lf 128655343566906))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 1777753) (lf 3178789)) (node (lf 117108257235091) (lf 66524816023605) (lf 3579091739248066953248) (lf 13087473688)) (node (lf 18143888220177) (lf 56630687883271) (lf 1117020816129425576) (lf 15704809578)) (node (lf 11879653543) (lf 122609439694991) (lf 16443662549) (lf 136352327729216))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 123709622395033) (lf 3293521)) (node (lf 100065759912070) (lf 12953542829) (lf 1013431976446263456) (lf 102265050841116)) (node (lf 106113677861009) (lf 14564270279) (lf 1071986469458690250) (lf 11677769774)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 7986667575) (lf 16644595832))))) (node (node (node (node (node (lf 1138823) (lf 15369617486) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 62128917192721) (lf 66527500640313)) (node (lf 43433863553039) (lf 102816619602099) (lf 1117015867454554264) (lf 3318163)) (node (lf 3246879176145877778440) (lf 12550774941) (lf 106994141370980030466244642) (lf 10469720092)) (node (lf 1008894837687255184) (lf 14027399305) (lf 1941613) (lf 133052584837166))) (node (node (node (lf 11208351879) (lf 827482) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 63228026183699) (lf 8255266875)) (node (lf 2951695242168969052168) (lf 12148170901) (lf 53332555767837) (lf 83572547584016)) (node (lf 50031738740763) (lf 12953460897) (lf 57731273252903) (lf 704542)) (node (lf 1876141) (lf 1053954476615417994) (lf 70926084186161) (lf 136351656640566))) (node (node (node (lf 900812294115631238) (lf 15704342629) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866318) (lf 16443482325) (lf 8658034785)) (node (lf 14161191059) (lf 100617260679318) (lf 6510338079) (lf 9664593936)) (node (lf 1318945) (lf 1876169) (lf 1908841) (lf 12886237248)) (node (lf 127004935774343) (lf 15906480269) (lf 134706483585203) (lf 13087801408))) (node (node (node (lf 15944059559947) (lf 16643981424) (lf 15944059559947) (lf 15944059559947)) (lf 97318524493969) (lf 66526426882121) (lf 3162411)) (node (lf 1237015) (lf 67623924949035) (lf 123710025212113) (lf 10201374744)) (node (lf 53330676293661) (lf 127007083520135) (lf 549498535348551754) (lf 16643981347)) (node (lf 15637749897) (lf 8781650092566125297806) (lf 136905641074869) (lf 737347)))) (node (node (node (node (lf 1204363) (lf 133054732320846) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 114912858316945) (lf 4722911483302723125304)) (node (lf 96216999387275) (lf 133602810945683) (lf 67626206978123) (lf 3342691)) (node (lf 119307280507017) (lf 1581237) (lf 8929278099347788546210) (lf 128653330300956)) (node (lf 417827) (lf 8560262142083443769480) (lf 15906726061) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 917594) (lf 13356032135) (lf 13356032135)) (lf 1941677) (lf 133055068520594) (lf 2007261)) (node (lf 114910844690577) (lf 16443154581) (lf 15101305045) (lf 95667175669776)) (node (lf 102264984453258) (lf 680003) (lf 531481387455791142) (lf 1875998)) (node (lf 30239724216359) (lf 6241755211) (lf 576522881959002160) (lf 113262180548666))) (node (node (node (lf 9597722763) (lf 16241279077) (lf 9597722763) (lf 9597722763)) (lf 35737416622125) (lf 65426915254355) (lf 8657838145)) (node (lf 12013756563) (lf 31339772813337) (lf 6376054863) (lf 10200793112)) (node (lf 53328528793629) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 1335382)) (node (lf 127005875298439) (lf 423382350740144198) (lf 134156727763122) (lf 123158187999296))) (node (node (lf 86321394720907) (lf 864788446912544936) (lf 66526963769417) (lf 3195205)) (node (lf 47832447000599) (lf 67074169061402) (lf 123710025113761) (lf 10201464856)) (node (lf 53330676293649) (lf 1035941177349128326) (lf 131407546245347) (lf 105564793733166)) (node (lf 58827026571307) (lf 44535523155985) (lf 8121147479) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 827478) (lf 1597587) (lf 1597587)) (lf 8633913990596238000266) (lf 123709085556881) (lf 16712106200)) (node (lf 113811198713999) (lf 133603213598867) (lf 4501428942933745811482) (lf 3309933)) (node (lf 972865490711134356) (lf 1482909) (lf 958565) (lf 1335326)) (node (lf 1466531) (lf 58829979639883) (lf 16040943847) (lf 12214550582))) (node (node (node (lf 40133852274697) (lf 15369764960) (lf 40133852274697) (lf 40133852274697)) (lf 26391433527334) (lf 7852499029) (lf 1056887)) (node (lf 7674638256168252850316) (lf 531455546046693414) (lf 15101304989) (lf 13087408144)) (node (lf 414348759850500116) (lf 1728707) (lf 131407277777063) (lf 16241279006)) (node (lf 56628003266567) (lf 14027432139) (lf 1990771) (lf 12483076154))) (node (node (node (lf 10403045515) (lf 128658296356966) (lf 10403045515) (lf 10403045515)) (lf 62125695688721) (lf 4353854988144777773078) (lf 3326211)) (node (lf 29139004497941) (lf 31339772715033) (lf 15034212558) (lf 102264782405656)) (node (lf 35736342749201) (lf 56630687948871) (lf 128108608430249) (lf 1876131)) (node (lf 1384489) (lf 122609573945487) (lf 16712114419) (lf 128655746220096))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 123709622493337) (lf 3342661)) (node (lf 100615582834823) (lf 12550758555) (lf 1013431976714764496) (lf 10940022812)) (node (lf 106113677893777) (lf 5973352521) (lf 130307900137643) (lf 11677646894)) (node (lf 58827831894059) (lf 53331750412305) (lf 7986896951) (lf 1597552)))) (node (node (node (node (lf 10134560903) (lf 917590) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 1728595) (lf 8255332459)) (node (lf 927820697673220230) (lf 8929061900174174208146) (lf 53332555817037) (lf 3187075)) (node (lf 17044376608787) (lf 70373106712624) (lf 2007269) (lf 12885426206)) (node (lf 1417385) (lf 113813212455051) (lf 16040911023) (lf 126456051843126))) (node (node (node (lf 110511187435657) (lf 133055940280416) (lf 110511187435657) (lf 110511187435657)) (lf 97318524477583) (lf 14295916693) (lf 70376932425822)) (node (lf 3025491222364862709779) (lf 100617327796375) (lf 1826911) (lf 123154966773776)) (node (lf 121506572230797) (lf 1679555) (lf 1071984270166999206) (lf 12214255651)) (node (lf 96218610196615) (lf 14832771277) (lf 4501537042520552914994) (lf 12483166266))) (node (node (node (lf 13624369291) (lf 15704391786) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 66526426882133) (lf 3195173)) (node (lf 99516339658901) (lf 35737953443865) (lf 4722803383716721393696) (lf 113259898847256)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 1049465172316979368) (lf 917539)) (node (lf 11342766217) (lf 122609439662223) (lf 16443662517) (lf 13825065027))) (node (node (lf 1171471) (lf 63225878470707) (lf 136904298930329) (lf 3162451)) (node (lf 100065692762246) (lf 12953542813) (lf 1013430876934635680) (lf 105563585773596)) (node (lf 123705863905425) (lf 15638012103) (lf 1071986469458690218) (lf 15369355310)) (node (lf 102816082665643) (lf 62127843418129) (lf 2039929) (lf 13825130574))))) (node (node (node (node (node (lf 1204359) (lf 126457662455886) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 101553901350691461298487368) (lf 4722911483303528562776)) (node (lf 25840603750411) (lf 100617462112403) (lf 1117012018828214424) (lf 3162467)) (node (lf 119307280507029) (lf 1532077) (lf 133606435250403) (lf 123155772080156)) (node (lf 1008911880453062800) (lf 15638143177) (lf 13429720636300764741676) (lf 136351119769646))) (node (node (node (lf 13355835527) (lf 1876058) (lf 13355835527) (lf 13355835527)) (lf 1450157) (lf 102158438002440724053245970) (lf 8255135803)) (node (lf 114908697059465) (lf 16443154611) (lf 53332555702301) (lf 85771570872336)) (node (lf 102814874558611) (lf 12953452704) (lf 531481937547378758) (lf 737310)) (node (lf 1876149) (lf 1053955576127045770) (lf 70926084153393) (lf 105565599039546))) (node (node (node (lf 900812294652502150) (lf 15705350250) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071953480082833550) (lf 14832803989) (lf 8658034753)) (node (lf 10403111059) (lf 12282282134) (lf 6376087639) (lf 133050571571216)) (node (lf 18144022470681) (lf 1745101) (lf 66528037642343) (lf 1597603)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 133605898215603) (lf 113262583201856))) (node (node (node (lf 24740957921293) (lf 136355683172466) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 48934106505241) (lf 3162419)) (node (lf 17044108140563) (lf 32438948806682) (lf 123710025212065) (lf 15369175064)) (node (lf 35736342700049) (lf 127007486173319) (lf 549498535348551722) (lf 16644333688)) (node (lf 1044931881915957384) (lf 8781650092566125265038) (lf 9150688575524852891828) (lf 1597530)))) (node (node (node (node (lf 1335435) (lf 136353267253326) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 123709085573321) (lf 136905641238745)) (node (lf 113809185431691) (lf 102816619585683) (lf 67626072694859) (lf 3309929)) (node (lf 119307280490633) (lf 12953428125) (lf 827491) (lf 10469900316)) (node (lf 811043) (lf 1663051) (lf 130307900154029) (lf 13087719478))) (node (node (node (lf 7305658333200028598407) (lf 16241279066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1744981) (lf 1941725)) (node (lf 6493974569610265067656) (lf 1499191) (lf 123709890928797) (lf 100065222246416)) (node (lf 1286173) (lf 811075) (lf 131407277777123) (lf 15435874334)) (node (lf 56628003282983) (lf 6241787981) (lf 508966138500743216) (lf 12482953274))) (node (node (node (lf 10403029131) (lf 16242221170) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 65426915254343) (lf 14167680478939081080896)) (node (lf 14161240211) (lf 35737953558569) (lf 6376054815) (lf 10939990040)) (node (lf 18144022437905) (lf 1630279) (lf 108807751488355205353373736) (lf 1335386)) (node (lf 6715398561535624495238) (lf 423382350740144142) (lf 133605831098546) (lf 12885729344))) (node (node (lf 95117487743115) (lf 797232803100295312) (lf 66526963769369) (lf 3227973)) (node (lf 47830836371463) (lf 549471593488007194) (lf 123709890961617) (lf 133051108442136)) (node (lf 88521223381137) (lf 1646665) (lf 131407546245323) (lf 11677491246)) (node (lf 58827831877675) (lf 53331750412361) (lf 8121147447) (lf 15704342595)))) (node (node (node (node (lf 873787397950750854) (lf 1876054) (lf 873787397950750854) (lf 873787397950750854)) (lf 8633913991695749628042) (lf 123709085524113) (lf 136905574121688)) (node (lf 113811198697611) (lf 6863008549520194945170) (lf 4501428942383386017818) (lf 3285391)) (node (lf 972861642219094152) (lf 1417373) (lf 1876195) (lf 11677319198)) (node (lf 1859747) (lf 50033081278475) (lf 16040943823) (lf 123157516910646))) (node (node (node (lf 84122371432583) (lf 126458870415456) (lf 84122371432583) (lf 84122371432583)) (lf 26391433527310) (lf 14564368595) (lf 1056863)) (node (lf 7674638256168252850312) (lf 531455546046693398) (lf 14832803997) (lf 113259361976336)) (node (lf 414348759850500108) (lf 1859779) (lf 128108608413863) (lf 16643981342)) (node (lf 56628540137479) (lf 14832738507) (lf 63228563054643) (lf 15369453626))) (node (node (node (lf 11476787339) (lf 15435956326) (lf 11476787339) (lf 11476787339)) (lf 35737416605713) (lf 4353854988144777674774) (lf 3350935)) (node (lf 46731190542357) (lf 66524279136281) (lf 1843297) (lf 105563317338136)) (node (lf 53328528793617) (lf 47834057990151) (lf 136904835670185) (lf 15435874339)) (node (lf 7046766631) (lf 122609439695047) (lf 136905641320661) (lf 12885819456))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 136903762026649) (lf 3211591)) (node (lf 83573018345606) (lf 102816283967642) (lf 1013431976714764448) (lf 95667980976156)) (node (lf 123705863938193) (lf 7047159881) (lf 131407411962027) (lf 11677679662)) (node (lf 58827026554891) (lf 62127843434513) (lf 7986798679) (lf 16241942642)))) (node (node (node (node (lf 11208302727) (lf 16241279062) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 50033618231379) (lf 8255332443)) (node (lf 927837190347636870) (lf 7852171315) (lf 53332555816989) (lf 3219847)) (node (lf 32437673631771) (lf 70373106712608) (lf 1892455) (lf 548894)) (node (lf 1482921) (lf 129206375243915) (lf 16040714415) (lf 128655075131446))) (node (node (node (lf 110512261177481) (lf 136354475212896) (lf 110512261177481) (lf 110512261177481)) (lf 96218744414351) (lf 14832836821) (lf 1958111)) (node (lf 10134659219) (lf 100617260679318) (lf 6510338139) (lf 15369109520)) (node (lf 121506572181645) (lf 1745091) (lf 1044962122311188646) (lf 12215148598)) (node (lf 127005338443943) (lf 15906513101) (lf 4501537041969656250418) (lf 133053390143546))) (node (node (node (lf 13624500363) (lf 133056611369066) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 48934106603545) (lf 3309861)) (node (lf 117108525703317) (lf 66524816023593) (lf 4722803383716721328160) (lf 10201251864)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 1117020815994978472) (lf 1335408)) (node (lf 15637749927) (lf 8781650092566125297862) (lf 134706483601589) (lf 13826023502))) (node (node (lf 25839664226311) (lf 63225610002451) (lf 136903761928345) (lf 3277139)) (node (lf 1253401) (lf 1581243) (lf 1859683) (lf 13087506460)) (node (lf 123708011454617) (lf 13490512009) (lf 1071986469458493610) (lf 126455514972206)) (node (lf 96218878664843) (lf 62128917192777) (lf 66528440164409) (lf 13825163342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21a635e82550ef1 0x21ae12a825d0ed9 0x21ac35682530d65 0xca4197852690db) (w 0x21c61c0834c90df 0x21ce1f4837907c9 0x16ca43ac5eb0a4d 0x20411b487790da)) (q (w 0x21ee0d9852c90f3 0x21f641b8547107d 0xf9243fc0570135 0x141c29d4881881a) (w 0x151c2f586069107 0x221e26284e0910b 0x189c31e488982b2 0x215c20286c09117))) (q (q (w 0x223e2f5863c911b 0xb04448c1ab0a51 0xccc19b857a9127 0x225e0ef855e912b) (w 0xd32438c3b510e1 0x1a4244cc40d0822 0xce42c3866f0d36 0x1a4610482488b0f)) (q (w 0xb1a44dc1b30469 0x138244ec0f5038e 0x94c191489f87d6 0x20b424f870e9143) (w 0x229607982c29147 0x229e31186250f61 0x22a62f585ed1031 0x22a442d85f71041)))) (q (q (q (w 0x1e1c2f687749157 0x17b42fd87a4915b 0x20842f78792915f 0x17bc3ce48b1915e) (w 0x17e442d48b38bd6 0x21da459c8b30f4a 0x131439348778a8e 0x132c39448b5897e)) (q (w 0x8da45ac8b51046 0x1c5c38d88b783ea 0x5640aa86bc9173 0x22f623084e09177) (w 0x22fe3d787b30f82 0x1384302c6050b65 0xa5400b48c18646 0x1a7433348c3832a))) (q (q (w 0xa0e0cc82830cb6 0x15fa333c5470c19 0x19ba462c24500b2 0xce434188c78d36) (w 0x232e0e4853c9193 0x1e9a466c5d50b99 0x5a467c3130612 0x186a468c7e30e9a)) (q (w 0x146428e885308fa 0x1ca4326871c91a7 0x1c9a46ac17302e2 0xc243d948d7898e) (w 0x1f9c3a7801691b3 0x1f143a280168e9f 0x1d4c3f480168e8b 0x1eac3a080168ea7))))) (q (q (q (q (w 0x12b4207834c8e83 0x236e27b84fb0962 0xd34258840b09f1 0x134c46d847b08ea) (w 0x12c4256834c91bb 0x1324266881091bf 0x238e2cf864091c3 0x23963e3859f0ed9)) (q (w 0x1f1c473c40b0699 0x133c3fe48e98fa2 0x5a470c8e10e46 0x23ae1a687558eaa) (w 0x18c2476c27305d5 0xaea477c51b0a3a 0x17bc3c848f184fa 0x31c07e48f3901e))) (q (q (w 0x1f242fd878a91eb 0x1c642fd872491ef 0x1e3c39f801691f3 0x1e4c16988208e7f) (w 0x11843d248fb8f92 0x6a247ec7970f26 0xb4c41f48ff83be 0x20fa480c7970f9a)) (q (w 0x1eb2481c8130bda 0x24163d587b711ba 0x6a2483c25f0351 0xce23a6c8170e9a) (w 0x17b43e049098cd6 0x17b439b490b8f5e 0x11f4458490d8e4a 0x1c642f78736921f)))) (q (q (q (w 0x66432b86609223 0x19862ea86148caf 0x98c483491388fa 0x14742ec88fe920f) (w 0x23fe0c886150c32 0x245628b851d0b95 0x245e3d984c10f5d 0x15fa48cc2090485)) (q (w 0x17a43ec491b8412 0x17bc3ed491d8fb6 0x17cc3ec491f8f16 0x17542e549218f92) (w 0x2496283857c9247 0x124a493c4d30c81 0x175430849298842 0x190c32587da9257))) (q (q (w 0x190c324883e925b 0x1f3432287da925f 0x1934323883e9263 0x78c0d449319262) (w 0x89c30a86190556 0x6440ca82c09267 0x11f44698933126b 0x234e0bf83270bfa)) (q (w 0xaa4223814101c5 0x24de1e887729267 0x24e638b84cf0ee9 0xf9c1ef80590135) (w 0x24ee198836a8137 0xf7c19983b70699 0xa8c160493d89f2 0x1eec313882a927f)))))) (q (q (q (q (q (w 0x102c49e48a7914e 0x250e05f89329283 0x24d40e4893f120d 0x1dcc2688716920f) (w 0x235e46b8724926b 0x235c26784cb1021 0x7242ce854091af 0x251e0e48248928b)) (q (w 0xf9c1f2836b00be 0x150a4a4c0970b3e 0x1ff24a5c331066e 0x5a4a6c45707a2) (w 0x38a4a7c73b0ee2 0x254606084470276 0x1d263ef8749002d 0x208a4a9c2a501c5))) (q (q (w 0x17224aac7070242 0x9124abc5170a3a 0x6440e84959840e 0x6ec131824683a3) (w 0x17dc2f8881e92b7 0x20ec322886492bb 0x1474309492f925e 0xa3c161495f8a32)) (q (w 0x11843c3496181e6 0x8b42bf49638eea 0xd1c20d49658446 0xd9c1f349678686) (w 0x25ae234860a92d3 0x2ba4b6c27d05d5 0x20a24b7c05100ae 0x8da4b8c7950366)))) (q (q (q (w 0x7d411d49738496 0xbdc111821292eb 0x25e634e865092ef 0x25ee0cc80030cb6) (w 0xae24bec1ed03ee 0x110c071497f81d2 0x194c32880029303 0x194e1bc893a8ca3)) (q (w 0x16c24c1c02b07cd 0xb5c15c498587d6 0xfa432983e4930f 0x262611082148ca7) (w 0xae24c5c24b0641 0xb4c378498d8356 0x7d43c3498f85a2 0xb4c3b649918f82))) (q (q (w 0xb5c30549938ed2 0x265e0d9823a932b 0x142e0cb85170a15 0x266602d805d0b05) (w 0x266e02b80590b05 0x16ca4cec2d30645 0xb4c38e499f84a6 0x1f1416987fa9343)) (q (w 0x269612a82369347 0xada4d3c1b30471 0xaac31849a981d2 0x88c11382449357) (w 0x26be0ed8244935b 0x19f24d8c5850c61 0x25da33ec66b0d3a 0x26ce17b89778326))))) (q (q (q (q (w 0x26d63c182510d89 0x26d24dbc23104a6 0xb5c3ed49b590da 0x26ee25e86409373) (w 0x1f1c3e2840f11d1 0x26f62a3860891d3 0x9c24dfc43f0699 0x89c18c49c18346)) (q (w 0x271623c834c9387 0x14a24e3c2a30631 0x272e2a289c98366 0x18624e6c27d0b79) (w 0x151c2d649cf8a8a 0x274e0f1861893a3 0x15924eac24b0b65 0x103c47349d789fe))) (q (q (w 0x1b6c367801691cf 0x68c13783268d9f 0x25e433549d9833e 0xcc335c3390006) (w 0x41406b80d3006a 0xa5a081c15b0206 0x166428441058546 0x9ec4bd49798b3a)) (q (w 0x66c00b427584ea 0x276e27f85ca8337 0x13da4eec2910591 0x121c4efc4fb077a) (w 0x16ca243c341068e 0x95411c49e18a8e 0x13da4f2c6b913c7 0xbda438c4f910e2)))) (q (q (q (w 0x89c19349e78522 0x27ae1fb89e093d3 0xe0427b49ed84aa 0x110431849ef89f2) (w 0x27ce2ea863093e3 0x14224fac1b30575 0xfc1a645098a2e 0xdec1b449f78342)) (q (w 0x27ee20284e093f3 0x17224fec2910585 0x18cc18f49ff888a 0x280e23184dc9403) (w 0x28163b480810d5d 0x1152492c5951249 0x137231dc63b0c72 0xa442e74a078932))) (q (q (w 0x282e14382c29413 0x28360c0841509f1 0x1722507c5e90c79 0x47c1764a118a0e) (w 0x2856323831e9427 0x181a50bc64b0c79 0x286e2a28a198ba2 0x125250ec53b0b92)) (q (w 0x231c33c4a1f824a 0x21c2204c4090672 0x107c33546798c7e 0x11d41a6466b8846) (w 0x11cc4e2487188f6 0xe540908494918f 0xe542b549c58c46 0x151c237860c9443))))))) (q (q (q (q (q (q (w 0x3ac23184569447 0x2d400d8046944b 0x26bc124401b8172 0x1541f249af8b3e) (w 0xa442e54a2780ba 0x15241ff85aa9453 0x28b62c681a89457 0xd0c215862b0b91)) (q (w 0x141c31f857d06d2 0x28c62eb855e945f 0x172421b86150abd 0x28c60ef834d1462) (w 0x10aa519c3f30b55 0xa9c5164a358ee2 0xd0c51a85c90b9e 0x14ec2a181df1462))) (q (q (w 0x18fc3b8877d0e76 0xe841cf8a2f0a0e 0x18fc3b885830afa 0xa5a516c00d0a0e) (w 0x17242e7820d0bbe 0x3439d8507145a 0x28be0768456945b 0x11a422b4a318da2)) (q (w 0x2a41028060946b 0x38427e81a9014e 0xec0be8115088e 0xd5451a40a988ea) (w 0x12f438b80e90eea 0x1b442f78a2d0efe 0xfac1e640e18ed2 0x28de1fb8782946b)))) (q (q (q (w 0x2a43568083126e 0x1dcc25e877d0e76 0x26d419140a98e2e 0x5f40bf876d1326) (w 0x11d40548119028a 0x38400684d501fa 0x1dfc3b9877506aa 0x12f422b40a9945a)) (q (w 0x28e63b485f901c3 0x28e423b80ed0da1 0x185422d877506aa 0x28e63bf87690bae) (w 0x115a51dc6430f05 0x28ec0544a3d81e2 0x28b43b98a390f0e 0x38607087748153))) (q (q (w 0x12f4047889f07c5 0x1de40a9889f8c7e 0x1e0a51cc71709a6 0x54c51c86ad13f6) (w 0x185422d84770da2 0x134c3bc84bd0bae 0x288c3c14a398e2e 0x115251fc4d30ef2)) (q (w 0x290625e83fb0cd6 0x28fe2fc82d7147d 0x227e269889f0ef1 0x227c3568a4109c1) (w 0x1dbc070835306b6 0x12425e877b0e72 0x1de43bb877f0bf2 0x1dd438b80f109a6))))) (q (q (q (q (w 0xf8c055811081c3 0x1bdc047832701be 0x5640a686ad0eda 0x1b44070814502ae) (w 0x28e43c38963147e 0x1de438b877f0c7e 0x19243c140e189a6 0x3f43bc80e1113f)) (q (w 0x1dc405484d306d6 0x2a65168769001a 0x11dc368815309c1 0x12f42eb861508b6) (w 0x1db418986f681c3 0x138451cc159029a 0x1de425e80e112c6 0x227c1f5871709a6))) (q (q (w 0x134c1b5877907c6 0x154516863f0ee2 0x11dc51840e18152 0x12f42eb861508b6) (w 0x28c63b4877f0bf2 0x1c5a51fc49f09b9 0x151c3c14a4182a6 0x28c43c38a4390ea)) (q (w 0x160c27f877506aa 0x1dcc31f80a900b6 0x2a6516877f01c2 0x1722070c20d13cd) (w 0x28c62838a2d8bb6 0x1daa1f7c3ef09c1 0x17dc31e4a459116 0x12f4313877f148f)))) (q (q (q (w 0x9ac1934a498eee 0x1dac52487749497 0x15142934a4981c2 0xd542fb8613149b) (w 0x29460a686f6949f 0x2a60548a311491 0x11dc3688a4109c1 0x12f42eb861508b6)) (q (w 0x1de425e84e09483 0x258c51c83eb09a6 0x1c5c3bc83eb1482 0x15431f84d307c6) (w 0x1dfc2eb8a4e9483 0x13fc5214a499462 0x18fc02d8583149f 0x1dfc3ba877306aa))) (q (q (w 0x1dcc52487871462 0x16c2c184ff1482 0x1dc43ba836b0152 0x1de2054ca310c7e) (w 0x18544638a41913e 0x292651d87870bae 0xd1c3b8877d0152 0x294e2b88a2c8153)) (q (w 0x12f431e40a98152 0x189c3ba85fb14ab 0x29661aa845694af 0x230c3b58a570eed) (w 0x1dc405485d70b9a 0x173c2b982f694af 0x222c3bb4a5b9186 0x29763c385ef097a)))))) (q (q (q (q (q (w 0x296e3b88a5b0ed6 0x33452fc5db0b99 0x1dc4054801714b6 0x292252bca570e76) (w 0x29261a387710efa 0x297a52dc0c70585 0x292452b87690526 0x1cec3b880a9002e)) (q (w 0x295e18486f68153 0x291426e8a5f893e 0x12f43bb871702a6 0x1de4368877f0bee) (w 0x185422d88c708ee 0x1dc43be85d70eea 0x7041604a61868e 0x17342ef89650352))) (q (q (w 0x177e3be873b0522 0x2912531c1c1058d 0x17ac31f84bd0bbe 0x1bda2efc7770efe) (w 0x5640a6876d05fa 0x29743b58a5f09ba 0x1de44b185df0ed2 0x12f426987770e2e)) (q (w 0x293c2e445df8f0e 0x19d419c4a4f8bb6 0x294652884dc8ceb 0x1dcc3ba8355149d) (w 0x2a453087870bbe 0x14f2054ca530efe 0x292405445df805a 0x22143c140a99462)))) (q (q (q (w 0x28c62e182c0910b 0x1dfa524c5970c81 0x5fc46e4a439486 0x294e2398614949f) (w 0x172452ec56d0c81 0x8344614a618bb6 0x2a60548a6094cb 0x13d427b817d0831)) (q (w 0x299e27f8a4294c3 0x1ab438b8083126d 0x13dc27a817d07d6 0xd541e64a698ee6) (w 0x29b61f585aa94d7 0x1dca534ca690da1 0x29c65218a6f86aa 0x29ce1f2802707bd))) (q (q (w 0x13d24cac4691329 0x14145214a35946a 0xf9c342834f0d16 0x1ab419c80930ce6) (w 0xfac1ff840507f2 0x29d63bd87390ede 0x29a622d846914d1 0x29ce1ef8a7306d5)) (q (w 0xdae31f836b07c5 0x74253bc45b09b9 0x29e616082c30052 0x1b4453dc0eb08ad) (w 0x29fe2c5834c94fb 0x2a63b8877d0152 0x1852540c1250925 0x2a1621b8a838876))))) (q (q (q (q (w 0x1dc43be858b069a 0x19245194a878152 0x165c5368a729467 0x1e1c2a38a330ee6) (w 0x1dc43c18649150e 0x2a263bc877f0b0a 0x2a2545c35508a5 0x29d43c14a8d950a)) (q (w 0x1dcc1d080170b56 0x2a343c385471466 0x16d439d87830c92 0x10bc2b785850ac2) (w 0x1dc41dc834d0852 0x2a243bf80a90efa 0x165c539456f8ef2 0x1074229877494eb))) (q (q (w 0x13d422d84529513 0x1dd420e83c3077e 0x2a0a546c597126a 0x2a32547c34d118e) (w 0x1dd42fb859714de 0x1dcc49a8a8a94df 0x13d422d8a6f14e6 0x2a3c1dc83c3077e)) (q (w 0x15bc3ba85f7083a 0x1dfc3be87710152 0x29be23484528787 0xd3421b843909e9) (w 0x15bc2c5877d0ee2 0x1e0c2a38a6d0152 0xf0c3c38a3b0b0a 0x17dc3ba43c38efe)))) (q (q (q (w 0x1a62536c77f0adf 0xce42e986730d0a 0x18341fc82a1151b 0x192451585ab0c0e) (w 0x18543c389630a8e 0xd3421784370876 0x1df43bd876f0b16 0x2a42c285b50ee2)) (q (w 0x28ae53687830efe 0x28dc27e817d0d59 0x16ac269877307d6 0x151c22984690da2) (w 0x2a3c21b84390f0e 0x1dc43be858b069a 0x12f4054841d0b0a 0x1dcc1aa8a6d0f06))) (q (q (w 0x28ac3bc877509a6 0x2a3a1e1c77f0786 0xf0c51d87870b16 0x1dc43be8a2b0ef2) (w 0x32c16143c38152 0x28de2ca86409457 0x154c30c4a6d8786 0x154c0e1853c9523)) (q (w 0x176414485ca9527 0x19be3378338952b 0x14ec29e802d06d1 0x2a661b38542952f) (w 0x225e29d88970a85 0x1dd4456896308a5 0xd3c054841d097e 0x141c2ca8a87112e)))))))) (q (q (q (q (q (q (q (w 0x2a6e3bb877d0786 0x172c2c182f1052d 0x10ac1a3843b0746 0x1c015819f058e) (w 0xda42af81df000a 0x1cec53684d3152e 0x2a1c44b80a90ee2 0x1df41e185070b2a)) (q (w 0xf9a054ca9b0ef2 0x17e431e43c3804a 0x2a1e13982c294db 0x27ca54dc2930585) (w 0x1df4324877911be 0x130426c4a9d8ee2 0xe6c5394a9f87e6 0x2a861a6859711ce))) (q (q (w 0xb0a551c1df0ab9 0xa242e64aa581ea 0x2a7c3b94aa78bb2 0x12c422d8a750ef2) (w 0x185424c83b7077a 0x1dc41a685d513e6 0x1e0c54e87750efa 0x15c1b54aa98152)) (q (w 0x2a7c1078773000a 0x116c2bf877905e2 0xedc1de84b112ca 0x27cc2e686150932) (w 0x1dd4554863f0baa 0xd34054873b153a 0x2a7e3c1877d0ee2 0x1722554c6730671)))) (q (q (q (w 0x290c3c34aab89fe 0x2abe1aa8874955b 0x190c27f8a190b91 0x1e0c3bf85470bd6) (w 0x290e3b983551486 0x1e1c3bf89631492 0x190c3034ab18eea 0x1e1c559c5470bd6)) (q (w 0x10540bf8876956b 0x13d427b86d107d6 0x190c55a845b08d2 0x18c42e887750f0e) (w 0x2a4558877911be 0x1df43b8834d0efe 0x161a558c783153e 0xbc42e6421f843e))) (q (q (w 0xe6c2bf8a451432 0x12f42a385eb0c86 0x1dfc4b18a430c7e 0x161e3ba87870f06) (w 0x1a14345850510e9 0x119422e83390ce6 0x237c31885d11566 0x1de4269877306aa)) (q (w 0x1dec39c876f0b0e 0x151c1d485610b6a 0x1dd43bf87830f0e 0x1dc41a68a9f1562) (w 0x161e3bb80a90efa 0x149c29681d70a9d 0x153e04183ce83af 0x4940908a570ed5))))) (q (q (q (q (w 0x136632284d88ce7 0xce243ac08307a1 0x11dc30a467d8cfa 0x290e07882b69433) (w 0x287a522c8c70c29 0x10fc30a4a1f8c4e 0x161c2eb80a913e6 0x1dfc4b1888494af)) (q (w 0x174452b8787110b 0x151c2348606953f 0x165c53087830da2 0x1de43ba86410bd6) (w 0x295c3c38347153e 0x111422085d10efe 0x151c5574a618b0e 0x1dcc3c18775153f))) (q (q (w 0x295c3c3877f0b2e 0x190453085c909fe 0x15ec02f83a294c3 0x12b43184aaf8afa) (w 0x1de455ac5db1563 0x299c2e44ab78c8a 0x1e1c3b9877f06aa 0x12dc5284a678eea)) (q (w 0x258c55b86310932 0x299c26987170ef2 0x1e1c55b8a61097a 0x2946054858714ae) (w 0x2abc27f8a710efd 0x18fc3c3877109a6 0x299c442877894cf 0xd1c3ba8a510ba2)))) (q (q (q (w 0x295c3c38ab714c2 0x13ea2c3c0a90b0e 0x18c2442c4f9087e 0x88c1074a5191be) (w 0x16542bd805f05e2 0x161c49285070b9e 0x29422c3c73b0152 0x1df43b880a90b82)) (q (w 0x10e451a45c18b0e 0x1dcc31f8587086e 0x116c5444a358b2e 0xd341db83b509ea) (w 0x161c3b8877d146a 0x17dc3bb84c90c7e 0x165c3b9877506aa 0x1dfc0548581071e))) (q (q (w 0x29a430645c18b82 0x83c16182ff1326 0x10ac2a3800d0196 0x10ec2e282230f0e) (w 0x170446f8a5113e6 0x1cec3ba85f706aa 0x161c05487710efa 0x13243c1863f0efe)) (q (w 0x17062cb87730eee 0xc8a39dc1210925 0xa4160499385a2 0x190c3c34a358586) (w 0x1e0c2e08a57953a 0xcdc28545c18152 0x254e06189528a17 0xa72284c1970a11)))))) (q (q (q (q (q (w 0x6440e7429d832a 0x10ae19a842a839f 0x14322f3c51d0bcd 0xcc41b6450d832e) (w 0xda6198836886db 0x83a14dc1950535 0x64c108420f8326 0x8560c982148423)) (q (w 0xe8a109c1930425 0xcd421643a38666 0x74e0c881d2885b 0xa5a14cc1950531) (w 0x64c10b4297832a 0xe9619983a4842f 0xe9a2c9c51b0b25 0x14642ad43a78666))) (q (q (w 0x156628c85588ab7 0x157a2aec5190ab9 0xc6c4da455f8a32 0x26260c98988936b) (w 0x27e24bcc19712f1 0x14542e949f98662 0x222632688888ba7 0x16222a6c5110a99)) (q (w 0xcb421345898a26 0x7ee0c581fa884f 0xd7a0dcc1890371 0xca41ae435f8652) (w 0x140e0c7850286bb 0x298a282c18f0a09 0x134c46d4a6181ea 0x4160ca810491b7)))) (q (q (q (w 0x19e24fdc64913f5 0x63414146798666 0x252600889488507 0x13724bec18b12f9) (w 0x130c2704a638c9a 0x28962628a2494cf 0x28f2335c32d0cd5 0x134443a4a3d8bf6)) (q (w 0x24f6269893c90eb 0x288a4a0c3411281 0x118c5174a238c8a 0x29a62fd863c945f) (w 0x24da460c6471181 0x23844a64937926a 0x136623084d8929b 0x662001c6550005))) (q (q (w 0x19740cc46558cb6 0x66632f81988cb7 0xce232ec66d0671 0x1a8432743398ce2) (w 0x193e351864e8cbf 0x1992336c69d0d0d 0x1a7c32d46658d3a 0x197634f865c8cb7)) (q (w 0x1a22337c69b0cdd 0x1a5c34946718d2e 0xce634b83388d0f 0x19ea32cc6850cb1) (w 0x1a14554467b8d0a 0xe33480028d0b 0x5a0c8c191002d 0x64c00b4197832e))))) (q (q (q (q (w 0x6560ca80168327 0x5a334c715002d 0x1d8c00b46898eb2 0x1a5e3af80168d27) (w 0x5a34dc6f5002d 0x1d6c00b469d8ece 0x5e35580168d3f 0x6a2004c0090351)) (q (w 0x4c0d4400f801e 0x6a63a381a88027 0x1412281c32f0a05 0x143c281432f865e) (w 0xcbe287832e8a07 0x1422282c7eb0ea9 0x145c286450f866e 0x1a8628b89788a1b))) (q (q (w 0x6a20cbc337032d 0xefc2c941a98fd6 0x19a639086688d47 0x1a4a344c7ed0d11) (w 0x1fd434b46938fee 0x1a6e37f869a8d2f 0x1a7a34ec7fb0d39 0x1ad400b469f8fe2)) (q (w 0x1aae2658a1e802f 0x252237ac64310ed 0x133c51e4715800a 0x1d561a489408e8f) (w 0x28ba3acc5eb1445 0x245c45f475b8bf6 0x136626684d88ebf 0x161c1a6843b14a1)))) (q (q (q (w 0x1d8e3be87710152 0x116c2a286111559 0x172c27f84530a4e 0x1dfc2fb8587083a) (w 0x119422e868488a7 0x11962e0864088bb 0x1dfc3ba84d314e1 0x1704345832e8b83)) (q (w 0x1dec3c18ab308ba 0x1e1c3bf87750ede 0x16d422985d10baa 0x34425e83a90ac2) (w 0x161c3b183470856 0x1dd4269877306aa 0x1162229c77f08ca 0xa5a232c76901e2))) (q (q (w 0x28dc22945c1839a 0x77c16181ce8d17 0x32c06883690a86 0xe8c1a3842b000e) (w 0x17c34584d3152e 0x141c49285950af6 0x1dc4054858708a6 0x1a2e1ca8a6a88a7)) (q (w 0x114c3b885091459 0x16ac2c28a508ec7 0x1e1c3be87710a8e 0xd3421d8783151e) (w 0x1d9e3bf87710efa 0x1d9c51d8a8f0f0d 0x10e421b84f507d6 0x1dc43be834d0ec6))))))) (q (q (q (q (q (q (w 0x1d9e06885ca8ec7 0x1da600780090329 0x1d9e2e487670855 0x291a3f5c6230c79) (w 0x188c3bf87751272 0x21de22987810eee 0x1dc445fc5090ecd 0x1d8e2298763068e)) (q (w 0x245e00680cf1365 0x1e1a4a0c12505d5 0x25e62ea89499476 0x21da50fc395092d) (w 0x27fa3b1c76312f2 0x10ec2e749ff8872 0x19cc24b4a238b96 0xd342ed85c9083a))) (q (q (w 0x12f43b885090efa 0x134c3b983950e2e 0x1e043b187770c46 0x25e42e44a2f88a6) (w 0x21dc22987710a12 0x34451584648a13 0xd1c284841d0856 0x1c5c2fb8355145e)) (q (w 0x12f426987750ee6 0xe92232c77f0ec6 0x14261f383df00b2 0x13fc2b285851561) (w 0x1ddc2ed83950c46 0x1dc43be834d0f02 0x166c320476388a6 0x11943b1877310ef)))) (q (q (q (w 0x1dc43be834d145a 0x25e611685928ec7 0x1d8c21d8a2f9562 0x114c3b8877d069a) (w 0x28f6456863c8ec7 0x125c2b2841d1555 0x176c55886730b0a 0x12f43b8877d069a)) (q (w 0x134c3b983950e2e 0x1e043b187770c46 0x32c215476388a6 0x153e1fb854e94d7) (w 0x7341634a718d5a 0x2a3e3118a3c9513 0x12cc20a817709f1 0x4c21585c8953b))) (q (q (w 0x2aae3f587809553 0x3c0098009129d 0x275e2c289d6955b 0x2a3e2298a8f0f01) (w 0x184c29785531551 0x2aa62ea830d0c82 0xbac09880d30505 0x159c1cc81fb00d6)) (q (w 0x196437b85030aca 0x6640bb866d0cca 0x21ac12c82d90caa 0xc7c2fd81d910da) (w 0x1dec339863d0642 0x1db40a286230e72 0x11f43688aa90e2e 0x16443c184f509f2))))) (q (q (q (q (w 0x2a3c4f98585077e 0x147c2da877d0eea 0x1e041d4834708ca 0x1ae3b184b108a6) (w 0xbac2b2827313b5 0x6a0fdc2ff0ed6 0x184c19085530496 0x1db40a8854f0d5a)) (q (w 0x13f423e86d103f6 0x1dcc1ca862308ca 0x1614229878109a6 0x175433983bf078a) (w 0x27cc3c1806b0e2e 0x9663b184b1151e 0x96432cc4eb0c29 0x1ae0358a8f0baa))) (q (q (w 0x96630985330581 0xb02332c6250c79 0x25dc4f3473983b6 0x18ec31e477b8522) (w 0x1ac3bb486b81d6 0x19cc0fd406b9272 0x1644554876c83f7 0xd1c3be8a570c96)) (q (w 0x1d8c2328a3b0f0e 0x1aa232c78300d6 0x17540fd46739476 0x295c32585850eda) (w 0xe5438b806b0c66 0x11943bb84d30ee6 0x19cc3c384530f02 0x187c494406b8f06)))) (q (q (q (w 0x1c5c210873a83f7 0xd3c072845888a7 0x19ce091849288cb 0x115239dc5850b55) (w 0x18f23b1c46901d6 0x187c50749298c3e 0x25de01281909273 0x276e3bf82e10ccd)) (q (w 0x2a2a507c5d10b71 0x14042b24a3b8842 0x2a2e30e863c94af 0xf32547c6210c79) (w 0x89c13743cd872a 0x17cc31e4aa9864e 0x292255cc61f156f 0x178430a4abb89a6))) (q (q (w 0x1ddc55c8774957b 0x25e43184ab98f0a 0x185255fc5e112f3 0x3445154ac18ba2) (w 0x179e15585e69457 0x18c2248c61f0921 0x8742c445e78bce 0x1df45564ac38aca)) (q (w 0x2b160b28a62955b 0xd3233ec67d084d 0x1dda25bc4b70972 0x27c2563c7871272) (w 0x107424949f1887e 0x2b2e1a08aae9593 0x15ea441c5951105 0x2b3e2ca8acd8a0e)))))) (q (q (q (q (q (w 0x181c30682a10ba5 0x174e2ee85ca8543 0x1a0c2544ad18512 0xeec05844a98cde) (w 0x16cc1d9821e8777 0x2c210fc5470b56 0x56418f466f80aa 0x150c1be853c8d07)) (q (w 0x2b4e1f984e086fb 0x18b42e64ad58f06 0x2b661f9878295af 0x2b643bb8a5f09b1) (w 0x189c3b587750f0e 0x2aba26cca3d0eee 0x2abe2838acd076e 0x172a56cc2d70eb1))) (q (q (w 0x29f256dc5dd0516 0x10aa53ec45b08f6 0x245a56ec3a3001a 0x220c3bf491781a2) (w 0xf441ca83550f02 0xde43568083079e 0x2b7e1f584170706 0x250e08c89430235)) (q (w 0xb02563cac70f09 0xbfc37a4ae18522 0x105c1bc88830efe 0x1e0c03583eb0706) (w 0x276e4ed878295c7 0x220c4ed82ff0ed9 0x11ec1bd83870da2 0x1e0457184fb08b6)))) (q (q (q (w 0x18f431386230ed6 0x2b1c03587770f0e 0x2b8e45684d90ef2 0x29f256fcadf00d5) (w 0x220c3bf8a7d86aa 0x2b96035837b070e 0x10aa56fcadf09f9 0x18a42e485cb052a)) (q (w 0x38a573caaf0a0e 0x2ba608c811b017e 0x276e368846913b5 0x78c193876d15d2) (w 0x1e1c2ad838b033e 0xfdc37a4aeb8686 0x254c56b46f58d5a 0x1c015842b0226))) (q (q (w 0xd0c01e838d06da 0x13943b686f513b6 0x18fc573877f15d6 0x12d43b883c90686) (w 0x1dac3c08ae515be 0x188c3c387170c4e 0x22b43c18777147a 0x2b1c0358ae30eea)) (q (w 0x1dac17f84d90ef2 0x1bd63bb8a3d0c4e 0xf3a4edc6230eed 0x20c49b4ad7872a) (w 0x220c3bf83550e2e 0xde41c183eb0792 0x2b1c03584170d5a 0x220a56fc4d90ef2))))) (q (q (q (q (w 0xd543bf85b30a8a 0x1ab41fb8875069e 0x1de40bf817d10da 0x1bd637a8ac709b2) (w 0xd543bf85071439 0x115422b841d069e 0x188c3c08639158e 0x1b44075878708d2)) (q (w 0x13d431f87170dea 0x1ddc311878115be 0x28f43c184d90ef2 0x29f438b4a1d8eea) (w 0x28743ba8a3d0c72 0x13643bc8ac700d6 0x220c4ed878094fb 0xdec1c38a7d0efe))) (q (q (w 0x2b1c0358a3d143a 0x18f24edc4d90ef2 0x1bd43c14a1d8bda 0x1c5c51e86230f02) (w 0x165457346f58eee 0x3ac22b83550efe 0x1dc437a86d108d2 0x1ac1a187870792)) (q (w 0x188c3c08639158e 0x1c5c51e86270ed6 0x13643bc89db0eee 0x17c431e44d98eea) (w 0x276e1f984de8deb 0x14f429d802d039d 0x29f622d8614947b 0x2a5a563c45b1111)))) (q (q (q (w 0xd3256fc53b06f6 0xb1a571c47f08ee 0x178c3094ae58a6e 0x2bae219867495cf) (w 0x1862576c5950a15 0xa3c1644aef8706 0x17962f2861495e3 0x2ab2579c03b0231)) (q (w 0x1dd257ac315062e 0x14cc1634af786aa 0x2bee22d8a6295f3 0x1c5c51c845b15a9) (w 0x17c451d4ad58ef2 0x2bf62ec86149477 0x2bd624f8af50ded 0x1732544c0f51511))) (q (q (w 0x2ba57fc5d90516 0x2b543304b0180ea 0x1c5a56ac4d91572 0x5141914a7194e2) (w 0x1ac23c86609607 0x136656a84d91572 0x184a56ac1e30ab9 0xdec5394b058ba2)) (q (w 0xe6c1a64b0787be 0x2c2e112820e9613 0xd32586c5e10699 0x162c2f34abf957e) (w 0x15c1f245e7869a 0x165c1d08583161f 0x19de32e86769623 0x2c4e188830d1559))))))))) (q (q (q (q (q (q (q (q (w 0x26fa58ac3430975 0x15142a049bf876e 0x22061cd8880962f 0x1d9a58cc39b07bd) (w 0xe6c53a4b1b8c1e 0xd1c2404a758682 0xa5417b4b1d8682 0x2c862a88610963f)) (q (w 0x2a162e48a850ecd 0x17dc2ea877f0a0e 0x258a591c775115a 0x2ae426e845b0cc2) (w 0x1de438b8a390ef2 0x7341b3854092c7 0x14ec1c388969473 0x189c52f876a964b))) (q (q (w 0x18f252fc9630ef2 0x2ae43bb8a5f1646 0x1a1434c82a094bf 0x1a662a986128543) (w 0x1de445685d515ea 0x2aac3bb8ab912c6 0x18f2456c77714be 0x22b43bf856f8ade)) (q (w 0x1ddc52f87810c46 0x258e1f58886915b 0x115252fc36307cd 0x249c4564aab8842) (w 0x18f2456c4d90ee6 0x3ac5554ab99156 0x237c2f34af58be6 0x2c8e57a87168bcf)))) (q (q (q (w 0x1e043bf86230add 0x1dcc45685970b36 0x185226cc77709b2 0x604538456f8bc6) (w 0x22b626c864b0eda 0x13ec27c847911bd 0x2c9e2c5863094e3 0xc9a594caf70efd)) (q (w 0x28ec3bf4b2b83c6 0x1b445918784965b 0x11e423e806b0eea 0x108424846d188b6) (w 0x290436889488923 0x21d2368c77709b2 0x16541fb877f15ee 0x6043c086ad0e2e))) (q (q (w 0x192c456876d072a 0x290432086d109f6 0x1e0c3bb877309b2 0x1e142ca8b2c95ef) (w 0x2c8c50f87809647 0xc4c3b586f70246 0x1db43ba842105fe 0x1ac3c187850c96)) (q (w 0x1364319845b0702 0x1e042ca8b288ed7 0x1c5c1ca86ad10ea 0xfac27b88ad0302) (w 0x1dac3c1864b0eda 0x190457b87770ee6 0x237a591c4d91482 0x1df43b88b2315de))))) (q (q (q (q (w 0x29043208af70ed6 0x25243bb877309b2 0x127c26d476b89b2 0x29062b78aac89b7) (w 0x114a44fc89f09b1 0x5e437b84d90c66 0x236c3bb87850eea 0x1df424c876b0da2)) (q (w 0x114e44f87790ee2 0x2aec3088551117d 0x12b43b584530baa 0x13d43b8877d11be) (w 0x114e44f87790da2 0x114c3b6864b0f05 0x114e26c894909b2 0x239c3218abd0f0d))) (q (q (w 0x1b4426c84530f06 0x1de43b587710efa 0x102c4634453913e 0x1dcc1aa89368def) (w 0x1dfc2a98a408ed7 0x20c3c0876b12ca 0x1ab41c7839507ee 0x1b4431f8181115a)) (q (w 0x134c3b9864b0eda 0x1de43bb87170eea 0x114e22984d90c92 0x114c19381e31625) (w 0x186426c864b0eda 0x13644a487830da2 0xe1c0f1855e88a7 0x1b462a285b289b3)))) (q (q (q (w 0x6423b5c507112d 0x1be23b8c0290196 0x1e7a3bbc49f0612 0x1ddc531477d8c46) (w 0x1e06105857e8eff 0x1e923c3c49f14c5 0x94c460489f85c2 0x22fe24f84de915b)) (q (w 0x138249bc20905ed 0x141c2c1494988de 0x2ab612e83209483 0xd32577c2530641) (w 0x13d457bc4b3095e 0xec61d885889627 0xc7a591c49f1589 0x93c0cc4b2985b2))) (q (q (w 0x52c1904b2d849a 0x4c007873e965f 0x55c4fd4b318f36 0x2cc60048b309667) (w 0x2cd622084370b91 0x1e7259bc091048d 0x141c59a4b39946e 0x2cf604b83e89677)) (q (w 0x92259fc4370855 0x9225a0c9af03a6 0x14f24c4c2471312 0x10dc5354b43837e) (w 0x2d1651f86f894d7 0xee41d14b478f2e 0x12225a4c5830afa 0x2cc2242c4850686)))))) (q (q (q (q (q (w 0x104c27c44898f36 0x2d2e324863c9663 0x18f25a6ca9d10e1 0xe2c00d4b4f8c9a) (w 0xd3200dc0b903ca 0x165459d8adf070e 0x6fc1214b518a0e 0x2aae2f98aaa96a7)) (q (w 0x1bca5aac3950929 0x7d42b3416382c6 0x2d660d5823896af 0x150a5adc25d0b65) (w 0xb5c4bf4b5d931a 0x18c25b0c1b316bf 0x3240ca4b63941e 0x1724153829696cb))) (q (q (w 0x7241634b678b9e 0x64c0c8824896d3 0x150c0ef81ce96d7 0x94c4164b6d8a76) (w 0x2dc62a3883096df 0xc825b9c1f51071 0x94c41d4b7582c2 0x15ae1c7856a96ef)) (q (w 0x25a25b9cb730f65 0x2c2c2bd49698b36 0x23ec1914b0b8b06 0x2dee2ae861296f3) (w 0x7440cf829d0585 0x6bc4bd4b7d858e 0x95435841af836a 0x2e064af885296ff)))) (q (q (q (w 0xd76194867706b9 0x14a25c1c5450a51 0x7d41744b858a02 0x940138542970f) (w 0x2e2e01585429713 0x20da5c6c8770a1d 0x12bc4734b8f8366 0x9441904b9189f6)) (q (w 0x2e5637b8a709727 0xc725cbc36111bd 0x2ac43b34b9984a2 0xdec49d4b9b8baa) (w 0x194033897a973b 0x25ee28085ba80cf 0x2a125cfc5d50ecd 0xee42c14a858baa))) (q (q (w 0xfdc5ad4ba18afa 0xfdc43a4ba38c96 0x1eb4358871b174b 0x21404586a8974f) (w 0x1c8c04086b69753 0x24d42294bab9752 0x2eb61aa83d0926b 0x1e5a5d7c3f70b65)) (q (w 0x192c1904b8f971e 0x2ece3248ad29763 0x2ed607885fb08a9 0x1f3438e81570d65) (w 0x2ee607682ba976f 0x1eb4391811f0e01 0x1ccc08f870e9777 0x17ec4084bbd8f7a))))) (q (q (q (q (w 0xd541e94bbf8f2a 0x1f1a5e0c80b10ae 0x22c38e4bc384a6 0x99c3ec4bc58f8e) (w 0x243494bc78d8e 0x1da25e4c84f001e 0x4a5e5c26304be 0x243a04bcd8e5a)) (q (w 0x1d3a5e7c7b7001e 0x90a5e8c00f0012 0x3c00481930322 0x1cb40074bd38352) (w 0x1cb40044bd58cd2 0x25da5e6cbcd17aa 0x25de122824300aa 0x1d9a5e7c013179d))) (q (q (w 0x145c5eac51d0696 0x2f4e0098bd297af 0x1d125ecc4210b79 0x1f44004800f0026) (w 0x2f761ca87ca97b7 0x1f225efc4210b71 0xda25f0c7cb0842 0x141c2a14be386fa)) (q (w 0x1f4c1aa87c897cb 0x2fa6283853c97cf 0x10aa5f5c34f0a85 0x8942c944398872) (w 0x2fbe116863097db 0x2fc612482011311 0x202a5f9c58d0af9 0x1f5a5fac3f5080a)))) (q (q (q (w 0x1a842e54bf78eb2 0x1b825fdc64117f3 0x19025fec83108de 0x127c37d4bff8b3a) (w 0xea40814c018f66 0x30162cc8b489807 0x1bf2603ca3f0e01 0x16542a04c09947e)) (q (w 0x3036280879c9817 0x2bc05b83c100f5 0xd601a80a4981f 0x260608c89810221) (w 0xe5e1cb83910cd5 0x6a2060c0c10221 0x8246024c1184c6 0x1a462cc8690980b))) (q (q (w 0x91a609c2090b05 0x305e5c48c158396 0x19a20dec1bd166d 0xd3260cc091011a) (w 0x91a60dc415082e 0x18fc60ec0230052 0xb1c1608b65183f 0x18541c38aa29843)) (q (w 0x15c10a4aa38c26 0x94c4e84c23848e 0x309e2e1850a984b 0x30a639a861f0e4d) (w 0xc8a45ec6451179 0x132449c4c2b8c9a 0x30be1c78964985b 0x15aa339c6270ce5))))))) (q (q (q (q (q (q (w 0x10842df456b83ea 0x30ce488863c9863 0x220a61ac5f10a4d 0x30ca61bc38706f6) (w 0x189c26486690526 0x162c5668727073e 0x299438d87370c86 0x141c2ca8ba10b9e)) (q (w 0x141c5424acd8e42 0x30e62a9853c9867 0x30ee1cd858b159d 0x30f639986430c79) (w 0x160c532871b0c4e 0x1c9c46b86690742 0x288c2ca87210852 0x78c1234c3f8a0e))) (q (q (w 0x30fc5164c418a7a 0x1cdc4868c3b069a 0x1c841b383611866 0xe8a516c5070e5a) (w 0x1ccc5168723159a 0x2b3600380d100be 0x1d9c2ee82c7052d 0xac01683a3068e)) (q (w 0x28b402f8acd0cd2 0x10aa566c2f10a0e 0x2b2c61dc369000e 0x15d456685cf1446) (w 0x28b428385950e42 0x2cc5d483d29597 0xe8c1c7899b00a6 0x2f340ed81bf0e2e)))) (q (q (q (w 0x17242e782a70b1a 0xdfc1be88e115ba 0x1c8c1a7834306f2 0x2b2c5d0857d145a) (w 0xda2566c5070b2a 0x2e8456683a3000a 0x28b428385951596 0x2b3614482c29597)) (q (w 0x10f408b8a6f0d99 0x2cec2ed85c9083a 0xda4010802b14fe 0x1c9c2648725121a) (w 0xd3c283872d0e42 0x2b3c39b8a2d0e46 0x92c0594a6f9596 0x8ec11a8bab14ff))) (q (q (w 0x266c10580510e2e 0xde4565858303d2 0xdf40d58a2d06fe 0x28b6283859514de) (w 0x31408b89950d99 0x2c2c14a85cf0ee2 0x190c0e181bf0e32 0x1c842ee8733179a)) (q (w 0x16542c18acf044a 0x19a43b385d10a0e 0xdf4392890d145a 0xd0c1bd836506fe) (w 0x165439b8acb14de 0x2f3214acc330a0e 0x82c1028b6d15a2 0x16542a181df000a))))) (q (q (q (q (w 0x81614a88830a0e 0xa2c33481cb041d 0x17742e485cb01a2 0xa5428385430346) (w 0x19a21b2c595040a 0xa4c5b6437f8b82 0xdfe2a1837f000e 0x170646b8c3d0e6d)) (q (w 0x172c2ea8995921a 0x8041bf87270c4e 0x2f34101871b040a 0x16542a181df06ca) (w 0x81614a88830a0e 0x45c36682d70569 0x6ac1188b6d0052 0x1aa215ac7190a86))) (q (q (w 0x16ac12583f70166 0xe8402987230b5a 0x1c5c0e586691336 0xa241528911056a) (w 0xe2c2ee85cb04e6 0x2c945e686430706 0x163439b87330abe 0x77c2a2872d1866)) (q (w 0x160c14a88830a86 0x141c102857d0b0a 0x16345e642a58b2a 0x150c0ef828d056b) (w 0x8142be82951106 0xa3615285070b2a 0xa342e585dd0569 0x150c0ef82050afa)))) (q (q (q (w 0x165428382951106 0xa3602e812c840b 0x134c209809507c9 0xf8431f83e2852b) (w 0xad630c8736854b 0xd96231863709b5 0x1b8a1bfc59b0ab9 0x20fa1f0c46108d2)) (q (w 0xf861f086f108c6 0xf8e409846f0dbd 0xa7226dc263064d 0x171615385c501a2) (w 0x172231bc3830ab9 0x166432049118a1e 0xd0c1a38418945b 0xf841f188208833))) (q (q (w 0xf8e24f867287c3 0x251a339c2a70581 0x118c41e49478b3a 0x15c1214a6f8dde) (w 0xb04064829c9597 0x27ac3914add858e 0xc3c1858bcc987b 0x231610588c4987f)) (q (w 0x1cd2565cacb048d 0x77c1234c43840a 0x18641f04c4583c6 0x6fc5e94c4788b6) (w 0x1ca2624c5170a1e 0x5b645d86a902da 0x1e4245dc14d147d 0x1ea625c7a107e6)))))) (q (q (q (q (q (w 0x19242d94c4d80a6 0x3146458863c989f 0x46a629c11f05d5 0xd1c2414c5581ba) (w 0xcdc2864c578682 0x1a8619b86a08a1b 0x1dc2351c2290d45 0x166448d4771866a)) (q (w 0x5b60b68bb69237 0x26fa5dbc17b1495 0x167c14a49bf8666 0x2c662cb8b18852b) (w 0x2ed23b4c0130ed1 0x131c5554bb5899e 0x2d4e2ce8b5298b3 0x1a2a4e2c4c91389))) (q (q (w 0x132451d468b8992 0x13162628b4e9477 0x2d5a4edc64913b5 0x190c6124b578c4a) (w 0x23162cc88c4984b 0x1d6a3aac3470ea9 0xcb433e44c18982 0x1d6e2cf8b408cfb)) (q (w 0xd92551c95f1545 0x134c5504365828e 0x153e268854e9543 0x125a3b1c4cf0ec5) (w 0x132c57a4b41898e 0x6260c481ae8997 0x13820d7c4cf14f5 0x133452c4a7b8c8a)))) (q (q (q (w 0x1d7e497875e94b3 0x2d72267c4cf10d5 0x1c07d486b8bde 0x17c1d140f981f2) (w 0x1da207dc57b0afa 0x130c4ed47698352 0x1d56269875493b7 0x2eca57ac4bf1645)) (q (w 0x13243f54b238986 0x1d8e2f6876296bb 0x1daa557c595155d 0x131c248476b8b2a) (w 0x2ece2fb8a588923 0x87a62dc64b1141 0x1edc5e7421f8c86 0x141c2ef8368979f))) (q (q (w 0x89410a45df9106 0x15d62ba805f18bb 0x31761218acb18b9 0x317e1a4851b01f5) (w 0x1c0e84c618a2e 0x8c1634c63853a 0x319e2ea8aa298cb 0x173a634c1c91545)) (q (w 0x17c3294c6b819e 0x31be63482c698db 0x25da533c3f314cd 0xdf42af4c7180b6) (w 0x6043544c738a7a 0xfcc1fb8c758e52 0x31e64ff876698ef 0x15f42bd805f041d))))) (q (q (q (q (w 0x17c110820e98f7 0x172a63ec925159e 0x76c56e4c7f8a72 0x320e1a9866a9903) (w 0x321635e83f71001 0x19a25a0c4211681 0x249a643c099012e 0x31a41604c898b3e)) (q (w 0x1f6a645c2890bb2 0x2daa646c7d313c2 0x4c34e4b6b8026 0x214c647c009001e) (w 0x2f8e5f185429923 0x194a649c50b0af9 0x204a64ac0050742 0x325e41e882318b2))) (q (q (w 0x1ea64cc1bb0581 0xbe45e94c9b878a 0x1c0954c9d85f6 0x3c0098196993f) (w 0x1da2650c5170012 0x4c0c84ca3850a 0x329e0d4800f194b 0x32a636383f71019)) (q (w 0x3272655c5010b7d 0xcc41ef4cad8376 0x3540334b07960e 0x19e09b813501a6) (w 0x142a06ac26b1799 0x2bb42c04caf8386 0xa41614aed8afe 0xb0a658c29115c2)))) (q (q (q (w 0xa40e08cb39946 0x32de48d850c996b 0x185265ccbaf0d51 0x2eba65dc55d070e) (w 0x11a462c4cbd8a8a 0x22f645e8724997f 0x1862632c02518c9 0xa92660c3830702)) (q (w 0x11f407b4cc386c6 0x331e0e38248998b 0x16b2664c0c705ed 0x2b242e64ccb8b0a) (w 0x33362cc85829593 0x333e34885991335 0x1aa2668c255175d 0x78c6394cd384aa))) (q (q (w 0x29361aa8a4c99ab 0xb02582cb050b75 0x70c6514cd78392 0x2f8a66cc2c3058e) (w 0xd543914cdb8386 0x337e23084dc99bb 0x250a670c2050e61 0x5fc19384f703c2)) (q (w 0x33960bf832699c7 0x1b3a493c59b124d 0x24373800f0026 0x245c2e64ce78dce) (w 0x305e31f8c16922f 0x1a7a674c64d0641 0x211c009800f0012 0x33b60dd82c699d7)))))))) (q (q (q (q (q (q (q (w 0x21d431e8521175d 0x64a290c3f70c4e 0x1d22677c0130012 0x2014009800f0012) (w 0x201c0d9879099e3 0x33d608f870499e7 0x184a67bc0810471 0x7d42b44cf98baa)) (q (w 0x189417645698c4a 0x25b6310896c99f7 0x1aaa67ac12519e9 0x18743dd4cfd872a) (w 0x3a436f4cff8c42 0x7d43cf4d0181e2 0x191431e4d038f12 0x1d4c24f874e9a0b))) (q (q (w 0x243a94d078d36 0x912684c00f0026 0x342e0028025042a 0x343609181250de5) (w 0x1e4a687c1210df5 0x340668086d301d6 0x34460a781530d79 0x3422689c00f002d)) (q (w 0x243444d09906a 0x3456421800f0026 0x269a68bc0131791 0x1ac43dc871b0102) (w 0xa0421280bc9a33 0x1cc2073c0d301ce 0x10960fa86c30102 0x216a68dc4690995)))) (q (q (q (w 0x18f268ec7a50366 0x7d443c4d1f916a 0x348e26883d29a43 0x349600880150259) (w 0xae2693c59f144d 0x76c1244d2981e2 0x2fce1018bf29a57 0xc7a696caef1075)) (q (w 0xb1a697c2d102a2 0x2ddc11c4d31996a 0x2dde40087290116 0x2732699c08b0471) (w 0x17ec40f49cd8842 0x14643084d358bea 0xe5442a4d378a3a 0x34e61e883cf06aa))) (q (q (w 0x26de4db886d0fad 0x22dc3cf81b310a9 0x191c4324d3b8472 0x1f8c4384d3d8c96) (w 0x34fe40b87030966 0x2d405881e104d9 0x350614885cc84db 0x350e35085770425)) (q (w 0x351611782290169 0x10aa6a3c0810e49 0x9943a64d499456 0x11b41f74d4b84c2) (w 0x353607a82c687df 0x33526a7c8fb063d 0x31ca465c8cb0392 0x2342622c53d188a))))) (q (q (q (q (w 0xdf41a64cd5824e 0x34d428388189aa3 0x141c40f4d538bf2 0x355641088ab0bd2) (w 0x20426abc09312d1 0x82c1224d59824a 0x256604689589ab7 0x17226aec0970489)) (q (w 0x2e245f14d5f81a2 0x358604c89889713 0x4526b1c47d0c29 0x4bc0b981431a7e) (w 0x141c0df8c389acb 0x34bc36f4c398b32 0x35a661c874c9acf 0x15fa6b5c11f0e05))) (q (q (w 0x25044084d6d8736 0x134c20984fa9adf 0x2d362698b4d1ae3 0x13ec27b84af1835) (w 0x35d654e88711ae7 0x15926bbc6b90e06 0x35dc4094d79872a 0x5140ac81550296)) (q (w 0x54436f87e3102e 0x35be6b787249aef 0x35ee2e78a230855 0xc9a6bec30f0e99) (w 0x5c41934d7f82f2 0x360e6118b529b03 0x97c3a64d85837e 0x361e6c0830b04c6)))) (q (q (q (w 0xbb26bec30b1af9 0x13ea6c4c24303d2 0x102c4384d8b9836 0x363e0ba83269b1b) (w 0x364618a83170e99 0x1f24190825d1039 0x91c1ee85429b27 0x365e332881a9b2b)) (q (w 0x33e435c892d1b25 0x36440f18265103a 0x192c4f98d4e9b27 0x192c6a74d998f92) (w 0x162c62e4d9b8f92 0x185467c8ae303be 0x367e31388109b3b 0x18ac5fc8d9d1a9d))) (q (q (w 0x36443f188171b32 0x1f246c9881d0c96 0x10c41d5867c9b27 0x124c35584dd09be) (w 0x189c0928d6f04f6 0x204446b836f1026 0x364c24c84b7096a 0x205c40a881d0c96)) (q (w 0x16d43c987af0fc6 0x13f233ec7c90e4a 0x189c5644d6f88b6 0x2ec440e4ac9824a) (w 0x31725d8c24b0f92 0xe1c2ae85070a66 0x248c67c8d9d0c2a 0x205c5fc86311b36)))))) (q (q (q (q (q (w 0x1a0a6c9c81d0fc6 0x1f2432585d511f6 0x354c2e946839026 0x366e6cf863c9b33) (w 0x13726ccc64b1b32 0x189431e88b114fa 0x192c3c98d991036 0x2544ed87fc9b33)) (q (w 0x12646cc8319135a 0x61c3418bf91b26 0x1f243f188b51026 0x2ec440e87af0e4a) (w 0x2ab435c467d8cfa 0x2074325867d02fa 0x16343a6467d8f92 0x36762ea8d4e9b33))) (q (q (w 0x364c24c8ac91021 0x1ebc45a881d0d06 0x22c448786148d07 0x2b263d78d9f0c7a) (w 0x1a0c5648d9d0f91 0x2374470881d0c96 0x1f243f188170d06 0x19f633e8bb10e4a)) (q (w 0x1e4c36f82d1063d 0x2b26325881c8d07 0x19f63e4867d0d06 0x13d2341c64b0645) (w 0x116c4fd4bb191ce 0x18646cec6b91b27 0x22d40f18265103a 0x34d431e4da19026)))) (q (q (q (w 0x36962f1874c9b47 0x271a6d3cd4f0f91 0x207a4e3c9f3045a 0x1ebc139827d0cfa) (w 0x189c4a0467d8f26 0x1ebc33e87251022 0x36a61328d908cfb 0x20646c485330c21)) (q (w 0x17e448785d51246 0x9f440f82731162 0x244c47d490f8f26 0x36a44878a549227) (w 0x189c092814b0e06 0x1ae46bb863f1022 0x204c0a886df02aa 0x19f43d78ac902b2))) (q (q (w 0x49417587c90e4a 0x1ebc39288110c4e 0x243e2ea8bfa8cfb 0x13dc27c84751835) (w 0x2fee312881a94ab 0x366a4e3c9c7121d 0x207432188b111ae 0x207a6c4c7af1042)) (q (w 0xc343a64da98c42 0x366a6d5c26304be 0x1ebc4098649116a 0x36b62a98cf89b37) (w 0x366c2fc8d351032 0x1e4c18683110e9a 0x366e33e8d89103a 0x190414b86a11abd))))) (q (q (q (q (w 0x25b440f85d5121e 0x36243c987af0fc6 0x1c0c08f867d061a 0x36ac3928d9b1afe) (w 0x207a487c67d0f5e 0x243c275866112da 0x1c9408f8793064e 0x36ac6cd8d7f0e06)) (q (w 0x19f63d7867d1b12 0x1902487c3110e99 0xe542b44d5f8d42 0x3626129881c9aff) (w 0x9d26cdc27d05d1 0x7ac0f981b1035a 0x239c46384fa9b57 0x231a257c4af0966))) (q (q (w 0x36be27c84fb0966 0x22d46cf85f9169d 0x36c63c987c91026 0x36ce409864d1a3d) (w 0x1c926d8cdb10f5d 0x367c6d94db582b2 0x36de3d787c91162 0xace1598d890639)) (q (w 0x354e3c98d531509 0xacc6a98b871035 0x1934159c7930c7a 0x19f43ba88b51026) (w 0x22d43c98da30f5e 0x207a6d1c8130c9a 0x1894310881b1866 0x36c440c8db71b46)))) (q (q (q (w 0x243a6d1c7c90f5e 0x22c468f490f861a 0x367c40988210c8a 0x29b43c94d1f8f5e) (w 0x243a6d8c81d0c92 0x36de2ea88190d32 0xd0c1a389ff157d 0x368c6d88db693ff)) (q (w 0x368e68f88b51026 0x1e4c6d18d351695 0x368e409881d116a 0x2e0e0d98b8319f1) (w 0x2a1461984ff1032 0x1894310881b103e 0x1ebc68f8da30c72 0x347e33e87750f26))) (q (q (w 0x35426d1c0d1052d 0x35462ca85070bb6 0x18f26d8cd010e49 0x6045984db791ae) (w 0x36dc321881c9663 0xaca6dcc8b11042 0x11f40be8d7111c2 0x1e4c5cc86b91ace)) (q (w 0x1b7a159cac90e4a 0x1f243c982d11226 0x25b2159c7c90566 0x1c94159881f1ab2) (w 0x19f43ba87930f5e 0x1d9a159cdb91a3e 0x162c48785530a1e 0x231c23c847314a2))))))) (q (q (q (q (q (q (w 0x205c2ea866119f2 0xacc6dc8d1f0fc6 0x35644b687928567 0x143429f467d8e4a) (w 0x19f440f48e19816 0x2692159c7af0566 0x367c159467d8102 0x1a0423842b38f5e)) (q (w 0x8a42bf44718cba 0x2bbc40e465d8442 0x244e4ae863c8d03 0xb045658c1d16c9) (w 0x20625ccc1c916d2 0x35665cc8c1d9226 0xa242e98cd70a1d 0x36e65658c209acf))) (q (q (w 0x207a6ddc74d0376 0x367c5a74dbd8bd2 0x36ca6cfc8ab0f5e 0x141c6aa881f0c42) (w 0x1f8c6cf8b991196 0x1dd440988b50f5e 0x22d455c4d558566 0x1ebc31288130c9a)) (q (w 0xc8c2ff89fa9b3f 0x359c6cb8d4b0d72 0x2e6412588cb0a1a 0x208432687af0fc6) (w 0x355440d8d9f0566 0x207440988b50f92 0xf6c1d145ff8eea 0x89c4d683b7118a)))) (q (q (q (w 0x1634100857f13e6 0x33e41c38ad49197 0x18845a74ad58cc2 0x1ebc56a881f12ba) (w 0x8046d24d559032 0x91c12281bb1546 0x178c6cc857c9acf 0x30840dd8aa3047e)) (q (w 0x359c32087e31336 0x359e5518db89843 0x3554610850b0baa 0x308615986410fc6) (w 0x190464588cb1ad1 0x35561518adc9197 0x30840e48cd71196 0x232e1598813116a))) (q (q (w 0x308657385e31975 0x27ec294845b139d 0x352c56e86b90356 0x25742808da11842) (w 0x204c45a8ad5103e 0x19024e7c8190566 0x2baa65dc5d51ace 0x195c27084dd07f2)) (q (w 0x16e430c827908b6 0x15242a582190b76 0x14a43a685d10a8a 0x2b740d581bb1546) (w 0xacc3a588150fc2 0x1ebc40c895d103e 0x8640cf8c208433 0x273c65d881f0a02))))) (q (q (q (q (w 0x22d415987e31032 0x8663d786251026 0x322c3308d4b1b39 0x7245cc82c11aaa) (w 0x17fc465881b0432 0xacc3f18775103a 0x1f24409864d116a 0x1526450881c8433)) (q (w 0x35422a5c50715a1 0x94c67445bb8b16 0x204c3a5c81d0bff 0x1d9a10cc2190f92) (w 0x273e2ea88cb93fe 0x27fe2a8847f0c31 0x1f244098db50431 0x1d2e3a587748433))) (q (q (w 0x167455c4ad18b32 0x1894326877515d7 0x206c32686810f5e 0x322e45a881315a2) (w 0xc540dd89cf15b9 0xacc3f188171b22 0x206c3128b4e9aa3 0x1f2445a8ad10f5e)) (q (w 0x276a45ac8130432 0x22d44ae89c70932 0x206435087e31aa2 0x322c2ce859f0ffa) (w 0x1f24409863f15a2 0x198210cc219103a 0x8643a548b588b6 0x204c6da87c91026)))) (q (q (q (w 0x2e6455c42198f92 0x1dd23a5c2b30fc6 0xc84125874b1b12 0x208432388110c4e) (w 0x207a3a5c7af0f92 0x2b5465d49c79272 0x2b463f18b9b0a0e 0x18c4645c5e315b9)) (q (w 0x1641d14cbb8566 0x1d341008aed128e 0x138c2a88a9115ce 0x72465d88df0962) (w 0x1f8c40b8ad1183a 0x204431384d30566 0x138c5904ad18f5e 0x2e6c4f98a510a1e))) (q (q (w 0x2c863f188170baa 0x2c84190824b1ab1 0x1f2415987e315a2 0x86432088110c4e) (w 0x36ea568c74b0f5e 0xc8430a824b0bc6 0x205c2c6858b118e 0x19043e482b30fc6)) (q (w 0x2c86568874b0432 0x17543f188171195 0x7244c58c5c9197 0x295c40f4b9b8566) (w 0x2e6c40c850f1196 0x1614590881b072a 0x134c3fe87c915a2 0x86432088110c4e)))))) (q (q (q (q (q (w 0x2b723a5c74b0f5e 0x2b243a54a578376 0x1a043e4474b8f92 0x1d2c3ba87c91592) (w 0x231c27b474b9376 0x20443138aea9377 0x1dd2568c8210c8e 0x191c40e8ad115de)) (q (w 0x1ebc3a587c91042 0x2064325891295a3 0x16742cc881d1196 0x232e40886270d42) (w 0x1a02489c41711bd 0x232c3ba881d0c96 0x1d2c3e487af15a2 0x1d2e0be8a548d03))) (q (q (w 0x1a02465c085046d 0x35dc392468191ae 0x2b4645b881a94ab 0x8f4161810d0161) (w 0x2bae6a5893f0546 0xb0c6b280cd11a1 0xdc086810f011a 0x1dc57580b9016a)) (q (w 0x1f8c40b84fd10e2 0x2bae0558c54821f 0x1972590c22704d9 0xe7c04f465d80b2) (w 0x9b46c883c714c2 0x2b4403b83170b16 0x43c43887750116 0xacc3f1881709fa)))) (q (q (q (w 0x1ebc3fe81450432 0x55435c814b0e06 0x1a0439281510dbe 0xec6c84ad18f92) (w 0x13a460d80df0236 0x2b425cdc7e3102e 0x2e6c087877504a6 0x54438186b90dbe)) (q (w 0x134c392814b02aa 0x8643e482b30c82 0x43e40e8681028a 0x1c0c568c14b0e49) (w 0x8643e4810f096a 0x18fc52a410f8d02 0x43e34087c9021e 0x43c193826b1af9))) (q (q (w 0xc9c135890e8433 0xb4c18f4681821e 0x17b42f98866921f 0x2e6e128899c94ab) (w 0x150260ec0e518b1 0x25426a4c55869e 0x13c4c580b298bb 0x137c34e83eb00aa)) (q (w 0x262e0a2810901ea 0x116265dc099048d 0x30526a8c329065a 0x96c1914c158132) (w 0x1374226849284b7 0xd7e33b835e889b 0x18ee26e848b0c75 0x2ed233bc25110f1))))) (q (q (q (q (w 0x25c4d74d5588b6 0x35664da8320935f 0x1e8a2c7c58f0afd 0x21ea6b2c5fb0be6) (w 0xec08b487b86aa 0x290e2fd8a429acf 0x9226b4c5570c31 0x2adc41e4d898132)) (q (w 0x9ba6ccc2911b2f 0x2192137c19f0346 0xfcc3624cdf99be 0x1cd25facbf50d6e) (w 0x154c6844d9d956e 0x36862f98bd89b3f 0xada6d2c5530a81 0x20c26d9c0f105a6))) (q (q (w 0x18b430a4dbb88c2 0x17ec2fb879c9b7f 0x370e1688a009b83 0x184c21f83870905) (w 0x9841224dc58c2a 0x263c44f86d29b8f 0x263c4dc86d6913f 0x340407686cc931f)) (q (w 0x9940dd82469373 0x6a40078cee9b93 0x20ac545882e99df 0x254c06481169b97) (w 0x185433085e10536 0x16f214dc56f0076 0x1da22dec4210c3e 0xc240c3829b060e)))) (q (q (q (w 0x373622d8d370ade 0x1da26e7c6611ac9 0x20b214dc56f0536 0x374e2298dd195de) (w 0x35b214dcd370535 0xcdc2878ae30b16 0x175467c87670aa6 0x35b64af84770c7e)) (q (w 0x29a26eac25310c5 0x127c3bb87110c3e 0x257c3b48d6d09ba 0xc1c18182f10536) (w 0x51418481871ba6 0xc2460447779b9a 0x1ddc604c1450f96 0x187c6d047779b9a))) (q (q (w 0x185433085d1107a 0xc1c6cf4da184e6 0x116c64b828b19f2 0xaec0d988371b42) (w 0x208c3cb85fb01e2 0x114c13987770e52 0x4c007812a8eef 0x187c311885e9b3f)) (q (w 0x15f46e6c63d1b43 0x1854548862b0a16 0x15bc31f82f51b3e 0x2c226ebc3071a6e) (w 0x45a584c57b0666 0x1400680fd01c6 0x142c2ab8b090426 0x2a4430c85e10c56)))))))))) (q (q (q (q (w 0xbdc677803b0c2a 0xc1c6e886611bae 0x34dc2b784530c7e 0x7ec3ec4dd988b6) (w 0x1bf424f81210cc2 0x116c6ec871d0f96 0x376669687cc83f7 0x116c6e7845303f6)) (q (w 0xd341f583c683f7 0x4402f805109c2 0x142c2ab8b090426 0x18642f0862d0c56) (w 0xbdc67786151522 0x114c31f8dd11bae 0xc0c18386611a6e 0x1c9c3c386f280a3))) (q (q (w 0x5140288c089b9f 0x208c494883c80a3 0x7ec33080511baf 0x5143bb8309030e) (w 0x37566ea832080a3 0x35b43bf80f118b2 0xc0c18382f71b3e 0x281c4f9477f92be)) (q (w 0x154c571850f0b16 0x257c4918cf9066e 0x1e1c4948710940f 0x374c3bf8cef140e) (w 0x257c181830708a6 0x37640a28c091b9e 0x61c0fd845300a2 0x1460a287770612)))) (w 0x1442fd8b47177d 0x1ddc184818703f6 0x51828a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,70427603630808318149271692),(26,24181209833117721066348558),(40,22747117217990681056890429805493665134330247888983),(51,136128234229064991239091504120160942432262),(53,1094498417932353582),(77,589326561757607511420547760262),(84,8966185102140568354862),(96,5903656245652006002824),(106,7121253957703136583710),(112,8966176068551893532811),(115,284753714274889124271362351123),(124,12215058583),(125,8781713157805590560972),(129,136127569817955574348880391086603411529738),(130,102266796662930),(135,12886425686),(177,702614870398582801),(182,123158188392481),(196,2089335797133173826439968242941962),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(212,107214464712872),(215,4353827965996116467737),(220,10847144912192706764806),(222,8781442908838773792903),(231,819750800968704134),(232,1035923583082487942),(233,1035927981128999046),(235,7301964598591474057116801623982150),(253,102443908626695824838084380821409507207701293557255078443477557280),(258,133606435250206),(263,837765199746654346),(264,1053944579064430763),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(268,837757502158413910),(271,20106865611006487074551378498111995970),(300,9187577554025263325362),(301,4722659247634501599249),(310,515041091202301341315915432076),(311,99517682008208),(314,16616688732438838669006218255830958086),(321,282280554095039643588122443794),(326,111612913737874),(330,1013423729169260689),(331,837769598330101906),(332,1089973376620331187),(333,616559428273799648607244329105),(334,1089973376486105234),(336,174244678830563355141440700973356967067714),(338,936862535504150670),(345,12483739734),(346,127557845319710),(407,194621209395299),(412,14794739153262386675778),(430,247614002861602096447494873094),(431,2069053392970647705593469678927878),(434,319417849944453044246726025241),(436,113263121064070),(437,4665506392969185958954794556178566),(438,126457663250566),(446,1071983720075436198),(447,1076488417939357864),(459,2028466291749516073564784185065478),(465,113263389532298),(466,128656552321162),(467,128656686538890),(472,1639371844329545772),(477,62871706699349633019265160),(481,71939277558301698171396231),(486,3948026620171965292614),(496,136354475475033),(497,3579091738697908314141),(503,38690090776634817505730592),(516,2028478670243140771177216585777168),(524,117112015798416),(530,8633724777281158995983),(531,12470512451469814947858),(533,14228807826),(534,16242073746),(540,14832787602),(550,21270122681189348739701061769352183834),(553,11677712430),(558,122408203798455938494070850),(562,7342484249757629472850),(568,2434136767347830231678982132613144),(578,136354476007576),(579,9150598492535645274264),(580,819754099772031030),(584,517964540790104138),(596,247616118703174372530829410332),(599,5050884559977448772069167811788957),(603,1026942224498704541),(608,436896997308817433),(610,549504032235331615),(613,4243161012903637934105),(615,38689980055634130512371737),(620,136355079987377),(621,106114617516192),(641,194621209362531),(642,125903880405126),(644,71939720343210412343918790),(645,16242229475),(646,16242262243),(647,15705358563),(656,21269940099887927812431337643221180433),(676,4722753828175485460512),(677,1094503917570941109),(678,13282196222757367775272),(679,508950193568473105),(684,136355080093896),(685,136355080093864),(686,128108541313192),(687,136355079848104),(692,486447588594638895),(693,7489927591911066394671),(695,16711876789),(698,130305752514731),(707,8966176081197418266670),(708,1639371844329504812),(711,8781708637711677890730),(713,130307833036972),(733,606664070238193087282589221030),(734,4353954082180255375410),(736,136347630092318),(738,134704335896755),(745,133605830860978),(751,73451025250241279394693320),(754,136903694917813),(755,614091408168631960482851913922),(767,508960088569274400),(770,38690090848689662831566896),(795,128108541386920),(797,2596452991836997541229438672568342),(807,14905550241887463145536),(808,14351864145614343323654),(809,71939572769257272575639686),(810,14315123789751604543522),(811,15089887040847405711394),(812,1121530462735163553),(813,14499591230488700059682),(814,8781708622316568699019),(815,14757976289297786732608),(816,16712098008),(818,576525630670880827),(819,38690090871220856651710520),(820,80273610948638),(821,2028466291749516060052333485178886),(822,3187043),(823,62870046276201970373058696),(824,3285347),(825,134702456807590),(826,15052993570294320398402),(827,292759817121161233),(828,72241730450702581410390176),(829,3318097),(830,508932599234945041),(832,102265319989334),(833,508942495779258400),(834,14942313105852063088706),(835,3285357),(836,1035908187906162790),(837,3948067152569081397327),(840,1058448728514674830),(841,1089951383434608754),(843,80273610948720),(844,136905574113449),(845,702641815480746012),(846,1116972981198831736),(847,1053922586415644778),(848,16040878255),(849,130307833077937),(853,414381198463688735),(871,684627416971264024),(872,1049409089505460272),(890,576527830231081054),(891,75264044999737504878420162),(906,67103057766501668680491147),(924,100617260769449),(925,1067423488015138896),(927,819735405792378934),(928,837749804301860922),(930,864771402066083904),(931,396364600662482975),(932,927821796849270862),(933,68917073752787108832157841),(934,98967590600790),(935,80273610948698),(937,1008886590141939808),(938,8781663602815117344928),(940,4464621029226963206169),(941,69520872399639044158505094),(943,9150593969136419160096),(945,544983389170819097),(947,134156727894228),(948,1026919683100868776),(949,74962366992199753001402566),(952,116009685147786),(957,73450877460088965743984778),(958,1053942376617959478),(960,8781713157803979694219),(963,29319919523416563847004189),(1013,576525630670880859),(1076,8264925050529462878257),(1077,589329282504743856253971128342),(1078,864786795631353905),(1079,64878166204483),(1080,8412728726838417309849),(1081,8781650092016033931406),(1082,360331405596811281),(1083,15503966415),(1084,216198623455862801),(1085,35667112149311342361632815),(1086,9150621011627119288416),(1087,783720353071489158),(1088,71939757236698009872507022),(1089,1094503917638443206),(1090,1013431976244936864),(1091,4722803380417380745247),(1092,436897547735801887),(1093,576525629798441019),(1094,1035907085978312785),(1095,576527830633734238),(1096,752166015937077346),(1097,6752310036589534044258),(1098,130857723322563),(1099,74962182506742967994745030),(1100,8412670175645416308881),(1101,463901001410535466),(1102,100617059246215),(1103,1116992773347090489),(1104,4722875425365424463904),(1105,85769423954013),(1106,100617260572819),(1107,15704998011),(1108,15436030071),(1109,16644882551),(1110,299615645240557872449226924064),(1111,136351656632407),(1112,16644489335),(1113,136354878374007),(1114,16712097881),(1115,481917598943272974),(1116,6862972480582209224718),(1117,38689205319406831901335581),(1118,4464548966683981905950),(1119,38689205319406831364472861),(1120,299615645240557872449226932256),(1121,8965991420966902775942),(1122,1062978716488294539),(1123,9187505493132019597506),(1124,12876277769596593307714),(1125,355810761995796497),(1126,136905506832562),(1127,10536615994),(1128,80273610948694),(1129,1121520015226888345),(1130,725165861938143262),(1131,95),(1132,123155839189050),(1133,8412728726288862822560),(1134,8412728721340187803801),(1135,1026944424931295426),(1136,1089998668676251814),(1137,14899863727),(1138,1076465869292830766),(1139,8412728724089973891266),(1140,8301989711202151415872),(1141,64080595611984007657504902),(1142,98414478450714),(1143,1876188),(1144,4353949547791886106646),(1145,1117005969500332110),(1146,100065961238662),(1147,105565331054656),(1148,12214788126),(1149,1116998272918667321),(1150,1117015865104736310),(1151,1121529912374952103),(1152,9150593972441799458873),(1153,136354475204704),(1154,8301872590671187656762),(1155,8523422688884007772335),(1156,14315123807345938333762),(1157,136351925067834),(1158,16643973150),(1159,576527277119430688),(1160,1099011915446534354),(1161,8412728729037776109713),(1162,16309330098),(1163,73753441168057331587858579),(1164,8781708627814328426662),(1165,1062978718233223343),(1166,1117025761380720704),(1167,1116998272918937664),(1168,133053792837696),(1169,136905506963634),(1170,1094504467595583658),(1171,15503990991),(1172,576525631207751771),(1173,136905507012824),(1174,136352327802993),(1175,16644833409),(1176,136354475802753),(1177,14832279698),(1178,13825851438),(1179,1058448728716075162),(1180,576527280475193435),(1181,126457260597382),(1182,4827778054336911403977479103758496),(1183,12282405030),(1184,549489186278096927),(1185,995414275643351176),(1186,1044962120432017583),(1187,1040432130981970062),(1188,38690090776634817572503577),(1189,130857387450534),(1190,62264033538115550323064846),(1191,783706608773414958),(1192,121508115734677),(1193,116560246309013),(1194,1008892084880662555),(1195,16309330130),(1196,8781492448984833335435),(1197,8781519474430888452238),(1198,16241320039),(1199,2040037),(1200,102816619372691),(1201,7711315536895115788319),(1202,130857655943341),(1203,123159598211216),(1204,8523395675534191083655),(1205,38690090871222504845148185),(1206,63225878470682),(1207,6494024117452704669832),(1208,1035927975893524519),(1209,97309933518862),(1210,481917598876090382),(1211,71938244396500788295458962),(1212,134156123865292),(1213,36876591452328371157786674),(1214,2170465435547780508135207559380998),(1215,4353683833213707083801),(1216,54407565543407564495143048),(1217,71939277558301695017074823),(1218,941322698448797744),(1219,4464643520832861315094),(1220,71939720181062681064751242),(1221,185592349622126690117712609464216785114034601313665089),(1222,752166012715458582),(1223,1116998270905163831),(1224,9150422825756194070571),(1225,4722659247085215547417),(1226,16643997726),(1227,463901001343385614),(1228,1071985919098314891),(1229,1071985919098216587),(1230,4722911454162376327200),(1231,4722875446807511965743),(1232,864757652734271518),(1233,1116999922856960055),(1234,508932599234830350),(1235,463901001410535438),(1236,4353683833214512390169),(1237,15839494325),(1238,130853629173902),(1239,932341341543014539),(1240,16376365165),(1241,8633918497494601515146),(1242,95667175825457),(1243,864786795630829615),(1244,819738700904062999),(1245,616563056637872164009267445920),(1246,38690090871222506590363704),(1247,1026942225639629000),(1248,864790646137094288),(1249,864793395117564060),(1250,3948017612972643049501),(1251,8928800658954488864854),(1252,4353900032388126662703),(1253,8596714219736106721327),(1254,302093037177474007727421743159),(1255,9187573052074970857666),(1256,4722911480554212614192),(1257,136903694622889),(1258,797207510372909136),(1259,1067477914444718154),(1260,869294245563072656),(1261,508960090381475872),(1262,1094477526070509718),(1263,1013431976446238880),(1264,4722911480553876881456),(1265,508932598966394894),(1266,5313171247268398153742),(1267,1094477526070542490),(1268,12953428128),(1269,38690090848697359345778705),(1270,38690090848697359345770513),(1271,1013431976714641568),(1272,15839469781),(1273,136905507045596),(1274,4353895502396998934550),(1275,7822338328240803946633),(1276,119310837670022),(1277,4169401061505165950993),(1278,133603213631638),(1279,136904701452441),(1280,67624327643168),(1281,38689205319407381590048793),(1282,6715398548333900587023),(1284,1094498968359362743),(1285,100617461874835),(1286,8302034753246612430993),(1287,9039454100151123853394),(1288,1099011915513651410),(1289,549471592951046173),(1290,66524816015392),(1291,549504033309311041),(1292,136905573965977),(1293,9039954005207722934360),(1294,576527830633660503),(1295,36876185524866361928048666),(1296,4501487493027436552234),(1297,133605831123122),(1298,4353868498392762802201),(1299,8781650092566124912779),(1300,1099011914909311159),(1301,14161469587),(1302,15772401839),(1303,1099006967040090316),(1304,1103515514603757734),(1305,508966138500882511),(1306,12282380423),(1307,15772475614),(1308,8781695141206782566535),(1309,4243215057748501389391),(1310,71939646596776408078729384),(1311,38689205319406831901343773),(1312,8966189605742276329642),(1313,391843957598208031),(1314,9187577552375861838018),(1315,576527829425700951),(1316,15772401871),(1317,106114214789265),(1318,8596714219736106983503),(1319,8412728721340188074137),(1320,9003074082841747325122),(1321,136905574064341),(1322,136355683164247),(1323,8929061901823508865193),(1324,4353895520541424082966),(1325,100617260589203),(1326,130307900334302),(1327,71939277558301698372518023),(1328,100616656593031),(1329,3579091739248066830368),(1330,73450914385104509913620614),(1331,4722875442959758254112),(1332,576527828821663799),(1333,14564352151),(1334,576527829425700919),(1335,8929233021562488823895),(1336,75264044999740253590274208),(1337,589328980125760083292073820354),(1338,71032878404546850786484418),(1339,8006463442074871758880),(1340,1035928531555958952),(1341,4464548966684519170080),(1342,16712106073),(1343,7674498634683864121393),(1344,36875705900513246224801823),(1345,136903694917843),(1346,16712098018),(1347,12282150963),(1348,127005875183751),(1349,576525631207858270),(1350,289712427268365160154757873716),(1351,576525631207751739),(1352,136904701575337),(1353,9187550532427431993513),(1354,1121529913046130869),(1355,71939646596776409689555138),(1356,8781690634858375987335),(1357,133602944925843),(1358,1013431975707648145),(1359,4464621029227030569039),(1360,581901340111485294469973606594),(1361,136905574105255),(1362,100617260572807),(1363,1121529911972389045),(1364,869290396869722256),(1365,4243174525351855054870),(1366,576522879072731153),(1367,73450951463264434129584322),(1368,134156258123989),(1369,544999334170386520),(1370,133606502310101),(1371,576527830231007319),(1372,1117019160016011358),(1373,15772426447),(1374,16711876821),(1375,75264266374178837206991042),(1376,16711876725),(1377,901257224969807697868629819435),(1378,3579091739248066830365),(1379,977334450822586399),(1380,8657748033),(1381,1071953480082833547),(1382,133602945179798),(1383,1094504467595583690),(1384,47283362340893),(1385,38689795628729638756933664),(1386,136905506996401),(1387,3948026620171965292558),(1388,4464621029226963197977),(1389,133605830910133),(1390,1089973376687440038),(1391,71939646596776410427801794),(1392,133603213631654),(1393,9187505488733100589209),(1394,1049465720126496918),(1395,16712007861),(1396,65289816489413132611166344),(1397,534853270023877722919169892497),(1398,1090000867967975594),(1399,576522879072854048),(1400,842273746773524627),(1401,7969754636150751019153),(1402,436899197540114461),(1403,8412728729037172129949),(1404,1049465722005545110),(1405,8006323828837021392928),(1406,136905506881717),(1407,1121529911972421813),(1408,53199119357155448965939336),(1409,725149913113362480),(1410,75264192109764900800970802),(1411,71939572769262770536964298),(1412,589330793994194933590863241416),(1413,71939757254709658328088714),(1414,9187582055974079889602),(1415,71939277558301698439864459),(1416,8670987650219026014347),(1417,564568668182813988854263464093),(1418,1008927826257715356),(1419,1071983718196101225),(1420,8670969628123868012742),(1421,9187573051525080752340),(1422,136354476007629),(1423,1094477525197996179),(1424,515041091312990812957427482764),(1425,508960090113040416),(1426,74962182506742967994884294),(1427,134156190974157),(1428,576496489988358169),(1429,128106058031264),(1430,122105197422654854925770786),(1431,576496489652805661),(1432,8302034753246746648721),(1433,4169401061505165942801),(1434,133605831155925),(1435,8781442908838572466311),(1436,1058467970437398582),(1437,1094503917571219669),(1438,71939277553795349765021835),(1439,14564352146),(1440,4501523517975896342554),(1441,8781695141208057569449),(1442,3691784823846066375211000162336800),(1444,8781708649256818393226),(1445,549504033309335646),(1446,564568667629312561060009681041),(1447,549504032235569217),(1448,601709892008019875144679391426),(1449,1040428282691272873),(1450,36876185524866912287842330),(1451,486447590205251631),(1452,91812442529806),(1453,4722875446807511965713),(1454,576525630670856271),(1455,4464643520832861364249),(1456,36574359938844929332338713),(1457,71334740474159586953936978),(1458,873796744135131270),(1459,8966135548799832473746),(1460,127005875363990),(1461,39549157744366023161490262293113553030),(1462,71939609680754869359984774),(1463,49482385727535),(1464,1116954837042126938),(1465,8634085135073625366571),(1466,576496489652789265),(1467,8265069139326038040614),(1468,614076294640081469416294187040),(1469,1121530463070519464),(1470,599232499111764944048062873734),(1471,6862837375892594237487),(1472,1876088),(1473,75264597920111876423213103),(1474,4353949574183454040102),(1475,549497982371119151),(1476,8781690634858308878479),(1477,8781690634855624401031),(1478,128658095980751),(1479,8486511180284925698087),(1480,4624946529753796700167508703051933),(1481,576496489585704977),(1482,616563056637872162360201330848),(1483,69823878811473872481214658),(1484,8781690617264579412143),(1485,38690090632498186805313553),(1486,126458401448070),(1487,136905506963668),(1488,1071985919098724522),(1489,508963937799643153),(1490,508950193300037649),(1491,7600896307071447253050),(1492,79170139185167),(1493,113259361722383),(1494,3800452665383265624078),(1495,4722875446807444717585),(1496,564568668182832007651624870082),(1497,463919145969901590),(1498,396364601467789343),(1499,106114214731921),(1500,4353823444802960932889),(1501,927843788289327131),(1502,102265051283483),(1503,12214788186),(1504,69520835190854387031949326),(1505,7600923311624432263215),(1506,927847080649941007),(1507,8929021365024385925136),(1508,8929034874177625145458),(1509,564559297937638673671957897362),(1510,98967590600734),(1511,837768498281513018),(1512,8412526040113757700186),(1513,71939498793112749145948328),(1514,16309330146),(1515,1990885),(1516,36876591452328370083913778),(1517,864790096045736000),(1518,864749957629435968),(1519,36876591452328370553708631),(1520,105560834465856),(1521,8781690634858308878470),(1522,8966189605742276296870),(1523,1035933472713662528),(1524,8966189605742343676070),(1525,1071983720075149383),(1526,130307833036971),(1527,16376365229),(1528,71937949244090909535092874),(1529,1071985919098577069),(1530,113259362132049),(1531,58032903917492130325921817),(1532,9003105614084372316335),(1533,128651115544635),(1534,1116976276981891161),(1535,15503966383),(1536,8264979100320718872634),(1537,279048158010132321621127127005903496290314),(1538,8670987641421523443850),(1539,4178562654333706465385734193397792),(1541,1058473471284658342),(1542,8486321992267675230262),(1543,435806883542358030672054009992),(1544,7195099482442733838508),(1545,8781708649256550097071),(1546,8781690624410935222407),(1547,8523413698176957669511),(1548,788210208870621214),(1549,8412728724089973784721),(1550,680106771759169623),(1551,1004399485672153223),(1552,136904634179752),(1553,589330187723269991831885406374),(1554,4464621031976145002543),(1555,134705611301043),(1556,16241352734),(1557,436884901741330464),(1558,576527280475168847),(1559,130857655705675),(1560,36876591447815424607707186),(1561,136905507037415),(1562,517971138665267270),(1563,1094503917571219657),(1564,9187573052624927580329),(1565,954879133305340103),(1566,510069986276425370615704436753),(1567,106114147655710),(1568,71939609680742224103784590),(1569,129208119345182),(1570,74962182506741865060286606),(1571,127558382452825),(1572,589330189235921020824535269543),(1573,927841585306673206),(1574,918845935957803149),(1575,508963939007725616),(1576,1116992771736944734),(1577,549471593487917085),(1578,1071984270166507591),(1579,123159866613912),(1580,517963990832963606),(1581,508942495779250208),(1582,1008928923822727311),(1583,1071985919300223182),(1584,130857656164558),(1585,599232499111751435999570624679),(1586,12282093703),(1587,136905506996391),(1588,1121530459916198055),(1589,1094498966211616915),(1590,589328980125755559897210118278),(1591,1121530459916198038),(1592,71938244396500787288752267),(1593,9150657044280012767398),(1594,869283245211238416),(1595,7121168354119737008158),(1596,134156727894237),(1597,71939794188743396533059756),(1598,73450951463264431780536494),(1599,9003105614086855344295),(1600,8929061901823508881577),(1601,17115838912022541379696567684838801414),(1602,8265069165717538734161),(1603,932341339932188702),(1604,15101190319),(1605,9187582063669453185190),(1606,614087779804302704712058667056),(1607,9150611980242568675448),(1608,1116991675178483832),(1609,8929296118144881705130),(1610,71939757272735053362872459),(1611,1089994261569142806),(1612,100617260753065),(1613,1067447680156934282),(1614,71939498851665591682850984),(1615,85772309971079),(1616,124806650757288),(1617,8412557571359201657000),(1618,564559297457987292910505246854),(1619,8412526040113757872262),(1620,8929151952371149840465),(1621,36876591447820373215297586),(1622,589328374592844530914273124519),(1623,1089995916675719335),(1624,133603213631623),(1625,8412557571358731862166),(1626,8412557571358731853959),(1627,8929287105995609694383),(1628,43526052381573457734139934),(1629,8781582520977380917383),(1630,8596759261228663439377),(1631,4464630029828476837910),(1632,16711819465),(1633,7674777890850203615367),(1634,9187491977930661314694),(1635,8781474434036232470663),(1636,842270998262898835),(1637,1067423488015138864),(1638,1058470170803429546),(1639,8670987630975357599883),(1640,4722875446807444709393),(1641,648580472037040158),(1642,6899789433930282745942),(1643,127005875388591),(1644,8523422685585472848022),(1645,71939609680759267473563782),(1646,927798153926205470),(1647,614056949244283857841571946528),(1648,133606165790750),(1649,8302034751046783672473),(1650,123708011577497),(1651,810742502202212376),(1652,53330676416544),(1653,1053941280395296874),(1654,100617059377302),(1655,1026919682631098536),(1656,927840490828922958),(1657,8486430115490425069607),(1658,85765866643483),(1659,216198623187427345),(1660,16712098024),(1661,58827831853082),(1662,3948017612972643278879),(1663,128655343706227),(1664,100065758928919),(1665,8633913996085943459883),(1666,549505682912321630),(1667,8264843986837359870045),(1668,1008905284121591904),(1669,589330187723269991831885373575),(1670,85768014356507),(1671,6862891406993494630427),(1672,1008885483583037465),(1673,564555065922452710034360025104),(1674,1035926881885814886),(1675,8929251051358054056050),(1676,69520097465186833368743983),(1677,4464630029828476887065),(1678,9150620988537844391975),(1679,123157786050646),(1680,3947868970543292342289),(1681,355825057190371342),(1682,13087752347),(1683,8191291231260732776587),(1684,4353823445353052291103),(1685,8781447412438468468878),(1686,8264717858555103141920),(1687,576496490122567705),(1688,8412557571358731714695),(1689,355810761995763743),(1690,16241319991),(1691,16711983320),(1692,579425455088583571087947325454),(1693,70730646769417284110114830),(1694,16644055105),(1695,8302030247994227081244),(1696,1099011913835569335),(1697,1076485117055426698),(1698,8744693534779314937998),(1699,47282154250255),(1700,14228807863),(1701,810745251450986582),(1702,100616455266439),(1703,74960485185556819997106208),(1704,531476438915244054),(1705,9187573052621638787158),(1706,977328953398583327),(1707,8523395675534191108231),(1708,783705508590133280),(1709,8781708621766947094667),(1710,8781582520977380950155),(1711,15235530927),(1712,589330188498078278923557355655),(1713,136905574064281),(1714,133053121749079),(1715,7969754632302258978961),(1716,136903694819497),(1717,702608824829468699),(1718,616567590035886217426590048409),(1719,1013430876397371481),(1720,1013428677307007121),(1721,564568668182813981154997411985),(1722,564568668182714883271296229521),(1723,999846400638591007),(1724,4501492001575336108111),(1725,133605830836370),(1726,106114147655766),(1727,3984978655114472939567),(1728,106114684526745),(1729,4827792911429812183138106617438374),(1730,589330189383521995011975905449),(1731,869290945887281238),(1732,8781582520427289559175),(1733,564568668182813991052883787921),(1734,68917073730263064254103705),(1735,106114684526737),(1736,11275575382),(1737,8006395888080460709905),(1738,589329282504856493531709431974),(1739,73148276804557915904786519),(1740,4543722796107627665462498278752343),(1741,549502380417671210),(1742,8928800659504244645918),(1743,8412526040113757782171),(1744,133056611442779),(1745,950361788171845811),(1746,9187550532425552830630),(1747,9150449851752541503520),(1748,133049162055739),(1749,2028404386284037923464322595741730),(1750,136905507004585),(1751,616563056637872157411526312093),(1752,100065759379479),(1753,36574359866792833389576223),(1754,53332085841953),(1755,8590934134),(1756,71939314388726255191449766),(1757,1116946039942357079),(1758,133049028108374),(1759,16711917784),(1760,126456051982423),(1761,553978491985723417),(1762,1121530462668038296),(1763,8781438404139701903502),(1764,8781474434036165386382),(1765,8929278044364891471962),(1766,8929278044364891471963),(1768,576510234689134624),(1769,6420043450086314221600),(1770,8928800655104251650080),(1771,8929233008368617783390),(1772,8265006106525521272864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576111,get4 s2576111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f639385bd0e69 0x1dde41e861f1b31 0x1aec3bfc9fb1059 0x18542e885bc940f) (w 0x15f46e68dca8b7b 0x18ac6518a910a16 0x257c31f830705e2 0x2d1e22d86150522)) (q (w 0x328c5488c931b95 0x185418382f10c56 0x3026148895f0c7e 0x2a8c6e5862b1611) (w 0xb1c1838cd90a16 0x3024085847f08ee 0x324e148895f0c7e 0x137424f8bd90e21))) (q (q (w 0x2aac3494d999b42 0x2c242c5834d0022 0x155c6cc850b01ca 0x18fc5308a911ace) (w 0xa44139896112be 0x17844a985d10c32 0xc1c6514d678c2a 0x13726b3c95f1ace)) (q (w 0x162c57180111a0e 0x2a8c2e88d991612 0x18fc66c8cb50a16 0xa44139896112be) (w 0xb1c6b3847708fe 0x5146b3810b060e 0x61c5a38c930eee 0x1dde02882910612)))) (q (q (q (w 0x20bc24f81210899 0x18e42f9883d0e22 0xa4418481450eee 0x29dc2de477780a2) (w 0x1bcc39a849f0be6 0xa443bb87290e4e 0xc24028814504e6 0x1dde183800e8b7b)) (q (w 0xbdc4d982030351 0x77c3bb812b0322 0x28d4085856f0c32 0xc242de82c30582) (w 0x146028895f12c2 0x19342dec6490fad 0x3366325883a9927 0x144649cc930f9a))) (q (q (w 0xe6c178857e80a3 0x206c3308ae30b16 0x18fc30f8623103e 0x341e40887e3102e) (w 0x33e42a983070e99 0x34d440c828b1acf 0x1e4c683863d0bf2 0x11c2683c8130c9a)) (q (w 0xffc24984dd0862 0x17841a683a909be 0x17f40a280ff0c2a 0x1f8c40b88150fc2) (w 0x1c943818121093e 0x2044148881f0c3e 0x206424f8a7713fe 0x1c0c40f892912ba))))) (q (q (q (q (w 0xa440a288110c9a 0x1f241848d07103a 0x2cfa218c0511026 0x175433085cd122e) (w 0x11c63c98d351aa6 0x24a440f8a770cc1 0x1c0c408849f08e2 0x11c640981450612)) (q (w 0x15bc30c81df0eed 0xb0451a810b11a2 0x10c423889610586 0x205c40987c90c9a) (w 0x36cc3e5405180a2 0x22bc39388310f2a 0x11c616988648863 0x1dde6d98b930d91))) (q (q (w 0x1abc47e89fb0f41 0x24c422981450eee 0xd7a3bbc8af04e6 0x6cc20f83fb0802) (w 0x115422b84e10362 0x1e2c23080f10576 0x1f3c3e187db0d66 0x114c1e481450eee)) (q (w 0xd7e45782731262 0xfee39b8b9b0d51 0x5bc1af871d0e32 0x24c41398431028a) (w 0x29021afc45300a2 0x150c1eb836714ca 0xaec0d58d1d0a0e 0x36cc43387fb10c2)))) (q (q (q (w 0x3c431e861f0c46 0x100645782730c7e 0x24c420088fd1689 0x1dde2308a3e8803) (w 0x100448bc7db0dfa 0x1ddc37944019262 0x10c41af84010e6e 0x1444988453028a)) (q (w 0x11843bf435f84e6 0x219a200c8310d76 0x5146e844319252 0xe842bf477f88a6) (w 0x29de51f871094cb 0x295421884611252 0x5143bf8b458522 0x1f2c49487d89a0f))) (q (q (w 0xc2452a8d071aa7 0x144498835f0522 0x1c3c24f8cde86bf 0x18341a78b1699bf) (w 0x6ac0d9882908ae 0x3c423082d31a52 0x1c9c41887950f96 0x337a58bc8af0c7e)) (q (w 0x228266fc45315de 0x337c48b4d0785a6 0x114c0a28309162e 0x29926ccc0511262) (w 0x1f2a532c63f041a 0x1dfe02889310efe 0x28ac161898b05ed 0x18ac2e58d410ae6)))))) (q (q (q (q (q (w 0x262c3f588609317 0x10c6389849f0862 0x18f4226c6390899 0x36ce4b0869c9317) (w 0x29941838c8f14c2 0xc0c4c5862310c2 0x127c090844d0862 0x51442987370e26)) (q (w 0x323e577870e8863 0x10c42308453147e 0xc240c38917028a 0x5141af8d990efe) (w 0x20e21afc0511262 0x228441d44318c46 0x1f3449881451202 0x245e69684528eff))) (q (q (w 0x24c40a2835f0f9a 0x23ec2a4435f80a2 0xd7c3e481450a93 0x366622980511262) (w 0x29fa6e5c309030d 0x23c09b832100c6 0x3cc26f88d107d6 0x127c0a2810901ea)) (q (w 0x20440b787030242 0x207c14882c30e4a 0x20846cc8dcb1272 0xd7c40987c91022) (w 0x345a028c0511262 0x33bc2be4063909e 0x1cc2084c63f1942 0x2bbc39941379516)))) (q (q (q (w 0x14602884d486bf 0x1f2a53fcbf509c1 0x188c4044a8b9252 0x9444654d178ffe) (w 0x1b2416986ae9197 0x372e30e88629b33 0x3c6e6c1910581 0x3d46984dcf8012)) (q (w 0x12ec4774d3192be 0x1cc26edc3490696 0x11244a94b5d96ba 0x1c3c090882c9bbb) (w 0x1da467782f69bbf 0x378e24f89c49bc3 0x37966778d9f05ed 0x379e09286271315))) (q (q (w 0x33a26f4cb930d75 0x1e7a6f5c6b104a2 0x1abc61982511a42 0x18f42fd8d651b82) (w 0x114c6f48deb0c4e 0x17ec4454de9821e 0x1e5c41187b31bd7 0x14408781451bd2)) (q (w 0x37be3268cd89bdb 0x37ac3934ded9bda 0x37b446a87190e36 0x2356028810f030e) (w 0x1ee44e5c4ff1395 0x17546198a850c22 0x18f43df845b114e 0x1bec2fd8929147e))))) (q (q (q (q (w 0x1be26f5c7890f62 0x379c313849f14d2 0x114c3268deb1ba2 0x107445a8bb49bdb) (w 0x20f413985d50b9a 0x1ecc313896d05d6 0x37b43cb882312aa 0x189c5a748b5821e)) (q (w 0x1c64393871b0bf6 0x23540b788b50e52 0x22d6028810f028a 0x1e243e08b9b0d61) (w 0x20c45cd86ba91ab 0x2e6e31384c492ab 0xfee1fd88af12aa 0x24c41fd8b930d5d))) (q (q (w 0x114c0a288d50efe 0x14408788b51262 0x1f043bb86fa87f7 0x114c58b888b0eef) (w 0x222c411477f915e 0x24c43bf88d58f66 0xfec0b7810f115e 0xfee0288145116a)) (q (w 0x1e9c3bfc88b0f95 0xfec47b87cd0b7a 0xc5c65043fb80a2 0xb0c3b381df0512) (w 0x33e40858477058e 0x187c3df85d50cc2 0x1d9a45ac7b10c7a 0x33e4085847715f2)))) (q (q (q (w 0x1ee43df85d50cc2 0x61c45a85f70be6 0x22d602883fb021e 0x1d9c1638af91545) (w 0x175467c810b08ee 0x113449487bf0cc2 0x5143d88c010242 0x5bc38d86fb021e)) (q (w 0xfee1fd8051116a 0x323a226c1451ab1 0x22d66e98de7093e 0x114c0a2844d02de) (w 0x25561fd8051021e 0x3674647cd930cc1 0x364e0a286a90e66 0x116c2f986610e69))) (q (q (w 0x5bc3798af50c7a 0x364e39386271b26 0xbaa6e9c5f30e21 0x25546c94ded8246) (w 0xfee028810f07f6 0xfec22981451a59 0x1ac44fd87bc87f7 0x28fc37d4955828a)) (q (w 0x1ec4230895502de 0x14408781450f82 0x70c56e495587f6 0x18f2084c1091b27) (w 0x17b44454df1914e 0xc8412886c90d76 0x127c50e87129be7 0xc845b786271bce))))))) (q (q (q (q (q (q (w 0x5144aa8df302de 0xfec028810f08a6 0x255448188d492ab 0x181a46ac3fb00a2) (w 0x222a28ac5150a22 0x144393871b121a 0xfee6f788d507f6 0x141c52083d70a85)) (q (w 0x7a40d587d307af 0x8dc11c85f71242 0x18fc45b87d50c7a 0x26dc3e580810c4e) (w 0x127c6f346078d66 0x181c0b786fd11ab 0x114c26a81450f96 0xfec3d387cd021e))) (q (q (w 0x1461fd871d00a2 0xfec303c5bd0f99 0x32bc56e405180a2 0x25560ac8ce887f7) (w 0x3c43ca4a1d84a2 0x70c5704b6f9022 0x287650e8452995f 0x114c50e8aef0d89)) (q (w 0x350250ec1590c9a 0x33a62ea8661167e 0x37be19b83310a75 0x114c2ffc1590bfd) (w 0xa6c0fd4df3905a 0x116c51f41fb88b6 0x28fc18381fa8537 0x114c6f985ff0e1e)))) (q (q (q (w 0x2874184864d02b2 0x175457d861483f7 0x1934494881f15f7 0x2044381849f02b2) (w 0x1c0c24f8afa9beb 0x1e4c6fa8d351022 0x7ee0ac830903f6 0x2192615c1591855)) (q (w 0x337c58b45ff8bfe 0x15240ac84530c9a 0x193422981fb0612 0x35ea0fdc4d502b2) (w 0xa446588549832e 0x2d1e5a382f6962f 0x20bc38881211315 0x1c4255bcab719bf))) (q (q (w 0x2d3c2f9882f093e 0x2ade0ac864d156e 0x3684415861d105d 0x2a442b78d9e9beb) (w 0x160c2c5850b15c6 0x257c31f830714ca 0x4ac02d801100ba 0x37d455b4df792c2)) (q (w 0x2b8c6044df79bee 0x2994106858b05ee 0x257c4b0874f0022 0x2d1a532c3071a62) (w 0x187c3498a77041a 0x37d41838d3114ca 0x19346fb8ab70c72 0x3a532c96102b2))))) (q (q (q (q (w 0x28fc22d856f1522 0x206454488d1060e 0x2044381892912ba 0xc246748a65103e) (w 0x564326896112be 0x4a466a4a6583f6 0x193452a863c94ef 0x20444e38820956f)) (q (w 0x2d1e0028c9e938f 0x376c18383031b3d 0x76c17982c09813 0x13c604803b015e) (w 0xc244b0812b011e 0x13e0288a1d03f6 0x464088844312a5 0xdc07a8a350887))) (q (q (w 0x143c0e18cee92a7 0x35ec07082f70606 0x3026183829115c2 0x1a743a789390d25) (w 0xc0c0074c9f962e 0x2ade6fa8ab699ab 0x83417b8b451ba1 0x327c60489c7156e)) (q (w 0x1934229896112a6 0x254e1848ddb02b2 0x254a4e3c7691bc9 0x28740288a65009e) (w 0x344a027c4d503f6 0x37820fdc0090026 0x110a4a9c303060e 0x3d451a82c7003e)))) (q (q (q (w 0x14003812c8887 0x4c007812c943b 0x103459080b494cb 0xf1a55bc07515c6) (w 0xd34146840d1a8a 0xf406f80d912a2 0x1d455b8119022a 0x257c50e88f51a4a)) (q (w 0x126411683c692a3 0x45422d8ae309ba 0xf6c1ea812d01b2 0x193403a8951011e) (w 0x287447a8d2502b2 0x23c13643d592be 0x4e4571812d081a 0xec088811901b2))) (q (q (w 0x23d469283d514ca 0x37a418a895f143a 0x3f21eac1590c9a 0xf42ab81190012) (w 0x186430a85e1069a 0x2a3c3a048f595c6 0x23c0498d650d26 0x1dc215826d119a)) (q (w 0x43c14b88f5068e 0x23d603b814284db 0x46c23f8ae3096e 0x9b406c80130076) (w 0x2c2c6b28df084db 0x4400a833316ce 0x254631f8337066a 0x10341a68ae31579)))))) (q (q (q (q (q (w 0x254418a826d0822 0x37a41ea8317021e 0x379a136c64d02b2 0x23bc3db88270932) (w 0x43c0ac864d04da 0x9b6027805109aa 0xec03b8ae30235 0xf5606c80130286)) (q (w 0x29e2206c0cd1149 0x257c4ff85570ed2 0x229606e81108823 0xe2c53c82bd0231) (w 0x18542f0834d13fe 0x25464af8ae30c32 0x1d043f882511a41 0x541998b0b002e))) (q (q (w 0x18fc19b800b0022 0x18542088b0c956f 0x257c571856f0c32 0x19840ef8adc8823) (w 0xdaa590c619161b 0x35b456e81c312c6 0x257c5328b2108b6 0x15402d828d143a)) (q (w 0x642146c40d025a 0x2c8456e800f0012 0x373a1b5c95f0cc2 0x77c67c4a1d8ed2) (w 0x41c16182c7053a 0x29840cd80730286 0x12e44af836b143a 0xb1c0ee811080e7)))) (q (q (q (w 0x1cc06c80f30026 0xd0418a828d06d7 0x193455b83170822 0x1ca532c95f02b2) (w 0xd0425c828d07aa 0x1ce4af83150822 0x5643268aef0d2d 0x114c00580150022)) (q (w 0x114c532831700e6 0x14426a81590c9a 0x3732039c26d009e 0x257c1b5426d832a) (w 0x187c57d87be851b 0x1bec60081211316 0x22d40ac864d0f62 0x1cc0ac864d08a6))) (q (q (w 0x2d3a039c04f021e 0x189c416436b8c76 0x564326836a87ab 0x255412987bc86d7) (w 0x264443044b988a6 0x17fe2ff8452916b 0x17fc2f68b9b1be5 0x13c039810f0972)) (q (w 0x1ce3308862809f 0x12e6005833116d9 0x17ec2ffccd90c79 0x255602788130f2e) (w 0x25844098ce91b2d 0x33644aa804f107e 0x116c62c4991809e 0x2ade3238d0694cb))))) (q (q (q (q (w 0x26442f686470c79 0x245a4c8c04f1026 0x245e4c88633009e 0x52c38382e311b1) (w 0x18f246cc04f122e 0x2bba48bc9311206 0x17cc2ff49918c96 0x1d4c02d8d6d107a)) (q (w 0x1044590828d081a 0xc546848a610fd2 0x204c0288917062e 0xa364aa804f11b2) (w 0x34b2206c04f0bfd 0x1c1c0a5840d0c6a 0x13540278453051a 0x18fc2838cda851b))) (q (q (w 0x17fe3138822881b 0x13c46c87b3051a 0xa3631f8b88809f 0x208246cc63f1691) (w 0x19a248bca551b7a 0x18324aac0f501e6 0x188c4164afb88c2 0x1df43ca4b4590ba)) (q (w 0x21ee2fd887a8efb 0x2d2600880150d11 0x2e263c882d3101d 0x1e4a5cdc0df0235) (w 0x30266e088190bf2 0x1cc264fc6610e6d 0x4c34d4cd98c46 0x236266dc00f0012)))) (q (q (q (w 0x19341af4ce99336 0x1c5c18486f302ca 0xc545e7435f809e 0xd7c38d4717862e) (w 0x17cc42c435f809e 0x1c0a683c95d1032 0x36b439a4d139ba6 0x2f342fb85f30e5e)) (q (w 0x1cba692c725121a 0x1c9a696c7370bd6 0x2a3c39a4d319116 0x13c3268d309a8b) (w 0x4c34b464d86be 0x30c2698c00f0012 0x189c3934c3184fa 0x36f6125831c9b2f))) (q (q (w 0x18fc2be822318f5 0x17246d185ca9b9b 0x11dc29987669b9f 0x34926e9c6150c26) (w 0xb043798289062e 0x23e43938dd315ea 0x2434330845b0baa 0x17dc2f9872f0e6a)) (q (w 0xd7c171804f021e 0x17cc655435f8c9a 0x13c1af87288c9b 0x108413e864c809f) (w 0x1fac3e5435f8c46 0x1fae46786fc8c9b 0x2fca57ac6230f95 0x162c5844dd38c7e)))))))) (q (q (q (q (q (q (q (w 0x1f4a6f0c34d1613 0x1bf2536c78b14da 0x118431d814d0612 0x3c43e68a850fb6) (w 0x189c3d3878b0e3a 0x37963e5861f0fb2 0x1bf40a6829b0c29 0xa6e3e585d5119e)) (q (w 0x1f6c29485470fad 0x1f646f284ff0536 0x1f343e586270c3e 0x1f4c0d985f90e3a) (w 0x1db43e48a6d0f16 0x13c3e685bd009e 0x247e48f863c8537 0x1932536c5d90c25))) (q (q (w 0x193602787d511ee 0x2faa6f2c61f0f95 0x5343f54beb8356 0x1f6c2308de98c76) (w 0x187c31387d91866 0x1e2c3e480f10f96 0x37cc47b863c9be7 0x1f3414d864d0e3a)) (q (w 0x31643e5429b809e 0x1f342de829a8c9b 0x2a8c160429b809e 0x37de2e186129be7) (w 0x10441a083471611 0x354a584c63f1ba6 0x354e3e987c90bee 0x17dc22a8c8308ad)))) (q (q (q (w 0x1f4c52387c89907 0x17546f94a47809e 0x37e60a686fc9be7 0x1f2416180e51bd1) (w 0x1f2c31387a70522 0x37cc3ed84611bd3 0x291c31387a70522 0x1f243e5871d1aa6)) (q (w 0x291e027829b0f9a 0x17546a9c4770ecd 0x16f45234df38cc2 0x9622dec04f0f9a) (w 0x9662df85d104e6 0x18fc2a18465058d 0x1f64490892888cb 0xc5c45d86fc948f))) (q (q (w 0x29ac2a98aa717b6 0x33e44e7845b15f2 0x1f443e28a470cc2 0xa6c2de87cd0f96) (w 0x37324e7c04f0e3a 0x2a4c23289510b16 0x1084490863f1612 0x1f143e487cb0fb2)) (q (w 0x9642dc44658fa2 0x187c210846509fe 0x1f2c3e487d91242 0x9642838df284b3) (w 0x14426a8607139e 0x1462de829b009e 0x24743ec89311515 0x18f212cc04f00a2))))) (q (q (q (q (w 0x11842f6871d1bd2 0x24c43ed82590f92 0x13c3e6829b00a2 0x1461108cee809f) (w 0x9662fa85f10f39 0x217a14dc14d0df5 0x119667f87bf0c4a 0x18f22decbab0471)) (q (w 0xe542a7460788ca 0x1da40098d7a9263 0xc441868ca092a3 0x291e0fa8a12939f) (w 0xc9c0f181db0a79 0x18944304af98c7e 0x189438d4b098f82 0x55c3534de98e62))) (q (q (w 0xc346484df3829a 0x188c4184dfb8622 0x334c3994dfd90c2 0x37fe3b48d7a99a7) (w 0x2172700c2a30ba5 0x2872701c7bd03ea 0x1aa250ec1a90026 0x1c6a0b1cdf302c6)) (q (w 0x1ef2702c7ad0116 0x17c442a4b7f96fe 0x202c12a86b69c0f 0x382e1f988be9c13) (w 0x18ac0098dcf1791 0xc444e78dcd0a36 0x365c38d4bc9861a 0x18fc62f89c69b2f)))) (q (q (q (w 0x317c6774dcd9942 0x317e650863f11b2 0x203a706c1490e0d 0x3cc0c84e0f8bda) (w 0x384616182c1146a 0x954358811f0d4d 0x35ac3d74e13977a 0x4c5a586969ad7)) (q (w 0x376c2fd800f0012 0xc341898d090912 0x347c0278b4b8622 0x18845a54e15914e) (w 0xc441868bc9179e 0x2d2e70a8d1f009e 0x1c9a3bbc6270eed 0xbfc0274bc999b2))) (q (q (w 0x101445f4b4b9696 0x33e46b2863c99b3 0x154c604863c9acb 0x323c4174d659aca) (w 0x189c310882d0d76 0x58c2298d651bd6 0x23326b2cbb70626 0x1074210886311da)) (q (w 0x20b46ef870f07c6 0x18cc32487bd0e66 0x13c5a583131aca 0x127c3794d659a3e) (w 0x1ddc68f4deb8e4e 0x118420288868eef 0x1ddc41688310d76 0x35944978c511b2e)))))) (q (q (q (q (q (w 0x2edc18981631a3e 0x13c17f804f1696 0x116c6b68c968eef 0xf5c41c4c519522) (w 0x18f449c8623107a 0x20dc628883f125e 0x8dc0d581b303d2 0x17ec411863f0472)) (q (w 0x21a4409872901e2 0x1ca435e80811076 0x114c26a87770f2e 0xf5e0278b4b176e) (w 0x28723bbc2ff1b2d 0x262a5a5c311061a 0x33624c5cde71a1e 0x204440e86b90c92))) (q (q (w 0x376c5a54c978e06 0x13c1eb8d0f8626 0x34943bb863c9a3f 0x1c2c6d687109a4b) (w 0x262c2f985f7093e 0x323c3de4d658c7a 0x187c31387bf0d62 0x2c8422d8a071aca)) (q (w 0xb1a503c163033e 0xbfc5034c8f8216 0x1c4a503cbb70626 0x18f44c585ed093e) (w 0x1bec66c87bc9317 0x10044c586270d62 0x349450382ff02c6 0xc4c5db819d033e)))) (q (q (q (w 0x100602783d71a3e 0x7a413982e90f79 0x19846b688cd05fe 0x124c20e842110c6) (w 0x228c399882d1bbe 0x10043198649125e 0x135402783131a3e 0x347c5db8163192e)) (q (w 0x20f2200c04f0626 0x320c30f845b0cc2 0x20dc2fb81b50c7a 0x20cc2088c510752) (w 0x7a40ce88130ea2 0x65402480e5046e 0x6ac16380f30582 0x208c41d88690472))) (q (q (w 0x1ca45db86bd0102 0x1fa4027877909aa 0xf5c68f8a610802 0x20f457087b29317) (w 0x20fc31e89390c4e 0x8e40d5898b1206 0x1af4040883b10d2 0x1ca44118d1f176e)) (q (w 0x10043bc804f07ae 0x116c17f8b209317 0x12441b81b51906 0x394079819518a2) (w 0x6ac0f482c70582 0x104411c82370752 0x20441d892f10d2 0x6745308bb70d7a))))) (q (q (q (q (w 0x208c4c58d0f033e 0x1fa43bc87291026 0x135420088330ea2 0x1efa027c04f07ae) (w 0x1b5a1ebc61f0c4e 0x1b52200c15902a6 0x20ba208c6e11116 0xf5e1eb87b10c42)) (q (w 0x5ae0ac816b0d99 0x1d4637086270da9 0xdae40e836b1059 0x20ce3ca86270f11) (w 0x3ac31e84630c75 0x8b418a8bda8c77 0x379c467486993e6 0x1f6c6d68868919f))) (q (q (w 0x1f4c46785ed0932 0x1bf431d85f71242 0x10043e48463147e 0x13c3e5871d0dae) (w 0x37fa434c4d70462 0x2f42467c0131942 0x2354414498b8026 0x2b7246ac7b90e16)) (q (w 0x281e0e1855319f2 0x8c03d89630165 0xa4c07b8347000a 0xb041638483030a) (w 0x2a8c1c381e5064e 0x341c2ea8cf915aa 0xc34590845b140e 0x135c5a582ff0622)))) (q (q (q (w 0x20c451f871297a3 0x1c0c51f881098a3 0xf8462885ed1907 0x376c118804f17a2) (w 0x151c46a4bd189ae 0xa842a28883105a 0x188426e8433094e 0xd3c1b883d7114e)) (q (w 0x2894443863d099e 0x1f9441287050f62 0x129e2088c510c76 0xbfc26b83e11906) (w 0xb9c11985ac992f 0x9cc27f85850a52 0x37142e486310a8a 0x10742ea8cf9119a))) (q (q (w 0x47c31e84cf07ae 0x18ec38287b1105a 0x135c118804f0822 0x281c22d8c8311aa) (w 0xbfc1868b4b1642 0xc4c5e88c971bb6 0x8ce26b8231009e 0x1c943668deb1405)) (q (w 0xc4c118804f0466 0x534365423389ae 0x57c3794a0382a6 0x8cc0afca030d9a) (w 0x135c118804f0626 0x2d2e4258d308467 0x2072119c23310d1 0x215a434c7fd15a6))))))) (q (q (q (q (q (q (w 0x11bc4074bd186aa 0x2eec1754c838dba 0x188c5aa4c978f5a 0xf84569886496ab) (w 0x209c4c54cd989ae 0x343e23787c09317 0x7ea4a4c9490e6d 0x89456741fb8d7e)) (q (w 0x343c36a4d1f9482 0x9a61348b4a9a1f 0x363a692c5ed0e99 0x32bc4554d3184d6) (w 0x5a43664d65922e 0x54c352416982ae 0x1ff26b6c1690d52 0x17dc4144d8f9c1e))) (q (q (w 0x118c3744dad9022 0x20c42f688109bd7 0x1c4c2f687029bff 0x1ffc04286ba9c1f) (w 0x385641686bb13c6 0x385e40e85ed10c9 0x1a6270cc93f15b9 0x1f4c0e18a931462)) (q (w 0x24842f685f70fb6 0x17b466c4a318c7e 0x386e5c087689527 0x38763ff8ad31059) (w 0x248a549ca931b1d 0xc344e78e1f8ed2 0x218a710c5d517de 0x118c0a9880d15a6)))) (q (q (q (w 0x17546e28e209c47 0x2a4c4af8e231c43 0x17cc0a980ff09ae 0x341c4218e209527) (w 0x1904549859b1156 0x3fc18d823309ae 0x33646c74a938bee 0x19841c3837e99b3)) (q (w 0x3886320837f99f2 0x154c4038ad310ad 0x118c0a98e2319f2 0x3364712c5f70be6) (w 0x2a4c2f6815301fe 0x2cd42ab848299b3 0x2352713ccf90cc2 0x17dc320859b0626))) (q (q (w 0x54c18d823319b2 0x28242bb877a91ab 0x3451580c7163e 0x32c432082c301ee) (w 0x166c71245778522 0x35942bb8d070c82 0x8cc11888d51526 0x2cd23bdc0ff0636)) (q (w 0x19841c38483139e 0x2b4c3de48d599f2 0x388c31e86210f5a 0x54c07f84d711aa) (w 0x3882549c77b08c6 0x2a4e549831b0466 0x2a4c58fc3d70c79 0xd540d74a938ef6))))) (q (q (q (q (w 0x18ec2318e1c99b3 0xa826b2c1530ef6 0x2acc1ff83af086a 0x29ec26e85471c47) (w 0x1f94412882d1052 0x18ec6b2859b1062 0xc6c11985b50c82 0x2a4c3bd846302a6)) (q (w 0x2a4c3bd8b1e9527 0x359601189dc9527 0x118c0a9863b1c39 0x2a4e17f8a929c3b) (w 0x21521fdc19f07f5 0x129a712c7b90c4a 0x166c2878e270626 0x135c3208e1d1492))) (q (q (w 0x54c07f831b0466 0x2c7c549877b08c6 0x862253c2ff0ef6 0x14d430c421982ea) (w 0x2a4e683863c8ef7 0x38762f485eb10b1 0x1b1a714c5f110cd 0x1c2a1fac80d07ea)) (q (w 0x67c6c94e2b9566 0x3874714885a9b27 0x38a628c853a9c3b 0x38b643185e910c9) (w 0x218c717c5f110ad 0x201c2f8880c9c63 0x381e703885e9c67 0x1eba106c20d0b05)))) (q (q (q (w 0x246524bfb97f6 0x1722652c00f0352 0x14bc1638e3594d6 0x175467c86610a6a) (w 0xfcc60387fe9c6f 0xc4c26e84e11146 0xc6c1198877180f 0x198271dc1531c73)) (q (w 0x20a271ac5d51c6a 0xa8251fc70b147e 0x151c28a843510de 0x228c1fc83ff1566) (w 0x28fc2f584dd09c2 0x143c71a831318a2 0x8cc2da8c071492 0x189c3ff42a18636))) (q (q (w 0x382c38944358f5a 0x145640788651062 0x21a6253815310d1 0x18f44558e271c41) (w 0x21a452488a70a1e 0xc6c11980ff09ae 0xc4c28a48699c76 0x33ea437c45b0cc2)) (q (w 0x22d44308bfd024a 0x116c11886611a1e 0xc6c119886f1492 0x54c07f886908de) (w 0x185429a8c8a90d3 0x14d622d86410c32 0x21be2378d931bf6 0x320c0458ad717f9)))))) (q (q (q (q (q (w 0x21bc71d4a3f87e6 0x21be434831b0466 0xa725fec2a70539 0x77c0e88a79000e) (w 0x186430a85e315ba 0x3874547886698a3 0x116c2378c511a1e 0x54c07f8231180e)) (q (w 0xd72603c86f10d2 0x149c38181b5094a 0x1ae42d182190a52 0xffc20283f916ae) (w 0x206c27084dd0a02 0x341c40c881d0f5e 0x8cc5248815103e 0x6d61e481530636))) (q (q (w 0x181a10ccc010f61 0x116c6288a491c3a 0x8c418d8233036a 0x129c434886f180e) (w 0x34c461f41b585fe 0x5a60af81690d52 0x1c8a1aece370c81 0x3fc399816915a6)) (q (w 0xc6c1198877036a 0xc6c119835d0a6a 0xffe2878e3487f3 0x2b4c39184a59492) (w 0x1984633845b058e 0x1bd20b4c73302d2 0x1cbc0b487350c42 0x3fc18d823307f2)))) (q (q (q (w 0x25240b4c1b50e36 0x1ccc2cd872307e6 0x6d418d82330c82 0x129e189815e87f3) (w 0x18f21fcc0ff07f2 0x388c26e45359bd2 0x168e2a385eb14f6 0x16d4237872b0e3e)) (q (w 0x1cdc1fc872f0e66 0x3fc25381b502d2 0x1cbc2f5871b1a8a 0x6d40b4873707f2) (w 0x5a62f9872481ff 0x287207fc2ff01fd 0x22da0dac30b061e 0x1bd604083f984aa))) (q (q (w 0x14fc434c02b13f1 0xb0430985c310ee 0x70c5488553058e 0x25262f98cde90df) (w 0x282a5abc1210f61 0x7d41764a0b81e6 0x20443d781251803 0xb40e84c079036)) (q (w 0x29e46318adc987f 0x2a8c15082c698a3 0x19842ea835d08b6 0x1b34501831b0466) (w 0x1b72150c31301fe 0x38e42cd86eb147e 0x280c2f586e9146e 0x190437686cd0626))))) (q (q (q (q (w 0xa84378831b0466 0x3fc20842a181fe 0x17cc36f42a18542 0x18f415080ff0dde) (w 0x1b5415086ef0c42 0x323c19340ff81fe 0xa863308ad518ce 0x1754150852f1aa5)) (q (w 0x1452150ccf90cc2 0x22ac18d823310ee 0xc6c11986410542 0x19041508713029a) (w 0x18f2208c31b0466 0x292428a4a039612 0xa845018713029a 0x190407f83130822))) (q (q (w 0x20a2208c31b0466 0x215c40383f3117e 0x8cc51b8a490e16 0x3002501c5eb0636) (w 0x242c31c881b1ad6 0x17b42fe83131406 0x5343814a038822 0x104418985ed1406)) (q (w 0x28fe2308ad29407 0x18945fd885d1012 0x28fc3d74ad38c7a 0x21dc56987bd0f5a) (w 0x104418d8233146e 0x9ac6784a3f9406 0x5ec19389e9061a 0xfcc1344ad394fe)))) (q (q (q (w 0xc9c270830d04d6 0x3fc5698a7f02f6 0xfcc10f89da84d3 0x1f8440a87fd1032) (w 0x11ac2368461103a 0x158451f841104d2 0x9a618d82331492 0x37c2208c3f31759)) (q (w 0x336a134ca0304d2 0x27a4384830d04d6 0x5140a68df3064e 0x9a6189826908db) (w 0x25242f9849f105d 0x28dc2328d13180e 0x181a232c31b0466 0x9a418d8233146e))) (q (q (w 0x1196189826908ca 0x104240ac2691526 0x218c42c880d0116 0x1eb470284109293) (w 0x252431087bd0f72 0x10446d487ae8823 0x29241348465102a 0x341c303831b0466)) (q (w 0xc4c236826908ca 0xa86150864084d3 0x37a407f87251b3a 0x9a418d8233146e) (w 0x1c8c1f988bc8823 0x1cdc320859b0e66 0x9a418d82330822 0x1cdc23087248823))))))))) (q (q (q (q (q (q (q (q (w 0xa8439b87330b46 0x3fc18d82330b6a 0x1044397872b0e3e 0x351438d446584d2) (w 0x9a420884651a0e 0xc4418680d48823 0x104206ac17b064e 0x3fc13480d502c6)) (q (w 0x24a441640d58626 0x78c29e40ff90c6 0x336a208c1c304d3 0xbfc06a44658e12) (w 0x1bb4231881c81ab 0x215c2fb881c88db 0x2d41c280468c0f 0x2144074047815e))) (q (q (w 0x8bc64d40af8d92 0x13e25e804e845f 0x290225ec231136d 0xabc4dc472b8b2a) (w 0x22f62ca8d1e902b 0x2eb238bc3090e2d 0x13241e644cd899a 0x24a62698b30879b)) (q (w 0xf8a440c5971101 0x167c6c443e3897e 0x26de3118a209293 0x177a4dcc33d14e9) (w 0x165c64a45df8b2a 0x28fe2fd8d289407 0xfba4b5c5ed12d5 0x16745cc43ef8986)))) (q (q (q (w 0x274632189d08987 0x2e1a520c63f1b71 0x1a846244a758c4a 0x273630f89cc94ff) (w 0x36aa549c16f1699 0x14742dd4ad3831a 0x2c260b78d748b77 0x2e4a45dc4bf1175)) (q (w 0x187c6184b3182aa 0x2e1e7098cd2969b 0x12ba263c4c71a71 0x63413a44af89a6) (w 0x1346268863c84eb 0x1832555c4bf1555 0x12fc45f4b998bd6 0x19e0ad8066917f))) (q (q (w 0xfba0adc4bf1271 0x13245aa43ef8c8a 0x28be2ed8a2e897f 0x2c824e6c5fb1399) (w 0x67c5034b21833e 0x2d362fd8b4c940f 0x22fa4cec6471339 0x132429048bf829a)) (q (w 0x148615285a08993 0x2d5635d849f0d4d 0x1a22112c22519dd 0x2a3c0314bad8a02) (w 0x17b435c4a8f979e 0x2be6c780af010a 0x1b225fdc34f0719 0x3242603c6b90bda))))) (q (q (q (q (w 0xfe440e4c319a4a 0xfe44304c499036 0x301c62485ed10ca 0x143a057c90b015e) (w 0x389c4f983f98ada 0x1c3246ac8d51b8a 0x312633282eb0246 0x1cba631c4cb1059)) (q (w 0x4dc39a4c8399ba 0x1c8c2cb8c7a826f 0x151c4e88baf0b0a 0x2f346c983fb0e5e) (w 0xbfc1868cd30e66 0x1aa411881370622 0x1cdc06a87290302 0x14d617f8534826f))) (q (q (w 0x1cbc6698c3d0e65 0x4dc29a82051576 0x1ca439b81810d52 0x3546eb413781aa) (w 0x30f617f8b1e8a6b 0x322e41c8a37106d 0xbfc647c6650f65 0x1b8a64ac0d51072)) (q (w 0x326e40983e1035e 0x5ec35e8c8510e9 0x20ec40083551936 0x32542b08a491916) (w 0x322e09b80d51026 0x37c2267c469099d 0x189c35d4c9585fe 0x123c2a74c9b8d62)))) (q (q (q (w 0x336e3d887bd0f5a 0x1ffc12a8b71175d 0x336c313882d1052 0xd544074b719936) (w 0x2dc4267845910b6 0xd545d244cf81d6 0x1ba437686dd16e3 0x133e31e84cf0d4a)) (q (w 0x207440c89ed0ff9 0xbfc26788210d72 0x5fc64a8a371576 0x4de09b8c8b0302) (w 0x60417f8927015d 0x4dc4558903146e 0x214266413781aa 0x17541ae88d4899f))) (q (q (w 0x4dc29a82a10c82 0x20f41ae88368543 0x204c15085f30bee 0x1722150c13701aa) (w 0x15b4463835d866a 0x13c43188df10b16 0x15dc32086610baa 0x234c4af8231187a)) (q (w 0x1cd229ac2a1026e 0x278a2bbc7250be6 0x1b1c43188d58102 0x1bd43d749ed8be6) (w 0x27b435c881b103a 0xc3417f8add0356 0x6046838577146e 0xb0229ac5350542)))))) (q (q (q (q (q (w 0x95436146f591da 0x1482476c1f51c06 0x3194463858b0772 0xa4c07b800b0056) (w 0x257c63382c1058e 0x387a290c66111a6 0xc44290886f0a5e 0xc3427984f10c62)) (q (w 0x33e432086610baa 0x4dc4af82a10a6a 0x9bc64041378462 0xe8a150c3271552) (w 0x1486576857d0b2e 0x218c3768d1b1059 0x51c3874535903a 0xbe4031486f8e66))) (q (q (w 0x21c427d49ed85f6 0xbfc6408326987b 0xc445478137061a 0x2a3e48b830d05fe) (w 0xc4456e81db1949 0x2a3c4af832705fe 0x1eb2547c137061a 0x1ef435887b913d6)) (q (w 0xfdc2664c818f82 0x325606585ce9917 0x2172647cc8f1071 0x2ba66dc7bd0cca) (w 0x35443f040af90ee 0x337e3328cea99bb 0x1d9a647c903191d 0x2cd41a689ef0c5a)))) (q (q (q (w 0x2414243c8db090e 0x121a482c3c90f56 0x241433287f1149e 0xbfc118850f0b42) (w 0x1eec56b87b0890f 0xfdc35887ad010a 0x336c52586b10f5a 0xbfc647848710ee)) (q (w 0x4dc32081a101aa 0x31244154487951e 0xc4c2438665114e 0xc9c0ed82c104e6) (w 0x22aa243c13705fe 0x292c17f8487015e 0x30c466f40af826e 0x2bc17f8311179e))) (q (q (w 0x27ac3ff40af861a 0x189c418882d1052 0x3204455863d1936 0x4dc52583270496) (w 0x2bc51b8a4905fe 0x18b433c8580890f 0x1da451185cb0c56 0x273c6848bd519de)) (q (w 0x35405784870622 0x4dc1868a8f0c82 0x7242ce8c72815f 0x1ebc23087b2826f) (w 0x16744a584c2890f 0x383439446798392 0x15f20b1c1630d7a 0x318c39949058b32))))) (q (q (q (q (w 0x1a124f5c81d0dda 0x21bc37644038806 0x27be0a3870690df 0x100a4e8c24b13a1) (w 0x80412243fd87fa 0x295e0cf8a568807 0xa0c33180010371 0x33ea000c18d0cb6)) (q (w 0x1cba0c6c12503ea 0x6e639987371566 0x29e232dc8b90e61 0x189c41446638e72) (w 0x2bc22947398f72 0x22e66118242815f 0x2a3e3d986211079 0x219440e84611075))) (q (q (w 0x308e24387c097ab 0x22ac31e8a2d114d 0x1c9a624c2ff015e 0x12fa631cd0d19ea) (w 0x2ffc0574c818246 0x13fc44840af9892 0xa3c1428bca9123 0x31260e482c10986)) (q (w 0x356a462c5851189 0x3ac3764c8f811a 0x2e662a38b9899b7 0x1f243e58aab0fb1) (w 0x337e1708c5a9557 0x5ae200816b0e39 0x21723acc2e10eb1 0x143c6bd4d0f945a)))) (q (q (q (w 0x335268fc0e11a37 0x6ec5704cd5860e 0xc0c1838d9f1a4b 0x34e6148820705ee) (w 0x2aac68fc2911a3d 0x168c2f58a8a9557 0x1f2a3e1c7cf0f86 0x4a437e8a8b9176)) (q (w 0x1b5c23787c29a8b 0x56c3e5446f8fa6 0x11be0b5846e82b7 0x3cc3a28d451555) (w 0x56c3ec47c381ca 0x56e38e87c313fa 0x11bc0ad84610f91 0x3468f415b815e))) (q (q (w 0x114c577815a88df 0x2aae57784528f87 0x1ffa68fc2911af5 0x1bca6a2c80d0c3e) (w 0x1f0c0ac81650612 0xdac399415b82b6 0x1f5c26b80e517aa 0x187442e436b815e)) (q (w 0xdac4fe80fe8f87 0x3fe0ad88570bd6 0x56e3d385eb0efd 0x222c3ff436b8fa6) (w 0x165c1f2477f8f5a 0x101464d808f0742 0x43a6a9c8a707d6 0x2bc0ad4d5b88c2))))))) (q (q (q (q (q (q (w 0x56e07f80af0fa6 0x35ae3a086270e9d 0x56a6bac8a9142d 0x189c3e5415b9556) (w 0x36266fc871c9557 0x3fc0578d7506d5 0xdac0ad81591b2e 0x223a0adc0ff015e)) (q (w 0x215c07f87bd07aa 0x1d643a840ff82b6 0x6ec28d8cd482b7 0x81c2cc8ccf0afa) (w 0x387431e8df506d7 0x81c17b82910a16 0x22a6454863c8eb3 0x1e9c3128a2d0fa9))) (q (q (w 0xfcc6a984349aeb 0x16ac12588c49aa7 0x28b46f448c58b66 0x354c2a388c49b3b) (w 0x22a4462c8a70e72 0x201a3acc0ff0eb2 0x22a61f583f31a4e 0x210c69c8e1d1a09)) (q (w 0xfa2693c129111e 0x356c53d4d538b3e 0x2bc693888f1152 0x3332454c75901fe) (w 0x4a469c8df50a16 0x3682693c05b00ba 0x14744138ccd1452 0x16c02e8d270a2e)))) (q (q (q (w 0x3fc45488c51a4f 0xa3c17b47598eb2 0x347c34948a98412 0x23160cb874f0c3e) (w 0x1d043128a2d0d3d 0x6ec67748c5918a 0x28a4065851d15e2 0xc1c6fa8af19412)) (q (w 0x22a417b83030a1e 0x2aac3d34d5b851e 0xb0c079815a9557 0x356c1eb82931556) (w 0x1874578885882b7 0xc0c2878855060e 0x215614788a905ee 0x56c42a8a2d1c49))) (q (q (w 0x3fc0578ab9118a 0x6ec15f415b8eb2 0xc0c183851b0026 0x37d42cc82090afa) (w 0x357c50442bf8a16 0x33c06380cd057e 0xb2444885ce857f 0x1ce431c854707ae)) (q (w 0x33406380cf057e 0x1d640ad8ab9118a 0x564379415b81fe 0x19a20b2cd8902ca) (w 0xc240b242c982b2 0x1f4c0ac872e8eb3 0x1d12462c88f10ab 0x2bc46242c98592))))) (q (q (q (q (w 0x287c3e348c582b6 0x367250fc7d50f96 0x1d663ac8d7502b2 0x356e6cb81591555) (w 0x2bc0ad87591189 0xf543de415b81fe 0x1d6601e80b087ab 0x223e0ad888f10ad)) (q (w 0x142c431836b0f85 0xdae10382f70522 0x1f0e3de86251a1d 0x2bc46e5436b86d6) (w 0xc1c17b850f10ba 0x1a5c14788a90606 0x3fc447836b0f86 0xafc34b436b82b6))) (q (q (w 0xdac44783d51a4e 0xbb207fc15b01fe 0x11bc433415b916a 0xafe313861f0f82) (w 0x20c21b5c599191d 0xf843c342bf857e 0x1f0418489610e26 0x1a7426b88310c4e)) (q (w 0x2bc07f87db057e 0x189c41842bf9572 0x280c28a446f8f82 0x36cc6fe80550252) (w 0x18e4410863b0de2 0x2ae441882bf0e6e 0x3fc55c846f01fe 0x14560ac8736857f)))) (q (q (q (w 0x2bc07f87db057e 0xafe1aa880c81ff 0x21623c3c05f161d 0xafe62c8457057e) (w 0xa7212dc2df04b5 0x2f9c3e342df8546 0x17402a86528f87 0x3360668c6a8ca7)) (q (w 0x1d0634f86250e81 0x1f42447c4370699 0xbaa454c72d02b2 0x166c54c48c5950e) (w 0x167c4c44961839a 0x1b32543c1c70132 0x294254cc73319be 0x13d255cc3410b16))) (q (q (w 0x10c1c64af191be 0xcc419983de8087 0x2c967148b24961f 0x31ae19d8331112d) (w 0x90a2d6c2530b59 0x20546d84d0f8496 0x1abc5d187a09a4f 0x81c3ad4d5f8f22)) (q (w 0x212c3fa834c8eb7 0xcd400a8b669aeb 0x263c3c54b67866e 0x5540a586a69b13) (w 0x1c9c5ae87229b3b 0x2a0646b8a8096bb 0x35b43718d110e51 0x35b60ac87ca9a23)))))) (q (q (q (q (q (w 0x1c9a26fc8d709bd 0x52c3824d6d9ada 0x51c38e4d9f8e4e 0x1c326d0c6fd0dae) (w 0x1b2a6d4c7310296 0x235c26e4dab82a2 0x36c60a887c489bb 0x25026d9c5f91b6d)) (q (w 0x35b44114db984e6 0x372e1858d089adb 0x375e3ed85eb0fa5 0x1e826f8c4bf19d5) (w 0xc9a6f9c8570bf2 0x52c6d549d393a6 0x17ae2f588569b57 0x37e63ff83f31059))) (q (q (w 0x13ea249c8d70925 0x1ada705c41702fa 0x38363e3872302aa 0x24b64968d3d0fad) (w 0x28f248fc8d7123d 0x28f628b81a10a32 0x1f34383814b0e51 0x17ac432416582ca)) (q (w 0x222e46b888a8bd7 0x1cca58ac3411629 0x2a0269ec72307e6 0x190c4054a818c4e) (w 0x190c42e4e13901e 0x190c4164e2190c2 0x190c3994e239062 0x190c42b4e258e6e)))) (q (q (q (w 0x18040814e2990b6 0xfdc36441038c06 0x343417546038c86 0x1a642874e378c4e) (w 0x1b340ae86f29c73 0x1aba0aecda11b56 0x2b826d0c6c10366 0x72c59b4dab8392)) (q (w 0x1ecc0ac871a8397 0x49c0cb4b378f4e 0x38f601d811a9c77 0x36962ce81bf1b49) (w 0xb0271dc1291c75 0x6cc3d04e3f8386 0x235c6824e4190ae 0x235c6fe863c9a0b))) (q (q (w 0x1c240a5872c8c7b 0x1bcc0b086a89c87 0x145441f41619b3a 0x1e5c0ac87188a2b) (w 0x1bac31186e09b3b 0x1e845d286ae9c8b 0x98c3b44e478e32 0x387e6508e1e9c93)) (q (w 0x1252270c8d709c1 0x235c22b449591ae 0x116646b845888af 0x125a22ac8d708a9) (w 0x235c460449791ae 0xf3e46b83ce9183 0xf4a1e8c8d707a1 0x235c53143d391ae))))) (q (q (q (q (w 0x27ee46b89fa94c7 0x24e2534c8d714d1 0x235c229493991ae 0x2f0646b8bc088a7) (w 0x199253dc8d714f5 0x235c562466591ae 0x379e46b8de6958b 0x2d3a6a8c8d71aa1)) (q (w 0x235c31d4b4f91ae 0x8ce46b82328c77 0x168a50bc8d7142d 0x235c06a45a391ae) (w 0x2b5e46b8ad681ab 0x337258fc8d7163d 0x235c0574cdd91ae 0x3fe46b80fe815f))) (q (q (w 0xafa50fc8d7143d 0x235c3bf42bf91ae 0x22b646b88ac8eff 0x92246bc8d71665) (w 0xa3c15e81950046 0x331e0118cc69667 0x1252725c64910c5 0x18d40d74e4d871e)) (q (w 0x394623e86189c9f 0x1c621aec33706b9 0x386a680cd011a4e 0x34643c44d278512) (w 0x394e07684569a33 0x115272ac34f08ad 0xd541e94e57883a 0x396e09182ec9cb3)))) (q (q (q (w 0x115a021c36d0085 0x940e94e5d8c6a 0x398631a8a589cbf 0x29e653c82a718a1) (w 0x1ee43978a130e15 0x399667a82ec9cc7 0x1e52733cdbf09e9 0x269c40c4e6992da)) (q (w 0x351c35c4e6b8f26 0x32a404184cc9a8f 0x207c431880d10b2 0x1572736c7350d8e) (w 0x2c243884e6f97fe 0x39ce1a783d09ce3 0x50a73ac6350b65 0x151473a4e7780da))) (q (q (w 0x2ffc2294e758c32 0x1fdc42788de9cf3 0x39f626184529cf7 0x95473e4e7f8496) (w 0x2d643c24e7d8496 0x1fdc26189ed1c32 0x341a4f6cd350f46 0x2bbc73f4b59924e)) (q (w 0x18d45984e7f8642 0xc82740c7350d8e 0x218c1298635028a 0x3a1631a8aee9d07) (w 0xc1456e4e8790c6 0x8e42f281ab00c6 0x2a4457b84fd1836 0x1bbc38889ff08fa)))))))) (q (q (q (q (q (q (q (w 0x213c74381510296 0x22c69a87a30fee 0x94c39a8b59101a 0x17967408e8310c6) (w 0x24fa339c6730c29 0x17942298e818392 0xda2741cd350f46 0x369423c8b690056)) (q (w 0x32dc5f14e879522 0x251c6638b3300b2 0xb0456e82210452 0x7242ce8b690986) (w 0x1fdc7418e8700c6 0x114c5ac8d350f46 0x32f430945e58bca 0xb041258bc7054e))) (q (q (w 0x31240e484c315ba 0x1f6431a87f7109e 0x27b25e3cd350f46 0x1fdc0508e7d04de) (w 0x67c69a87a310c6 0x92c0d58d3293db 0x1b1c0c08327127e 0x2f1c3c2808b13da)) (q (w 0x179469a87a30fb2 0x1cd45ac880d10c6 0xc9c113806293db 0x3862624c1811496) (w 0x39f469981ab05fe 0x1e144f68c490d8e 0x1fdc2f287d9178e 0x1cd44318d350f46)))) (q (q (q (w 0x17966838b59101a 0x28dc4f6c50d0a85 0x2d662cd81cd06ce 0xf9a2f2c5e5122d) (w 0x39f473a4bc7811e 0x1e8c43184050fee 0x1b1c2f2883d1a6a 0x292c0da4c499a0e)) (q (w 0x5640a687d90e22 0x179441e884f028a 0x114a0dacd350f46 0x5ec06a8327120e) (w 0x218c3fb8e7e996f 0x20f465b87d9036a 0x18d469a87a30bca 0x1cd422d8c49109e))) (q (q (w 0x29542f28a6f1a0e 0x295604583d0836b 0x1fdc42789070985 0x20f431a80d508a6) (w 0x34d43d187d90bca 0x130c68349079a0e 0x130e69a87a30fee 0x7244a382071c31)) (q (w 0x341c04b8d350f46 0x15e44b182a494df 0xd9c66385430a1a 0x7241608b6518ca) (w 0x29bc40f8d07036a 0x1e8c31a87f70b3e 0x241c39a81591a6a 0x222bcc5e5107a))))) (q (q (q (q (w 0x331c6d28221127e 0x7241608b650056 0x1fdc4278d070b3a 0x130e2618d350f46) (w 0x251c04683f51111 0x7245f1850d0416 0x207c68381b50b3a 0x241c39a8d350f46)) (q (w 0x130c00285e5107a 0x2da468341b58af2 0x6d669a87a3036a 0x245a1fac1590e69) (w 0x3407b41b5836a 0xd3c52a44c3800a 0x218c74289068af3 0x241c1fa81b50f0a))) (q (q (w 0x36dc0dac5e5107a 0x241e18987108bcb 0xfd43ec8735029a 0x258e3218db687eb) (w 0x241a537cad30471 0x1cd413586c70292 0x18a483c145064e 0x89c4838c49861a)) (q (w 0x2bb2483c145064e 0x55439a4cb7877e 0x39d636389070fb2 0x1f6439a814b1ce1) (w 0x213c73a87f7120e 0x50a1fac3f5107a 0x41e083810d0cde 0x1cd2337c00d18e1)))) (q (q (q (w 0x1f641fa86ef02a2 0xb8450043f5920e 0x31c65168452920f 0x1382738c08b1a45) (w 0x13f273ac3f30c96 0x36da741c17d10e2 0xc243884e859bea 0x3a2624f8a629d0f)) (q (w 0x3a2e22d8e4b09b9 0x13c40f863b0ddd 0x237a746c83d036a 0x1a42747c4e31ad2) (w 0x25c0ca4e91838e 0xa3c6644e939292 0x3ac23484569993 0x3a5e1fb83d09d2b))) (q (q (w 0x9225eecbdd079d 0xaf465182430cba 0x150a32ec599040e 0xd3c22c4ca38b3a) (w 0x8ce11987cc9d33 0x116274dc61f1b6d 0x2fae31f82bb17d6 0x1c7274ec27d1485)) (q (w 0x2a443e14e9f8996 0x1084269863508b2 0x1f6464987cb0f92 0x1f2407586150baa) (w 0x15943ea4ea18e3a 0x28441cb858509fe 0xd444f985d50ece 0x10743ec87c306ae)))))) (q (q (q (q (q (w 0x18cc22a8c5908ae 0x1f243a187cf0c6a 0x324c26987c70f96 0x116c27184730e87) (w 0x1f2438e80eb1d42 0x2e9435947cf9926 0x15ec1da84fd02fa 0x30d428087d50b16)) (q (w 0x1f6428588df069a 0x2af42ea85450aae 0x18643eb87d30f86 0x1b5c23e8a910c2a) (w 0x1f143e8863f0f9e 0x324c26987c70e3a 0x49409087ea8f9f 0x1f3e3e7892c8fd7))) (q (q (w 0x11cc36b80eb0e85 0x138c496874388fa 0x324c3e4871d08b6 0x15bc1168bda986b) (w 0x3a864968c350f9e 0x1acc113822b0171 0x15441c587c3174a 0x1f4446f84e709ca)) (q (w 0x134c3e3871d0f8a 0x15bc5ed87d71926 0x8ae3e78c35125a 0x1f2c50f8c2f092d) (w 0x27cc3f587d90842 0x3a842b78bdb0456 0x134c31f8633125a 0x324c3e587c90e3a)))) (q (q (q (w 0x1d0a115cc350f9e 0x24b430c845b09c6 0x8ac64987c90e3a 0x1d0e1ca8b408457) (w 0x1f3e31a86330b71 0x140442b8553152d 0x217428683410f9e 0x10843fa819d0b26)) (q (w 0x1bb23e7c81d10c6 0x2c8422d847d0996 0x175443189cd0f42 0x20b439987bd0ba2) (w 0x114c6d288568fd7 0xe542b4834f06aa 0x162c075885d08ae 0x11f446385850dda))) (q (q (w 0x1fac30a863108b6 0x20b43fa880b0f7a 0x18d43998b4b125a 0x23bc115864b09a6) (w 0xc2418b8c93021e 0x1fae18a8c93096a 0x287e24b81f90cd5 0xd5c1a884a319f6)) (q (w 0x18cc0418d23097e 0x1d325a0c3950242 0xe5424b4c2f8606 0x13fc2e48862986b) (w 0x125c2b28c59083a 0x162c075885d072a 0x116c23e88c70dda 0x20b439986330c2a))))) (q (q (q (q (w 0x134c40587f51096 0x2d2a67dc585103a 0x16462c585910f9e 0x2d2c2c68c3510b9) (w 0x16446ba88c71ad2 0x17842ea88630842 0x18cc67d85d10bc6 0x1fd4425882d0c7e)) (q (w 0x164640e84d31016 0xe5427f857b10b9 0x18cc24b85b9071e 0x175443184210c6a) (w 0x138c30a47cf8ba2 0x20742c887cf0c62 0x377c496882d1016 0x134c31f87eb0e66))) (q (q (w 0x8ae115864b1926 0x2daa1d1c3b70745 0x35d23f5c00f0012 0x23a664988e90c96) (w 0xd2c19f84ad157d 0x324c207840b11d2 0x25c6364b6b8792 0x8461088215000a)) (q (w 0x1f625b5cb6b1259 0x20b261ac8630c96 0x2f84325881d0842 0x140456085b897c3) (w 0x18cc3ea87d30b73 0x16e442b4ac18c6a 0x2f84560864b10ba 0x30d22dcc6350c66)))) (q (q (q (w 0x12b428785b9173e 0x24b45b58c9309ea 0x2e5c28445b98456 0x16e42cd8d37161e) (w 0x2dac64984f50962 0x324c55d892d0456 0x2d2c3258bda8b73 0x119c46484aa9583)) (q (w 0x12ae680845888cf 0x232649684791925 0x102c4744b6b8b72 0xd32474cc930792) (w 0x35d432587d10f8a 0x31b631a89c8972f 0x31b43c58c1d058d 0x24b455186130a8a))) (q (q (w 0x10842808a0f0fa6 0x1f542878b9f186a 0x2c1c55087d311ca 0x116c1e486350c66) (w 0xcf411588e90692 0x1f245b58473172e 0x16e4649864b0f96 0x23966498927125a)) (q (w 0x2e7c61a84cb0e65 0x1bb44938aa10a1e 0xcf4472881d105a 0x11cc23e8b970692) (w 0x16e422d892d1926 0x14045b148e596d6 0x324a474cc350842 0xe6c5cb892d08e6))))))) (q (q (q (q (w 0xe6e4728b6b0b72 0xee44f98e9f1869 0x324c23e88c70dae 0x1f2c3e4833308b6) (w 0x2dac2dc88e5137e 0x2172507c92d0fa2 0x2074416885711d2 0xe6c46383b913e6)) (q (w 0x2dac31a8633137e 0x283c32588e50666 0x192c425892d0b72 0x114a1cdcc93141e) (w 0x192c37e43b98ad2 0x192c41645b98e1e 0x192c38e48e58f96 0x249c64948e98e66))) (q (q (w 0x192c36b439b8736 0x2b243e44a0f8dda 0x2f843308c349593 0x24b424c86330926) (w 0x9f46f64b0791ca 0x307644f8d8896d7 0x275e4f989d7173d 0x31b63e9864b10ad)) (q (w 0x11f450780eb11d1 0x1154649892d1592 0x2b2422d86350842 0x33ec4eb8c3499f7) (w 0x11cc5cb84b10c66 0xe5464988c9125a 0x33ee075845493af 0x23926b4c52f0a1d)))) (q (q (q (w 0x192c40549d793ae 0x31b26c4c39b0f8e 0x30d44728a3b146e 0x192c42e858b13e6) (w 0x12c4564845b0456 0x23244968473172e 0x28ee6c489d71926 0x30d43e584cb11d1)) (q (w 0x28ec3ea858b13e6 0x2e5c2588d8913ae 0x11f42398ac9141e 0x116c649892d1192) (w 0x12d40bb84f69193 0x11541cb83ce93af 0x21d4507c35706a2 0x2c1a51dc0830c6a))) (q (q (w 0x324c4eb85b90242 0x306a4ebc22b1192 0x24b427a8b07957a 0x1f443e289d7172f) (w 0x275e11588c91926 0x2a444b2856f1581 0x1f543e1838f0b2a 0xe6c4988ba50a9e)) (w 0x275c35987d7125a 0x39b9192 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,70427603630808318149271692),(26,24181209833117721066348558),(33,38552277366824368913276026352047358086),(35,435805674616520401644369838214),(39,123160269013145),(40,1026919682966642856),(49,1089970077414260850),(51,16617216092415160063352149675826356230),(53,1094498417932353582),(57,136903694106736),(77,589326561757607511420547760262),(84,8966185102140568354862),(87,1117014766332076160),(96,5903656245652006002824),(102,133605830647955),(106,869295341987176495),(112,8966176068551893532811),(115,284753714274889124271362351123),(124,12215058583),(125,8781713157805590560972),(127,74961887318280646809354337),(129,1438562779418960800669590602711336997122875402),(130,102266796662930),(131,36558171682000598085806243146909188235),(132,40213934103061809292491391757534527660),(135,12886425686),(155,9150625516330956480680),(173,614088988508968560990064435226),(174,105563586494497),(175,85772108308513),(176,85771571175457),(177,123155772473377),(178,123158188490785),(180,7986896926),(181,105563317608481),(182,123158188392481),(196,2089335797133173826439968242941962),(198,481935191867514911),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(212,107214464712872),(215,4353827965996116467737),(218,16241320050),(220,1117019159210426398),(222,8781442908838773792903),(229,8781690607368437637255),(231,819750800968704134),(232,1035923583082487942),(233,1035927981128999046),(235,7301964598591474057116801623982150),(253,810742502202146832),(258,133606435250206),(262,8781708649256550097035),(263,837765199746654346),(264,589330189346790653494310568107),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(268,1008908581582118970),(271,20106865611006487074551378498111995970),(274,1067478468093370536),(277,14966849665),(279,130302598029450),(281,67708074011067850603102255),(300,126456051982451),(301,4722911454161436672017),(308,8781690634856362746022),(310,873798942822842502),(311,99517682008208),(314,2028404386284037923462673126735878),(321,282280554095039643588122443794),(326,8523413698178970861711),(330,1013423729169260689),(331,837769598330101906),(332,1089973376620331187),(333,6862891410292029530143),(334,1089973376486105234),(336,73147133367667664639754384),(338,936862535504150670),(345,12483739734),(346,127557845319710),(351,599232499849341927386772070422),(356,7084207325725359611937),(367,133053390676114),(407,194621209395299),(412,14794739153262386675778),(430,16376553667),(431,34760565381073157854027831),(434,319417849944453044246726025241),(436,113263121064070),(437,1058442681200550027),(438,126457663250566),(446,1071983720075436198),(447,1121529913918742696),(459,2028466291749516073564784185065478),(461,7084130738689479802911),(465,121509860958346),(466,128656552321162),(467,128656686538890),(472,1639371844329545772),(476,783685715971620923),(477,62871706699349633019265160),(481,71939277558301698171396231),(486,481935193277063238),(487,43985767317518),(488,43985767284750),(489,43435675926542),(490,12483256432),(491,16241868923),(496,136354475475033),(497,436899197137412125),(503,544988886527975456),(506,133055806062625),(508,131407546204387),(509,1089995916877160617),(510,122407908650548009959440401),(511,1121529913583386775),(512,864774697848676383),(513,8781708621766947348622),(516,2028478670243140771177216585777168),(518,601709892007997351097684795526),(520,8781690634856765464745),(524,117112015798416),(530,8633724777281158995983),(531,12470512451469814947858),(533,14228807826),(534,16242073746),(536,1053965466362183771),(538,113262180917326),(540,14832787602),(545,824246703209259143),(550,783714855513227329),(553,1425454),(554,531473140380483606),(555,531473140380385302),(556,531472590289027094),(558,122408203798455938494070850),(562,810742502202245148),(563,16617297288917148088337256800034455577),(566,83570400698457),(567,136351925100664),(568,1116954284601581623),(578,136354476007576),(579,1008908579233275962),(580,819754099772031030),(584,517964540790104138),(585,549489738181656602),(586,549489738181591066),(587,549489187821797402),(594,9187573049875544793239),(595,106113073422369),(596,247616118703174372530829410332),(597,6715299454850662285382),(599,616563056637867653262143127709),(603,1026942224498704541),(604,8781690634857570812078),(606,105562780344367),(607,481935743771074586),(608,436896997308817433),(609,10201784459),(610,549504032235331615),(611,70730646359605113329934350),(612,2596428234849489828522301130530833),(613,4243161012903637934105),(614,463918595744325646),(615,3800421136337515962385),(616,576527830432210975),(620,136355079987377),(621,106114617516192),(622,576514084792107040),(623,576514084792041504),(624,576514084523606048),(641,194621209362531),(642,125903880405126),(644,71939720343210412343918790),(645,16242229475),(646,16242262243),(647,15705358563),(650,1117015860943790113),(656,73148720008358026915692682),(666,1089954680828461087),(676,1094472575784927366),(677,1094503917570941109),(678,13282196222757367775272),(679,508950193568473105),(684,136355080093896),(685,136355080093864),(686,128108541313192),(687,136355079848104),(692,486447588594638895),(693,7489927591911066394671),(695,16711876789),(698,130305752514731),(699,16241319966),(700,896260311613825055),(707,8966176081197418266670),(708,1639371844329504812),(711,8781708637711677890730),(712,75264377041134124815745050),(713,130307833036972),(721,21270102386405180730532719012201644064),(726,4722875449008145834031),(732,105563586306076),(733,74055672636498179599646886),(734,927820691297132582),(736,136347630092318),(738,134704335896755),(745,133605830860978),(751,8966176093294126809288),(754,133049497895026),(755,614091408168631960482851913922),(757,136354877857904),(767,123153557487675),(769,9150233649832362909775),(770,38690090848689662831566896),(771,15436013680),(795,128108541386920),(797,316948316947814207631476908057),(798,1117021359039250550),(806,7084067686645966045206),(807,14905550241887463145536),(808,14351864145614343323654),(809,71939572769257269421498502),(810,14315123789751604543522),(811,15089887040847405711394),(812,1121530462735163553),(813,8633913991687494156302),(814,4766930814040091064588401508540555),(815,14757976289297786732608),(816,16712098008),(817,1035928531555983534),(818,70376663900219),(819,38690090871220856651710520),(820,80273610948638),(821,2028466291749516060052333485178886),(822,3187043),(823,8781523974182225010827),(824,3285347),(825,1121515066753458342),(826,15052993570294320398402),(827,292759817121161233),(828,127005875372207),(829,3318097),(830,508932599234945041),(832,102265319989334),(833,508942495779258400),(834,14942313105852063088706),(835,3285357),(836,1035908187906162790),(837,3948067152569081397327),(840,1058448728514674830),(841,1089951383434608754),(843,80273610948720),(844,136905574113449),(845,702641815480746012),(846,1116972981198831736),(847,1053922586415644778),(848,16040878255),(849,130307833077937),(853,414381198463688735),(871,684627416971264024),(872,1049409089505460272),(890,824249999461670938),(891,75264044999737504878420162),(906,67103057766501668680491147),(907,11275575354),(917,1094503917571096746),(924,126456320450662),(925,1067423488015138896),(927,819735405792378934),(928,8633913976300372017275),(929,36876480731318336772235290),(930,864771402066083904),(931,396364600662482975),(932,927821796849270862),(933,68917073752787108832157841),(934,98967590600790),(935,80273610948698),(936,102264782938136),(937,1008886590141939808),(938,8781663602815117344928),(940,62871558931738411075223692),(941,569514986882342018429739950214),(943,9150593969136419160096),(945,544983389170819097),(947,134156727894228),(948,1026919683100868776),(949,74962366992199753001402566),(952,116009685147786),(955,12953018398),(957,1121527714358689959),(958,128655075270710),(959,927843786410606670),(960,8781713157803979694219),(963,8781650092566125043851),(993,1035941176878358592),(999,41377191148489191286347560010029588506),(1013,589328374629706489465985630350),(1034,83568722632727),(1049,102266796204086),(1066,1035933474257379361),(1076,119310837670039),(1077,589329282504743856253971128342),(1078,864786795631353905),(1079,85772108431393),(1080,8412728726838417309849),(1081,8781650092016033931406),(1082,360331405596811281),(1083,15503966415),(1084,216198623455862801),(1085,3800470679781707800623),(1086,9150621011627119288416),(1087,783720353071489158),(1088,8670969627573977489550),(1089,1094503917638443206),(1090,1013431976244936864),(1091,4722803380417380745247),(1092,436897547735801887),(1093,70376663769147),(1094,1035907085978312785),(1095,8412692694742863511746),(1096,1022408932553719911),(1097,6752310036589534044258),(1098,130857723322563),(1099,74962182506742967994745030),(1100,8412670175645416308881),(1101,463901001410535466),(1102,100617059246215),(1103,1116992773347090489),(1104,4722875425365424463904),(1105,85769423954013),(1106,6678442016945168629896),(1107,15704998011),(1108,125906967076897),(1109,16644882551),(1110,36574175444396339576037408),(1111,136351656632407),(1112,16644489335),(1113,136354878374007),(1114,9150639005139001606187),(1115,481917598943272974),(1116,71939720181063231424790694),(1117,4722803382067185049629),(1118,1094503917571096749),(1119,4722803382066648178717),(1120,36574175444396339576045600),(1121,8965991420966902775942),(1122,824241203368648730),(1123,9187505493132019597506),(1124,14564196481),(1125,355820107844632593),(1126,136905506832562),(1127,1094500065857601704),(1128,80273610948694),(1129,1121520015226888345),(1130,508932598966509585),(1131,508960090112647185),(1132,8670987650768647307402),(1133,8412728726288862822560),(1134,8412728721340187803801),(1135,1026944424931295426),(1136,1089998668676251814),(1137,14899863727),(1138,12885958746),(1139,8412728724089973891266),(1140,12885958686),(1141,64080595611984007657504902),(1142,70729023284802011896602667),(1143,1876188),(1144,4353949547791886106646),(1145,1117005969500332110),(1146,66498483964537087903039633),(1147,105565331054656),(1148,12214788126),(1149,1116998272918667321),(1150,1117015865104736310),(1151,1121529912374952103),(1152,9150593972441799458873),(1153,136354475204704),(1154,1062978719843737770),(1155,554009278982389785),(1156,14315123807345938333762),(1157,136351925067834),(1158,16643973150),(1159,576527277119430688),(1160,1099011915446534354),(1161,8412728729037776109713),(1162,16309330098),(1163,16644980855),(1164,8781708627814328426662),(1165,1062978718233223343),(1166,1117025761380720704),(1167,9150449851752541798464),(1168,133053792837696),(1169,136905506963634),(1170,1094504467595583658),(1171,15503990991),(1172,1013430876330533009),(1173,136905507012824),(1174,16644571265),(1175,16644833409),(1176,4169446095851568226321),(1177,14832279698),(1178,13825851438),(1179,1058448728716075162),(1180,70376865292379),(1181,126457260597382),(1182,4827778054336911403977479103758496),(1183,12282405030),(1184,549489186278096927),(1185,995414275643351176),(1186,1044962120432017583),(1187,1040432130981970062),(1188,932341341542989959),(1189,130857387450534),(1190,62264033538115550323064846),(1191,783706608773414958),(1192,8966144564794777501864),(1193,125356876300442),(1194,824242854582894622),(1195,16309330130),(1196,8781492448984833335435),(1197,8781519474430888452238),(1198,16241320039),(1199,2040037),(1200,1040455772629557383),(1201,67078330433649),(1202,130857655943341),(1203,123159598211216),(1204,8523395675534191083655),(1205,4722911482202070384665),(1206,63225878470682),(1207,6494024117452704669832),(1208,1035927975893524519),(1209,97309933518862),(1210,481917598876090382),(1211,71938244396500788295458962),(1212,134156123865292),(1213,36876591452328371157786674),(1214,2170465435547780508135207559380998),(1215,4353683833213707083801),(1216,54407565543407564495143048),(1217,71939277558301695017074823),(1218,941322698448797744),(1219,4464643520832861315094),(1220,71939720181062681064751242),(1221,98967590600794),(1222,752166012715458582),(1223,1116998270905163831),(1224,62126769430560),(1225,4722659247085215547417),(1226,16643997726),(1227,463901001343385614),(1228,1071985919098314891),(1229,1071985919098216587),(1230,544971292731113504),(1231,4722875446807511965743),(1232,864757652734271518),(1233,1116999922856960055),(1234,508932599234830350),(1235,463901001410535438),(1236,4353683833214512390169),(1237,15839494325),(1238,130853629173902),(1239,932341341543014539),(1240,16376365165),(1241,8633918497494601515146),(1242,95667175825457),(1243,481939042305957930),(1244,8671005664617535496397),(1245,616563056637872164009267445920),(1246,38690090871222506590363704),(1247,1026942225639629000),(1248,864790646137094288),(1249,864793395117564060),(1250,3948017612972643049501),(1251,8412557569709464420508),(1252,4353900032388126662703),(1253,8597205120342162858031),(1254,4280162589091381600311),(1255,15235293352),(1256,797203662082244711),(1257,1121515067424448672),(1258,797207510372909136),(1260,869294245563072656),(1261,508960090381475872),(1262,1094477526070509718),(1263,1013431976446238880),(1264,4722911480553876881456),(1265,508932598966394894),(1266,5313171247268398153742),(1267,1094477526070542490),(1268,12953428128),(1269,83570602147928),(1270,8929296117045101379750),(1271,8264843959342521901081),(1272,15839469781),(1273,136905507045596),(1274,4353895502396998934550),(1275,7822338328240803946633),(1276,119310837670022),(1277,508960090112655377),(1278,133603213631638),(1279,136904701452441),(1280,67624327643168),(1281,8671005664617467854987),(1282,6715398548333900587023),(1283,1121523313292009641),(1284,1094498968359362743),(1285,100617461899411),(1286,8302034753246612430993),(1287,160629894382547443879428759297013798060046),(1288,1099011915513651410),(1289,549471592951046173),(1290,66524816015392),(1291,67078129066049),(1292,136905573965977),(1293,9039954005207722934360),(1294,1026921332435419304),(1295,11145143210644324641226432585244332928704262127622),(1296,4501487493027436552234),(1297,133605831123122),(1298,4353868498392762802201),(1299,8781650092566124912779),(1300,1099011914909311159),(1301,14161469587),(1302,15772401839),(1303,1094503367412719820),(1304,67404698817491529485705280),(1305,508966138500882511),(1306,12282380423),(1307,15772475614),(1308,8781695141206782566535),(1309,175602318527068736271817242003670432923665),(1310,1071983720276607150),(1311,391843957598109727),(1312,8228121655819296432294),(1313,391843957598208031),(1314,9187577552375861838018),(1315,4501487471584006627357),(1316,15772401871),(1317,106114214789265),(1318,8596714219736106983503),(1319,8412728721340188074137),(1320,9003074082841747325122),(1321,136905574064341),(1322,360331405596942367),(1323,1089973376687399081),(1324,4353895520541424082966),(1325,100617260589203),(1326,130307900334302),(1327,71939277558301698372518023),(1328,100616656593031),(1329,436899747295928352),(1330,977344347165614102),(1331,4722875442959758254112),(1332,70376932171831),(1333,14564352151),(1334,136905507012789),(1335,2028404386284037923464872620023822),(1336,75264044999740253590274208),(1337,589328980125760083292073820354),(1338,58827831918639),(1339,842259452384034902),(1340,74055635711457893532680360),(1341,544988887132012576),(1342,16712106073),(1343,70730536080009972552138919),(1344,414381199000559647),(1345,136903694917843),(1346,16712098018),(1347,70729798237272470224715911),(1348,127005875183751),(1349,58033162144882616692891677),(1350,289712427268365160154757873716),(1351,1089994267609227360),(1352,136904701575337),(1353,68917073685218818287411345),(1354,1121529913046130869),(1355,71939646596776409689555138),(1356,5608355169699897802782),(1357,133602944925843),(1358,1013431975707648145),(1359,4464621029227030569039),(1360,581901340111485294469973606594),(1361,136905574105255),(1362,100617260572807),(1363,1121529911972389045),(1364,869290396869722256),(1365,105565599522880),(1366,576522879072731153),(1367,73450951463264434129584322),(1368,134156258123989),(1369,544999334170386520),(1370,133606502310101),(1371,4464621008333423632416),(1372,9003069579242119995586),(1373,15772426447),(1374,16711876821),(1375,75264266374178837206991042),(1377,901257224969807697868629819435),(1378,436899747295928349),(1379,977334450822586399),(1380,12885958742),(1381,1071953480082833547),(1382,133602945179798),(1383,1094504467595583690),(1384,47283362340893),(1385,247607957310063223079140941863),(1386,136905506996401),(1387,481935193277063182),(1388,4464621029226963197977),(1389,133605830910133),(1390,1089973376687440038),(1391,71939646596776410427801794),(1392,133603213631654),(1393,9187505488733100589209),(1394,1049465720126496918),(1395,16712007861),(1396,65289816489413132611166344),(1397,534853270023877722919169892497),(1398,1090000867967975594),(1399,576522879072854048),(1400,68917073752784910748811458),(1401,7969754636150751019153),(1402,105561371533376),(1403,8412728729037172129949),(1404,8523413698178098471072),(1405,38690090871215908446724152),(1406,136905506881717),(1407,1121529911972421813),(1408,53199119357155448965939336),(1409,725149913113362480),(1410,75264192109764900800970802),(1411,75264044999736955122499729),(1412,68917073752772812697968785),(1413,71939757254709658328088714),(1414,75264229426628801152319657),(1415,1071978771065200835),(1416,8670987650219026014347),(1417,564568668182813988854263464093),(1418,123160135016604),(1419,1094477526070345866),(1420,8670969628123868012742),(1421,9187573051525080752340),(1422,136354476007629),(1423,133053390258294),(1424,1121515066954801321),(1425,508960090113040416),(1426,9150657044280013168838),(1427,134156190974157),(1428,576496489988358169),(1429,128106058031264),(1430,122105197422654854925770786),(1431,576496489652805661),(1432,576496489585696785),(1433,4827693862928374670001550256169098),(1434,133605831155925),(1435,1008911882129981473),(1436,1058467970437398582),(1437,1094503917571219669),(1438,71939277553795349765021835),(1439,14564352146),(1440,175603481784114162146269795371882868088849),(1441,8781695141208057569449),(1442,15704481904),(1443,10470252679),(1444,126456924520550),(1445,98967590600816),(1446,4243192539750297198647),(1447,67078128934977),(1448,601709892008019875144679391426),(1449,1040428282691272873),(1450,702640713217318928),(1451,837701418608730139),(1452,8929264585249029283975),(1453,4722875446807511965713),(1454,1053955571093258270),(1455,4464643520832861364249),(1456,36574359938844929332338713),(1457,71334740474159586953936978),(1458,873796744135131270),(1459,133603750527158),(1460,127005875363990),(1461,4501523517974017138717),(1462,71939609680754869359984774),(1463,100061598179351),(1464,4169428079254035488785),(1465,8634085135073625366571),(1466,576496489652789265),(1467,8265069139326038040614),(1468,614076294640081469416294187040),(1469,1121530463070519464),(1470,599232499111764944048062873734),(1471,837748699420827695),(1472,1876088),(1473,75264597920111876423213103),(1474,4353949574183454040102),(1475,6862891436129948917787),(1476,9150512902143969075257),(1477,8781690634855624401031),(1478,128658095980751),(1479,8486511180284925698087),(1480,4624946529753796700167508703051933),(1481,576496489585704977),(1482,616563056637872162360201330848),(1483,4624946529753759806672214324027521),(1484,4722911480553876947000),(1485,7969952794534623781000),(1486,126458401448070),(1487,136905506963668),(1488,1071985919098724522),(1489,508963937799643153),(1490,508950193300037649),(1491,7600896307071447253050),(1492,79170139185167),(1493,113259361722383),(1494,69518621698681124309262435),(1495,4722875446807444717585),(1496,564568668182832007651624870082),(1497,463919145969901590),(1498,396364601467789343),(1499,106114214731921),(1500,4353823444802960932889),(1501,927843788289327131),(1502,102265051283483),(1503,12214788186),(1504,8486430077008122298382),(1505,7600923311624432263215),(1506,927847080649941007),(1507,71939277558301698171216011),(1508,15704481822),(1509,564559297937638673671957897362),(1510,98967590600734),(1511,837768498281513018),(1512,1035889492785487943),(1513,71939498793112749145948328),(1514,136354475147353),(1515,1990885),(1516,36876591452328370083913778),(1517,864790096045736000),(1518,7084031653450363699214),(1519,36876591452328370553708631),(1520,105561774252115),(1521,8781690634858308878470),(1522,8966189605742276296870),(1523,1035933472713662528),(1524,8966189605742343676070),(1525,4685796234743261126791292644638742),(1526,130307833036971),(1527,16376365229),(1528,71937949244090909535092874),(1529,1071985919098577069),(1530,113259362132049),(1531,58032903917492130325921817),(1532,9003105614084372316335),(1533,8560262142083443261511),(1534,1103514962096447634),(1535,15503966383),(1536,549497982371094554),(1537,279048158010132321621127127005903496290314),(1538,8670987641421523443850),(1539,136349106495504),(1540,15436529783),(1541,1058473471284658342),(1542,8486321992267675230262),(1543,435806883542358030672054009992),(1544,7195099482442733838508),(1545,8781708649256550097071),(1546,8781690624410935222407),(1547,8523413698176957669511),(1548,788210208870621214),(1549,8412728724089973784721),(1550,1116998272919207993),(1551,1004399485672153223),(1552,136904634179752),(1553,1117015865373171770),(1554,4464621031976145002543),(1555,134705611301043),(1556,16241352734),(1557,436884901741330463),(1558,576527280475168847),(1559,102815881298006),(1560,1116991675178483831),(1561,136905507037415),(1562,133053792919666),(1563,1094503917571219657),(1564,9187573052624927580329),(1565,954879133305340103),(1566,564568668182777957857818312857),(1567,1035937327380496551),(1568,71939609680742224103784590),(1569,129208119345182),(1570,74962182506741865060286606),(1571,127558382452825),(1572,1089977224239841394),(1573,927841585306673206),(1574,918845935957803149),(1575,508963939007725616),(1576,73148498426729119549341864),(1577,549471593487917085),(1578,1071984270166507591),(1579,123159866613912),(1580,517963990832963606),(1581,508942495779250208),(1582,1008928923822727311),(1583,71032620078056829302931594),(1584,130857656164558),(1585,10469466139),(1586,12282093703),(1587,136905506996391),(1588,1121530459916198055),(1589,9150657044280147460291),(1590,126456723152998),(1591,1121530459916198038),(1592,15772401710),(1593,9150657044280012767398),(1594,869283245211238416),(1595,7121168354119737008158),(1596,134156727894237),(1597,71939794188743396533059756),(1598,73450951463264431780536494),(1599,9003105614086855344295),(1600,3948017612972643278877),(1601,1035941169831927838),(1602,8265069165717538734161),(1603,932341339932188702),(1604,15101190319),(1605,4169428079254035374094),(1606,614087779804302704712058667056),(1607,8781708621766947119243),(1608,1116991675178483832),(1609,15033958529),(1610,1094498966211584147),(1611,7600896313669121065010),(1612,100617260753065),(1613,102264246067216),(1614,71939498851665591682850984),(1615,133605159272478),(1616,124806650757288),(1617,1040455772025512102),(1618,1026919682631073959),(1619,8412526040113757872262),(1620,8929151952371149840465),(1621,36876591447820373215297586),(1622,589328374592844530914273124519),(1623,1094501715594895529),(1624,133603213631623),(1625,8412557571358731862166),(1626,8412557571358731853959),(1627,8929282592500579123370),(1628,43526052381573457734139934),(1629,8781582520977380917383),(1630,8596759261228663439377),(1631,4464630029828476837910),(1632,16711819465),(1633,7674777890850203615367),(1634,9187491977930661314694),(1635,8781474434036232544391),(1636,842273747041968275),(1637,1067423488015138864),(1638,1058470170803429546),(1639,8670987630975357599883),(1640,4722875446807444709393),(1641,79168125919262),(1642,125356876300427),(1643,127005875388591),(1644,35667112104275346087731225),(1645,684608721850195991),(1646,7919394838),(1647,4464621008332886638617),(1648,133606165790750),(1649,8302034751046783672473),(1650,123708011577497),(1651,810742502202212376),(1652,71939757254721204542324879),(1653,1053941280395296874),(1654,100617059377302),(1655,1026919682631098536),(1656,927840490828922958),(1657,8486430115490425069607),(1658,85765866643483),(1659,216198623187427345),(1660,16712098024),(1661,4353827965996921774105),(1662,3948017612972643278879),(1663,128655343706227),(1664,12215058455),(1665,8633913996085943459883),(1666,67078330433633),(1667,16242229367),(1668,1008905284121591904),(1669,589330187723269991831885373575),(1670,85768014356507),(1671,1071952929991475249),(1672,123155504037921),(1673,133051376918556),(1674,1035926881885814886),(1675,128656685883470),(1676,69520097636370898410143791),(1677,1094503367747977362),(1678,9150620988537844391975),(1679,1094498966815826066),(1680,3947868970543292342289),(1681,355825057190371342),(1682,1094477526070583465),(1683,8965941876972485673080),(1684,4353823445353052291103),(1685,8781447412438468468878),(1686,136354877857822),(1687,576496490122567705),(1688,106114214764689),(1689,355810761995763743),(1690,16241319991),(1691,16711983320),(1692,73450656099160081296490635),(1693,70730646769417284110114830),(1694,113256207884318),(1695,8302030247994227081244),(1696,1099011913835569335),(1697,1076485117055426698),(1698,133054732394574),(1699,79170608947215),(1700,14228807863),(1701,810745251450986582),(1702,100616455266439),(1703,74960485185556819997106208),(1704,64877025058838),(1705,8191286724913870004366),(1706,977328953398583327),(1707,8523395675534191108231),(1708,783705508590133280),(1709,864793391291703329),(1710,8781582520977380950155),(1711,7600878292672333750326),(1712,589330188498078278923557355655),(1713,136905574064281),(1714,8965959893569615552647),(1715,9187573050422951575638),(1716,131407344902371),(1717,837749804301860987),(1718,123158187950113),(1719,1013430876397371481),(1720,1013428677307007121),(1721,564568668182813981154997411985),(1722,116561924391024),(1723,999846400638591007),(1724,4501492001575336108111),(1725,133605830836370),(1726,106114147655766),(1727,3984978655114472939567),(1728,106114684526745),(1729,4827792911429812183138106617438374),(1730,589330189383521995011975905449),(1731,869290945887281238),(1732,12885958734),(1733,564568668182813991052883787921),(1734,68917073730263064254103705),(1735,136353267245134),(1736,11275575382),(1737,1089998115900416169),(1738,589329282504856493531709431974),(1739,12483256350),(1740,9150404794861318774800),(1741,549502380417671210),(1742,1008906376451637281),(1743,85767947296801),(1744,8486322008206566809616),(1745,950361788171845811),(1746,1121523314097250473),(1747,9150449851752541503520),(1748,1053928081825734689),(1749,1094501715594895535),(1750,15436013658),(1751,616563056637872157411526312093),(1752,878307482668359705),(1753,70376932302903),(1754,53332085841953),(1755,8590934134),(1756,806211409616003103),(1757,1116946039942357079),(1758,97315369525304),(1759,16711917784),(1760,126456051982423),(1761,553978491985723417),(1762,1121530462668038296),(1763,8781438404139701903502),(1764,8781474434036165386382),(1765,8265010634319237193824),(1766,581899223679473075245322403996),(1767,9003105606937009897652),(1768,576510234689134624),(1769,1058470172212813997),(1770,8928800655104251650080),(1771,1117019164310954048),(1772,8265006106525521272864),(1773,15369765020),(1774,134702188167317),(1775,85769423413275),(1776,589330491504476598005464105154),(1777,3948040130970779901981),(1778,105561371598912),(1779,316941969902793790093026131999),(1780,128655343706142),(1781,8486186877131357364311),(1783,130857454854339),(1784,579410346393877243642778345498),(1785,126456051982448),(1786,16242262139),(1787,1121529913449144499),(1788,113256207958097),(1789,136352395231352),(1790,136355146326136),(1791,16643973210),(1792,16309305525),(1793,1053944574902657067),(1794,927843781712404495),(1795,1089999768120123498),(1796,927820693310414895),(1797,8302034751047320412305),(1798,927847086018904097),(1799,136349911801884),(1800,873798944970449034),(1801,136353267327054),(1802,927820694115704870),(1803,16643973232),(1804,133053390708902),(1805,810746350761476216),(1806,136355684073591),(1807,9187573048773214306472),(1808,136355146375274),(1809,16644055130),(1810,16644055070),(1811,9187573047676655444120),(1812,136354877939814),(1813,69518990556991509095972892),(1814,136355683164272),(1815,126451824091248),(1816,133056342974576),(1817,1089997567486255182),(1818,136905506963607),(1819,85768014356530),(1820,1121530463339176105),(1821,1022419930287661190),(1822,7969754636150751002769),(1823,127005875388585),(1824,1035927977369919527),(1825,125904550895649),(1826,128653062004760),(1827,819734302320803894),(1828,68915892971992665942253740),(1829,133049564938337),(1830,914297800740266010),(1831,4759656335617726603289),(1832,136904768757913),(1833,4353827965996116664345),(1834,896281202939060246),(1835,950324398467506198),(1836,463918595677175822),(1837,549489186278031389),(1838,581012736281460758),(1839,1035927981128999055),(1840,4759723890163034218518),(1841,8486340029207179739178),(1842,702628616038858783),(1843,1121520017173315792),(1844,819718360140308506),(1845,8486321976320796778510),(1846,1089997567486460018),(1847,1049460772391215272),(1848,355825057190502431),(1849,109406776320014),(1850,4169401058206027358240),(1851,66496823744058005491163275),(1852,15503966254),(1853,1089994819714482290),(1854,8523269560994420367377),(1855,69822624243674542282121248),(1856,127005875413167),(1857,564568668108990981562980049041),(1858,133056611483766),(1859,133053457252380),(1860,3579078226248617689117),(1861,8929201475473235476512),(1862,4908897788625338579935047606075423),(1863,75264044999740804218503337),(1864,8670811988390866698375),(1865,512565815771121345115649622159),(1866,4464643538427194892313),(1867,508950193299922958),(1868,896281202871910422),(1869,70376663965787),(1870,4243142982560129671199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23924ebc083079d 0x21721cdc8e90736 0xe6c3258395146e 0x2ffa560c22b11ca) (w 0x2141e74ded8456 0xfac5608ded08a6 0x1b141aa8c6d09ea 0x8ac464839b0c96)) (q (w 0x1fd44968b071926 0x13d41cd864b1096 0x2b06649822b1192 0x324c11588c9172d) (w 0x21740428c70960f 0x2c1c36283cd07a2 0x192c42587f51582 0x232427a83eb0736))) (q (q (w 0x20744728c930456 0x1242115c39b0c96 0x13fc0eb43cd872a 0x28442e4868f18da) (w 0x30d434283570baa 0x2f8420f83970722 0x124c24a885d083a 0x2b244748ddf138a)) (q (w 0x24b42fe86350c66 0x126442487f30eba 0x212c3fa88df06de 0x16e4472839b0c96) (w 0x75e649822b096a 0x195a115c5e11561 0x5400b425784ae 0x49424b439b8022)))) (q (q (q (w 0x75e0eb8d888923 0x36da2dcc61d1b6d 0x75c6db46578bee 0x15ec1da80fa9193) (w 0x23a674d87fe91cb 0x1c02496c1511325 0x203a4c9c14b0612 0x202c40389e1157a)) (q (w 0x20342f98bde9563 0x184630885d70ba2 0x2b06406842116c5 0x161456085df145d) (w 0x13fc3088d8f0b62 0xfac31f8ab1152e 0x1ffc40584e909ca 0x306c20a84170ffa))) (q (q (w 0x1b4426988050fbe 0x1846269880b07d6 0x24d2368c1bb1481 0x1b74123815118b6) (w 0x79c3e3803b014e 0x316a053c723064e 0x24d430884351326 0x92c13582650f8e)) (q (w 0x202c276863f014e 0x134c70984190e46 0x1b745cd8700814f 0x1e424c9c1510296) (w 0x94c3b981bb1a52 0x7744c981ab0646 0x1c8c0ed83270f8e 0x202c27484ed014e))))) (q (q (q (q (w 0x134c7098d8f0ffa 0x2e24570880c814f 0x18443e384350c3e 0x384c3ff824b04d6) (w 0xb8436e4ac989a6 0x79c3e3803b160f 0x203c2768ac9064e 0x35044064ac989a6)) (q (w 0x94c5584b638c3e 0x2e240e181bb126a 0x2b240ed83270f8e 0x13a427683eb014e) (w 0x134c70984191016 0x1dfc5b18610814f 0x46c129843d0892 0xb8452086dd126a))) (q (q (w 0x1ffc40587df1712 0x384c6c7880f0832 0x78c19387c703be 0x13b427480a703ca) (w 0x36c08d461189a6 0x1d2430684690dba 0x22843b98acb0396 0xc9c3e389930c22)) (q (w 0x77c0f2855903c6 0x13b431f80a70a8a 0x1c8c3fe880b09d2 0x363c40784190686) (w 0x14ea053c4d31c26 0x1dfa06dca9706f2 0xbfc5e141cb9c26 0x187c56085850b62)))) (q (q (q (w 0xc445e14379901a 0x16141df85930b62 0x2bba29dc3eb1016 0x2ad43e38c1b1c1a) (w 0xde4283853b05fe 0x1ffc40588050fbe 0x72c27f83eb1c26 0x134c3fe8d8f09ca)) (q (w 0x1adc7068aac86f3 0xbfc55a87c71836 0x202c40287df0b0a 0xb4c51f453b89a6) (w 0x32743c887c70ab3 0x90c5a981ab0392 0x16c42b3824b03d2 0x345c404850d0a76))) (q (q (w 0x203c391880b100a 0x72c27f83eb1c26 0x1dcc31f87fd1b1e 0x271a29dc4d306f2) (w 0xc24181824b16a6 0x2b042c285b1060e 0x141c104880d0c3e 0x72c1bc87730a76)) (q (w 0x1ffc405880509fe 0x134c7098d8f0ffa 0xc8a0e5c4e507d6 0x38343e38ae51712) (w 0xc9c60b802b10da 0x29c0f183691836 0x36c1c1855f112e 0x20143ef863f0396)))))) (q (q (q (q (q (w 0x13b42698e131016 0xfac70985b2814f 0x202c05388070a8e 0x1f1a06dc4d3101e) (w 0x140456041cb864e 0x16ac5178585101a 0x1ff43ff8d171012 0x13941f58e131b1e)) (q (w 0x202c05388070a8e 0x1f7c60d8415101e 0x23921bcc4d3100a 0x384c31f83790e76) (w 0x29c403854707d6 0xde6269880f1016 0xde435b825d0395 0x202c27680db0496))) (q (q (w 0x13b419340db89a6 0x72c5ad87c68397 0x201c2a383eb1c26 0x1adc407880b014e) (w 0xfac70989d509a6 0x203c40588070a8e 0x2ad20e5c0a709a6 0x72c60d85ab0b0a)) (q (w 0x201c2a380db0a16 0x20143ef83eb014e 0x134c709880f1016 0x134c6c78db6814f) (w 0x90c44888d881b7 0x94c3b98209191e 0x10d468b82ff0f8e 0x203c31f854701b6)))) (q (q (q (w 0x72e12584d31b1e 0x25443b9820916a5 0x1f1c56d8dd304a6 0x187c40682ff0a0e) (w 0x1ffc40284351a2e 0x201c6db824b09a6 0x72e2698d8f0396 0x1d9a1bcc181064d)) (q (w 0x134c55784ad0c52 0xbc42e744ed8a0e 0x2cec5928c3b1742 0x13b427e8c3716a2) (w 0x345c30f880d0a0e 0x1f7c31f80db086a 0x29c70987ff100a 0x2c0a29dc4d3100e))) (q (q (w 0x14ec0be8567960e 0x72c40783790f8e 0xde6269880b1c26 0x6040be85670f8d) (w 0x13f40f18ade8a77 0x141c56d84ed19e2 0x1f7c31f84351a2e 0x24e44068db709a6)) (q (w 0x384c6c7880f0ffe 0x14ec2698807014e 0x203c709880b0396 0xde4113837909a6) (w 0x1f1c597870086f3 0xde229dc2ff0612 0x203c40581cb13c2 0x15fa0e5c4d31c26))))) (q (q (q (q (w 0x323c10483a30c5e 0xbfc3e382530ee6 0x36dc68b853b0496 0x363c391880b0c7e) (w 0x363c3bf84d31c26 0x1e421bcc4d31c26 0x159e07280f113fa 0x115a308cb890f8d)) (q (w 0xdc46db84350ace 0x20346c7872306ea 0x134c3ff87fd0842 0x141c55988068e77) (w 0x1dce6a08a090ba2 0xbfc3e381511b85 0x10d468b87730f22 0x3a0c36e846901b6))) (q (q (w 0x203439d84090752 0x135c20e8421083e 0x20143ee88030fbe 0x203c39187fd0ffe) (w 0x2ed206dc0a109a6 0x355427e440988d2 0x1e4420486dd02fa 0x134c40787230ffa)) (q (w 0x25bc1cf857e8813 0x2b847088cf103b6 0x2ae42c5810d0bba 0x5f474182c309fa) (w 0x134c40287df0c7e 0x1152086c291060e 0x102408686dd08d2 0x345c30f880d0ace)))) (q (q (q (w 0x1c8c3fe87ff086a 0x36dc2698d8f101e 0x202c0e5837901b6 0x29c2698e131b1e) (w 0x36e3028322814f 0x974269853b0e45 0x4362698d8f0efe 0x1adc08682ff0f8d)) (q (w 0x29c2698d8f0efe 0x29e269880b1c26 0x7a427f828d0491 0xaec17785bf0356) (w 0x49431f842104fa 0x1c8c3fe80f10ffe 0xa34620410d89a6 0x1e420e5c63f18e6))) (q (q (w 0x16fc1398cd704fa 0x203421085f309fe 0x4343c842ef8ffa 0x150c5f1802b058e) (w 0x10d43ff863f05de 0x1ff440685f30f5a 0x3c4478410d89a6 0x6ac0e4879105df)) (q (w 0x17cc39187ad021a 0x43626987fd101a 0x31a2177c5f305dd 0x15ec2c182250556) (w 0x20221bcc1bb0c7e 0x125c1c783791956 0x17cc09280a7100a 0x6ac17787910842))))))) (q (q (q (q (q (q (w 0x1ff439184350f5a 0x4a1bcc4d30ffe 0x234c07b830d0622 0x9cc1618db703ae) (w 0x1e440e381bb06f2 0x29c40281ab05de 0x17cc39187ad086a 0xde626988070ffa)) (q (w 0x102630984790ab9 0x295c56e82a70ce6 0x102430a453b8582 0x1ffc4e687ac8813) (w 0x18522b3c4d30ffa 0x29c2b385d114ca 0x3c426987ff0ffa 0x1c8c3fe853b0f22))) (q (q (w 0x4342858379014e 0xbba086c4d3101a 0x1022177c79119e6 0xc9c464437994f2) (w 0x2b740ed8b2109d6 0x29c1778379033e 0x17cc39187ad086a 0x43449a87fd101a)) (q (w 0x17cc3bf410d89a6 0xbbe26987fd101a 0x33c21bcc31103ad 0xbbc0eb8379061a) (w 0xde608684d31b26 0xc34204c31119e1 0x75c30985530a77 0x1e442b382ef0ba2)))) (q (q (q (w 0x134c40680a706f2 0x8046e3410d821a 0x19645958cf085df 0xc342ea8cf90622) (w 0xde608680a709a6 0x10d43fe8657100d 0x159e269837903ae 0x5446978e7f0f21)) (q (w 0x175408645bf8fbe 0x16fc36e410d814e 0x202c2b3810d1ac6 0x1f1c0eb8723014e) (w 0x231a086c4d306f2 0x3ac36e43799572 0x159e22d847d18b2 0x18642b38cf91019))) (q (q (w 0x134c39187fd0ffe 0xbec0eb4567814e 0x2bfc2a98cf11b6e 0x134c0538567021a) (w 0x78c19381d68b7f 0x13ac2df855d1b6e 0x395c053856708f2 0x11f436e80eb08b6)) (q (w 0x134c39187fd014e 0x1e442998ae08b7f 0x18162fb85fb100e 0x181405385bf0cc1) (w 0x134c3fe810d0ace 0x17541bc86608b7f 0x20143ef8d1706f3 0x11cc58d460589a6))))) (q (q (q (q (w 0x29c30285bf0cc2 0x2c9c46340a78ace 0x1f1a2b3c61509c6 0x17cc26982ff142e) (w 0x29c406861f0ffa 0x134c405810d0ffe 0x43624c8492814f 0x16fe1488a5b162d)) (q (w 0x36da302cd071b6d 0xa8c2e6473b922e 0xd3c47047738556 0xbf40ed8e188eff) (w 0x5e418783270e9a 0x13540bf89e89007 0x203e56887c8900b 0x2e401d83010e99))) (q (q (w 0x36d4409486d80da 0x1a060a286809123 0x292c3a6489785f2 0x51434082fb112e) (w 0x1d32407c80f0d03 0x43c0a283011c7a 0x225e40787030d02 0x228627188f510e1)) (q (w 0x234406c8305112d 0x203c38181510dbe 0x1a0408787c90e4a 0x1f8c46880d91142) (w 0x203c3818145102e 0x1c940a886df1aee 0x46a44bc6810f92 0x22840a18af7007a)))) (q (q (q (w 0x1b7c0a288170fc6 0x203c381806d02a2 0x1a043e487251aee 0x1504333881891cb) (w 0xb1c41088b111f6 0x116c083847d13f2 0x76c0f1814109fa 0x37460d874d10da)) (q (w 0x1b418288e501be 0x51440b87e3112e 0x1c0c08781d7103a 0x1b7c269863f101e) (w 0x1f243928d7702a2 0x150473540dd8d02 0x11f4083c4d918ca 0x1f46bb863f09fa))) (q (q (w 0x2e41258025004e 0xdc05880910eea 0x54436f80df1836 0x1c0c34087c90e4a) (w 0x51440b87e3101e 0x34fc08c414181ba 0x51405880230282 0x37c60d80dd006e)) (q (w 0x1f2439281510dbe 0x1f8c40787030d02 0x4fc7414141902e 0x37c60d814100ee) (w 0x203c38188170fc6 0x1f2439281510dbe 0x228408d413f8d02 0x1b7c06e8037027e)))))) (q (q (q (q (q (w 0x1f8c3928d7702a2 0x1a043e48145102e 0x46a06ec80f0e06 0xdc6bb814509d2) (w 0x1f2439281510dbe 0x203c38180dd14ee 0x44209fc681021e 0x3a0c03b80b10046)) (q (w 0x51440b87e3027e 0x1c940a886df006e 0x1c0c06e8a770f92 0x4fe340810f101e) (w 0x4f408980230161 0x51409f8d3f09ca 0x54436f80371aee 0x37453b87c90e4a))) (q (q (w 0x1a04087880f0e06 0x11f408387748227 0x24401380250496 0x2c405c84fd00fa) (w 0x37c09c813b1836 0x18fc36f80370226 0x29dc3928d7702a2 0x51440b87e301ba)) (q (w 0x1c0c34087c9021e 0x1a043e48891101e 0x204c0ab872481bb 0xaca083c0dd0d72) (w 0x190c057811385fa 0x41c23e8821103a 0x44c5308d7c8273 0x1ae439281550f92)))) (q (q (q (w 0x524392411381ba 0x1ae4089813b8e06 0x53c392411381ba 0x37435c81130dbe) (w 0x1b7c09c8ce28227 0x1c940a4814f0e06 0x4e608380dd0d72 0x1ae409c8d7d0275)) (q (w 0x103440c413981ba 0xfdc45b89e11036 0x35f440188210c86 0x1ebc15988d3103a) (w 0x36043ba824b05fa 0x1c0c36f8d870616 0x1ff40a4814f0106 0x1ae409c84d30e4a))) (q (q (w 0x41e089810701ba 0x41c3e481550e49 0x44206ec0dd0d72 0x36da083c03901ea) (w 0x16a427041119162 0x38a089c60d0646 0x17ec3cf4139888e 0xc1c617413b9036)) (q (w 0x9c1b4413d8aa6 0x1e4c67c8d34804f 0xbec3a6413f9162 0x4f409f414185f2) (w 0x4f615988b11812 0x204a09fc04f0905 0xc0c159444794ce 0x13646b382b289b3))))) (q (q (q (q (w 0x36dc31188108b53 0x2084321881b027a 0x39cc2a046678b52 0x2d4c12481e300fa) (w 0x1f22340c1bf0b3a 0x1e4c06e82ff156e 0x1dd415985a91042 0x6fc1348b528b53)) (q (w 0x16a41048dd30e9a 0x141c51b859515b6 0x369a134c2b30cce 0x3745bc45a983ae) (w 0x2b54333c7c903ae 0xaca401c24b04c6 0x3746a7480f85fe 0x21b640787c903ae))) (q (q (w 0xbc4448cc670485 0x97433348979246 0x225c43646678f92 0xacc134863f1006) (w 0x91472f82429007 0x7f444bc22710db 0xacc56d88030e9a 0x1d32401c63f04d2)) (q (w 0x33e433348a1844e 0x1ae4450826303c6 0x16a226cc4d91a96 0x90c06e82ff18ce) (w 0x200c287820909b2 0x1366134863f0566 0x1f222d4c2531259 0x192436f85a905fe)))) (q (q (q (w 0x22c0538813009e 0x1dd43c982b30e4a 0x50613581408ccf 0x200e09e8e9b1021) (w 0x316a450cae30cc1 0x220445088e591f6 0x187c311881f1036 0x1f242d486df142e)) (q (w 0x205c06e87e3101e 0x199c03e8793027a 0x22c3fe8d470c92 0xc9a09ec7750e4a) (w 0x4f440841418282 0x351c0c08140827b 0x11f447241418eea 0x1b7c209817d09f6))) (q (q (w 0x1c9404585a90ffa 0x5040eb87c91a8e 0xacc333813d1026 0x4f63ba879301ba) (w 0x1e4c3e48253134d 0x4f609e880f0eea 0x20641348803103d 0x4f640781d7027a)) (q (w 0x382a0a0c0a709e9 0x1d2c46f826988f6 0x16a606e831e8567 0x37422d847d088d) (w 0x19042cf87fd0cc2 0x16a447d82d10dbe 0x4f43c9881f09b2 0x200a09ec7c903ae)))))))) (q (q (q (q (q (q (q (w 0x4f6407813d03ae 0x2072223c43f0905 0x357c3c5413d827a 0x1cc43a1873489b3) (w 0x75a2d4c7230e4e 0x23b45bf46678626 0x1f623bac2390476 0x307418f47939bca)) (q (w 0x203e0eb84e09007 0x2322440ccbf0f49 0x18846db48e58636 0x23d61bd89be91e3) (w 0x1e0c47dc267064d 0x24b6041808b0d8a 0x23d427d493583ae 0x29c1f283e709f2))) (q (q (w 0x1f442589351016 0x20c053864087cb 0x1ccc1f281810d8a 0x202a1f2c1d707d6) (w 0x20404187830b3e 0x23d60c087330d8a 0x212c3fa837b11bd 0x2c41888c4c926b)) (q (w 0xedc4df83890cce 0x2043628935054a 0x1f4425859f0f06 0x75c47a84fb09f2) (w 0x24b440543898c7e 0x1ccc0eb88f50712 0x12521c4c3eb07ca 0x20747118e5d0796)))) (q (q (q (w 0x116c24c863308f2 0x24b625a84f887cb 0xf9623d8cdb07c9 0xd6c1d583990cd5) (w 0x215c42e84950926 0x202c0d7859b0b2e 0x18cc424875d07ca 0x20b422d84990c6a)) (q (w 0x11ec376836f103a 0x1fd427c88df0e66 0xfac31f84fb1096 0xf94090873287cb) (w 0x18fc416892d0e1e 0xd6c32843e587d6 0xf961f2883a926b 0x237c1bd8e4d07bd))) (q (q (w 0x24b424c882d1bbe 0x1fd426984f909f6 0x1252496c6331096 0x254624c882d1bbe) (w 0x28842b281f10761 0x19ac342885d0d2a 0x125443183af0a0e 0x377c27f8cbf083e)) (q (w 0x215c22a8b25105a 0xd5c1b883550796 0x1d743f981af069e 0x202c31a86331092) (w 0x11a407583eb125a 0xf2c4a843b190ca 0x11a41d881af09fa 0x24b440586350c66))))) (q (q (q (q (w 0xec61f5866710ca 0xcbc300852710ad 0x218c336845709da 0x107c210890901de) (w 0xf2c1d58e21072e 0x13ec4a884bf0926 0x20b46ef836f08f6 0x1d743f9849911be)) (q (w 0x18cc42587f51092 0xfac33388650c6a 0x141c33187a081df 0x2b4c2f38ab90b86) (w 0x1ef47018ba105d6 0x8dc11c82ff03d2 0x339426d824b0f06 0x11ec1888ddf1696))) (q (q (w 0x13f4186847510e2 0x199c1d886ed01de 0x212c3fa88490fe6 0x24b440581d70c66) (w 0x2d2a077c3eb0712 0x138c186831113a6 0x377c2c887cf0c62 0x212c3fa8a71105a)) (q (w 0xfac496880b03ae 0x75a077c66701de 0x3bc39943b193d2 0x3be41d83e5103a) (w 0x16221f2c50711b1 0xf9442e856503e2 0x124032804b03d2 0x19b432886950a06)))) (q (q (q (w 0x1a141ab83cb10ae 0x6bc5d988631212 0x11a465f841f0846 0xfc41f680eb0ec6) (w 0x29c4168ddf103a 0x21243ae87f309a6 0xbfc3de40498e1e 0x1ccc0bc8ddf05da)) (q (w 0x20ec077863303ae 0x1966ef87328097 0x16542cb8bc11039 0x9d464c87a083e3) (w 0x217469181ef06b2 0x16742cc880b10ae 0x75442487f30b3e 0x7c4701435984e6))) (q (q (w 0x2d2c17583590f06 0xc3417f83110f7a 0x7c6399817900ca 0x3940d581030a55) (w 0xd6631a82c30582 0xf2c1ac8b610f41 0x16542cb88571016 0x21243ae87f31c06)) (q (w 0x40a1f2c3ab0c6a 0xd6429387a101d2 0x215c42e83cb0ac6 0x167c2ce85991016) (w 0xbac13983e50f06 0x1d743f982ff0f7a 0x75c31a86331092 0x19402581f10756)))))) (q (q (q (q (q (w 0x18d41c480490c82 0x5fc37688650c66 0x60436281790e1e 0x3bc41d81d70e66) (w 0x1e0c2cc8e2080cb 0xbfc3de81f303f2 0x124320804b00ca 0xe2431a863310ca)) (q (w 0x604362873302f2 0x20ec077817f0dda 0x10cc099404983ae 0xdc40d7404b81ae) (w 0x231c0a0406586ea 0x212c3fa83a907da 0x28c025410387d6 0x35c22f810108aa))) (q (q (w 0x3ac03281030d0a 0x1fcc3278951103a 0xc6c31a86331092 0x5e438781810d8a) (w 0x1242fe817f0dda 0x75c0778733028a 0x5e43998ddf1076 0x12e41d81d701de)) (q (w 0x62051c3390cbd 0x28a00cc033036e 0x21243f98e4f08be 0x207439981d70636) (w 0x1b141f883cb0bfa 0x1240bf86ed0302 0x75c077804b0756 0x19ec32740339076)))) (q (q (q (w 0xc6c31a8065080e 0x1bb4019881d03ae 0xeac02485fd02fe 0x75c07787330096) (w 0xe544eb40339076 0xc0c1838b4a8097 0x1a5a051c1bb00cb 0xb1a06bc1270252)) (q (w 0x55419040ef8146 0x92404682708203 0xc0c3f541039596 0x4ce42587f5135a) (w 0x232417c82fb1695 0x1540998599168a 0x6ec0e385eb0d2e 0x332417b82c10392))) (q (q (w 0x38b4464413381de 0x218c2cc885d0c3a 0x506099829105fe 0x75c3eb81010e65) (w 0x2341258bcb0d8a 0x50412482431666 0x1fd40998285057a 0x4060778cc91096)) (q (w 0x212c16081bb12a5 0x40608082f505e2 0x7243b8850f1411 0x4ce103820915c2) (w 0x32c40998cc90d2d 0x16e4431413381de 0x1a5a0a0c85d0266 0x16641048cc9198e))))) (q (q (q (q (w 0x75c0a041b781de 0x218c40e85f3036e 0xaac5a541338266 0x2d9416081bb18d2) (w 0x40417d80ef0fea 0x2f2c17882408283 0xa401182c1050a 0x212c3fa8141000e)) (q (w 0x25ea099c13301de 0x142c667885d0c3a 0x218c09988571c62 0x2b842e882c104e6) (w 0x2a444348da48283 0xc9c08584c2836f 0x21740f1861d1192 0x50466786150c26))) (q (q (w 0x26bc0db8e310a16 0x218c099820701de 0x212c66a810115c2 0x1f2a051c0a30266) (w 0xb4c3d340ef9b3e 0x1d1c3d141018f82 0x134c27c41338e6a 0x24346db41418826)) (q (w 0x17b46db41f183ae 0xd6620087cc8673 0x2b2a1bac5f51b6d 0x32721c4c63f195a) (w 0x5c00a86d10c7e 0x256c63286bf0712 0xbe417d81fb04c6 0x11a472942f98c7e)))) (q (q (q (w 0xe061c0841a8713 0xeae4338461103d 0x33321e5c46109b9 0x11621f2c3a10416) (w 0x18cc19043ed81e2 0x2e4026807a87e3 0x94c1f84401816e 0xeee1da83ba87e3)) (q (w 0x16c2203c151120d 0x187c4c5442384a6 0x12341e744bf80c6 0xf5a246c63309be) (w 0x37543c9452b85fe 0xfd61fa86330a56 0x37d22b1ca2d0f09 0x76c34845659492))) (q (q (w 0x16261048599048a 0xfd66fa83f50ac5 0x1c422b1c2ff0f25 0x18cc1848aef0296) (w 0x14ac3c98c2907ae 0x142c674459190c6 0x1624190824b16a6 0xc0c3888dcd0296)) (q (w 0x16443c282090612 0x30a4183852b0f26 0x18cc1fa863f09a6 0xeaa1facdf507ae) (w 0x1374745862b0c36 0x2d4c0ef850b120a 0xc1c38889c7093e 0x213c31982430612))))))) (q (q (q (q (q (q (w 0x16641fa883d105e 0xeae1eb8df50412 0x1b1c20288bf1d0d 0x18cc031826510c6) (w 0xf5c1fa883d105e 0x5641eb83ab060e 0xf5c18183f5107a 0x3a342b243ab8e6a)) (q (w 0x56441786330756 0x35141fa883d0e6a 0xfd441e886307e6 0x137c24f8e868757) (w 0x56441783d70c66 0xeac1fa883d0e6a 0x367a1d5c3d70ac6 0xf5c1d5861f0612))) (q (q (w 0x30121fac3d70ac6 0x2540468b530a16 0x158e2c4820904ca 0x1e4c3198aad1059) (w 0x158c35d83f505fe 0x37d41818307097e 0xfd61d5861f07ae 0x18cc1848d9f1ba1)) (q (w 0xfd422983ab0c3e 0xeae1eb852b0f26 0x3ba1ebc2d11351 0x11ec2f343f58612) (w 0x134c027447588ea 0x14ae2a3882c897f 0x2ab22b1c5971bc1 0x1646325856582aa)))) (q (q (q (w 0x20da2f3cd6301ed 0x36da2f5cdb712ba 0x304a300c68912ba 0x75c2dc461b8b32) (w 0x194628f86008c9f 0x252c2cd859d013d 0xbfc0eb86511692 0xa3c0ca82bd0522)) (q (w 0x292430d809e8ca3 0xccc0cb861d0d3e 0x65414886930ca2 0xeac3004651851e) (w 0x194431f894b03ae 0x65415e829105fe 0x331409f4601851e 0x1d3c5ec88d08ca3))) (q (q (w 0x1fd232fc6930756 0x13c07b466d8c92 0x18542e8865e8cf7 0xcfc19d82730ca2) (w 0x252c148868912ba 0xa3c15e81950c7e 0x14040f18b048ca3 0x91c34f80510c3a)) (q (w 0x2574328861b0492 0x9cc31f894b0d12 0x1a4c0cb82bd050a 0x65419985050522) (w 0x1a7a280c601051e 0x1876516859d175a 0x352328c8d301ed 0x232432887530cda))))) (q (q (q (q (w 0x19461478195129e 0x197e0f48a210e9d 0x90432782fb1c91 0x1d24320861d0cbe) (w 0x19443488d530d3e 0xa4434982bd050a 0x65419983310a0a 0x14062808601051e)) (q (w 0xeac28085f311a1 0x140614782910d26 0x1ca44098cd90dc5 0xc1c0044505906e) (w 0x1cd42dc87308c03 0x18122dcc1d71a0e 0x32e4399461d8aa6 0x341c26885b88c9f))) (q (q (w 0x54c37445b983ae 0xd62328c72f106e 0x5ac371872902a2 0xd661d58db682d7) (w 0xbfc0eb465f9a0e 0x20dc31d86e88cdb 0x1a56414872f1032 0x232234fc5f30369)) (q (w 0x1e0e34f87498756 0x26ea3c9c1d70cbd 0x1f3e57b8a9d02ee 0x236a45fc69f1b6d) (w 0x19343e448d9972a 0x154c300464d8fb2 0xa14148879311c2 0xbfc4af802b057a)))) (q (q (q (w 0xed465b42858a02 0x180657180f68a03 0x2322236c46d1075 0xd1c55f47938d3e) (w 0x2426307813f1b8a 0x24b64318a170fb1 0x253e1d58e331191 0xa4466a81b70cbd)) (q (w 0x114c14281d712be 0x378c38541b785fe 0x257470388290e5e 0xe7e1cf8aec8cbf) (w 0x2a442ab85a1069a 0x190466a85e10c56 0x257c14280110522 0x185417881b70462))) (q (q (w 0x197c41b49518c32 0x15f44a7874912ba 0x33543158a910a16 0x18544a8863f05fe) (w 0xa4414282f112be 0x1c3c45d882c8afb 0x2bbc3e6465f9076 0x1ffa4a7c1d714ce)) (q (w 0x253c38088011176 0x1c9a32fc1d70cbe 0x1ca438e86f31d12 0x116c17f81650cbe) (w 0x15f618481b70afa 0x16e232fc4731579 0x168432080a70756 0x2a442ab834d073e)))))) (q (q (q (q (q (w 0x179c3158cc50c32 0x15f417f8cd50cbe 0x257c0db823105e2 0x44002828f0522) (w 0x22a441a41b7850a 0x15f626988d8873f 0x331432f88e71ccd 0x257c008800509a6)) (q (w 0x20d64ae88c88b73 0x24ec03083c10549 0x143008341073a 0x2cc436046018022) (w 0x22a60eb87d30e5e 0xe740308071106a 0x2af42ab834d0756 0x4443b86010c32))) (q (q (w 0x257c66a89af08a6 0xbcc66a89af0cf6 0x16e44af800505e2 0xa3c14281b705fe) (w 0x25743a442f18522 0x114c33d88771152 0x16e4178808f012e 0xa14002828f0522)) (q (w 0x11a0dbc2ff036e 0xb1a023c00500de 0x824482406f836e 0xa1613186d0836f) (w 0x90c52088950429 0x18fc13181bb1596 0xbc46ed8a1c85e3 0xbfc1888313061a)))) (q (q (q (w 0x295c1ae8a4085e7 0xc3450e82630376 0xbcc28d83110c56 0x113c1e842f385fe) (w 0x16e62ff87b2889f 0x20e22ffc95f1439 0x2b5456e46018cca 0x20d6503866583b6)) (q (w 0x23663d98e371045 0x20b438783650dd9 0x3543248733103a 0x8bc05983eb11b2) (w 0x37140f28c6513e6 0x33e426180f7030a 0x2b7413980c90baa 0x13c22982c1058e))) (q (q (w 0x20d4189832705e6 0xbfc2fe8b81143a 0x19244f58e4a8167 0x132c41e422f81aa) (w 0x1b8c40987291046 0x2c8422d8453045e 0x319c179804f05fe 0xbfc50e8a070166)) (q (w 0x2ce18885fd1702 0xd9606a86010f65 0x1ecc41189031115 0x20d61398e368c03) (w 0x35430048d98582 0xbfc22980b3125e 0x362a300c30d05e6 0x28ac6bd49059a6e))))) (q (q (q (q (w 0x32824a7c2911412 0x25460e1853314da 0x16b24adc09716c9 0x23ea2d6c4530a8a) (w 0x297c550496f8302 0x194a4bdc8e70b2e 0x16e2cf805b128e 0x167c64482f30c81)) (q (w 0x194e1888e1a85e7 0xb0c63781bb054e 0x264e05785fd058e 0x6ec63485e319e1) (w 0x39ba2f1c311015e 0x19cc1538613070e 0x1f7c4af82631796 0x269e05782c10192))) (q (q (w 0x19e470c8a2d07fd 0x264c05785e3134e 0x2f4c0dd88b887ff 0xffe17983fe8bc7) (w 0x264e198833307d1 0xed61f483b507cd 0x166c63388a70c09 0x329a4d3c0af0b2e)) (q (w 0x26ee5258327044e 0x38d24d3c9a70c81 0x89c69349d5971a 0x17f452583271c32) (w 0x2a3c2f549d78582 0x29244ea80ae8bd7 0x1dd24d3c9a71c32 0x1c6a11ac235084a)))) (q (q (q (w 0xb9a212c6b119ee 0xb9e11a88ed170e 0xb0c13981ab08a6 0x275618989a7058e) (w 0x292c188830d1c35 0x2aa24fcc18113d7 0x1092510c32703b6 0x27e44ea842596fe)) (q (w 0x6ac16184530bfa 0x2aec4d380af058e 0x104c442893c93ab 0x17f44f5493d8302) (w 0x194e32982c293d7 0x33e4524895d06c9 0x194c0e181df106e 0x2bc4d382c70bfa))) (q (q (w 0xa8c22980d513aa 0x2b521b2c9a70586 0x8e40d58add146e 0x2eac11b81f51012) (w 0xd9470487ad015e 0x2032329c3ff08a6 0x2024175862106f2 0x5e45dd8bab116e)) (q (w 0x25763d687df064e 0x9cc4ae826f0ca5 0x35440080af12be 0xffc22983651c12) (w 0xb040d585bc84df 0x114c1b28e0904de 0x1a7c474426f87fe 0x14cc54a880d0ffa))))))))) (q (q (q (q (q (q (q (q (w 0x89c3318cf115ce 0xc9c4eb8a4b13d6 0xd94400826f0302 0x2bc1ff845301aa) (w 0xd9618689ba84df 0x202c32488010302 0x14dc49e43ff92be 0x198c23c8ae70b36)) (q (w 0x6041938d711376 0xb0c014895f12de 0x257c1b245378582 0x1c1c5238c7486cb) (w 0x116c11787b31072 0x77c2298c670c32 0xc4465381bb0386 0xc4c1b2817b061a))) (q (q (w 0xa41ff85371492 0x18cc4af82c10586 0x3242117c0a104de 0xc441b2cb4b0c86) (w 0x292c29bc30d07ff 0xbaa329c92f0302 0x9cc31987bd177a 0x194c11789eb02ea)) (q (w 0x314c63a466384de 0x198c32487b30e0e 0x9cc4f5818102ea 0x18cc0508653045e) (w 0xb9c21240a184de 0xb0c13981ab08a6 0x38244ae4175858e 0x19040ba85971002)))) (q (q (q (w 0x76c13984530626 0x28416382c30376 0x5d613786490342 0x1b0a117ce090b79) (w 0x8d412a85a50ad2 0x1e446383c7071e 0x33142618425002a 0x42c0d0819d09e6)) (q (w 0x42c1178a49030a 0x1864189862d0c56 0x77c2298a211546 0x6ac0dd81c10386) (w 0x1e60ba826f0142 0x8be67c85530949 0x2b741398313192e 0x18cc0ba80790582))) (q (q (w 0x2b7203cc19f04de 0x5d60cf82c7045e 0x1c3c3de8a130e65 0x6ec2298e030626) (w 0x1e44058a4902ea 0x19f203cc26f0c66 0x238c0bac453116a 0x190c36487371492)) (q (w 0x8d64b98326845f 0x8d40bc8bbd05d9 0x114c0fa8e250102 0x1b1452488e31c42) (w 0x384c497822f0f7a 0x284137863300f2 0xc341888b4a80f3 0x190c0ba86c8845f))))) (q (q (q (q (w 0x38941798a49045e 0x1e4050826f1c26 0x166c1bf8c508143 0x1024186864102eb) (w 0x2860508079061a 0x8be0048ca715b9 0x1e405088e30a75 0x74461f83c280f3)) (q (w 0x1ae4690881a8143 0x29c30042358e4a 0xb0203cc2ff00f2 0xac4ee406f80de) (w 0x1184270426f805a 0xbce0128d6485cf 0x28221bfc2231991 0xf0e0c98197066a))) (q (q (w 0x32c1bf8d431411 0x10264fe800d1992 0xd745fc8c7f03a1 0x7460cf82ab127e) (w 0x129620482910a91 0x3fc35b82b31001 0x1c8c5708c671662 0x143c2298a490f8e)) (q (w 0x446bd85170d42 0x1e40eb80f7094a 0xa4432089fd0812 0x166c6578cf0894b) (w 0xc1c14881d1094a 0x3a120e8ccb10c82 0x18e466c44a583ae 0xd54041894c89e7)))) (q (q (q (w 0x1526319890e8a77 0x33aa2b4cc2508a5 0x16966fa8223195e 0x143c4d9800d1af5) (w 0xbd418185a51bea 0x70c6648d1a85eb 0xc1c6758ae10586 0xbd61818df505ea)) (q (w 0x2b840dd830719d5 0xbd617a83031bea 0x724664837f0425 0x1dc4504850f032e) (w 0x70c68d437f9bea 0x209c1818307001e 0x2b84161837f001a 0xbd43118df51962))) (q (q (w 0x89628d822485eb 0x1f521bfcc5b0e65 0x26a2d2c7a70c4a 0xbd4453409b978e) (w 0x1c740a486b285eb 0x208a2dec1610dfa 0xc2445344318862 0xfd2331c7d51b52)) (q (w 0xbfc45386630c46 0x18040eb43f5914e 0x1a862ea85c88cc7 0x75a35bc59517d1) (w 0xd1c51746538ca6 0x23a62cf8b3c9003 0x3052337c0110cdd 0x198c119490f8b36)))))) (q (q (q (q (q (w 0x24f62ce8b428467 0x2ae2322c64501fd 0xb8c47643498692 0x25760be88dc91db) (w 0xfb212dc64704b5 0x134c33d43ed8bf6 0x11e0ce80468cf7 0x29ca178c19d05e1)) (q (w 0x1a7c15f4973961e 0x269e0d08e8e857f 0x1faa4d9c5f31d35 0x17b468247eb8352) (w 0x27562fc89f49377 0x16a23ac47d08e9 0x1404d405b80aa 0x18ee0a9863a8137))) (q (q (w 0x39fa4ebc64313c1 0x75c48f464b8c96 0x44e3238112923f 0x2c7a4bdc00b12f5) (w 0x194434a49e185c6 0x191e3238db68ca3 0xc6c34ac1d70641 0x14fc434861893d7)) (q (w 0x70c29e859b058e 0xac5ce453d8aa6 0x19162fe8644945f 0x2e621a4c33d0691) (w 0x1402d4a478c86 0x25ee269897a80b7 0x1f5252dc35507d9 0x154c2874a5f95ea)))) (q (q (q (w 0x1f9c31187f094cb 0x29b617f88a694cf 0x29ce18383031941 0x116c6fe86611be9) (w 0x1cdc5da87a494ef 0x29de53b841d05ea 0x33e453cc55314e5 0x37d453b89230a1e)) (q (w 0x23346fe4a77914e 0x1c6253bcdf514ee 0x2c8c3cb49a19342 0xfd45004a8f8f42) (w 0x297c17a877d05a6 0x1c121faca7714da 0x4f2386c70d0c46 0x2ba1fac2f507ea))) (q (q (w 0x122300c92f0c02 0x190c36240498c06 0x2f246db46038d92 0x334c2d84a778b1a) (w 0x29dc5e6828508a6 0xc3439987210b0a 0x1cbc1398e3e850b 0x48c5e68ab305d6)) (q (w 0x1c6c6cb83110ba2 0xc3414282ff0c62 0x5e437987270302 0x139c03c873318ee) (w 0x2bc3928469121a 0x5fc36687371c4a 0x3ac29d42858c02 0x204437086bb1052))))) (q (q (q (q (w 0x37fc6db453b8792 0x2a5e2108a8094ef 0x100c2294aad8f82 0x28ea201c07d0116) (w 0x21243ae846901d6 0x2abe32186030dda 0x18040c0817f00f2 0x12403c4ab1850a)) (q (w 0x2ac4300818109ae 0x2ac6321881d105a 0x114a55ccad710b9 0xb040d581bb13c6) (w 0x37ec3e08e3704e6 0x5e40c086c905fe 0x2ac443288310c02 0xbfc567810893c7))) (q (q (w 0x39f42d885851356 0x322c1c7885b12ca 0x208443283f70a9e 0x60403c87fb0d92) (w 0x139c477863f050a 0x4264f180af0c02 0x6ac70a888b0849 0x170c28382c11156)) (q (w 0xbc42298c7b07f6 0xbfc3188311143a 0x23bc31f81810792 0x278c057860109ce) (w 0x322c3d742f180f2 0x189c17f8c9b0e72 0x278c0c088ab1b6e 0xb1a42dc0790c02)))) (q (q (q (w 0x70c20685071716 0x1e41e488cf10b6 0x180427388ef0c7e 0xbc42c689e3015e) (w 0x216c1d5873a90b7 0x70c2dd485b93c6 0xeac20e853b1422 0x262c234876307ee)) (q (w 0x1b8435d8dff14ee 0x163442d87e71022 0xa140c0817f05e2 0x1e4084860113c6) (w 0x5fc29a42f1861a 0xbc40848601050a 0x284450d88828a6b 0x2ecc20e834f10ae))) (q (q (w 0x11a40758763035e 0x20742f6817f0dda 0x1e408482f10a6a 0x4264f18601050a) (w 0x36dc6918451092d 0x20844308121072a 0xbc63898dfd1062 0xbd617a8291114d)) (q (w 0x301c2f689311035 0x60453b8db71c2e 0xbd4178c17905e2 0x180414289e30212) (w 0x37d4178445180f2 0x1e44f1810908a2 0x36da084c2850c02 0x114660382f19936))))))) (q (q (q (q (q (q (w 0x22c35680af05f2 0xa1403c81090106 0x20c30186010302 0x1e40c082850212) (w 0x136c1ff41098c02 0x180c042830d08a6 0xa1608480790ca6 0xbe60fd80831799)) (q (w 0x2eac22984db061a 0x26b408480790792 0x1e41e48bab08a6 0xa14057863f00fa) (w 0x14d44b786008a6b 0xbec4458e048a77 0x292c1e4830d179a 0x1c9c48681090a6a))) (q (q (w 0x1e429d84530116 0x31840074285850a 0x42415042fb98be 0xe3c39542a185fe) (w 0x153c0f488190a6b 0x95411a88790992 0x204435c881d0f5e 0x13264558db6846b)) (q (w 0xa8217dc63f05f5 0xbea150c1091496 0xc44675453b8622 0x1e41e4830d0a76) (w 0x1d0a29dc2310542 0x2f3c4c5874d19ea 0x1e41888063179a 0x14ec18683ab05fe)))) (q (q (q (w 0x36da150c2310542 0x1ab617f853b914e 0x1d0e38986430e1d 0x3894024804b1c41) (w 0x1ebe3298e230c06 0x4245258311119d 0x24c4430481b97ae 0x206c11a8c070bda)) (q (w 0x1ab44868dff1c2e 0xbfc26b830d0f5e 0x8d615080790c02 0x21e42a781e90a69) (w 0x152c40d8c0704aa 0x1e4455890d1c2e 0x38a229ac2350542 0x16142d885af0a4a))) (q (q (w 0x7a42bf872b0472 0x153c43a8237071e 0x2d5a2d7c25507ee 0x103450e46ad99ea) (w 0x13342218e290622 0x189c6db8049155e 0x2194416881d0f7a 0xbfc14284d70b5e)) (q (w 0x8d463082a10c02 0x14d403c83c90c7e 0x1cba142c109061a 0x338466983f713ae) (w 0x1e414287370e66 0x8d611a85610542 0x8d4142c60305e1 0x206a11ac53505fe))))) (q (q (q (q (w 0x8d61508235061a 0xc441b289e1179d 0x8d422984db05fe 0xa8618689170212) (w 0xc341888bd7119d 0x8d422984db0542 0x1f0211ac3130212 0x2362150c7bd0c86)) (q (w 0x194c1508a210626 0x388c17f810909b6 0x2072084c235015e 0x4241ff42f1899a) (w 0x2be11a80af061a 0x7ec0ef82ff15b9 0x116c2b786190cc2 0xfdc63b86a5035e))) (q (q (w 0x2bc469863500f2 0x199405741098302 0x42426641af833e 0x3422084c07906aa) (w 0x321426641fb9842 0x8d632480790792 0x141422d8b0d188d 0x67c11a817b05fe)) (q (w 0x2bc03c810903f6 0x42628f86490c6a 0xc3456a81af045d 0x2e0408482ff064e) (w 0x42628f80af0bfa 0x28ec41441fb8622 0x198467c845b0aa6 0x1e41608add1c36)))) (q (q (q (w 0x114a117c0af0bfa 0x329411c82358376 0x131c41443ff8356 0x154c1a486c107ee) (w 0x175467c800b148a 0x2b7470d829301ee 0xbfc1ff82c1058e 0x17f45c08079030a)) (q (w 0x281c3974185815e 0xffe05782ff179a 0x8d2206ca07015d 0x3ac0c2822f04aa) (w 0x21043ab86e907ee 0xbfc03c840d0d82 0x17fc057418587fe 0x20dc17f840c845f))) (q (q (w 0x2bc0c288d307ff 0xffa0c2c22f0c92 0x192411781850302 0x10340d74185861a) (w 0xffe186822f035f 0x61417f8443864e 0x7ee18881fb025e 0x131e0fd86491025)) (q (w 0xd2410a82410b41 0x29140028c650c82 0x17541ae85e70cb2 0xb041638add0192) (w 0x17f45c080790792 0xc44186822f081a 0x279422940c9815e 0x8bc06481ab0376)))))) (q (q (q (q (q (w 0xbfc192830d0622 0x7ee263818103f6 0xec619383b107fd 0x7ee0fd83ff85fe) (w 0x6040648bab0469 0x8d60d780790792 0x3082263ce35058d 0x2eac17c84531d02)) (q (w 0x1e41e48181046a 0x389c52b4235815e 0xc3433c822f0a1e 0x1af4516817b04ce) (w 0x1e404580830ef2 0x8d43318729015e 0xbfc32483b10622 0xbfc11a41fb83f6))) (q (q (w 0x1cca17cc83b0622 0x131a1d8c0790106 0x131e2878a570376 0x99c1868679045e) (w 0x1ccc0458453145a 0xbfc1d886c50622 0x1e417c84d70cc6 0x10342634267815e)) (q (w 0x2bc1888a2d045e 0x15b46e289f285f3 0x175432085a11c6a 0x1e41e482c715ba) (w 0x20721d8c40d015e 0x18d403c80e514b2 0x83c29044c788b6 0x2df4241800d0682)))) (q (q (q (w 0x186432085a1098e 0x77c2f0862b07f6 0xec45518c670382 0x198c17c80790792) (w 0x2bc117840d10ae 0x21d41aa881c87f7 0x5ec39986c517ea 0x8bc206885707f6)) (q (w 0x7ec41d80790792 0xe5424a43fb8622 0x217441688a30246 0xfec0cf8c21146e) (w 0x2bc03c883b0cc6 0x7ec3de812f0c66 0xc44186822e87f7 0x10341788856898f))) (q (q (w 0xfec26b8033098e 0xbfc0fd826700f2 0x424381403387fe 0x20c11781c30e16) (w 0xc3437980790d4e 0xffc0c0803302f2 0xc4c38341098622 0x42601986490212)) (q (w 0x4240fdc3130e1d 0x42c1d841098066 0xb1c56e822f0cc2 0x2bc03783110886) (w 0x1c1c591870e8217 0x42c2b7830b08b6 0x514331803300f2 0x42403783110886))))) (q (q (q (q (w 0x16744f64267815e 0x15bc610828910d2 0xb0403c83c9033e 0x28b417c80af058e) (w 0x424037866304ce 0xd540c24267815e 0xfdc37988750e06 0x1c3c3538443046a)) (q (w 0x1e4189831113f2 0x1bc16080330bfa 0xce13380af0212 0x109401988f11cd9) (w 0x341c0d584530302 0xc4411781bb18ce 0xbfc19380c9061a 0x1e603c83c9015e))) (q (q (w 0x6bc6108311045d 0x1e603c82ff015e 0xbfc188840d045d 0x17aa03cc079061a) (w 0x114c08580d518ce 0x103403c80b30066 0xbfc1868311045e 0xbfc05982f9015e)) (q (w 0xce03c80af061a 0x1c9203cc25f1821 0x203a057c72f0bee 0x167c6ae40b38066) (w 0x57c4f786e28193 0x4264cd858881ab 0x1da2085c1c91945 0x42460241858546)))) (q (q (q (w 0x1b5417087c08213 0x8be2f78db6835f 0x8d649e81e316a5 0x4b2133c3a7078d) (w 0x7fc124412d9332 0x25fa178c63f1312 0x3404e42f98366 0x37cc6db43a7800e)) (q (w 0x36e12e80da8763 0x1f6a1fdc88b1061 0x268439b43ff8a2a 0x4060808788881b) (w 0x10963d084710fad 0x36da221c88b1059 0x34ac4bb44719556 0x15617b812b00aa))) (q (q (w 0x1f4c3ed8bf70dad 0x2b6439944c78f9a 0x1cbc38c87370d9a 0x2a6439b45058e52) (w 0x1e242fc87b88a6b 0x179e11689f28bc3 0x1ffc3d688f31115 0x1ccc12e86a88bd7)) (q (w 0x6f22ffc71d0bfb 0x1a0a0dec2650c7e 0x11c2300c71d081a 0x78c6fb447183ae) (w 0x6ec19b86d10582 0x19666eb84708ca7 0x1e22300c2530c01 0x1c643ca879f031a)))))))) (q (q (q (q (q (q (w 0x19960c389808cc7 0x1a0e399808b1015 0x18fc2878a7f1b05 0x335a353c263033a) (w 0x5ec47d46bd8512 0x1b4653e88ba82f7 0x37f2385ce930491 0x37623abcb45156e)) (q (w 0x58a3bcc03303ae 0x1f44cb47af8616 0x15ec1128582901f 0x15ec1db80fa844b) (w 0x206e27d863f09fa 0x2106505889d04d9 0x1cba42dcbd11015 0x1fda434c79d01e2))) (q (q (w 0x2ba243ac7ab0c42 0xcc09e48d38082 0x1eda087c10f11b3 0x2e0a478c8270c4e) (w 0x20cc229873909fe 0xcc5168c33150a 0xeac453863911e7 0x2b9c619855c9263)) (q (w 0x24c418c493d833e 0x17541ae88f1096e 0x24c61d588a7127a 0x2aac30a845b1589) (w 0x1c14498896f8622 0x12dc24c86271046 0x17541ae88f111be 0x17544b749318756)))) (q (q (q (w 0x23cc18c496f8756 0x24c437d87b312de 0x229c24c8639127a 0xd7447888df096e) (w 0x1982479c3ab0baa 0x23cc67c8931870e 0xfcc3e348f38756 0xd04450496f8fae)) (q (w 0x1b4631986d092ef 0x365a4bfc3f30f79 0x11fc25b86fb0da2 0x185427187b31b8a) (w 0x17543db87ab0f62 0x3712368c3ab11e6 0x31e428b84b712ee 0x25de1d585d506ba))) (q (q (w 0x12641868ac51555 0x235c6cb498188b6 0xc645db882d1936 0x120c4b289811316) (w 0x12ec58a8705076e 0x18fc22d843f12ee 0x189c41188f3114e 0xede1d586610da2)) (q (w 0x138c21a8a4d1255 0x141c39c83b709a6 0x13fc0878639114e 0xeac47985d518f2) (w 0x51426d816c876f 0xfd41c3893c887f 0x12ee2b782a315ce 0x18e439c89c91065))))) (q (q (q (q (w 0xfac44487788da3 0x365c0b58023054a 0x149c1aa84350cf6 0xa4c22d86390e72) (w 0xb1c51780330466 0x15cc12184530da2 0x15c446681e30c7e 0x120c21b8e2709fe)) (q (w 0x2b8c2a288c7070e 0x43c1ae89f30b16 0x387c30a855303be 0xedc47785e70976) (w 0xeac67c83ab0baa 0x29747134527914e 0x23bc30a8ae3118e 0x162c29385d506ba))) (q (q (w 0xedc1d589f3114e 0x2b9c498893c8a4f 0x23bc45385271c3e 0xede1d583b70bce) (w 0xa8c1ae888f0b99 0x288c47545278bba 0x2465080130352 0x149e293800f0ed2)) (q (w 0x40a237c3b708dd 0x309423741038416 0x21b41698dbc8ae3 0x11bc28f86331066) (w 0x15cc2b884531126 0x233c15185d309fe 0x16342c2851b0c72 0x35aa2b8c46f0a8e)))) (q (q (q (w 0x1b4600780090026 0x15b418685711555 0x163436881850ba6 0x141c70041858a36) (w 0x163436881850e72 0x1cda0c2c3d50a36 0x2f3228dc6cd05c2 0x5722b8c26104ca)) (q (w 0x302382c2ff0612 0x1c92060c03b018e 0x105c3e740c78cae 0x134c13347799b5e) (w 0x99e20a8a9d00ee 0x35c43a58269137d 0x36da14ac4d3052a 0x2c022f4cdf50bd2))) (q (q (w 0x24aa048c091006e 0x1cb446f47cf8aa2 0x11e43e7472d8e42 0x1f3e057890d0e5a) (w 0x574447c47d1ae1 0x1cba0b0c14502c2 0x38940634893818e 0x21c446988de818f)) (q (w 0x12b425a819f0342 0x32343eb48d38962 0x3a7439348d783ae 0xfdc46b48eb8f2a) (w 0x235e3eb86b30f8e 0x3a5c2a2803117f5 0x9741fb8ba3014a 0x139441680830063)))))) (q (q (q (w 0x134c3ff872709c6 0x237c25a80ef0f96 0x1f2a052c7e7104e 0x2ba2077c0ef0d2a) (w 0x2e4026807b0346 0x12b4077824b016e 0x138c27384e50962 0x29435d803d096a)) (q (w 0x1363f3882711be 0x17dc60389ff0d81 0x75c5ba40a58d72 0x2ba2077c71d0de6) (w 0x22fa154c11b0552 0x12b415446958756 0xaa625a84e309ce 0x1ae60eb831f0e39))) (q (q (w 0x1ac404180310f79 0x1f6c2f684d08fff 0x48468686fa91e7 0x1f143e888de9263) (w 0x1c2437f88de927b 0x1eac46f4709896a 0xf43ff49778f6e 0x1eb438d87a712ee)) (w 0xaa427184e509a6 0xfff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,255036806323886042834280759303),(13,70427603630808318149271692),(19,113263121064079),(24,4381515518197795285382845538902030),(25,1581239),(26,24181209833117721066348558),(33,38552277366824368913276026352047358086),(35,53199119357152700186869899),(36,9150233649831222059087),(37,3948013103325701726225),(38,8302039257395122872410),(39,123160269013145),(40,1026919682966642856),(42,4827693862928190184543665805033618),(45,8191286714466965872779),(49,1089970077414260850),(50,12550733936),(51,16617216092415160063352149675826356230),(53,1094498417932353582),(55,136901748514982),(57,136903694106736),(60,878308042290372783),(72,435807790716356108556700885127),(77,71939277558301698171453579),(80,589328980125760083290194509991),(81,102816619552880),(82,905307647405645840),(83,15101321294),(84,8966185102140568354862),(87,15436013598),(89,824212064028983328),(96,6235720158076627738769),(99,136347629969438),(100,932341891634380939),(102,133605830647955),(106,1008892088638775327),(107,842259452384034928),(109,316949224232465717916732751889),(110,704545),(112,8966176068551893532811),(115,284753714274889124271362351123),(119,864776893583573009),(124,12215058583),(125,8781713157805590560972),(127,74961887318280646809354337),(128,9150449853955188408377),(129,589330490176081319124530413707),(130,102266796662930),(131,6752269527285920596103),(132,71939757254711857418461353),(133,1040455772025577647),(134,995362593965752346),(135,1523798),(136,136351656706170),(137,299617156988141716291329654816),(150,8781708649255476093074),(153,8929043849485673488454),(155,9150625516330956480680),(156,995394484165582994),(157,128655075237994),(158,1491030),(159,8265145767050023076014),(160,1013430876330262673),(173,614088988508968560990064435226),(174,105563586494497),(175,85772108308513),(176,75263934238194521875161121),(177,123155772473377),(178,123158188490785),(180,7986896926),(181,123158188458017),(182,123158188392481),(186,616566380519631167656792801448),(189,106114617385105),(194,8966185102139628781691),(196,2089335797133173826439968242941962),(198,481935191867514911),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,14905419600110310195234),(205,873791246241448070),(212,107214464712872),(215,9150422813657874776121),(218,16241320050),(219,1062978719843836079),(220,1117019159210426398),(222,1004398935513636999),(229,74961924229805187802718374),(231,819750800968704134),(232,1094496767792570446),(233,1035927981128999046),(235,1572993),(248,136352327745566),(253,12952928284),(258,133606435250206),(262,8781708649256550097035),(263,837765199746654346),(264,589330189346790653494310568107),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(268,1008908581582118970),(271,20106865611006487074551378498111995970),(274,8781708649256550039720),(277,136905037193429),(279,70376932450359),(281,8265145753304180457519),(282,1040455770481967273),(299,1012665177679242374300435759121),(300,126456051982451),(301,544971291791458321),(307,584378429005172683356905808010),(308,1013431975439179921),(310,873798942822842502),(311,1094484123408851079),(314,2028404386284037923462673126735878),(321,282280554095039643588122443794),(322,1116994971833909264),(326,8523413698178970861711),(330,564568667629312569306548215953),(331,837769598330101906),(332,1089973376620331187),(333,6862891410292029530143),(334,1089973376486105234),(336,136351925149754),(338,936862535504150670),(340,1013432526537171080),(345,8412728729586524954769),(346,127557845319710),(351,73148498516750528387145750),(356,7084207325725359611937),(367,133053390676114),(371,4722911471756710117408),(375,8781708621217057087630),(376,70730388533078430749868174),(377,1094477526070321287),(378,133606367748219),(380,35667111960142563678347289),(381,8670974130622171545768),(407,194621209395299),(412,70376932450391),(420,134156191015117),(428,16241393782),(430,16376553667),(431,34760565381073157854027831),(434,1116991675178483841),(436,113263121064070),(437,1058442681200550027),(438,126457663250566),(442,70376932401207),(444,9187573052624726663362),(446,1071983720075436198),(447,292764765259038750),(448,1008925627570028688),(452,4464643538427195088921),(459,2028466291749516073564784185065478),(461,107212048482320),(463,125909115338785),(465,121509860958346),(466,128656552321162),(467,113259563843727),(469,1982587),(472,1035927978444275824),(474,8781650092016235233422),(475,16711630971),(476,783685715971620923),(477,7564079388915934544008),(481,73449143448125039587704966),(485,4722911471757045719072),(486,4243233072696968011855),(487,43985767317518),(488,43985767284750),(489,43435675926542),(490,12483256432),(491,4353724365611158724633),(496,136354475475033),(497,436899197137412125),(498,1058470171138973835),(502,391858252256043039),(503,544988886527975456),(504,554004880936001568),(506,15704932475),(508,131407546204387),(509,1116963084386091067),(510,122407908650548009959440401),(511,1117015865776078881),(512,515044718053547161499015979144),(513,71939757029513726859141135),(515,554009278982381593),(516,1094506113641406611),(518,1116998272918429726),(520,8781690634856765464745),(524,117112015798416),(529,4722875449006535221295),(530,1116998272918880313),(531,12470512451469814947858),(533,14228807826),(534,16242073746),(536,128657893843040),(538,113262180917326),(540,14832787602),(543,1008902535140999201),(545,70376663941179),(547,1008927827130122392),(550,783714855513227329),(551,4390725957743834423310),(552,1116994971833991184),(553,1425454),(554,531473140380483606),(555,531473140380385302),(556,531472590289027094),(558,122408203798455938494070850),(562,810742502202245148),(563,16617297288917148088337256800034455577),(566,123155503775833),(567,12483256440),(568,105565599481920),(570,73148683083344133221793945),(578,136354476007576),(579,1008908579233275962),(580,819754099772031030),(582,37178048031371698632917006),(584,4501415426636164587551),(585,549489738181656602),(586,549489738181591066),(587,549489187821797402),(594,133056612008054),(595,106113073422369),(596,247616118703174372530829410332),(597,6715299454850662285382),(599,616563056637867653262143127709),(603,1026942224498704541),(604,8781690634857570812078),(605,136905506594939),(606,105562780344367),(607,122609439457433),(608,436896997308817433),(609,10201784459),(610,549504032235331615),(611,74961887327292795073855544),(612,136354877931642),(613,4243161012903637934105),(614,463918595744325646),(615,3800421136337515962385),(616,576527830432210975),(620,7600923349562013057078),(621,106114617516192),(622,576514084792107040),(623,576514084792041504),(624,576514084523606048),(630,73450914551758589800456386),(633,37178269378793632556113945),(640,1090000316467355818),(641,194621209362531),(642,9150621011631750184990),(644,71939720343210412343918790),(645,16242229475),(646,16242262243),(647,15705358563),(650,1117015860943790113),(653,1116976274834137118),(656,73148720008358026915692682),(659,73450656234279616667549864),(661,66527500755034),(666,9150269643440580198430),(667,136352395231361),(669,128655343747190),(670,1121523315976364201),(676,554009278982578208),(677,1094503917570941109),(678,13282196222757367775272),(679,508950193568473105),(684,4464503914743111925791),(685,136355080093864),(686,128108541313192),(687,136355079848104),(689,71032804635587153480974530),(690,576522879072722961),(691,75264635340589908245602498),(692,6420011935335491362881),(693,7489927591911066394671),(695,16711876789),(696,810745251450986526),(698,130305752514731),(699,16241319966),(700,896260311613825055),(702,9187505493131348426912),(707,8966176081197418266670),(708,1058448728514699406),(711,8781708637711677890730),(712,62126769299473),(713,130307833036972),(721,21270102386405180730532719012201644064),(722,1053947878404218944),(724,73148646090720160426213402),(726,8596966435060141883457),(727,41210997084196566676994379236275003406),(732,123157785567328),(733,74055672636498179599646886),(734,105563586428961),(735,1094477526070419594),(736,136347630092318),(738,134704335896755),(745,133605830860978),(751,8966176093294126809288),(752,1035930181091385402),(753,4827792910523117849955081175556268),(754,133049497895026),(755,136905506914477),(756,1089999761275035763),(757,9150512904349972168782),(766,79169199677470),(767,105562780344350),(768,614076294640013903875803447326),(769,136349106577424),(770,133056343048314),(771,15436013680),(776,9150512907648506642489),(781,1058470170803527855),(782,9187568547921627447418),(795,128108541386920),(797,38689980096168726517506073),(798,1117021359039250550),(802,8486502173637977514081),(803,67078330433601),(805,8523269560994420498464),(806,1089976668846030870),(807,5313238811160560926750),(808,8486511163794399346790),(809,75264598411070212209500329),(810,14315123789751604543522),(811,70376932302935),(812,1117019164311502912),(813,8633913991687494156302),(814,4766930814040091064588401508540555),(815,16711950549),(816,16712098008),(817,1053944579600334895),(818,4543735174600477716932271952494728),(819,1286273),(820,80273610948638),(821,2028466291749516060052333485178886),(822,1532033),(823,1071953480082743435),(824,3285347),(825,1121515066753458342),(826,15052993570294320398402),(827,292759817121161233),(828,127005875372207),(829,8228180197664971964550),(830,508932599234945041),(832,8523183985458433097807),(833,113257214238735),(834,14942313105852063088706),(835,3285357),(836,1035908187906162790),(837,3948067152569081397327),(840,1058448728514674830),(841,1089951383434608754),(842,16241393751),(843,80273610948720),(844,136905574113449),(845,702641815480746012),(846,1116972981198831736),(847,16241320023),(848,136905506963666),(849,130307833077937),(851,579424553153938252727659651241),(853,414381198463688735),(854,837755294678491163),(859,1094503917638443174),(860,105556874625054),(862,1094501715326443695),(871,684627416971264024),(872,8412553066109837049979),(890,824249999461670938),(891,75264044999737504878420162),(898,12550602785),(900,123709890822172),(901,589322027769149009063056818322),(902,128653330440220),(906,67103057766501668680491147),(907,11275575354),(917,1094503917571096746),(918,123709890822174),(924,126456320450662),(925,136355683238010),(927,819735405792378934),(928,8633913976300372017275),(929,136349911883804),(930,864771402066083904),(931,396364600662482975),(932,16241918070),(933,68917073752787108832157841),(934,98967590600790),(935,80273610948698),(936,102264782938136),(937,1008886590141939808),(938,8781663602815117344928),(939,74962034446311996887785504),(940,62871558931738411075223692),(941,569514986882342018429739950214),(943,9150593969136419160096),(945,544983389170819097),(947,134156727894228),(948,1026919683100868776),(949,74962366992199753001402566),(952,116009685147786),(953,16309174453),(954,8633913975194752696334),(955,12953018398),(956,616563056637872149712663191697),(957,1121527714358689959),(958,128655075270710),(959,1089998668675989575),(960,8781713157803979694219),(961,16241918039),(963,8781650092566125043851),(969,133053792862295),(983,1008912431550955553),(993,1035941176878358592),(999,1094498419341189150),(1013,71939498793112199188775054),(1023,557140423447190313254022234144),(1024,133606368092373),(1025,74960485185570016955211808),(1026,1004415979554709657),(1031,644071375254183978),(1034,83568722632727),(1037,584378731273543599210492444832),(1049,102266796204086),(1050,98416760414267),(1056,7158160958848662446218),(1066,1035933474257379361),(1069,1035941171509780551),(1076,1035927976699158551),(1077,589329282504743856253971128342),(1078,71939572589096243238879400),(1079,85772108431393),(1080,8412728726838417309849),(1081,8781650092016033931406),(1082,133053994713211),(1083,15503966415),(1084,216198623455862801),(1085,3800470679781707800623),(1086,9150621011627119288416),(1087,783720353071489158),(1088,614073269853502094329082224662),(1089,1094503917638443206),(1090,1013431976244936864),(1091,4722803380417380745247),(1092,436897547735801887),(1093,70376663769147),(1094,1035907085978312785),(1095,9187491972433707212945),(1096,75264598460613655931510954),(1097,126452428128286),(1098,130857723322563),(1099,71939572589095693348847784),(1100,8412670175645416308881),(1101,463901001410535466),(1102,100617059246215),(1103,1116992773347090489),(1104,9187573048774825099417),(1105,85769423954013),(1106,6678442016945168629896),(1107,15704998011),(1108,1035933477075992623),(1109,16644882551),(1110,36574175444396339576037408),(1111,136351656632407),(1112,16644489335),(1113,136354878374007),(1114,9150639005139001606187),(1115,481917598943272974),(1116,71939720181063231424790694),(1117,4722803382067185049629),(1118,1094503917571096749),(1119,133049497894999),(1120,36574175444396339576045600),(1121,8965991420966902775942),(1122,824241203368648730),(1123,9187505493132019597506),(1124,12885901430),(1125,355820107844632593),(1126,136905506832562),(1127,1094500065857601704),(1128,80273610948694),(1129,8302030235350917709977),(1130,508932598966509585),(1131,74961887246228001244315696),(1132,1581142),(1133,8412728726288862822560),(1134,8412728721340187803801),(1135,1026944424931295426),(1136,1089998668676251814),(1137,14899863727),(1138,8188248129),(1139,8412728724089973891266),(1140,8191286724913870004363),(1141,6715132806271286599736),(1142,8633724777281293246507),(1143,1876188),(1144,15369453691),(1145,614076292647806088408593858591),(1146,8818557083263001559055),(1147,105565331054656),(1148,12214788126),(1149,106114617442449),(1150,1117015865104736310),(1151,1121529912374952103),(1152,9150593972441799458873),(1153,136354475204704),(1154,616562149832799962598647005329),(1155,554009278982389785),(1156,338960122098497424415631011210809455263896),(1157,136351925067834),(1158,16643973150),(1159,1040445325188653191),(1160,1099011915446534354),(1161,8412728729037776109713),(1162,16309330098),(1163,16644980855),(1164,8781708627814328426662),(1165,1062978718233223343),(1166,1117025761380720704),(1167,1116998272918962240),(1168,133053792837696),(1169,136905506963634),(1170,1094504467595583658),(1171,15503990991),(1172,1013430876330533009),(1173,136905507012824),(1174,1089976671128174706),(1175,16644833409),(1176,837755298705039387),(1177,14832279698),(1178,963148483613934191257938182154),(1179,1058448728716075162),(1180,70376865292379),(1181,126457260597382),(1182,1013431425616576576),(1183,12282405030),(1184,549489186278096927),(1185,995414275643351176),(1186,1044962120432017583),(1187,1040432130981970062),(1188,932341341542989959),(1189,130857387450534),(1190,62264033538115550323064846),(1191,133605830910135),(1192,75264598429086809742213287),(1193,125356876300442),(1194,824242854582894622),(1195,16309330130),(1196,8781492448984833335435),(1197,62569069307998209798430854),(1198,8412728721340187746449),(1199,2040037),(1200,1040455772629557383),(1201,67078330433649),(1202,130857655943341),(1203,123159598211216),(1204,8523395675534191083655),(1205,4722911482202070384665),(1206,63225878470682),(1207,927847082864812096),(1208,1035927975893524519),(1209,71939572769257822667489480),(1210,481917598876090382),(1212,134156123865292),(1213,581901340111485294469973131399),(1214,2170465435547780508135207559380998),(1215,837722862441324602),(1217,71939277558301695017074823),(1218,941322698448797744),(1219,4464643520832861315094),(1220,71939720181062681064751242),(1221,98967590600794),(1222,752166012715458582),(1223,1116998270905163831),(1224,62126769430560),(1225,1071978770997993614),(1226,16643997726),(1228,1071985919098314891),(1230,544971292731113504),(1231,4722875446807511965743),(1233,1116999922856960055),(1234,508932599234830350),(1235,9187491981233894211753),(1236,4353683833214512390169),(1237,15839494325),(1238,130853629173902),(1239,932341341543014539),(1240,16376365165),(1241,70376462442583),(1242,95667175825457),(1243,481939042305957930),(1244,8671005664617535496397),(1245,67078330261591),(1246,38690090871222506590363704),(1247,1026942225639629000),(1248,864790646137094288),(1249,864793395117564060),(1250,3948017612972643049501),(1251,8412557569709464420508),(1253,8597205120342162858031),(1254,4280162589091381600311),(1255,15235293352),(1256,797203662082244711),(1257,1121515067424448672),(1258,463901001544753174),(1259,544997684231667760),(1260,869294245563072656),(1261,508960090381475872),(1262,1094477526070509718),(1263,1013431976446238880),(1267,1094477526070542490),(1268,12953428128),(1269,4362469408),(1272,15839469781),(1273,136905507045596),(1274,4353895502396998934550),(1275,7822338328240803946633),(1277,508960090112655377),(1278,133603213631638),(1280,67624327643168),(1281,8671005664617467854987),(1282,6715398548333900587023),(1283,1121523313292009641),(1284,1094498968359362743),(1285,100617461899411),(1286,8302034753246612430993),(1287,160629894382547443879428759297013798060046),(1288,1099011915513651410),(1289,549471592951046173),(1290,66524816015392),(1291,67078129066049),(1292,136905573965977),(1295,11145143210644324641226432585244332928704262127622),(1297,133605831123122),(1298,4353868498392762802201),(1299,8781650092566124912779),(1300,1099011914909311159),(1301,14161469587),(1302,15772401839),(1304,67404698817491529485705280),(1305,508966138500882511),(1306,12282380423),(1307,15772475614),(1308,8781695141206782566535),(1310,1071983720276607150),(1311,391843957598109727),(1312,8228121655819296432294),(1313,391843957598208031),(1315,544997684231733304),(1316,15772401871),(1319,8412728721340188074137),(1320,9003074082841747325122),(1321,136905574064341),(1322,360331405596942367),(1323,1089973376687399081),(1325,3800421137437027655711),(1327,128655746359360),(1328,100616656593031),(1329,436899747295928352),(1330,1121524965713928361),(1331,15705071739),(1332,70376932171831),(1333,14564352151),(1334,15705055355),(1335,2028404386284037923464872620023822),(1336,75264044999740253590274208),(1337,15235244200),(1338,58827831918639),(1340,1121524415823896763),(1341,544988887132012576),(1344,414381199000559647),(1345,136903694917843),(1346,16712098018),(1347,70729798237272470224715911),(1348,127005875183751),(1349,58033162144882616692891677),(1350,289712427268365160154757873716),(1351,8264961048537874219040),(1352,136904701575337),(1353,68917073685218818287411345),(1354,1121529913046130869),(1355,4243165518152532975647),(1357,133602944925843),(1358,1013431975707648145),(1359,4464621029227030569039),(1360,581901340111485294469973606594),(1361,136905574105255),(1362,100617260572807),(1363,1121529911972389045),(1364,869290396869722256),(1365,105565599522880),(1366,614074478963897238837671944223),(1369,544999334170386520),(1370,133606502310101),(1372,8633580679687484071950),(1373,15772426447),(1377,901257224969807697868629819435),(1379,977334450822586399),(1381,1071953480082833547),(1382,133602945179798),(1383,1094504467595583690),(1385,247607957310063223079140941863),(1386,136905506996401),(1387,481935193277063182),(1389,133605830910133),(1390,1089973376687440038),(1392,133603213631654),(1393,9187505488733100589209),(1396,65289816489413132611166344),(1397,534853270023877722919169892497),(1400,68917073752784910748811458),(1401,7969754636150751019153),(1403,8412728729037172129949),(1404,8523413698178098471072),(1405,38690090871215908446724152),(1406,136905506881717),(1407,1121529911972421813),(1408,53199119357155448965939336),(1412,68917073752772812697968785),(1413,71939757254709658328088714),(1416,8670987650219026014347),(1417,564568668182813988854263464093),(1418,123160135016604),(1420,8670969628123868012742),(1422,136354476007629),(1425,508960090113040416),(1428,576496489988358169),(1430,122105197422654854925770786),(1432,576496489585696785),(1434,133605831155925),(1435,1008911882129981473),(1436,1058467970437398582),(1437,1094503917571219669),(1439,14564352146),(1440,175603481784114162146269795371882868088849),(1442,15704481904),(1443,10470252679),(1445,98967590600816),(1446,4243192539750297198647),(1447,67078128934977),(1449,1040428282691272873),(1450,702640713217318928),(1452,8929264585249029283975),(1454,1053955571093258270),(1455,4464643520832861364249),(1458,873796744135131270),(1459,133603750527158),(1460,127005875363990),(1461,4501523517974017138717),(1462,71939609680754869359984774),(1463,100061598179351),(1464,4169428079254035488785),(1465,8634085135073625366571),(1466,576496489652789265),(1467,8265069139326038040614),(1469,1121530463070519464),(1471,837748699420827695),(1474,4353949574183454040102),(1479,8486511180284925698087),(1480,4624946529753796700167508703051933),(1481,576496489585704977),(1485,7969952794534623781000),(1487,136905506963668),(1490,508950193300037649),(1491,7600896307071447253050),(1492,79170139185167),(1493,113259361722383),(1495,4722875446807444717585),(1496,564568668182832007651624870082),(1498,396364601467789343),(1499,106114214731921),(1500,4353823444802960932889),(1503,12214788186),(1504,8486430077008122298382),(1506,927847080649941007),(1508,15704481822),(1510,98967590600734),(1511,837768498281513018),(1514,136354475147353),(1515,1990885),(1517,864790096045736000),(1518,7084031653450363699214),(1521,8781690634858308878470),(1522,8966189605742276296870),(1523,1035933472713662528),(1525,4685796234743261126791292644638742),(1526,130307833036971),(1527,16376365229),(1528,71937949244090909535092874),(1529,1071985919098577069),(1534,1103514962096447634),(1535,15503966383),(1536,549497982371094554),(1537,279048158010132321621127127005903496290314),(1539,136349106495504),(1540,15436529783),(1541,1058473471284658342),(1542,8486321992267675230262),(1543,435806883542358030672054009992),(1548,788210208870621214),(1549,8412728724089973784721),(1550,1116998272919207993),(1551,1004399485672153223),(1553,1117015865373171770),(1554,4464621031976145002543),(1555,134705611301043),(1557,436884901741330463),(1558,576527280475168847),(1560,1116991675178483831),(1561,136905507037415),(1563,1094503917571219657),(1564,9187573052624927580329),(1566,564568668182777957857818312857),(1569,129208119345182),(1570,74962182506741865060286606),(1572,1089977224239841394),(1573,927841585306673206),(1575,508963939007725616),(1577,549471593487917085),(1578,1071984270166507591),(1579,123159866613912),(1580,517963990832963606),(1581,508942495779250208),(1582,1008928923822727311),(1585,10469466139),(1586,12282093703),(1587,136905506996391),(1589,9150657044280147460291),(1591,1121530459916198038),(1592,15772401710),(1593,9150657044280012767398),(1596,134156727894237),(1597,71939794188743396533059756),(1598,73450951463264431780536494),(1600,3948017612972643278877),(1601,1035941169831927838),(1603,932341339932188702),(1604,15101190319),(1605,4169428079254035374094),(1610,1094498966211584147),(1613,102264246067216),(1615,133605159272478),(1616,124806650757288),(1618,1026919682631073959),(1620,8929151952371149840465),(1623,1094501715594895529),(1624,133603213631623),(1625,8412557571358731862166),(1626,8412557571358731853959),(1629,8781582520977380917383),(1630,8596759261228663439377),(1632,16711819465),(1633,7674777890850203615367),(1634,9187491977930661314694),(1637,1067423488015138864),(1640,4722875446807444709393),(1641,79168125919262),(1643,127005875388591),(1646,7919394838),(1647,4464621008332886638617),(1649,8302034751046783672473),(1650,123708011577497),(1651,810742502202212376),(1653,1053941280395296874),(1654,100617059377302),(1655,1026919682631098536),(1656,927840490828922958),(1658,85765866643483),(1659,216198623187427345),(1660,16712098024),(1661,4353827965996921774105),(1662,3948017612972643278879),(1663,128655343706227),(1664,12215058455),(1665,8633913996085943459883),(1667,16242229367),(1668,1008905284121591904),(1669,589330187723269991831885373575),(1670,85768014356507),(1671,1071952929991475249),(1672,123155504037921),(1673,133051376918556),(1674,1035926881885814886),(1675,128656685883470),(1676,69520097636370898410143791),(1678,9150620988537844391975),(1679,1094498966815826066),(1682,1094477526070583465),(1686,136354877857822),(1687,576496490122567705),(1688,106114214764689),(1689,355810761995763743),(1692,73450656099160081296490635),(1693,70730646769417284110114830),(1694,113256207884318),(1696,1099011913835569335),(1700,14228807863),(1702,100616455266439),(1704,64877025058838),(1705,8191286724913870004366),(1707,8523395675534191108231),(1708,783705508590133280),(1709,864793391291703329),(1712,589330188498078278923557355655),(1713,136905574064281),(1716,131407344902371),(1717,837749804301860987),(1718,123158187950113),(1719,1013430876397371481),(1721,564568668182813981154997411985),(1722,116561924391024),(1724,4501492001575336108111),(1725,133605830836370),(1727,3984978655114472939567),(1730,589330189383521995011975905449),(1734,68917073730263064254103705),(1736,11275575382),(1737,1089998115900416169),(1738,589329282504856493531709431974),(1739,12483256350),(1740,9150404794861318774800),(1741,549502380417671210),(1742,1008906376451637281),(1744,8486322008206566809616),(1745,950361788171845811),(1749,1094501715594895535),(1750,15436013658),(1751,616563056637872157411526312093),(1752,878307482668359705),(1753,70376932302903),(1755,8590934134),(1756,806211409616003103),(1757,1116946039942357079),(1759,16711917784),(1760,126456051982423),(1761,553978491985723417),(1762,1121530462668038296),(1764,8781474434036165386382),(1765,8265010634319237193824),(1767,9003105606937009897652),(1769,1058470172212813997),(1774,134702188167317),(1775,85769423413275),(1779,316941969902793790093026131999),(1780,128655343706142),(1781,8486186877131357364311),(1783,130857454854339),(1784,579410346393877243642778345498),(1786,16242262139),(1788,113256207958097),(1790,136355146326136),(1791,16643973210),(1792,16309305525),(1793,1053944574902657067),(1794,927843781712404495),(1799,136349911801884),(1801,136353267327054),(1803,16643973232),(1806,136355684073591),(1807,9187573048773214306472),(1808,136355146375274),(1809,16644055130),(1810,16644055070),(1812,136354877939814),(1813,69518990556991509095972892),(1815,126451824091248),(1819,85768014356530),(1820,1121530463339176105),(1821,1022419930287661190),(1824,1035927977369919527),(1825,125904550895649),(1826,128653062004760),(1827,819734302320803894),(1829,133049564938337),(1832,136904768757913),(1834,896281202939060246),(1836,463918595677175822),(1837,549489186278031389),(1840,4759723890163034218518),(1841,8486340029207179739178),(1842,702628616038858783),(1844,819718360140308506),(1846,1089997567486460018),(1848,355825057190502431),(1850,4169401058206027358240),(1851,66496823744058005491163275),(1852,15503966254),(1853,1089994819714482290),(1857,564568668108990981562980049041),(1864,8670811988390866698375),(1866,4464643538427194892313),(1867,508950193299922958),(1868,896281202871910422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576111 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d412d82db04ad 0x1d74432831f16ea 0x1aac1c8870f1092 0x124c018832d083e) (w 0xc61b786270106 0x126401880a51115 0x34340eb84e309ca 0xaa401e84b5009a)) (q (w 0x17f40774031814e 0xf430c80310d52 0xaa427184b50716 0x1a4a018c7ff021e) (w 0x542af86611366 0x79446f800b0022 0x1322052c4e30a32 0x2f5c42740ef9bde))) (q (q (w 0x18fc4d980ef11be 0x138c30c8627021e 0x1340eb8031014a 0xc63ff810f0552) (w 0x24f41c5861911e5 0x189c01887c70e3a 0x75c27184d30ffe 0xc608782a9009a)) (q (w 0x1cb449e814b0e11 0xf625a85bd007a 0x2f5c40b89b300c5 0x254a052c1a7034a) (w 0x237c00880150256 0x75c25a803b014a 0x134154803d0062 0x1fb46458d7481df)))) (q (q (q (w 0x5c0f280831bde 0x543f187df008a 0x134c31f800b0022 0x95e39684b1095a) (w 0x95c46f81a10149 0xaa402681d701de 0x29618389c6809b 0xc402683450082)) (q (w 0xc0c25a82a9007a 0xc6154803d0062 0xbec6788df11315 0xc3424c84d30622) (w 0xf6273803111a6 0x10667a89310f61 0xc425a803d05fe 0x3f409c8114807b))) (q (q (w 0x12d401e800b002a 0xcc18684e309ce 0x20145e6403d8062 0xc3401e872111a6) (w 0xc627384d30062 0xbfc01ecd970b81 0x23e41868bcd13a6 0xd441cb404d8066)) (q (w 0x11a43a38357092a 0x21343b087a30dde 0x12640868421101a 0x27a40268033027a) (w 0x134c27384e30062 0x10743b140ef8756 0x436019813d0b9a 0x23ac521882f04e6))))) (q (q (q (q (w 0x18b417f82d70f62 0x262c37089d31062 0x4e6019813d0f2a 0x38dc3c482d71485) (w 0xcc09e810d04e6 0x9ac4fb8400821b 0x1bb432184d084af 0x3a5a086c10d0ea2)) (q (w 0x2194041806706ae 0x1d9442887130de2 0x95c08686c919ba 0xbfc1ae8931014e) (w 0x7544e988b10c5a 0x4f424c8bd7119e 0xc3409c80331a02 0xc44f484e5009a))) (q (q (w 0x12b425884e709c6 0x2ab44334067896a 0x274c17f893101de 0x4e4019813d0932) (w 0xc44f4804d061a 0x19c25a84e709c6 0x18c54b8bce81df 0x4e403380ef05fe)) (q (w 0x4f44f4804d061a 0x138c27384990066 0x22fc087404d8062 0x19e1d5804d03ae) (w 0x19c45f88170149 0xeac25a804d03ae 0xeac02688c880cf 0x245c3f189a6814b)))) (q (q (q (w 0x19e03380a50d3e 0x12d40ae82e10d71 0x13438e80310d9a 0x29603384e3193e) (w 0x19c5eb8307119d 0x242c67e886081df 0x43608785ed1bfe 0x156c00280470085)) (q (w 0x25944e183a300b2 0x206c44a850711be 0x12d4269863f0b1a 0x2f5c46784e709ca) (w 0x19c271866101de 0x36da021c04d0062 0x11e45380a7021a 0x126407786610086))) (q (q (w 0x19c02681d709c6 0x12640234043814a 0x3be052804d03ae 0x70c21580cb13b9) (w 0x9cc1fa410d9a82 0x1df46e18e448273 0x5740eb8db714be 0x22c40268031096a)) (q (w 0x3bc3b3850f021a 0x19c0218661095a 0x297c48f40ef89c6 0x3be31680ee84af) (w 0x12b43168d491a81 0x35242e6425b80ce 0xd4603384ad0553 0x1ce41abc46909e5)))))) (q (q (q (q (q (w 0x22ac6db846f0ea2 0x18a440d85070717 0x134c12d810f06a2 0xc402681d709ce) (w 0x138c0338661014a 0x96e27280ef014e 0x252a1a8c38b021d 0x19c31f84ed0386)) (q (w 0x43c1c580ef0086 0x1340eb825b0522 0x19c33080a50062 0x2f9a021c0a709c6) (w 0x75c2348457063e 0x29418f87da814b 0x96e458813d03ae 0xe2e0eb831f0dad))) (q (q (w 0x18fc276850718d5 0x138c033866117ae 0x96c1c540ef81de 0x10c68080ef183a) (w 0x138c0338661014e 0x12d4018804d02ba 0xeac2b7873a8087 0x3be181804280cf)) (q (w 0x1340eb84e300cd 0x22c45ae40678086 0x19842158a2b008e 0x138c24c84d30ee6) (w 0x12b4077804d03ae 0x2943a840478086 0x340460e8db708de 0x22ac087815d03ae)))) (q (q (q (w 0x177414482a8814b 0x96c05285ea84b7 0x11c276856f03ae 0x12d426985dd06ba) (w 0x13401884e3095a 0xc603380ef0086 0xa0c51a80bb04d9 0x38dc10d84c304e6)) (q (w 0x1c4c50988c50642 0x6bc42887fb1062 0x57402081d7183a 0x11bc16e82d905a2) (w 0x2134141404385c2 0x3dc3b880bb119a 0x130c1398a350582 0x23141908e370436))) (q (q (w 0x14cc2ae40479426 0xc6449f847903be 0x179c3308cf9173e 0x197c01887bf009b) (w 0x11c026871080cf 0x1040eb803100ce 0xb7416c82d102ba 0x10c32f82e108de)) (q (w 0x92c00d84d8808f 0x231c2a28321078a 0x198467c84e909d6 0x134c3d1878f13e6) (w 0x5740eb803111de 0xc645358aa68037 0x20bc2f38661118a 0x10c00d8067008e))))) (q (q (q (q (w 0xc416882e108de 0x5740eb831f0082 0x16d42f983588037 0x43c0eb801b0087) (w 0x43c2f98db68037 0x38044a8893e808f 0x28c42f3804d9c3e 0x17b447b87d30fb6)) (q (w 0x1f646db80678bee 0x23bc00d8aab008e 0x6e0eb810f0062 0x1ba2026ca070099) (w 0x1b4c2f3804d0bee 0x23242f685fb0de2 0x1e4c3a8810f11de 0x43c018801b0ea2))) (q (q (w 0x2963c1810e8037 0x24941c78e590e71 0x89c116840312ca 0x6144d540ef8446) (w 0x3be0778319033e 0x38046b185070991 0x249426441858bba 0xc642f38223045a)) (q (w 0xc431f80ef030a 0x29400d81d7021e 0x63443040ef814e 0x43c6ff890b0bda) (w 0x61645381d71b6e 0x114c12181c90221 0x270c2f38223030a 0x75c018863f0632)))) (q (q (q (w 0x61607780a5114e 0x10ac6b18a0b0221 0x75c0c285dd0ee6 0x29440088a70036) (w 0x52c3e2401b81de 0x143c5cf84c8830b 0x3bc45388010036 0x3a0a00dc0a503ae)) (q (w 0x61437f40a59836 0x132077c5bd014a 0x2bc47c890d0bce 0x365c46441858aee) (w 0xc4477801b030a 0x365c26985a88037 0x2be417d41af821e 0x134c0bf830d0622))) (q (q (w 0x86c6808bea8437 0x9f408784210066 0x86c27f8b4c8437 0xc44778185035e) (w 0x1c6c39a810f0e4e 0x12aa0d7c0330e32 0x108401888ef030a 0x2ba210dc10f0e4e)) (q (w 0x2edc67281e10832 0xc3418884fd05f6 0x23bc10d847502fe 0x1cd439080330062) (w 0x1c6c68681af1906 0x134c087801b0e4e 0x365c08784d30b52 0x6be393871b1a1a))))))) (q (q (q (q (q (q (w 0x195c7128ad5064d 0x814397810f09d6 0x1984063421b9b2e 0x8143978d970436) (w 0x2f3435383b8818f 0x18c45f78dcf0b0a 0x1cc4186871b0066 0x23bc0c2803c840b)) (q (w 0xe5410285d50062 0x1c8c0d780c70e62 0x6c01884d30e4e 0xa846bf8e20807b) (w 0x133471440c79c46 0x22c08783510092 0x380c4b188b4835f 0x8dc0d78c7d114e))) (q (q (w 0x114c045824b1162 0xa8445b8e20835f 0x22c45888a71b6e 0x1b2455986c0840b) (w 0x216c3a3421b8d8a 0x1adc10d85af0f42 0x6bc574845b040a 0x78c19284530116)) (q (w 0x98c13581db03c2 0x6be019810f0496 0x13341ea80490761 0x36da102c0831916) (w 0xa1210dc7391c52 0x72a102c21b040a 0x18fc2838c7b037e 0x306c6b784568397)))) (q (q (q (w 0x86c10283550302 0x114a116c03309ae 0xbb40f481f516a6 0x229c6db82a11c42) (w 0x3394680822d0396 0x18ac46780a7035e 0x17542ed88b10622 0x134c31f84d70ba2)) (q (w 0xf4020810f11de 0x6c186803316ce 0x1a6406341af8062 0x114c33185fb1b6e) (w 0x43c28388a70d4e 0x1982063c0331b9e 0x96e01888ef118e 0x340422b83550435))) (q (q (w 0x43c6e0845b10e2 0x30c225822c850b 0x116420e85cd052e 0x37045b3821b06aa) (w 0xd5472340c38066 0x3c44348bb70437 0x96c14280c31a02 0x43c063850f0b16)) (q (w 0xcc6e78b67007a 0x2fbc46786310b0a 0x6c18688ef035e 0x1e52061c0a70062) (w 0x31e019896d1102 0x116c1aa8a910f71 0x11c1508c5908b2 0xeac3d887bf0842))))) (q (q (q (q (w 0x340408780c30d3e 0x6c67280a70066 0x25b410d879c808f 0xc9c0c084eb1522) (w 0x31c0198041021e 0x33946808041021e 0x2a4473640c78066 0x219c193818109d6)) (q (w 0x134c4318db70c86 0x25b436941af8756 0x29c02381af018e 0x10400d803319ca) (w 0x43c061869f007a 0x1242bc8c0a808f 0x39a2063c2051c42 0x238473641af98b2))) (q (q (w 0x116c22b81af069e 0x135c0fa80c70c32 0x3404087869f09a6 0x2e9a063c0a70066) (w 0x31c3de8d1918aa 0x134c31f8db7046e 0x1a7c1d580410066 0x31e053808b021e)) (q (w 0xa843dc847d1521 0x1e242108db714b6 0x1a7c1d587b10f7e 0x29541f584fc835f) (w 0x1504286834f08ea 0x23bc31f8def15f2 0x1e72102c17f0062 0x9e414087990312)))) (q (q (q (w 0x32a41e7421b92da 0x160c1c7821b1782 0x8e4102850b1a76 0x7ac0f982eb1aa2) (w 0x134c31f82ed03d2 0x31c0d7869f0756 0x22c12581db03c6 0x9ac053826308a6)) (q (w 0xf402080c3008e 0x816087801b0066 0x4643c784750f3d 0x22dc10280e501e2) (w 0x22c063817f035e 0x7840f18453014e 0x92c131826b03b6 0x43c01888ef008e))) (q (q (w 0x30c01e801b0066 0x2f8c1af8688807b 0x12245e7898b19d6 0xbec00780130012) (w 0xc440318ca51942 0x23bc269863f061a 0x6c019810f0062 0x232200dc03d0186)) (q (w 0x199c6db403d8066 0x43c34f83ab0036 0x61401e8718808f 0x30e01888ef1b2e) (w 0x2aac23784070ea1 0x31e00d83130186 0x22ac09281c30de9 0x143a0d7c8b11bfe)))))) (q (q (q (q (q (w 0xd743b385530ace 0x6bc2ea865f19f2 0x30c18a8317119e 0xc4c0eb80c71b6e) (w 0xc447780470036 0x31e18b801a8187 0x6be0eb85fb0a75 0xc44f9858b04b5)) (q (w 0x1bb44de86e883c3 0x75c08783fb12d6 0x86e0eb83fa840b 0x8b63eb8a470fa5) (w 0x8b212dcd971125 0x8b60eb84691a5e 0x8b43768a9f0dd1 0x17446e784ff04b6))) (q (q (w 0x29c4c781d7040a 0x2d9c0d781e10436 0x6c1898315055e 0x81608780c30bf6) (w 0x72c6e7898d0b75 0x7844c782050a0e 0x2d9c06388cf035e 0x23bc26983150626)) (q (w 0x17ec157801b0062 0x31e08780c3102a 0x43c06185fb0e91 0x30e00d8313018e) (w 0x31e0eb83b71b6d 0x17dc2f3804d0f71 0x29a43c480c70d3e 0x75c087803111de)))) (q (q (q (w 0x191a026c3b70186 0x1343e0890b120e 0x1c6c36a87a702a2 0x13600d83130186) (w 0x1502061c3130035 0x143c0f181db004e 0xf143b380b10172 0x164c1a08347077e)) (q (w 0x5cc269863f0c56 0x13401d801b062e 0x1eac6dc85ce804f 0xcdc19a87e70e42) (w 0x2c402c83c6818f 0x29460d807704ce 0x229c0138ab5018e 0x6c0b9803111de))) (q (q (w 0x20ca013c04d0076 0x29846db873910f6 0x114c63d809f09fe 0x2c4455805904ca) (w 0x29c0e583c70172 0x18fc2c58077082a 0x5cc087803109a6 0xec06181d70036)) (q (w 0x30941ea4077809a 0x2e6555846f0e72 0x4400a8d6b018d 0x21c45cd40c78016) (w 0xec0138077014a 0x1340b9803111de 0x9e063801b062e 0x75c3de8e170885))))) (q (q (q (q (w 0x31e0eb888a80ef 0x1f2a0d7c5910f4d 0x159403341cb8b22 0x43c0d781cb018e) (w 0x75c03b845103ae 0x365c0c28db680ef 0x75c01888ef00ee 0x23bc46780270186)) (q (w 0x9e00d83170062 0x1de3c581550d5d 0x6a013c027008d 0x1984023401b862a) (w 0x13400d802708fa 0x23bc38b89c68037 0xeac30e402785c6 0x1984013861903ae))) (q (q (w 0x11e018801b0606 0x159c026ca790a1d 0x17545cf835d19f2 0x30e00d803111de) (w 0x4f4063c1c300dd 0xbfc0eb86050d2a 0x11cc06183ab0036 0xc0c01382ff008e)) (q (w 0xe32023c01b0062 0x105c01f80b109d6 0x11c48b8748807f 0xce2058c01b05fe) (w 0x75c3f187fb14ce 0x1df42a48dfc8187 0x297c6db418585ea 0x6be0eb87c900ce)))) (q (q (q (w 0x22ac70b814b0c95 0x72e4868e0f1162 0x216c596845d08ad 0x1fcc424875d05b6) (w 0xc844c88865103a 0xb040dd806b063e 0xa4416180e5195e 0x7861d4834109a6)) (q (w 0x230c11f80c105ed 0x25640de8c0f0322 0x26446cc845302fa 0xc842128c1d04ba) (w 0x2c4023863f063e 0x77417f81d70612 0x6c181802703b6 0x72c0f080c18062))) (q (q (w 0x9c17f81d7067a 0x2c418480310606 0x10920edc01b008e 0x8160eb831f1322) (w 0x90c02a8265074d 0x1a440db82090b86 0x6dc0c28db6836f 0x18fc0ed820508a6)) (q (w 0xcf40e581e109a6 0x9c17f81d70c62 0x2c418480310606 0xeea0dbc01b008e) (w 0x2b3c28381df051a 0x1c320edc3410bbe 0x23240f0cbc90296 0x16f401d814503b6)))))))) (q (q (q (q (q (q (q (w 0x38ac38941db82ba 0x52c0dc421b8e1e 0x116c26981db0436 0x5142de8c1b09fa) (w 0x11c47781cb036e 0xc0c01383090162 0xcf41a3801b05fe 0x6de01886310ba2)) (q (w 0x2f9c738848f08b1 0xb0c657806b01ca 0x1c743e482911a4a 0x123c1f6406b8f96) (w 0x1dac3e141b987a6 0x162422941db869e 0x6e410dc07d178a 0x36dc035878b03b6))) (q (q (w 0x1c743e58067035e 0x23bc26981b70f92 0xc0c01380b1008e 0x6c17f81d70062) (w 0x35e20dbc341014e 0x8b63e587d514be 0x6166db81e10309 0x143c08688b1045a)) (q (w 0x162c315876709fe 0x11c1a381b70b0a 0xc0c01383090162 0x6c17f81d70062) (w 0x5f46ac410d814e 0x2b840ee811b028a 0x10ac5a3843d01ee 0x15cc53580cb13ce)))) (q (q (q (w 0x28a469282c31a82 0x30468741b78522 0x81422982090642 0x164c0db835d0c7e) (w 0xbfc0eb862b021a 0xc240188303004e 0x30600d80470162 0x230c08c87710b99)) (q (w 0x8244ac81bd0486 0x6de01d835d0c7e 0x776399814b0e1d 0x92c12981b708a5) (w 0x3a0c1f581dd0b62 0x5140ae85bd10e2 0x18ac2c9835d0182 0xc2405888ef0b0a))) (q (q (w 0x75c0188303004e 0x306086801b05fe 0x16f407787210149 0x225406140ef82ba) (w 0x72c0eb8184836f 0xbfc060863f036e 0x11c058801b0612 0x114c6588204830b)) (q (w 0x26d20e5cb47126e 0x2b840ef8321007e 0xb0c261807b013e 0x200c0eb84d31a4a) (w 0x134c0e5836d03ae 0x16241d38054807f 0xfc0528d590412 0x61407d85070b86))))) (q (q (q (q (w 0x2ad407781b7069a 0x134c31f80c10c62 0xc24058804711de 0x75c0188303004e) (w 0xfe086801b05fe 0xd3c3e185551105 0x29474a86d680ab 0x6bc02a8ba50d66)) (q (w 0x19c3e284d3069a 0x1c7401888ef0f92 0x1e2a02ac01b05fe 0x75c6db806b0372) (w 0x86c3e5871d0f92 0xd0c40081db09a6 0x19c3ed87d700aa 0x29c086803f0f92))) (q (q (w 0x134c18182ff004e 0x11c00d803111de 0x389411740278162 0x188c46440318e6e) (w 0x6c1838026807f 0x1f2c01f87d4804f 0x11e0da892c807f 0x15639b84690d99)) (q (w 0xb8437c80330df9 0x1bc087406785ae 0x1b2a035c69f122e 0xa2c1fa406780ce) (w 0x141c066407b9bea 0x150c137812c813f 0x266404f869d039a 0x22ac45885070b2a)))) (q (q (q (w 0x30343cf409f922e 0x29e2308454814b 0x16545f240b18fb6 0x33601384d48183) (w 0x24da077c63b0dad 0x104c25e40fb9186 0x19844638dc4821b 0x1c62096c5d51142)) (q (w 0x30dc1a6407780ee 0x166c51c41859676 0x1f3423189fa835f 0x2a2436b87d709a6) (w 0x190401985f70fa6 0x166c54486d7029e 0xcc35985f70fa6 0x26242b58452836f))) (q (q (w 0xf240e883e90f4e 0x24c2cd854309fe 0xd9c0e680c10faa 0x36ac4c441b98066) (w 0x6e4269823308a6 0x30438e81b70126 0x1f4c2cd81cd06ce 0x1f2431c89210bee)) (q (w 0x3ba0dbc0330e8a 0x91c6e480511082 0x1f2c22981c71292 0x134c119871d0f9a) (w 0x1f143e881d70c7e 0x1d22077c0930066 0x72e0db81b98066 0x76e03782df0581)))))) (q (q (q (q (q (w 0x36da0eec03302d5 0x74423841e18b4a 0x1f240db80ef0792 0x3be0e580330e8a) (w 0x8ca0e5c1d703c1 0x9c20f0c03309a6 0x2aac01e42058066 0x7441ac421b8066)) (q (w 0x75c1e4845303c2 0x8b601981b70436 0x1d1411680991d21 0x86e01981b70436) (w 0x6dc10d8033007d 0x7445ac8d06807f 0x167c28441b78792 0x8b6019816c8437))) (q (q (w 0x6dc1e481d10371 0x8be17a83aa836f 0x347c683423f807a 0x96e003850f047e) (w 0x96e12d81cd00dd 0x13244b08cb10a19 0x96c117803303ae 0x30448b81b884b7)) (q (w 0x1bc12d81cd06ce 0x374c65a425d839a 0x257c0378cb10a16 0x1cbc26586e884cf) (w 0x9be414881910b2 0x99c65888ab0371 0x6de0db825b04ba 0x1cda0dcc63b0e6d)))) (q (q (q (w 0x21f212dc6f102a2 0x94c2d989d710aa 0x20ea12ec51503ae 0x97612e873302b2) (w 0x6dc5f8895f0011 0x167c04c81c7000a 0x78c67c8a5684cf 0x71c12381b704ce)) (q (w 0x76a133c59f0132 0x1c13382c10512 0x11241a641db838e 0x2b8c08b8cc10c2a) (w 0x2c05083b512be 0x940ed804f01ea 0x7c01681c1039a 0xa9c0ba401f9a9a))) (q (q (w 0x70400f82c31546 0x6dc07a8d4d039a 0xedc01e401f83b6 0x185201ec1b7004b) (w 0xe942e18347027e 0xfac4b482a5146a 0x15440608545189e 0x7341b381af12c2)) (q (w 0x14003803f04a6 0x28626b81db08a6 0x12642a28ccb0c61 0x36b46f385d519f2) (w 0x75c12980a10d3e 0x14003803f0066 0x43c0ed84530d3e 0x221c41d40a1836e))))) (q (q (q (q (w 0xfa208bc46d0e66 0xe94284841b0126 0x1400f8483068e 0x6bc2a883670b36) (w 0x75c6378d58827f 0xcc3aa8145007e 0x355c3078007000a 0x4fc463859b0dee)) (q (w 0x14641b381cd0182 0x25a4011800b035e 0x1464005813f0dee 0xd9c0e680c1035e) (w 0x2a246b08908827f 0x166c005813f09a6 0x6dc0d785190aa2 0xd9c0e680c1000a))) (q (q (w 0xb042e18614827f 0x4fe09f8961039a 0x4fc4b08abb0a19 0x114c4cf811682eb) (w 0x5d40ed801f02d6 0x151401981d707d6 0x14003803f035e 0x43c34f8a16822f)) (q (w 0x1c01f83b7027e 0x33ea0bac1b7000a 0x20b439986ed0842 0x7c0ba846d10c6) (w 0x6dc087813f0d3e 0x11146b1818282eb 0x231c44284f51626 0x134c58c8d57069a)))) (q (q (q (w 0x4fc286811702ea 0x6bc4b085510a32 0x45e019800b06ce 0x309c2e286a117f9) (w 0x45c0038d63154a 0x45c4bd8910827f 0x5d6003842b0baa 0x45c23c8aa11221)) (q (w 0x2c003842b0baa 0x13d425a8182839b 0x5d404981cd09f6 0x134c019800b11ce) (w 0x2f5c2ea8a53027e 0x45c6838024827f 0x260a012c1b7027e 0x7c6f5413f8046))) (q (q (w 0x13840128117021e 0x45c446803303ae 0x6dc0874175836e 0x5d601e81750bee) (w 0x17dc3dc80a10e5d 0x45c01e8607021e 0x2860ba81b70126 0x20dc40985f70079)) (q (w 0xf608b80250142 0x9401e801f03b9 0x961138b00803f 0xbc06f83630901) (w 0x240e0810715e6 0x5941cf88a5004a 0x5141168093006e 0x9607a801f0066))))))) (q (q (q (q (q (q (w 0x13a017c005150d 0x11bc1708751113a 0x51446e8024807b 0x7c24240a18016) (w 0x151c0d7873881bf 0x2cc2dc41078a8a 0x116c55d80df0142 0xf52050c3eb045e)) (q (w 0x77206fc46f020e 0x11840594025804a 0x94087846f0b72 0x28b4226402587d6) (w 0x94269841311b6 0xcc0eb80a1007e 0x8bc0058007000a 0x28b44cf8452804b))) (q (q (w 0xcc55583d503ae 0x8ba050c22f01be 0xb416340b39576 0x101464d809307ce) (w 0x4fc05080b30b72 0x8bc01283d50b2e 0x16e457d810e804b 0x37c01284d3007a)) (q (w 0xcc0eb846f1556 0x23c2012c1b70c72 0x145c28e83ab1452 0x32c4fe4025804a) (w 0xf600685be805b 0x20fc37881b91061 0x1b8a049c6391042 0xb8403386e11176)))) (q (q (q (w 0xf840498a150a36 0xc240b581d70baa 0x24dc079845303c2 0xcc6a0803d13fa) (w 0x74414883f509a6 0x19ea016c02d0792 0x38409489fd1a72 0xfd44a7802d032e)) (q (w 0xf240e88291122a 0xeaa016c3ab004a 0xb40128d6b1536 0x5ac66f8750807b) (w 0x2aac23784d3009e 0x19e2298033005a 0x94c03389851621 0x15ec229858507aa))) (q (q (w 0xcc55581d707ca 0x8bc1d08597005a 0x161405c4093807a 0x165c50180570afe) (w 0x16e464484530742 0xcc23780250c8a 0xeac0498507007a 0xf5202bc02d045e)) (q (w 0x114c027875119be 0x3a049c46f09a6 0x9142bf8229159a 0x24c04b8ced0416) (w 0x15c26985b91ab6 0x2aac47885970742 0xcc01e83ab045e 0x2744122403d805a))))) (q (q (q (q (w 0x15e2cb80970416 0x35ac07989070ea1 0xf4012858500ae 0x16e46ad809308de) (w 0xb41178aab09a6 0xb8408940578066 0x18e46b580f30ea2 0x16e423080331556)) (q (w 0x1e02050c46f021e 0x9402b80a10742 0x356c0498597007a 0x8bc55584d30b72) (w 0x1ce41ea8033005a 0xe840504057805a 0x356c01e8025159e 0xf5401984d30b72))) (q (q (w 0xb41d5822f00ae 0x6ec2088d948127 0x24c2c688cf00ce 0x15c283854b07aa) (w 0x165c1d5802d11e2 0x19e42d64057845e 0x1b440e184110d6e 0x2aac0eb85070a96)) (q (w 0x165c1d588f10066 0x8bc1ea858d0b0a 0x32242b44067805a 0x19c39c86450b72) (w 0x11bc012858507aa 0x15c01680331556 0x191455d85b880cf 0x15c016846f004a)))) (q (q (q (w 0x2d9464a4057845e 0x141c56783a11ad6 0x165c033889500ae 0xb401283ab045e) (w 0x25c3ad4025807a 0x390c3e8402d800a 0x59400a82b2807b 0xcc2de815d007a)) (q (w 0x19e0a5869a80af 0x1e1c030409381de 0x23c513839d00e2 0x1c6005895c80c3) (w 0x1c4049801112b9 0x16f40ae816500ae 0x1d1202bc033007a 0x9c159406780ce))) (q (q (w 0x24e0cf89c080e3 0x28627c8d8d09ed 0x2ce15785fb0279 0x35ea05cc207128d) (w 0x1dfc1e840df8512 0x27ea070c07d047a 0x6d41ac40ef88b6 0x13dc50688c6820f)) (q (w 0x41e7258106822f 0x60436388d50e69 0x162c31788c709ee 0x21640d987f7109e) (w 0x4a601987a3146e 0x1b1c39a82551a65 0x133c40f41758302 0x29c413583eb0d8e)))))) (q (q (q (q (q (w 0x165c4068175064e 0x1fdc427812918f6 0x28dc42c81b30a16 0x1e8c3c282ff0036) (w 0xc4418680630066 0xc4c72d87108037 0x6c42f81f50756 0x219c3c287bf105e)) (q (w 0x20f417f88630c86 0x6d4445401b9c96 0xbfc3df801b105e 0x18e53788788037) (w 0x6e1d5801b008d 0x4a601480230d21 0x2820bacdf50bc9 0x22e20c1c4d302fe))) (q (q (w 0x11a0d7c19d03be 0x97c62440478756 0x9c51641b984c6 0x73601386408383) (w 0x76e17183b705d9 0x77601381071079 0x164c5f6819d10d9 0x82e0ee864083c3)) (q (w 0x71e0e381c90c89 0x3456581c901f9 0x75c697422d921e 0x6d4472423d8636) (w 0x6c2ce820a848b 0x9140dc87d88417 0x20ba0dccdf50036 0x219a025c7350096)))) (q (q (q (w 0x218c0f086430456 0x20342cf88e70816 0x60436381750096 0x20f400d87f7109e) (w 0x217c157820b020e 0x6e419381b907d6 0x12e6fa81b51192 0x7743fb884f15e1)) (q (w 0x6e60258107107a 0x7860838e7b1079 0xe3c1a9835b143d 0x1ab44b9813303b6) (w 0xea43df859f105e 0x231c40f866d1cda 0x1c440ba864310ce 0x1d840c081790e6a))) (q (q (w 0x6c3fb884f109a 0x37d4157820b10b2 0x6e422d886310be 0x20f402581e109f2) (w 0x6d446481dd020e 0x5fc61e404b9bea 0x20bc345881e8267 0x19aa0dac20b10b2)) (q (w 0xd3c03e881f0032 0xe4c2cf83df10e6 0x1254406838f0732 0x3a40908493138a) (w 0x1d840c087350d8e 0x20f40ee801b109a 0xdbc1058859020e 0x219c32188628033))))) (q (q (q (q (w 0x7743fb884f14e2 0xafa090c107107a 0x116c1bd881f0436 0x6c00c849909ea) (w 0x1c4442f8df50416 0x1bbc39a80e902f2 0x41c41e83410266 0x20bc42787f703ba)) (q (w 0x203200cc1d70242 0x641f5840f036a 0x20f442f804b02ea 0x77400d8a2d020e) (w 0x1e8c01980468033 0xfdc34040198032 0x9b4046865d0d66 0x1c2c3e38b6918ca))) (q (q (w 0x16743e887c5051e 0x8243eb81c90d22 0x38200dccd70066 0x92c1fb8baf0a8a) (w 0x1c74075864c808f 0x1f1a025c0330f92 0x1f5c35980471912 0x8045f8824304c2)) (q (w 0x2a4414e8bdb001a 0x11a43e687db0ce6 0x75c025845b08c6 0x1f2466b859d0392) (w 0x2b72023c0330036 0x6c66b81c9050e 0x40a025c0330eda 0x12c14e81950346)))) (q (q (q (w 0x16740e487c514ae 0x11c36b889d19ae 0x6e019876d0036 0x1445ed82291249) (w 0x1adc144867903c6 0x335c0e480330fa2 0x6e019876d0036 0xcc4908033094a)) (q (w 0x1d141498cd6808f 0x1db40238099012e 0x88c2f1404b8066 0x90c565874505e6) (w 0x1db42ce81c90fa2 0x14601980470036 0x1acc3eb81d71979 0x3861a78e96811b))) (q (q (w 0x1db4125808d128a 0x1acc02587c70fae 0xbcc10a408d8066 0x2b2c02887450346) (w 0x6c2ce808d0486 0x1db40e48047074e 0x185a025c0330096 0x5b417387db01de)) (q (w 0x1acc0eb87cd080a 0x1f1c3e48c890066 0x251466b85c301c2 0x1f5c138841103c6) (w 0x251c11086b3008e 0x16740e4804b048e 0x2622025c0330eda 0x72a028c07d15c2))))))))) (q (q (q (q (q (q (q (q (w 0x16740238051040e 0x12c03e89470392 0x17b4019801b0eda 0x190200dc0330f92) (w 0x1f6c10284110ca6 0x251c11080470036 0x724025807d048e 0x6e019876d0b3a)) (q (w 0x98413286bd17b5 0x6c02380330eda 0x6e019876d0cf2 0x1f54023c18d0f95) (w 0x1462f480188097 0x13da03ec1b312e9 0x48c4b6408d896a 0x3be5a0888a81c3))) (q (q (w 0x36da060c0c10031 0x2a1400c41039812 0x1bc432186ec820f 0xcdc199861a8243) (w 0x1e8432487968267 0x20b433e86ba82eb 0x192441141958e4e 0x2d5426e41b5905a)) (q (w 0x19245b941b993f6 0x76e22981cb9c06 0x6b451f81d90471 0x9d44a0882a83b3) (w 0x1fbc42281f303d6 0x776319845303ea 0xb544048a4f0dd5 0x6b40ec8a3f0116)))) (q (q (q (w 0x7d442387f103ba 0x76617181db08a6 0x104c0c08a711c41 0x22c04088090d86) (w 0x76e01388470fe2 0x340c0d881d90279 0x75c019845305c6 0x776324885c83b3)) (q (w 0x1cc40ed81d90471 0x1eec118818111da 0x75c0ee883905fe 0x1dd44008c1a83c3) (w 0x1e7c13e8ad30032 0x1eec3f788450066 0x78453881d705fe 0x9c3f88e21108e))) (q (q (w 0xaea100c1dd1072 0x76c074820103b2 0xcc3cf82310c6a 0x77441c82ff0f76) (w 0x766375873103ae 0x1c427b88d31551 0x9c0f081d908fa 0x211c0ee88391c42)) (q (w 0x76611881d70fe2 0x76e0ec81f50541 0x24ac00c83cd0279 0x237c27787b10706) (w 0x7763db87ab0932 0x1ac40428ad70f61 0x1eb41f581dd022e 0x1edc0ed857d14e2))))) (q (q (q (q (w 0x7d40eb80330f56 0x75c17f802703b2 0x9fc13b897c83b7 0xae415b81ad0362) (w 0xbfc0e541dd8c6a 0x1e920edc1d703b6 0x75c01987a10c86 0xff401a868483c3)) (q (w 0x4c409a80690866 0x25f4069811d017a 0x18d44d482cd0332 0x6c40d681ed0316) (w 0xd604080e90472 0x198422d8c03118d 0xd415881dd0032 0x1c6c07480810472))) (q (q (w 0x1b5437d86b116fe 0xa840bf81790302 0x1edc3d481cb1c06 0x19b468187b50f56) (w 0x7d40c581d70066 0x76c0a281d903ee 0x1a6521813c806b 0x2f67128e650541)) (q (w 0x860f3802106d1 0x18d411d82bb1409 0x34e11881d70066 0x47667c8a650d41) (w 0x18cc08e82e90541 0xa8c14c8273006a 0xcc17f810501a2 0x3444ab876903ae)))) (q (q (q (w 0xbfc18881050532 0x4c615181d70066 0x328209ac9d51cc5 0x1754350850f0d32) (w 0xc44082829901a2 0x75c019892f05fe 0x366c00c418b8546 0x6c63198d9a835b)) (q (w 0x620e5c4cd0279 0x18d45c241d98b9e 0x1264640898a83b7 0x1e844d286ae83bb) (w 0x79e01a81d70066 0x7b63de86490f65 0x7de38786490e0d 0x107427f85b703b1))) (q (q (w 0x248c6b48cf88403 0x9f4103c019040b 0x1924684420b85d2 0x82c0f6421b9696) (w 0xd4019863302ea 0x75c105c2ff0262 0x92c01088e08453 0x11e411d82370356)) (q (w 0x4c401a8a91040a 0x6b2010c229124e 0x2f3c4e784891246 0xd401986330042) (w 0xc3418882ff0262 0x1f468a402183ae 0x1f65e7848919d6 0x8dc6d082551c81)))))) (q (q (q (q (q (w 0xd40eb80330476 0x184c31689290457 0x75c11880210b42 0x60411540218452) (w 0xcc03e81e3064e 0x75c186831105fe 0x19a203ec0210452 0x4c004800f1426)) (q (w 0x1f42a98bcf08ca 0xd431980210a32 0xc34188831305fe 0x48c711402183ae) (w 0x2f2114c2ed00fb 0x18cc17f83130042 0xa82010c03503ae 0x1d0c01a86330452))) (q (q (w 0x2f633681d70626 0x15f2114c7210af9 0x2eac11480810d6a 0x84192826b0453) (w 0x8ae05e81d70342 0x204397889b0e31 0x9160eb803304aa 0x1ac4074827d01a5)) (q (w 0x1aa46d086a50d5e 0x81417f8019048a 0x23d40c08bab0b36 0xcc115832719ca) (w 0x84098803503ae 0x6c400c4021817a 0x2f3c2448ca11246 0x75c019830d05fe)))) (q (q (q (w 0x8405e8131006a 0x2f410581d70622 0x366c0f6402183ae 0x20dc324885681a7) (w 0x81609181b48363 0x82e01380210c81 0x6045388913022d 0x28140f34117804e)) (q (w 0x1c6411881d70066 0x1e6c3c78175022e 0x210a0f3c1d70066 0x1afc12a889b147a) (w 0xd411880331096 0x8ae0f381d70042 0x248c2ea8e391c3d 0x6410580d2848b))) (q (q (w 0xd4319822b048a 0xbfc18683110262 0x6b2069c1e703ae 0x7b410d81a1048a) (w 0xc4409880350c66 0x79c0eb82ff061a 0x226c2d381da835b 0x1fc43f681db8366)) (q (w 0x210a105c0350fea 0x45c423884b03b6 0x79c0eb80350416 0x45a01ac1ad01a6) (w 0x143401a8a3d0972 0x8c40eb80330b6a 0x860d680d30042 0x8400c89150489))))) (q (q (q (q (w 0x4c40eb8311061a 0x6840d283648043 0x8405e4035834e 0x2f629b81d68043) (w 0x6cc09e86351771 0x165400c87ed04fa 0x1eac0828b0b0b9e 0xcd419b80210462)) (q (w 0x1e3c19980150022 0x75c17f81d70066 0x18d44fa40d38db6 0x13bc330413181da) (w 0x145c2b6863114e2 0x9c54285d5039a 0x25342658c82835b 0x7a46808229032a))) (q (q (w 0x116c463813d0a02 0x6451b80330c6a 0x75c08b8021035a 0x9c53883eb0afa) (w 0x33bc290419581a6 0x6544e989df001e 0x8451b81ad0a16 0x34c08b802713b2)) (q (w 0x13da0cac1d70462 0x6542c588c70c5e 0x27a406980270042 0x2dac5e7419583ae) (w 0x23bc413870905fe 0xd140d081a50f36 0x6b400c8195034e 0x840eb80330c66)))) (q (q (q (w 0x133c36e419581a6 0x15f437483eb0d4a 0x9c51b8a71022e 0x34c0ca86e7027a) (w 0x34e01081d70066 0x1b5408f806305d5 0x1bb4040825505fe 0x1b9435286cb0d9a)) (q (w 0xcc31986d30db2 0x34c0eb81790302 0x65651b802080c7 0x75c0198b7f1a31) (w 0x69e2788dbe834b 0x201c360854f0e5d 0x16041c7813110ae 0x4c601085b50a16))) (q (q (w 0x9f409881e90269 0x69431989f30032 0x75c0198d01027a 0x9bc73087de8263) (w 0x2a1430a845b118e 0x4c42c583f90c56 0x5e4019813d1a02 0x257c01085970cda)) (q (w 0x6040318195034e 0x25b2098c0d303ae 0x4c4320413598c6 0x39e08f80e68263) (w 0x1e520cac27905d5 0x1e643c6818901ce 0x1e2443c81f303d6 0x281435782550472))))))) (q (q (q (q (q (q (w 0x75c01987190462 0x640ca8b390032 0x19b43c4811f06f2 0x1e3c3d086f90e32) (w 0xcc31981310f36 0x75c0bc81810042 0x18e013806301a6 0x34e3fd86430fe9)) (q (w 0x84073c027146d 0x62603180bc8263 0x9d4301807f0471 0x1fe4428824b04d6) (w 0x18d415c82d7064e 0x7840d981d503ae 0xaec17681eb03e6 0x38a40d986350c66))) (q (q (w 0xa8403e81e10262 0x199c3a181d705fe 0x389203ec0630312 0x18c0f0807d01d2) (w 0x9544c3886480fb 0x180c7128cf701d2 0x38a40d9807d0302 0x18c0eb863503c2)) (q (w 0x18e03181210262 0x180c04280330395 0x75c5278e130092 0x34c031803500e2) (w 0x9c51b8e2909ae 0x24cc08a40358042 0xe140228007003a 0x13dc27d89430156)))) (q (q (q (w 0x5fc193802719c6 0x75c031803508fa 0xd64668018803b 0x5d2024c11f12d9) (w 0x7dc091803312da 0x75c17f81ed0626 0x6c2031c01d036a 0x30cc5428cf91396)) (q (w 0x5d431a80630032 0x740eb80330042 0x24ba00ec01d125e 0x8600e84530382) (w 0x640f48c331121 0x7dc102896d05da 0x28b4013817503da 0xc4c01986330042))) (q (q (w 0x114c2cc81d705fe 0x38400c4021803a 0x2f3c10d81ad1316 0x1e405e84650912) (w 0xcc0108263064a 0xc4c188801d08a6 0x860eb82ff061a 0x114c13181cd0435)) (q (w 0x75c1868311003a 0x262c4e6813c80c7 0x1a8c46f86310ba2 0x2b5453880191982) (w 0x9c031859d12be 0xc9403c80bd0436 0x74229803304c6 0x840eb830d0622))))) (q (q (q (q (w 0xc4c0ee846480c7 0x167c678802119d6 0xc44186801d08a6 0x274120407983ae) (w 0x32940078009022e 0x167c03c88ef19de 0x6a4031801d08a6 0x7340eb830d0622)) (q (w 0xc4c09a801880c7 0x344082407983ae 0x68403c811d048a 0xc34188803300c6) (w 0x18e01081d705fe 0x38a47128a5b1c25 0x18c019813d1912 0x114c20e802717fe))) (q (q (w 0x64203cc1d7003a 0x84412189af1a16 0xc4400e84530b3e 0x1f601081d705fe) (w 0x47c17582730b9d 0xc4c31987431c4a 0x840138bff0a1e 0x74229806300f2)) (q (w 0x124712407983ae 0x18c03c80190e86 0x24bc024c1d70626 0x9144b6801880c7) (w 0x62c188821b0342 0x8418680630092 0x1240fb820503ae 0x5d2024c1d70626)))) (q (q (q (w 0x75a031c1d70066 0x24d4296407991b2 0x2940ca81ab0caa 0x1f400c82430176) (w 0x9cc3c882450b3e 0x2d4c3ce82eb16e2 0x284c0f481f903de 0x1abc38c811f00f2)) (q (w 0x9c3d081e1022e 0x1be40ea826300c6 0x1e6c3c7879f0912 0x12439e878d0f32) (w 0x114c01986350c66 0xc341898311003a 0x1eb2024c02103ae 0x1ef43dc8b711912))) (q (q (w 0xc9c38d81810d62 0x2f3c00e845304c6 0x1240f6830d0622 0x3612031c1d705fe) (w 0x2f3c13180210b3a 0xbfc18683110092 0x18c00e845303ae 0x760eb8033027a)) (q (w 0x62010c5cb0031 0x7408840499446 0x1e600e8db680c7 0x946db407d8bee) (w 0x7431e407f803a 0xfd44618df4810b 0x1c2052c00d000e 0x5742de803d0f8a)))))) (q (q (q (q (q (w 0x1bfc03840bd82ca 0x57401e80bd0296 0x1c2068c1650b7a 0x16f40ae803d0e42) (w 0x1f6a01ec0d102ca 0x1f3422d84610cc2 0x1f3454587c9004e 0x7437e871d004e)) (q (w 0x171c08e8a7281a3 0x34e1fa83b7150a 0x335c33c82890ae1 0x3a662e804e81c3) (w 0x1faa082c69f00f1 0x44631f826504c2 0x29a2081c01d0205 0x742d94115803a))) (q (q (w 0x1aa40a886a4822f 0x59c0aa86cc823f 0x74268411f823e 0x22ac28389168243) (w 0x4c600e84c88247 0x1f7a09ac01d06e9 0x620a5c7210116 0xa2c00c41678512)) (q (w 0x6062ec801882eb 0x620c4c5dd0031 0x173400c418b8b92 0x6862838018832b) (w 0x14320d2c8c30031 0x170c00c41a78b6a 0x6c62e38018835b 0xc720dac01d0645)))) (q (q (q (w 0x7427041c1803a 0x75600e84dc8397 0x182a0ebc5d50031 0x7430641db803a) (w 0x78600e860883bb 0x10b20f3c4290031 0x742d841eb8b6a 0x7ce00e85aa83db)) (q (w 0x620fbc01d09bd 0x175c00c41f98522 0x82e1498018840b 0x62108c01d063d) (w 0x16d448e421b91fe 0x8ae50480188453 0x62054c0a90031 0x74443424593e6))) (q (q (w 0x97e553801884ab 0x62130c8010031 0x7449c42638b0e 0x9ae3b3801884cf) (w 0x62137cafd0031 0x745944271966a 0x9de00e8c2c84eb 0x6213cc9230031)) (q (w 0x2b8400c427d9962 0xa062e9801884ff 0x62142c01d12d5 0x33e400c42879a82) (w 0xa2e57f80188513 0x62146cadb0031 0x2a5400c428f8cc2 0xa4e6bd80188523))))) (q (q (q (q (w 0x222a14bcc330031 0x1cac00c4299803a 0xa8661c8018853b 0x22ea154c01d1bcd) (w 0x7459842b1803a 0xafe2da89168567 0x341a166c01d0c75 0x16d468942d58b6a)) (q (w 0xb7e45e801885b7 0x3872171c01d0b45 0x7466842e78b6a 0xbb6508801885d3) (w 0x62179cc670031 0x7407f42f593fa 0xbde2da8d9281ff 0x6217dcb670031))) (q (q (w 0x32bc00c431195aa 0xc7e00e89b2863b 0x62190c9e70031 0x2e7c00c4323919e) (w 0xce63508018864b 0x6219ec35d0031 0x741e543418d6e 0x4162da8104868b)) (q (w 0x620e8c1d10031 0x16d41d5435198f2 0xd561e1801886a7 0x37d21adc01d0c9d) (w 0x74328435d8b6a 0xd8e204801886bf 0x1aa1b2c01d1725 0x1f3c00c406b8b6a)))) (q (q (q (w 0xdb62f3801886d3 0x621b7ce1f0031 0x7406d43758976 0x10e00e804281b7) (w 0x21d21bcc5270031 0x349400c437b8b6a 0x4b609680188707 0x6206fc0df0031)) (q (w 0x746d94185830a 0x3ee07d8018870b 0x621c5c01d0845 0x16d41ac438d929e) (w 0x740284359803a 0x740dc40518b6a 0x47608e8018803b 0x620dccacd0031))) (q (q (w 0x34c00c40d181a2 0x66070801881a7 0x11ba070cd990d65 0x226a1c8c83305a6) (w 0x1a3c0cc854d043a 0x45c1d983770d0a 0x21443fc87650716 0x109444481f704a6)) (q (w 0x226448083ff085e 0xb2c16783eb0826 0x103416988531346 0x13da0ccc2af0636) (w 0x96403c41f7804e 0x9662ce8c44843b 0x1c4a165cdbb1045 0xd12167c83f07c6)))))))) (q (q (q (q (q (q (w 0x17c403c431b893e 0xe2e24c81d486ef 0x8663d9821903a9 0x1aba1c9c4b11639) (w 0x41409e439780e2 0x1c621cfc3530733 0x1e5a0a3c6f9028e 0x1e6c0a68149072e)) (q (w 0x1e2a1cbc7190f1e 0x1c46ce83a38626 0x1be21d3c78f0f36 0x1b4a1cbc3a7072e) (w 0xe8a0a3c397028e 0x1b4c0a3871902a2 0xc4c03b4147872e 0x52438c4077828e))) (q (q (w 0x51c35780770df2 0x51e013874a80ef 0x35ca055c0ab0235 0x2e440fb439782ee) (w 0xe9e14c87948747 0x12d40fb43a98f12 0xeae2e881e083ef 0x1c6a1d8cd6b00f1)) (q (w 0x1ec43d984870562 0x116c0e543b38df6 0x7fe0ff80c8876b 0x5b21dcc855106d) (w 0xb243f443bb8f5e 0x5a1dfc00b0022 0x2f320abc75302ae 0x365c03c43c389b6)))) (q (q (q (w 0xf1e2fa8358878b 0x7620afc15f0e51 0xab46ee80e3018a 0x2a3c3c840c58892) (w 0x8cc00d40e380ee 0x145c133826a855b 0x214c413834b0a3a 0xb243a9426792be)) (q (w 0xd2e0b6808f0593 0x23921e5c0af00f1 0x2bc019871d004a 0x255400f8054879b) (w 0x7ac0e843cf8cd2 0x243422a43d18792 0x130c07b83cf003e 0x32c392841d01ca))) (q (q (w 0x1cdc48680a6879f 0x185439483d38e4a 0x134c59f842b0876 0xf7e065841d01ca) (w 0x7ac1e9c28f07a5 0x32c20e80e5167e 0x45c39943e38e52 0x114c04d83eb021a)) (q (w 0x3a646a9410d8066 0xfb6643894700be 0x36c02281450235 0x1ccc35487370386) (w 0x104c7288541087a 0x15141f5840f11ce 0x116c1a7810d0136 0x1c7419a845508b2))))) (q (q (q (q (w 0xfb407a859b0066 0xf7c1e683cf12aa 0x39420e80cb0e4a 0x2ec2022c3e304ce) (w 0x33146b18369040a 0x1140b4890d07c6 0xcd41ef83cf01ea 0xa92022c2670196)) (q (w 0x1ac204dc08f1132 0x1e9a06dc6bb0922 0x4c2086c7cb0922 0x32c01280f7003e) (w 0x65c5b2829286d3 0xcd40f5836901ea 0x72c48143698196 0xa9426983eb07c2))) (q (q (w 0xd1c06083a507d2 0x3d421581eb00fe 0x150c0cb801f0046 0x1dc406583690b36) (w 0x134c59f839686d3 0xcd40b5815d023e 0x5a1cbc2670196 0x3d403387531526)) (q (w 0xda40ac8155072e 0xcc0658335007e 0x1f3200bc267008a 0x18541f580ff04ba) (w 0x114c1f482a50b36 0x1b40a1805b00ba 0x514002834b02da 0x50a01fc033007a)))) (q (q (q (w 0xfa02dc05300ba 0x3a01fc14509ee 0x50c4d6866f15d6 0x5b46e482a500da) (w 0x18fc269804f0696 0x10ec01e805b007e 0x2cfc21c842b087a 0x99c0028033028a)) (q (w 0x33bc28780de807f 0x3240ff836b045a 0x25c31f8dc90156 0x99c26984c3009e) (w 0x10ac21e8b3f12ce 0x5c26980cb03d6 0xaf4287829280bb 0x2b2c1b5867900cf))) (q (q (w 0xa9402e8967015a 0x18fc06581eb0856 0x134c261804f012e 0x19c124405d802e) (w 0x1741d0805f128e 0x18fc269804f012e 0x32c0f580170986 0x18dc30b813080bb)) (q (w 0x9438a8947135e 0x10ac21d8343167e 0x16402f80cb00ba 0x30043d84059802e) (w 0x10602084971056 0x5bc06d82b30219 0x164229804100b6 0xcc20e838f0742)))))) (w 0x10e402284c3004a 0x1741e8842b087a 0x20c0cb002e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,7785458353092229783690),(12,8523220017002620796958),(13,127005874454574),(14,5756032731472638705696),(15,136903090692231),(16,134155586650226),(18,13893034107),(19,1843423),(22,8486434621845811880075),(23,8634008573885799587975),(24,136347629576222),(25,1581239),(26,136903291977842),(30,12886179873),(31,522473265795330429110451265569),(32,7785458355842015748247),(33,942167),(34,950373333110808606),(35,7084031644652928360479),(36,124259109585010),(37,8633940952812857188383),(38,1121524965713928379),(39,123160269013145),(40,15704465523),(42,1116976276444995614),(43,8191286714465689804831),(46,8228198230208577724567),(48,71939277558301698640978059),(49,16644489338),(50,12550733936),(52,819685922198405151),(53,100616454987891),(55,136901748514982),(56,1026944423118971025),(57,136903694106736),(59,12214255649),(60,999542),(61,128655411290235),(62,8188125271),(63,13893034102),(66,136355146301558),(70,1013431976445870237),(72,435807790716356108556700885127),(73,105565264421008),(77,564564738620434863205414740107),(79,1117021910607003767),(80,564568668182832002702614200473),(81,102816619552880),(82,1053948977983152251),(83,4464643543925894299670),(84,8744815146813600186414),(87,15436013598),(88,614076292278758616943919890454),(89,974903),(92,8523238035801190285451),(94,105563585773601),(96,1058472919313989746),(97,136355146916032),(98,1103506163989913714),(99,1121523313359118505),(102,1827022),(104,1004408280489803840),(105,136904902140018),(106,1008892088638775327),(107,842259452384034928),(110,704545),(112,9150449851753615007760),(113,1008919578443186230),(115,15772475617),(116,1008928922346332303),(119,160631057639592869753881312644885066784785),(124,12215058583),(125,581890458266250536891381235826),(127,9150621010532305518689),(128,9150449853955188408377),(129,15436529786),(130,8188223575),(131,16711958642),(132,71939757254711857418461353),(133,1040455772025577647),(135,1523798),(136,68916999776635988869259406),(137,299617156988141716291329654816),(138,8187994167),(139,62129386946608),(142,1121524964169949298),(143,83572547919905),(144,67078128787487),(145,136355214286967),(148,1058448728514551943),(150,9187505490932123844722),(152,16644882554),(153,129205704024239),(154,8188223543),(155,9150625516330956480680),(156,15704481843),(157,128655075237994),(158,1491030),(159,8781650092566124880007),(160,1013430876330262673),(163,8412728728487013326993),(165,113262784274447),(171,67705232996282978609143839),(173,614088988508968560990064435226),(174,105563586494497),(175,1008892088638775326),(176,75263934238194521875161121),(177,123155772473377),(178,123158188490785),(179,100617462112370),(180,7986896926),(181,123158188458017),(182,123158188392481),(186,102816485367922),(189,106114617385105),(192,136905640812658),(193,68917073743772762752163993),(194,71032915325061543570718834),(196,16443154546),(197,134155586912370),(198,481935191867514911),(200,873790146729820294),(201,873792345753075846),(202,134154512908402),(203,124804368777350),(204,614081433497228584924020662319),(205,873791246241448070),(208,129208120270962),(210,7158178972145177116786),(211,15705333875),(212,107214464712872),(214,134705409581170),(215,71939720392737911536476329),(216,124808731189362),(218,35737886392352),(219,113812004331655),(220,100617461874802),(222,1004398935513636999),(224,4362534960),(227,8191178623677325320289),(229,53332220182560),(230,1949921),(231,819750800968704134),(232,999901933895303246),(233,1035927981128999046),(234,53332488683552),(235,16712114290),(236,124258908258418),(237,545000433883217976),(238,545000433077911608),(240,545000433883349048),(243,117112149532786),(245,14161166451),(246,62129655382064),(248,136352327745566),(249,62129655578704),(251,123709554950301),(252,102816619585650),(253,12952928284),(255,932341891634405515),(256,97863179329587),(258,136905641074802),(259,1121527714559705202),(261,100617327632498),(262,8781708649256550097035),(263,837765199746654346),(264,4362534944),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(268,8264979100320383057952),(269,1121515066015146098),(270,126456052007027),(271,20106865611006487074551378498111995970),(274,8781708649256550039720),(276,1116998268691046464),(277,1017928977057505394),(279,15704973435),(281,8265145753304180457519),(282,1040455770481967273),(286,35737819144217),(287,15704973430),(290,136905037152370),(298,436897547735531551),(299,1117021363334725696),(300,9150625516330419536014),(301,1116976278525190177),(302,614087780985182537662673051681),(303,1121511768218574962),(304,128657961689202),(305,8670915580528077717550),(307,229),(308,1013431975439179921),(309,134155586928754),(310,873798942822842502),(311,136903694655602),(312,124259378307186),(314,35737684934681),(315,66528171745359),(316,136904365719666),(318,102816619225202),(319,102816619479154),(320,124256962101362),(321,282280554095039643588122443794),(322,544999332425170969),(323,1098993770350174322),(324,16712007794),(325,1121511768487010418),(326,124257364779122),(327,16711876722),(328,1121520564311597170),(330,564568667629312569306548215953),(331,136904970133618),(332,7919591483),(333,6862891410292029530143),(334,1058472919582457970),(336,9187537021625127215218),(338,936862535504150670),(340,29319845736439718850330655),(342,8523404690978776735808),(344,436899197539835933),(345,35737282273297),(346,127557845319710),(351,16643973235),(356,8265006116423945207841),(357,1117015858930720855),(358,4353868500592926908441),(359,74961665660079549385949243),(362,15436013683),(365,85769893863452),(367,1058472919582482546),(369,2454453846526764071806047716130848),(371,136354877857907),(372,508963937799495697),(374,1099007517198532722),(375,8781708621217057087630),(376,70730388533078430749868174),(377,136904634065010),(378,102816619348082),(379,1040433780786274419),(380,35667111960142563678347289),(381,107214867447922),(392,136904634146930),(397,4464548965035184226333),(398,1040434330542088306),(399,7718264919),(400,842273747041992818),(401,1026919682631073906),(402,136904365998194),(407,194621209395299),(412,136904365981810),(414,16376160370),(416,1058473471284396146),(418,544988887400505376),(420,134156191015117),(421,67707483715237151939543073),(424,134155587002482),(425,1007731),(426,56524034345510701504708722),(427,37178933529134280510529561),(428,966771),(429,648575526247989278),(430,15704481907),(431,1035951069799039078),(433,1076463127560872050),(434,35737282281489),(438,136903963025522),(439,9187505468389987778674),(442,136901345370226),(443,8188223591),(444,68916778523806139594113138),(445,107214866964595),(446,1071983720075436198),(447,292764765259038750),(448,1008925627570028688),(449,842273747377660018),(450,8188125239),(452,4464643538427195088921),(453,121502545149984),(454,124257364795506),(456,837769594503962681),(457,136354274681037),(460,12214812787),(461,107212048482320),(463,1491059),(465,564568668182813988304104718493),(466,128656552321162),(467,100063477456950),(468,102266796163126),(469,1103448437078949944),(472,837749804301860982),(473,1008908581582348346),(474,119303521828896),(475,16711630971),(476,1035951072483262497),(477,123157450194977),(479,1008913531800797217),(481,7121253956603625078814),(482,12483215390),(483,942135),(485,15436038174),(488,8191304742060420423826),(489,7969506903531863654422),(490,12483256432),(491,4353724365611158724633),(496,136354475475033),(498,1058470171138973835),(503,544988886527975456),(504,554004880936001568),(506,15704932475),(511,1117015865776078881),(520,8781690634856765464745),(524,117112015798416),(530,1116998272918880313),(531,12470512451469814947858),(533,14228807826),(536,128657893843040),(538,113262180917326),(540,14832787602),(543,1008902535140999201),(547,1008927827130122392),(551,4390725957743834423310),(553,1425454),(554,531473140380483606),(555,531473140380385302),(556,531472590289027094),(563,16617297288917148088337256800034455577),(566,123155503775833),(567,12483256440),(582,37178048031371698632917006),(584,4501415426636164587551),(587,549489187821797402),(595,106113073422369),(596,247616118703174372530829410332),(599,616563056637867653262143127709),(603,1026942224498704541),(606,105562780344367),(607,122609439457433),(608,436896997308817433),(609,10201784459),(610,549504032235331615),(611,74961887327292795073855544),(621,106114617516192),(641,194621209362531),(642,9150621011631750184990),(647,15705358563),(653,1116976274834137118),(661,66527500755034),(666,9150269643440580198430),(670,1121523315976364201),(684,4464503914743111925791),(687,136355079848104),(689,71032804635587153480974530),(695,16711876789),(696,810745251450986526),(698,130305752514731),(708,1058448728514699406),(711,8781708637711677890730),(713,130307833036972),(732,123157785567328),(734,105563586428961),(752,1035930181091385402),(767,105562780344350),(768,614076294640013903875803447326),(771,15436013680),(776,9150512907648506642489),(781,1058470170803527855),(802,8486502173637977514081),(803,67078330433601),(805,8523269560994420498464),(812,1117019164311502912),(813,8633913991687494156302),(818,4543735174600477716932271952494728),(820,80273610948638),(824,3285347),(827,292759817121161233),(828,127005875372207),(829,8228180197664971964550),(833,113257214238735),(835,3285357),(836,1035908187906162790),(843,80273610948720),(844,136905574113449),(871,684627416971264024),(898,12550602785),(901,589322027769149009063056818322),(906,67103057766501668680491147),(918,123709890822174),(924,126456320450662),(927,819735405792378934),(928,8633913976300372017275),(930,864771402066083904),(931,396364600662482975),(933,68917073752787108832157841),(934,98967590600790),(935,80273610948698),(936,102264782938136),(937,1008886590141939808),(939,74962034446311996887785504),(940,62871558931738411075223692),(943,9150593969136419160096),(945,544983389170819097),(948,1026919683100868776),(955,12953018398),(956,616563056637872149712663191697),(957,1121527714358689959),(958,128655075270710),(963,8781650092566125043851),(993,1035941176878358592),(1013,71939498793112199188775054),(1031,644071375254183978),(1049,102266796204086),(1050,98416760414267),(1069,1035941171509780551),(1077,589329282504743856253971128342),(1079,85772108431393),(1080,8412728726838417309849),(1083,15503966415),(1085,3800470679781707800623),(1086,9150621011627119288416),(1087,783720353071489158),(1095,9187491972433707212945),(1099,71939572589095693348847784),(1100,8412670175645416308881),(1103,1116992773347090489),(1105,85769423954013),(1106,6678442016945168629896),(1107,15704998011),(1108,1035933477075992623),(1109,16644882551),(1110,36574175444396339576037408),(1111,136351656632407),(1112,16644489335),(1113,136354878374007),(1114,9150639005139001606187),(1116,71939720181063231424790694),(1120,36574175444396339576045600),(1123,9187505493132019597506),(1124,12885901430),(1125,355820107844632593),(1128,80273610948694),(1131,74961887246228001244315696),(1134,8412728721340187803801),(1137,14899863727),(1138,8188248129),(1139,8412728724089973891266),(1140,8191286724913870004363),(1147,105565331054656),(1148,12214788126),(1149,106114617442449),(1150,1117015865104736310),(1152,9150593972441799458873),(1153,136354475204704),(1154,616562149832799962598647005329),(1157,136351925067834),(1158,16643973150),(1164,8781708627814328426662),(1165,1062978718233223343),(1171,15503990991),(1179,1058448728716075162),(1181,126457260597382),(1188,932341341542989959),(1189,130857387450534),(1197,62569069307998209798430854),(1200,1040455772629557383),(1202,130857655943341),(1203,123159598211216),(1207,927847082864812096),(1208,1035927975893524519),(1212,134156123865292),(1215,837722862441324602),(1219,4464643520832861315094),(1220,71939720181062681064751242),(1224,62126769430560),(1225,1071978770997993614),(1226,16643997726),(1230,544971292731113504),(1233,1116999922856960055),(1238,130853629173902),(1240,16376365165),(1243,481939042305957930),(1244,8671005664617535496397),(1245,67078330261591),(1247,1026942225639629000),(1250,3948017612972643049501),(1251,8412557569709464420508),(1257,1121515067424448672),(1261,508960090381475872),(1263,1013431976446238880),(1269,4362469408),(1272,15839469781),(1280,67624327643168),(1283,1121523313292009641),(1287,160629894382547443879428759297013798060046),(1289,549471592951046173),(1291,67078129066049),(1292,136905573965977),(1298,4353868498392762802201),(1301,14161469587),(1302,15772401839),(1305,508966138500882511),(1307,15772475614),(1311,391843957598109727),(1312,8228121655819296432294),(1313,391843957598208031),(1315,544997684231733304),(1316,15772401871),(1319,8412728721340188074137),(1320,9003074082841747325122),(1327,128655746359360),(1329,436899747295928352),(1331,15705071739),(1333,14564352151),(1334,15705055355),(1337,15235244200),(1338,58827831918639),(1341,544988887132012576),(1344,414381199000559647),(1345,136903694917843),(1350,289712427268365160154757873716),(1358,1013431975707648145),(1365,105565599522880),(1372,8633580679687484071950),(1373,15772426447),(1377,901257224969807697868629819435),(1379,977334450822586399),(1381,1071953480082833547),(1393,9187505488733100589209),(1403,8412728729037172129949),(1412,68917073752772812697968785),(1413,71939757254709658328088714),(1418,123160135016604),(1422,136354476007629),(1425,508960090113040416),(1435,1008911882129981473),(1439,14564352146),(1442,15704481904),(1447,67078128934977),(1455,4464643520832861364249),(1460,127005875363990),(1462,71939609680754869359984774),(1463,100061598179351),(1467,8265069139326038040614),(1469,1121530463070519464),(1471,837748699420827695),(1479,8486511180284925698087),(1492,79170139185167),(1493,113259361722383),(1498,396364601467789343),(1503,12214788186),(1506,927847080649941007),(1508,15704481822),(1510,98967590600734),(1514,136354475147353),(1517,864790096045736000),(1518,7084031653450363699214),(1528,71937949244090909535092874),(1529,1071985919098577069),(1535,15503966383),(1539,136349106495504),(1540,15436529783),(1548,788210208870621214),(1550,1116998272919207993),(1551,1004399485672153223),(1553,1117015865373171770),(1554,4464621031976145002543),(1557,436884901741330463),(1560,1116991675178483831),(1569,129208119345182),(1573,927841585306673206),(1577,549471593487917085),(1579,123159866613912),(1581,508942495779250208),(1592,15772401710),(1593,9150657044280012767398),(1604,15101190319),(1613,102264246067216),(1618,1026919682631073959),(1625,8412557571358731862166),(1629,8781582520977380917383),(1632,16711819465),(1633,7674777890850203615367),(1641,79168125919262),(1643,127005875388591),(1646,7919394838),(1651,810742502202212376),(1661,4353827965996921774105),(1663,128655343706227),(1664,12215058455),(1672,123155504037921),(1675,128656685883470),(1678,9150620988537844391975),(1686,136354877857822),(1688,106114214764689),(1689,355810761995763743),(1694,113256207884318),(1704,64877025058838),(1709,864793391291703329),(1712,589330188498078278923557355655),(1713,136905574064281),(1717,837749804301860987),(1718,123158187950113),(1736,11275575382),(1739,12483256350),(1744,8486322008206566809616),(1745,950361788171845811),(1750,15436013658),(1751,616563056637872157411526312093),(1752,878307482668359705),(1761,553978491985723417),(1762,1121530462668038296),(1764,8781474434036165386382),(1765,8265010634319237193824),(1769,1058470172212813997),(1775,85769423413275),(1780,128655343706142),(1783,130857454854339),(1788,113256207958097),(1790,136355146326136),(1791,16643973210),(1793,1053944574902657067),(1794,927843781712404495),(1803,16643973232),(1815,126451824091248),(1821,1022419930287661190),(1824,1035927977369919527),(1826,128653062004760),(1834,896281202939060246),(1842,702628616038858783),(1848,355825057190502431),(1850,4169401058206027358240),(1851,66496823744058005491163275),(1852,15503966254),(1866,4464643538427194892313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576111 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18541f584130ebd 0x1ac202cc08f054a 0x114c3d380590566 0x19dc023405991d2) (w 0x1f52023c45303ea 0x23a422980470566 0x1b0c0c686ba808f 0x23a42298033008e)) (q (w 0x166c30a8130808f 0x16202dc08f07d2 0x9402d8033008e 0xa7403e88a8808f) (w 0x11c2cb83e910fe 0x14012803300b6 0x1044748453021e 0x7ac21d805d07a2))) (q (q (w 0x130c01f8b3f0856 0x5e0658045002e 0x19da01fc2670135 0x301c3ed829d116a) (w 0x10608785ed1156 0x13a023c16f1ced 0x51c0e880598172 0x16202dc267021e)) (q (w 0x1661e481d1124e 0xc5c318809f0b25 0x20c448582cf008e 0x107419a8615028e) (w 0x99c21d843d068e 0x1760ad890a808f 0x17e209817d09f9 0x11642f68059008d)))) (q (q (q (w 0x16c20e834f167e 0x10ac1a1893b011e 0xf2419a843903d6 0xcd40a288dc808f) (w 0x17b403c405b84ce 0xcc036c7db00cf 0x11643258e16812f 0xf44087805b012e)) (q (w 0x107419a84d31ac6 0x16e215843b004a 0x242c020838f0921 0x1e1c22980791bfe) (w 0x10601280330e2a 0x72412c81b119ad 0x259c020804f07ba 0x1062cd8343083a))) (q (q (w 0xf240e883dd00b1 0x16430a804080b3 0x10ec49d804700b6 0x2cfc21581eb0686) (w 0x3dc1a7804501ca 0x10600b80cb0056 0xac020833504d9 0x25e200bc0cb002e)) (q (w 0x259a020c3470b2e 0x11615283e909a6 0x11e528858503d9 0x99c19a87330bfe) (w 0x215c0d98a3e80b3 0x4a430a80a9084a 0x3043d083d514a2 0x11c133802b0052))))) (q (q (q (q (w 0x114a023c267027a 0x11c12584bd1976 0x4fc1f581830052 0x16403c826709a6) (w 0x60c269813f07d6 0xe9401480c11812 0x140208045068e 0x3f40158023066a)) (q (w 0x7ac21583430876 0x3e40658b3f0872 0x18c2023c267002e 0x13c4a481290aea) (w 0xe94023841b027e 0x1407c8041008a 0x3f4011802b0052 0xd1c1a18439002e))) (q (q (w 0x116065842b0876 0x1ca2023c50f0519 0x30aa02cc0e507a6 0x2f5447e82530332) (w 0x4f4058813d08aa 0x39409482ff08a6 0x308c22a405b9812 0x1074072862700b6)) (q (w 0x3e4022805f027a 0xac01480c11812 0x7ac147801701fa 0x1e40658b3f0872) (w 0xa40608c0900b2 0x142158347074a 0x4fc011802b07d2 0x3f407c804500be)))) (q (q (q (w 0x10e40f5841d002e 0x208a02cc0cb167e 0x7ca02dc831014e 0x16441d887d1362) (w 0x10ec072828f00b6 0xe9401480c11812 0xfa4002842b068e 0x4fc1f580230056)) (q (w 0x7ac07c804500be 0x3f409e8b3f0872 0x16620e80170196 0x11e00280471ac1) (w 0x18c202dc2a30091 0x13c088805b0ae6 0x1504023826700be 0x2524088826f0abe))) (q (q (w 0x1640278c1f037a 0x10ec022805f0082 0x10e421581eb0686 0xa40158023167e) (w 0x5c06580fd01f2 0x55c334401784ce 0xa61c2872e8047 0xe7402987590699)) (q (w 0x99c44c808f007e 0xfe1c287b88057 0x32c5358a830855 0x116133834c8083) (w 0x239a023c26711b9 0x99c463405384ce 0x16e133887080b3 0x3a009c2670025)))))) (q (q (q (q (q (w 0x99c004400f84ce 0x17e1338ae28013 0x1da204bc267096d 0x99c527409b84ce) (w 0x29e13389be813f 0x1d2a054c267095d 0x99c6d740ab84ce 0x2c61338b08815b)) (q (w 0x271a05cc2671965 0x99c57b40c984ce 0x37e13387ea81b7 0x1c207cc2670645) (w 0x99c44c407184ce 0x436133856281fb 0xdba094c2671949 0x99c3bc413f84ce))) (q (q (w 0x55e1338294828f 0x4b20adc26706f1 0x99c0c2412d84ce 0x28613380a082fb) (w 0x4420c1c2670305 0x99c1d1411184ce 0x66614c8822830b 0x1c642fc82ff0789)) (q (w 0xf0a0d8c72f0066 0x7ae0b8830f0616 0x7b63f080f119b9 0x12420f9ce710e3d) (w 0x1c7c313832d0656 0x8b62a283aa83eb 0x7b2124c1c50181 0x31ca0f6c71f0166)))) (q (q (q (w 0xa345f982350252 0x6842ce8209052e 0x8d6138826a8413 0x9fa12cc45b051d) (w 0x1e341c6850f0a72 0x7cc3b7426783da 0x18fc0e882670b32 0x7b43c6832b0652)) (q (w 0x1352133c64103e7 0x99c0f983c9039a 0xd400b82c2839b 0x7b43c687dd03f2) (w 0x19c3f041cd839a 0x35420f9c1cd0ff2 0x7ca133c7e11156 0xe3413381a1045e))) (q (q (w 0x7340f6878d01ca 0x3960f6878d05ea 0x1f9407281f50f51 0x3e41ec8bf081cb) (w 0x42c148822507ca 0x7242cd81a10542 0x39408287e0839b 0x2db2072c0e506a6)) (q (w 0x299c099822b0b2a 0xcdc00583350662 0x124105819083db 0x28c3de4191867e) (w 0x6660cc87b283e7 0x70c34c81ad0581 0x6b65df8dad0a7a 0xedc13f831d05e5))))) (q (q (q (q (w 0xa220fac1ad00f2 0x154c1a0422583be 0x114c4b8852884cf 0x18fc48c426d9052) (w 0x41c27f826c8523 0xa442a2826703ea 0x34c112828903c6 0x34e0d68079076e)) (q (w 0x51419381e30511 0x1acc0a7871c835b 0x5aa08fc11f0dae 0x6b60d6814f804e) (w 0x7d63908db10db5 0x307c074834b0139 0x18fc0278acb048e 0x46c08c80bf004e))) (q (q (w 0x86c30c81e503c6 0x6b40a2819d13a6 0x2fe00a83be813b 0xec04a80b701fa) (w 0x51426a843f04ca 0x11f402784db009e 0x5140d6809d08ee 0x78c02681ae8077)) (q (w 0x75c144847704d6 0x136027863f051e 0xc640d88e650431 0xedc2b98631012e) (w 0x90c148832503d2 0x116c23b847f067a 0x18fc14781d705e6 0xa8401d819d033e)))) (q (q (q (w 0xa84188804f009a 0x136013804f009a 0xd204ac5ff06b5 0x8642418437106a) (w 0xbfc189845b0aae 0xec069828f0512 0x25e204bc04d004e 0xa3c0eb8c571b8a)) (q (w 0xc9204ec04d004e 0x370c3d040b784e2 0x7e406889910dda 0x25c01d83b70612) (w 0xbcc1218263006a 0x315c0be83110c7e 0x75c19e804d004e 0x27405b89f10ae6))) (q (q (w 0x4661a1828f086e 0x20ec30382cd0e65 0x8cc08789910dda 0x98c08c8103050e) (w 0x27c42b982f30486 0x34c31f8343086e 0xc4405b80970076 0x9c62b809d02fa)) (q (w 0xa3c0eb833d009a 0x120c1c382888077 0x9c026828f0076 0x127424d8a8c8077) (w 0xf6c084404d81ca 0x186c6e980f90b12 0x8204bc28d0c7e 0xfd40d08341045a))))))) (q (q (q (q (q (q (w 0xadc15c82730356 0x184462d40218bde 0x29c2c7409d9016 0x88c096850f070e) (w 0xdb41a88289051e 0x1e2053c63f03ae 0xedc03c40d38862 0x46618280f88213)) (q (w 0x113c0e5412d8602 0x77c037417d80f2 0x8f43eb41ad8c32 0x11ec06d41af85fe) (w 0x6c655c880a81b7 0x1e20e5ce2f00f1 0xa6441641e38c0e 0x6be0d7873283cb))) (q (q (w 0x6bc10cc2990f79 0x17ec40e41af905a 0x79406b87bc8437 0x12cc27c83c10286) (w 0x364003808d00b6 0x5410d81af0dda 0x28606d80a0811b 0x14c0f384410329)) (q (w 0x1e84105801509f2 0x540c284b5011a 0x35e1b1864080a7 0x3660a38e170531) (w 0x2b407383eb0361 0xa644168e170c0e 0x1ef406c86c50106 0x54029880b01ae)))) (q (q (q (w 0x2343d08733105a 0x236050818480a7 0xd942298cd703c5 0x5e43eb814507aa) (w 0x82c02981770d8a 0x7a446584528143 0x49c19080a303a2 0x1b140bc87d70142)) (q (w 0x1bb2050c05302ee 0x1e840bc87d7047a 0x1ccc02981730142 0x28611e87a080a7) (w 0x232029c02700a5 0x117c233408d82e6 0x2a0424883ad08aa 0x21242f9842101d6))) (q (q (w 0x1ef41a98733105a 0x135c40e80e50dda 0x28e1848053025e 0x202c23e827710c9) (w 0x28c0b9804709ee 0x20b400a84b5004e 0x10c40e404780a6 0x2174077880a80a7)) (q (w 0xd942298a2d1912 0x21243ae80d70f7a 0x1ccc023870f105a 0x842051c0530fae) (w 0x385c05180d9884a 0x13dc0a28053051e 0x13dc362817f0fae 0x9c00a881d0156))))) (q (q (q (q (w 0xfac0418a0e81b7 0x13e440580f10e8e 0xcc0bf81830f42 0x1b1441688490eba) (w 0x52406c40838156 0x20c051c0a30fae 0x9c05586c50292 0x116c23e881d1c2e)) (q (w 0x11c387801501b6 0xe4c02d40838e66 0x28c362405b88fa 0x1ccc387801500e2) (w 0xa3c023803d103a 0x54029808300b6 0x28c0398e168147 0x14c041801500b6))) (q (q (w 0x20b417f821880b7 0x16c01987a10bf6 0xf5202dc027103a 0x86c03c407385fe) (w 0x1ce01987a100e6 0x140c1ca8ac3136d 0x20e33f86710d0e 0x385c3d0820b0069)) (q (w 0x20c21380790bf6 0x125c25084a3083a 0x377c38780bb138a 0x2d1428f80470e66) (w 0x14c073885d072a 0x2072041c80b105a 0x2192051c73301d6 0x11a420e81a5006a)))) (q (q (q (w 0x1e422b845907aa 0x1c40e860710b6 0x20c051800d002a 0x3602d80530dda) (w 0x943d082d10421 0x1f5c376860700f2 0x11c02d886f00e6 0x2843eb400d801a)) (q (w 0xb641418c528107 0x284c10881ef05ba 0x20c15780d70f7a 0x34073885d168a) (w 0x21bc03987d7004e 0x212405d805b0dda 0x14c39980470e1e 0x3cc10582c2801b))) (q (q (w 0x9e42998288808f 0xdcc026405385e6 0xb841428a2503ba 0x75442488651c2e) (w 0xb1202dc159103a 0x16c01a80cb00a6 0x11c376846d04ea 0xcc10587d702b2)) (q (w 0x3441d8733105a 0x9cc20e803480a7 0x1ef41ea82eb176a 0x228c147830908b6) (w 0x16c12c81d480b7 0x1e202dc81d1076 0x1f5c38782fd07aa 0x20ec02d8159029a)))))) (q (q (q (q (q (w 0x1e8440e85fb001a 0x7ea02dc73300a6 0x20ec02d8bd50562 0x1ce399882d001a) (w 0x76c0ea829f0099 0x1d1c12a8a4306e2 0x10940ac804d8bf6 0x21943d088490fae)) (q (w 0x16c5ea80730107 0x20ec399882d103a 0xa006c053001a 0x39410f400381ca) (w 0x16e07284a880a7 0xab2039c0e505c5 0x3540af40a18066 0x2ee2cc82ee8147))) (q (q (w 0x1c2a065c5ed0711 0x8a403c40d58b3e 0x36616a807881af 0x5942de815702b9) (w 0x28ac59f40db828a 0x8e2072c26f04be 0x362075c1170a46 0xbec0c940ef86a6)) (q (w 0x64c1bd813481e7 0x85c2ca8b0a824f 0x65c093878f0216 0x49e0c983330662) (w 0x42c10b82df041d 0xcc40cb812701e6 0x2342079c1930666 0x52c11d4127820a)))) (q (q (q (w 0x80c1ae81268287 0x3ca093c0f306aa 0x70c0d481498606 0x42c10985950a86) (w 0x49c0c981970662 0x73c2af853e8217 0x49e2ce8213033a 0x150c0fe81df0251)) (q (w 0x65c1988b6d1bde 0x524085819301e6 0x3cc2ca812681e7 0x64c198833b032e) (w 0xf1c19c40f38216 0x64c19a819701e6 0x268a079c10b0e7e 0x1a5c2a381e105fe))) (q (q (w 0x1fec2fc818b0ba2 0x1a241aa873f0672 0x64c0cb833501e6 0x49e2f883588217) (w 0x42e07986890216 0x1e40a4c5f7021d 0x1a242cc8741029b 0x8da0abc10b01e6)) (q (w 0xcc3a282530296 0x57e34b82fb0297 0xdec0a581350e7d 0x85c2cb869702be) (w 0x7a4085815708a6 0x2c2c10b410b8326 0x3cc09386888297 0x1cfc0d9814282af))))) (q (q (q (q (w 0xd540f483c908a6 0x64c199810b0296 0x3cc3448157032e 0x1d3c16686688287) (w 0x57e25f88d10d9e 0x1cfc0f4880f1325 0xccc085814b06aa 0x3cc3448157032e)) (q (w 0x64c0a187df08a6 0x134c0af875282e7 0x17e40a187df02e6 0x55c0a583550e7e) (w 0x1a240c98333032e 0x30a0a1c10b01e6 0x7f40d4803b05fe 0xa9c2fb83b10266))) (q (q (w 0x65c0ec818b11a2 0x64c0798689066a 0x49c08586410286 0x299a079c0f30d12) (w 0x3ca085cd6b0266 0x151415a40f3802a 0x2c8c08b88c108b6 0x31e0638a06822f)) (q (w 0x1c6a093c111048d 0x3c01141338536 0x2cc03c400f8012 0x50e45380788047) (w 0x114a0a5cd5b0b71 0x96c3ed41578482 0x5ce2c5824482bf 0x4ea017c1b7005d)))) (q (q (q (w 0xa643dd413b8066 0x4ee415813b05fe 0x5de36f831f0dc1 0x4120bcc3e103ae) (w 0x5e430a417f876e 0x43a0bcc45b07c2 0x118c2b7874d060e 0x6b422d83e102f2)) (q (w 0x5e4231813d021e 0x204a0bcc45b07c2 0x3720bcc1790086 0xa3c1f040438086) (w 0xd620bcc17908b6 0x36b403c4183857e 0x64e08a8788830b 0x1e20cbcbbf00f1))) (q (q (w 0x9cc100419d91f2 0x6a60d9887b0576 0x16a0bcc02702f1 0xac4381405b875e) (w 0x20440bc87250612 0x82c33d41ad821e 0x70c33c82c70582 0xc5c4b08c310822)) (q (w 0xc54455863f0246 0x335c10580f68247 0x48c02e802f16d2 0x49438988ab004a) (w 0x17b46ff890b0562 0x6b40c184d502f2 0xbe26a802500f2 0x37fc15883090e25)))))))) (q (q (q (q (q (q (q (w 0x7c401780790bda 0xcc0bc84d5004a 0x1074143402f835a 0xb843b182850ba2) (w 0x3de481819880bb 0x60c07b805d0e51 0xcc3e6883f1026 0x11bc03c402f805e)) (q (w 0x3de017806280bb 0x44e16681131059 0x227c02e80f71b2e 0x5e4017813d115e) (w 0x20c4166873680bb 0xbc09e88af0247 0xb5c0768020835b 0xd7c29581dc835f))) (q (q (w 0x5e43bb82cd035e 0x68443541af85ae 0x2aac0d788328363 0x60c02e81ad01ee) (w 0x176017813d115e 0x1c6207bc63f0361 0x14120d6c795059a 0x13041a780f70226)) (q (w 0x5e46808123035a 0x227c09e88af0306 0x22bc0424113805e 0x2145008646810b) (w 0xbc44f813d115e 0xbfc38e40858226 0xb3417f87ca8227 0xbc09e88af0226)))) (q (q (q (w 0x77202ec08500ba 0x3dc41b82b90a4a 0xb5c21880cb069e 0x4f43cb807901da) (w 0x60c0bc805d107e 0x176017813d115e 0x22bc03c877702d5 0x1740a9802f027a)) (q (w 0x32e5368a5e810b 0x1e42dc82ff02d5 0x4f4457805d010a 0xa62017c027005e) (w 0xc2436a405d8bda 0x1b2c36f86f100ba 0xbc0bc86e10562 0x9c01786cd0dc6))) (q (q (w 0x1761e480cc805f 0xac416d80c71b21 0x1743fe84d31026 0x4f416a802f02f2) (w 0xd642f988110be6 0xac4096870280bb 0x204401d80271026 0x174087802f02f2)) (q (w 0x3b6072802e810b 0x75c07bcdc506d9 0x3b407c802f0227 0x9c017805d0076) (w 0xc5407b80f88247 0x1e5c15886f903ae 0xec2fd879502f2 0x1740918027005e))))) (q (q (q (q (w 0x107467d40f7810a 0xbc0bc81090516 0x21607b808500ba 0x422091c49906d9) (w 0x21407c80f7060e 0x176017805d0076 0x21602e816906b1 0xa3c2a88c5702b5)) (q (w 0x3de01781a30512 0xbc0bc838b06d9 0x54e1ba802e825b 0x3e40a980ed0339) (w 0xec2698729025a 0x174066802f010a 0x372a042c14f00bb 0x28c688830f1a62))) (q (q (w 0x9c02e8085094e 0x3da042c17700bb 0x28e01780850076 0x339c01780850225) (w 0xbc042803b0146 0xc24084408580ba 0x21437485f7005e 0x1b840bc82b10d96)) (q (w 0x1b3402e86e30dbe 0x1e2017c02700ba 0xbc02781c900d6 0x4da02ec3530732) (w 0xf6c4d6406b85ee 0x174077408592ca 0x4c007405d804e 0x136c1dd8163061e)))) (q (q (q (w 0x59c160400f828a 0xaa2009c05d0392 0x1e2437c80a3893e 0x43c2fd8bbf0f2e) (w 0x20c40518712819b 0x43c2f689030f82 0x82c11080d481db 0xec66b867901f2)) (q (w 0x724009894b01da 0x13c02e863f019a 0x35626a8079005e 0x652076c3b30f81) (w 0x6e40b380170312 0x92c52040f780ba 0x1312089c1bb13d6 0x43c3d987b90bee))) (q (q (w 0x17437f80a6825b 0x1e40518dac826f 0x1f441b40a3826e 0x3e409680a3026f) (w 0x17407b81310076 0x11fc5bd40a3821e 0x1e207bc26f0302 0x35405180cd819a)) (q (w 0x28e02e80d109aa 0x28c01283910421 0x28e02e84d501a2 0x28418b81131861) (w 0x4c31f81c91296 0x28603f802f009e 0x2da407c895b05e1 0x7c01d81cd19ae)))))) (q (q (q (q (q (w 0x724009894b0142 0xbc027805d0c7e 0x308c03981f28143 0x1ecc3dc87b50f82) (w 0xa64017804f00ba 0x1cc41640d19156 0x208c41488310596 0x28408780d1104a)) (q (w 0x1ce02e84d50146 0xec07c87ab014d 0xaa2053c05d01ca 0x3e408780d18246) (w 0x1cc05380e50076 0x17426a80a30142 0x284012810f026e 0x940c284d50146))) (q (q (w 0x1ce26a80a30142 0x1f040808c230099 0x1743d987890f6a 0x43c4578299021e) (w 0x2864578298809b 0x16a026c0730099 0x29ec1a283710866 0x20c41658457176a)) (q (w 0x2094411879516de 0x4bc08788af009a 0x43a026c0730146 0x262202dc3b70326) (w 0x24c0b780e90056 0x184c29885331172 0x60414b8477046a 0x135431f81a304de)))) (q (q (q (w 0xae017804f00ba 0x1e5a049c05d01a1 0x24c0cb40a7822a 0x43c01580f9014e) (w 0x16c01d83b705f6 0x1740518073009a 0xec07b802e80b7 0x3024084409380ba)) (q (w 0x136039804d00b6 0x2d4287819101f9 0x43c03383fe80b7 0x3e2033c04d0296) (w 0x2fc01e802b062e 0x174033803b009a 0x7fc02d81d28057 0x91c04880750176))) (q (q (w 0xac049811101f2 0x2fc07480670076 0x1340a2803d02da 0x1354017804f0c7e) (w 0x365c4ca402b80ba 0x23e45a7404d8056 0x1ca438e801300b7 0xac017804f1b2e)) (q (w 0x16c11386788027 0xbc0278013179a 0xac6cb87290e3a 0xf2c02e804d0076) (w 0xc34009c02b1b2e 0x5c426d80f88057 0x23ec007404d861e 0x3e017804f028a))))) (q (q (q (q (w 0x954202817b0d75 0x13c05082cb105a 0x3b4007810f005e 0x22bc0cc80130066) (w 0x1340098033021e 0xbc027805d0056 0xc6c379402b8026 0x1ca439381eb0e6e)) (q (w 0x43c017804f0056 0x3e2015c013001e 0x13602e830b061e 0xedc00780330199) (w 0x174015803b009a 0xac1db819d0026 0x9fa007c0130066 0x18a009c05d0392))) (q (q (w 0x3c009820900f6 0xae017804f00ba 0x13600783070191 0x13c31f80e9024d) (w 0x4c031405b805e 0x19e017804f001e 0x2d146fe84610039 0x4f40df805b00ce)) (q (w 0x13c00780130412 0x17401e802b005e 0x46200ec02b009a 0x72015c30100ba) (w 0x2da00ec00f0612 0x17401d828f14e6 0x76007801d009b 0x5c09580b90059)))) (q (q (q (w 0xaac49b8195019e 0x68c14681750a1e 0x143a02dc05d033e 0x17431f838d010a) (w 0x18fc07c81fd112e 0xe0a033c05b00ba 0x18ac0ca407380ba 0x3ec0d2891b019e)) (q (w 0x162404c83db0336 0xb402e83370a1e 0x330a03ac06700e6 0x9c424083a50702) (w 0x62c062811b163a 0xe40c38665002e 0x13540cd8099037a 0x13c02e800f012e))) (q (q (w 0x29403c4017805e 0x1d404b80c3002e 0x16c0338073005a 0xbc027805d09aa) (w 0x5e00e88ab001e 0xbc027806709a9 0x17400b803b001e 0x38ec07d4017803a)) (q (w 0xcdc28785890132 0x3c1848016803b 0x8440268900802f 0x13c00780130f9a) (w 0x1fa406d8017005e 0x5c017804f09aa 0xae015800e8027 0x4e00783090025))))))) (q (q (q (q (q (q (w 0x1d401cc09701a5 0x1354007802f009e 0x4c41b85f700ba 0xe201dc0171026) (w 0xac039802d003a 0x4c41b85f70076 0xbc027805d09aa 0xbfc00b8813001e)) (q (w 0x454087400f801e 0x5e03e83b88027 0xe19780030d19 0x28b4007c027001d) (w 0x9e0078a48803b 0xae1ea8e1700f1 0xb6229800f17fd 0x43a017c7fb0c95))) (q (q (w 0x22c401780398bda 0xee0078a36805f 0xac0178079114e 0xbe00788768057) (w 0x1f6c555803900f1 0x39c0a1402b8056 0xac59b890b0073 0x1fec058815e809b)) (q (w 0x3742f68903180e 0x3c0aa8159007a 0xac026862700f2 0x35b46ff8038809b) (w 0x1b201cc02b009a 0xac06e80391556 0xe600e84528057 0x114a026c00f0c81)))) (q (q (q (w 0xd143d9404f80d6 0x144c519405b8f82 0x50408f405d8a22 0x19e0078145011a) (w 0x276c1f7846b00a5 0x14e02e83f31646 0x1e2202ec3f118e1 0xac098403f807e)) (q (w 0x229c02e83d480d7 0xac32c806b001e 0x1740a5806a80bb 0x1d603886d480e7) (w 0x1f9a03dc7ab0d62 0x1d44058807b0c4e 0x1cc035800f1936 0x1740a88155007a))) (q (q (w 0x174015865880bb 0x1760bf810e8057 0x25fc3d6406b8056 0x4fc176811c80e7) (w 0xa3c1b68315167e 0x43c15484991146 0x3609281d7001a 0x1c0403dc315027d)) (q (w 0xaa424c849f06da 0x1cc00683f3021e 0x360eb86991bf2 0xa3a03ec64b1075) (w 0xcf403e800d158e 0xedc009400d83ae 0x1e5a042cc4b00fb 0xa3a009c3b70026))))) (q (q (q (q (w 0x340098085076a 0x362006c02b00d6 0x340158013876e 0x94c075807880d7) (w 0x1cc01c87bd1c0a 0x1ce01583b70f72 0x116c03c8e750c0d 0x17c36e4085851e)) (q (w 0x17dc0b9828f059a 0x126404288070fbe 0xedc039810f0552 0x1ce035800d0056) (w 0x1cc042c50f020d 0x1ae035802b001a 0x1ce05d8dc901bd 0xac1db806b0309))) (q (q (w 0xedc0a6406b801a 0x3441b802b011b 0x1664039400d80d6 0x1e7c0c68e7880d7) (w 0x24e2f9810e80e7 0x1f603e80331161 0x1f403c8a3714d9 0xa5c039407d801e)) (q (w 0x3c01987890f2a 0xa6403e80331162 0xcc03e87950f12 0xaea039c033073e) (w 0x4a203ec23b05ca 0x81450c4097838a 0x286312813a8133 0xcc6048033074d)))) (q (q (q (w 0x8e050802300e6 0xa050c00f145a 0xcc0814003831e 0x3c408740a380e6) (w 0x21c13d8002814f 0x1f415d85290112 0xf5423789710a8e 0x158401980a70e72)) (q (w 0x1cc05084530046 0x28c31386210c72 0xe01980a31066 0x10d44b8808b00f9) (w 0x8e31386391066 0xfe0198073007d 0x1f601980a70f11 0x122c02d40878006))) (q (q (w 0x1ec40878c2308aa 0x28c2f08087076e 0x16e03980030066 0x1ecc02d83130265) (w 0x261c36a40038006 0x28b422981b3013e 0x1e242f087ab0006 0x1ee41db87c10066)) (q (w 0x3c039803f00fa 0x2d7c03a8b7e80b7 0x7422981b31a66 0xedc3e0805b0f5a) (w 0x1ee42f08789007e 0xc03980330f56 0xe55d8002803b 0x114a01fc03316dd)))))) (q (q (q (q (q (w 0x1cc0198a2d0046 0xc0078627007e 0x30240a1801d0146 0x114a001c0730066) (w 0xf1200ec00f11c6 0xce2011c0b30006 0xf9a01fc2791b46 0x3c4ef405b801e)) (q (w 0x1d60078a9c80e7 0x2aa03ec00f1371 0x3c0564087801e 0x27e00786448113) (w 0x9a2050c00f01fd 0x3c0e840a3801e 0x2ae0078904814f 0x15a056c00f028d))) (q (q (w 0x3c0304057801e 0x3e00781c680c3 0x114c6698bab0cb5 0x2d611885a08163) (w 0x114a05bc23116d9 0x24422940b99832 0x2ee2b884528123 0x114a00cc01908a5)) (q (w 0x42c229400f801e 0x1ae03584528187 0x3ca058c2310161 0x1c62062c00b0022) (w 0xe00180330046 0xa2011c1150fc5 0xac6cb80030056 0x7dc01e40298006)))) (q (q (q (w 0xef40b940c9828a 0x424014407d80fa 0x1d40ae40298166 0x32423e8059023e) (w 0x32423e81f480eb 0x2a4033407580ea 0xec0144067828a 0x115c1a780b68053)) (q (w 0xccc06285808153 0x19c05e40b3866e 0x4d205ec0030f8a 0xfa062c02919fe) (w 0xabc01fc2790546 0xac01840c9818a 0xa445340318006 0x14bc14440318062))) (q (q (w 0x32428780c5009a 0x1cca014c0290062 0x112018c71d1322 0x69c02740c586c2) (w 0x22cc41988c8809f 0x285a064c0030052 0xac399871d1a5a 0xbc06480250006)) (q (w 0x143c10e803e804b 0x9c0178025076e 0xc1bb87d2807f 0x92064c025076e) (w 0x264471740cd8212 0x76064801d019a 0x82c064cb3f051d 0x143c012833904f2))))) (q (q (q (q (w 0x7601f8027003a 0x72064c0c90671 0x184062401d805e 0x442cd80fd00b6) (w 0x17602e802480b7 0x75c130850f04d5 0x31608280dc80c3 0x1ea00bc01701b9)) (q (w 0x1ee0eb8699062e 0x740b580470591 0xc01f8025003e 0x23c04c805a808f) (w 0x740b5816d008e 0x17400b8003004a 0x7401283b70006 0x7d4447839a808f))) (q (q (w 0x11c05e806702aa 0xfc00f800300ae 0x7e00e8145004a 0x1c84023806702c1) (w 0xc00e801f0e3a 0x3438c401d804a 0x7401480030f16 0xfcc1298116803f)) (q (w 0x3439987290e46 0xedc0be810e804b 0x1f344b78bc50056 0xe4001871d0f8e) (w 0xc01c8025003a 0x2f743e34025803a 0xfe5e28003003a 0xc00d808d0fa5)))) (q (q (q (w 0x74001802b001a 0xb4057401b803e 0x9400d8de900f2 0x1f544b7803e8037) (w 0x94001800d0f9a 0x6c018801b003a 0x2d4026400d8006 0x4c17383588037)) (q (w 0x146c02a8a468027 0x1cb4043401f8e6e 0xf12012c7210146 0x234001802b1a5a) (w 0xac01c8060807f 0x34001803f0e5e 0x9435440138026 0x151c62d82e90a36))) (q (q (w 0x1cbc38e87230e66 0x74001802b0e6e 0xfe0848013001a 0xfc00181490fa5) (w 0x4c4c88606808f 0xb4009c03f008e 0x11e01483a8807f 0x1e4117803b0025)) (q (w 0xac4868047808e 0x24c02340558006 0x1c7202bc055051e 0x264400187a70096) (w 0xfc009800d01ce 0x93c0008a748097 0x8dc11d8275049a 0x17cc0738e0310ba))))))))) (q (q (q (q (q (q (q (w 0x3423e810f0dda 0x15402380130a3e 0xc3eb88490052 0x12c01f86830f7a) (w 0x55a000c057003a 0x3c048806b042a 0x1c00280b90176 0x1dc07a8037114a)) (q (w 0x28412e81450052 0x5ac0b2816d1a7a 0x401480770e52 0xac39b801d0e3a) (w 0x9400f40058006 0xac397871d01ba 0x25400280010006 0x1cbc2a3801d0e46))) (q (q (w 0x16001802b0e6e 0x26ea003c3591885 0xc01587371bd2 0x1ca4003800101ba) (w 0x14001802b121a 0x310c1a98994800f 0x3600280030056 0xa403b804f0031)) (q (w 0x3e001802b0002 0xac38e851b0381 0x3c12980710006 0xac38e8007001a) (w 0xb2003c0050006 0x14003800d0162 0x1ccc001802b003a 0x5a002c0030056)))) (q (q (q (w 0x40018005076e 0x21c22280aa800f 0x2b40ae847d1ac6 0x5140018007001b) (w 0x112003c001000a 0x11f420c8cc100e6 0x5b42de811f0112 0x140a2801d0006)) (q (w 0xedc062400f8002 0x59403d8001000a 0xc002800f000e 0xc007800d0002) (w 0x160008005028a 0x2fc39080750055 0x600280010006 0xc0c000400385fe))) (q (q (w 0x1e0d28000800b 0x2006c3090001 0xc1c000400f83f2 0x5e11580008027) (w 0x200cc27f0001 0x834000401d851a 0x960538000803f 0x2014cbf30001)) (q (w 0x1c14000402b80de 0xfe0528000806f 0x2022c27d0001 0x194000404783da) (w 0x12e01c823e8003 0x13e38c899d0e39 0x2f2413982d300d1 0x37f41fa80cb0efa))))) (q (q (q (q (w 0x41a02bc07900ab 0x16e01c850f043a 0x16c1a9803f0191 0x1cda01fc0390a1e) (w 0xe402b404f809e 0x4c201fc03f1166 0x15e01c803f045e 0x9e416a804b007d)) (q (w 0x12e02b80390a1e 0x8bc02580d9001d 0xb6016803f0072 0x1c7201cc1a908b1) (w 0xec077403f8c02 0x14602888648097 0x4c002899117b5 0xb406380578066))) (q (q (w 0x12c016801b073e 0xe7c01980d68037 0x2644025835d0036 0x31c000401b805a) (w 0x6c0e580510003 0x6e025835d073e 0x31c00980051799 0xe7c03f801a8067)) (q (w 0xb54017801a8097 0xe8400f401b8096 0x10c00d401f8b2e 0xa3c58a84468037) (w 0x1342b6800d048a 0x162021c01b020e 0x75c14780430692 0x68405440438036)))) (q (q (q (w 0x4f400d802d0b2a 0x390451f404b9162 0x131c62d87330f42 0x302028c16b183a) (w 0xa400481c51caa 0x16540d0804b003a 0x340445883e100a2 0x10c00d802d027a)) (q (w 0x1e2c17c87d28013 0x1562025c6d70e3a 0x316c43287a11c82 0x22cc60e804b06fe) (w 0x39c09e80370097 0x26021802d0012 0xb2028cc5b0059 0x3a543e440599322))) (q (q (w 0x1c7436b87c30fb6 0xd5c42b405b9156 0xfc443286ed103a 0xb400d802500f2) (w 0xdc02d85351156 0xb402180090076 0x1f6c01080788013 0x1e82021c01b0f16)) (q (w 0x6d412988650042 0x27400d802d0242 0x6c621802d0086 0x10e02887328043) (w 0x482028c96f17b9 0x1e202dc3d70272 0x391202ec0090196 0x4843be812100b6)))))) (q (q (q (q (q (w 0x16c68b88e480b7 0x1e8202dc00900ba 0x23dc2fd802d1322 0x16e01b813d00b6) (w 0x1c6436682d10085 0x10e02d871d006e 0x14202dc009047e 0x6c012802d0116)) (q (w 0x24028c7cd0faa 0x6ac00c405d8086 0x6c01682530472 0x3c103804c8033) (w 0x17400c8e1700c3 0x9401680090116 0xc402d801b0086 0x6202dc16b005a))) (q (q (w 0x6c012802d0116 0x31c03a80568033 0xb402d804d016a 0x1b400487d70086) (w 0x24021822f0f92 0xb400080b480af 0x15c0048019009a 0x6470b40018086)) (q (w 0x8bc000807900b7 0x602b80090086 0x13401680330169 0x265400080090086) (w 0x24021822f0002 0x2da004c0270003 0x4341b0837d012e 0x68414080490052)))) (q (q (q (w 0x6c1e48025005a 0xd9c12440278b2e 0x7c01480070136 0x6c0d08027003a) (w 0xbc00040078b2e 0x740048084803b 0xb400e804b0036 0x41e48025027a)) (q (w 0x600180370036 0x2dda004c01b051d 0xe200ec7cd171e 0xb43e387d30f86) (w 0x298c00e401f81e2 0x302409e802d003e 0x5cc018849901c6 0x2422d805f00fa))) (q (q (w 0xec000801b005a 0x4841f9848c803b 0x310c0168bc50f8e 0x1f5c3e580070036) (w 0x8200fc0590f9a 0x7c3d0842501e2 0x310c00e8007027a 0x1e00e88b10036)) (q (w 0x11845da848b0689 0x1f6c3e58079027a 0x1c459878b0f9a 0x7401f8059003a) (w 0x20c09e4007805a 0x1ccc5ea882d1076 0x1e00e80070036 0x3c16180410069))))) (q (q (q (q (w 0x14c3e9400f8036 0x9400c87cd0fb6 0x11404f40198036 0x7600d88651076) (w 0x6439480450141 0x1584007803b003a 0x22003c01b000e 0x1c004c00108fa)) (q (w 0x20425e8238801f 0x401680710d66 0xb43c587d30366 0x347200cc00701ce) (w 0x760da823905a6 0x22cc6d080e10571 0x204128801c803f 0x1c409e80f1003e))) (q (q (w 0x640738001005a 0x1aba007c007001e 0xb4000807106ca 0x3e0038019001e) (w 0x1aa41288009009d 0x1c74003800100e2 0x235a007c02d001e 0x8e40d5802b13d6)) (q (w 0x6c0128ba90792 0x1c4073802d097a 0x1e00780070002 0x1c006c00d0079) (w 0x1a64009813e800f 0x1600d800503ae 0x14287801b020d 0x1c12b8005800e)))) (q (q (q (w 0x1d5c45888e4801f 0x1c0168005001e 0x3c3be8062801f 0x182002c007000a) (w 0xf24028400f8036 0x3c02d801b004a 0x1c002822f1192 0x1f6c2f687c88027)) (q (w 0x3e003800e8033 0x1cdc3998d3d1159 0xb400d80250792 0x4c38e8729001e) (w 0x152002c00d000a 0x18c0028009000e 0x2d2004c0050012 0x11f4015804d0ef6))) (q (q (w 0x941e48001005a 0x16c00c40018036 0x8bc46480050002 0x285a006c009000e) (w 0x41178733121a 0x1c7400380050012 0xcdc000c003001a 0x1e0058000800b)) (q (w 0x2004c3350001 0x54000400b8022 0x1f9c30f8046801b 0x4011800f8002) (w 0x4143f180008023 0x3c008878f002e 0x3e00480050002 0x17c42fc80170f1d))))))) (q (q (w 0x4600080050012 0x1fec61280030f89 0x299c05985850672 0x3c3f6869706a6) (w 0x2c00480050002 0x4403c8007001a 0xe000800f0fda 0x4400180c300f1)) (w 0x4003800f0fda 0xb001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h79 h92 h94 h95 h107 h109 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576111 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4105,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1053,Z2029,Z3088⟩,⟨Z308,Z1254,(R Z2270 u107 107),Z3726⟩,⟨(R Z587 u140 140),(R u94 Z1532 94),Z2499,Z3949⟩,⟨Z823,(R u98 Z1836 98),(R Z2751 u125 125),Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),Z2076,(R u63 Z3137 63)⟩,⟨Z353,(R u18 Z1303 18),Z2336,Z3890⟩,⟨Z622,(R (R (R Z1630 u30 30) u31 31) u160 160),Z2602,(R Z3968 u79 79)⟩,⟨(R u82 Z909 82),Z1894,(R Z2855 u120 120),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z187,Z4141,Z187,Z187⟩,(R Z1176 u95 95),(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z437 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2388 63),Z3912⟩,⟨(R u94 Z716 94),(R u98 Z1735 98),(R Z2645 u123 123),Z3986⟩,⟨Z951,(R u98 Z1944 98),Z2946,Z4063⟩⟩,⟨⟨⟨Z244,Z4160,Z244,Z244⟩,Z1211,Z2229,Z3496⟩,⟨Z501,Z1413,(R Z2460 u176 176),(R Z3930 u109 109)⟩,⟨Z791,Z1778,Z2700,Z4011⟩,⟨(R u82 Z1008 82),Z2006,(R u126 Z3003 126),(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4109,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z2033,(R Z3093 u188 188)⟩,⟨Z317,Z1265,(R Z2274 u107 107),Z3771⟩,⟨Z596,(R u126 (R u94 Z1536 94) 126),Z2537,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),(R Z2779 u62 62),Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4127 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2100,(R u126 Z3220 126)⟩,⟨Z392,(R u94 (R u82 Z1331 82) 94),(R Z2354 u62 62),(R Z3897 u79 79)⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u179 179),(R Z3972 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,Z2878,Z4051⟩⟩,⟨⟨⟨Z194,(R Z4145 u120 120),Z194,Z194⟩,(R Z1181 u95 95),(R u98 Z2163 98),(R u63 Z3272 63)⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3916⟩,⟨Z779,(R u98 Z1740 98),Z2653,Z3994⟩,⟨Z961,Z1958,(R (R Z2959 u123 123) u125 125),(R Z4068 u107 107)⟩⟩,⟨⟨Z262,Z1222,Z2233,Z3613⟩,⟨Z518,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2466,Z3934⟩,⟨Z795,(R Z1794 u107 107),(R (R Z2724 u55 55) u181 181),Z4017⟩,⟨Z1023,Z2010,(R u63 Z3019 63),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u107 107) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1071,Z2044,(R (R Z3118 u123 123) u128 128)⟩,⟨Z332,Z1274,(R Z2297 u173 173),Z3813⟩,⟨(R Z612 u92 92),(R u126 (R u94 Z1541 94) 126),(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R u126 Z2799 126),Z4038⟩⟩,⟨⟨⟨Z141,(R Z4131 u109 109),Z141,Z141⟩,Z1129,(R u34 Z2119 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z401,Z1343,(R u126 Z2369 126),Z3902⟩,⟨(R (R Z692 u30 30) u142 142),(R u98 (R u65 Z1689 65) 98),Z2623,(R Z3976 u79 79)⟩,⟨Z934,(R u34 Z1917 34),(R (R Z2883 u55 55) u184 184),(R Z4055 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4149,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,Z2184,Z3317⟩,⟨(R u65 Z452 65),Z1400,(R u63 Z2402 63),Z3922⟩,⟨Z783,Z1751,Z2681,Z3999⟩,⟨Z966,(R (R Z1983 u55 55) u167 167),Z2965,Z4072⟩⟩,⟨⟨Z277,(R Z1234 u120 120),Z2247,Z3637⟩,⟨Z531,(R u94 Z1478 94),Z2474,Z3938⟩,⟨Z815,(R u34 Z1800 34),Z2732,Z4021⟩,⟨Z1033,Z2018,(R u63 Z3029 63),Z4094⟩⟩⟩,⟨⟨⟨⟨(R Z113 u131 131),(R Z4118 u107 107),(R Z113 u131 131),(R Z113 u131 131)⟩,Z1076,(R Z2060 u120 120),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z345,Z1283,Z2329,Z3848⟩,⟨(R Z616 u92 92),(R u94 Z1547 94),(R u98 (R u82 Z2583 82) 98),(R Z3964 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,(R u127 Z2847 127),Z4042⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2148 98),(R u63 Z3237 63)⟩,⟨Z405,(R (R Z1366 u31 31) u155 155),(R u126 Z2375 126),(R Z3907 u107 107)⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),Z2633,Z3981⟩,⟨Z941,(R u98 Z1937 98),(R Z2933 u185 185),Z4059⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,(R Z2196 u171 171),Z3378⟩,⟨Z486,Z1406,(R Z2456 u176 176),Z3926⟩,⟨Z787,Z1765,(R Z2694 u120 120),Z4006⟩,⟨(R u18 Z981 18),Z1997,Z2995,Z4076⟩⟩,⟨⟨(R Z294 u66 66),Z1242,Z2266,Z3691⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1527 94),(R Z2485 u128 128),Z3944⟩,⟨Z819,(R u98 Z1826 98),Z2745,Z4025⟩,⟨Z1043,Z2025,(R u63 Z3036 63),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4106,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2030,Z3089⟩,⟨Z309,Z1259,(R Z2271 u107 107),Z3745⟩,⟨(R Z588 u140 140),(R u126 (R u94 Z1533 94) 126),Z2512,(R Z3950 u107 107)⟩,⟨(R Z824 u79 79),(R u98 Z1837 98),(R Z2752 u125 125),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4124 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),Z2077,(R u63 Z3138 63)⟩,⟨Z366,(R u94 (R u82 Z1319 82) 94),Z2338,Z3891⟩,⟨Z628,(R (R Z1631 u31 31) u160 160),Z2603,(R Z3969 u79 79)⟩,⟨(R u82 Z910 82),(R Z1900 u109 109),Z2871,Z4047⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4142,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1177 u95 95),(R u98 Z2158 98),(R u63 Z3269 63)⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2390 63),Z3913⟩,⟨Z719,(R u98 Z1736 98),(R Z2646 u123 123),Z3987⟩,⟨Z952,(R u98 Z1948 98),Z2947,Z4065⟩⟩,⟨⟨⟨Z247,(R Z4162 u120 120),Z247,Z247⟩,Z1213,Z2230,Z3500⟩,⟨(R Z510 u66 66),Z1447,Z2462,Z3931⟩,⟨Z792,Z1779,Z2719,Z4012⟩,⟨(R u82 Z1009 82),Z2007,(R u126 Z3004 126),(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4110 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1065,Z2039,(R Z3094 u188 188)⟩,⟨Z320,Z1268,Z2282,Z3773⟩,⟨Z598,(R u94 Z1538 94),Z2538,Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R u126 Z2787 126),Z4035⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1119 82) 94),(R (R Z2112 u107 107) u109 109),(R u126 (R u94 Z3221 94) 126)⟩,⟨Z398,(R u94 (R u82 Z1332 82) 94),(R Z2355 u62 62),Z3899⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u179 179),(R Z3973 u79 79)⟩,⟨Z917,(R u34 Z1906 34),(R (R Z2880 u55 55) u184 184),Z4052⟩⟩,⟨⟨⟨(R Z218 u133 133),(R Z4146 u120 120),(R Z218 u133 133),(R Z218 u133 133)⟩,Z1182,Z2166,(R u63 Z3273 63)⟩,⟨(R u65 Z447 65),Z1395,(R u63 Z2398 63),Z3918⟩,⟨Z780,(R u98 Z1742 98),Z2654,(R Z3995 u107 107)⟩,⟨Z962,Z1959,(R (R Z2960 u123 123) u125 125),(R Z4069 u109 109)⟩⟩,⟨⟨(R Z270 u2 2),Z1225,Z2235,Z3632⟩,⟨Z519,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2468,Z3935⟩,⟨Z796,(R Z1796 u107 107),(R (R Z2726 u55 55) u181 181),Z4018⟩,⟨Z1025,Z2011,(R u63 Z3023 63),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4115 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,Z2046,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z333,Z1277,(R Z2299 u173 173),Z3814⟩,⟨Z613,(R u126 (R u94 Z1542 94) 126),(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),Z1860,(R Z2802 u120 120),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z146,Z4133,Z146,Z146⟩,Z1130,(R u34 Z2122 34),(R u63 Z3232 63)⟩,⟨Z402,Z1345,Z2370,Z3903⟩,⟨(R Z693 u142 142),(R u98 (R u65 Z1692 65) 98),Z2624,(R (R Z3977 u79 79) u120 120)⟩,⟨Z935,(R u34 Z1922 34),(R (R Z2884 u55 55) u184 184),Z4056⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1191,(R Z2191 u171 171),Z3318⟩,⟨Z460,Z1401,(R u127 Z2416 127),Z3923⟩,⟨Z784,Z1754,Z2682,Z4000⟩,⟨Z967,(R (R Z1984 u55 55) u167 167),(R Z2990 u62 62),Z4073⟩⟩,⟨⟨Z282,Z1235,Z2261,Z3639⟩,⟨Z541,(R u94 Z1479 94),Z2479,(R Z3940 u79 79)⟩,⟨Z816,(R u34 Z1802 34),Z2733,Z4022⟩,⟨Z1037,Z2019,(R u63 Z3030 63),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4119 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R Z2063 u120 120),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z347 u79 79),Z1285,Z2330,Z3854⟩,⟨(R Z617 u92 92),Z1606,(R u98 (R u82 Z2586 82) 98),(R Z3965 u79 79)⟩,⟨(R u82 Z901 82),Z1881,(R u127 Z2849 127),Z4043⟩⟩,⟨⟨⟨Z184,(R Z4137 u120 120),Z184,Z184⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2151 98),(R u63 Z3239 63)⟩,⟨Z406,(R (R Z1367 u31 31) u155 155),(R Z2377 u109 109),(R Z3908 u109 109)⟩,⟨Z704,(R u98 Z1730 98),(R Z2641 u123 123),Z3982⟩,⟨Z948,(R u98 Z1938 98),(R Z2934 u185 185),Z4060⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,Z2223,Z3488⟩,⟨Z489,Z1407,(R Z2457 u176 176),Z3927⟩,⟨Z788,Z1766,(R Z2695 u120 120),Z4008⟩,⟨(R u82 Z997 82),Z1999,(R u126 Z2997 126),Z4077⟩⟩,⟨⟨(R Z298 u66 66),Z1247,Z2267,Z3694⟩,⟨(R (R Z563 u79 79) u107 107),(R u94 Z1528 94),(R Z2486 u128 128),Z3945⟩,⟨Z820,(R u98 Z1827 98),(R Z2747 u125 125),Z4026⟩,⟨Z1044,Z2026,(R u63 Z3037 63),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4107,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,Z2031,Z3091⟩,⟨Z310,Z1262,(R Z2272 u107 107),Z3756⟩,⟨(R Z590 u140 140),(R u94 Z1534 94),Z2513,(R Z3951 u109 109)⟩,⟨(R Z825 u79 79),(R u98 Z1838 98),Z2753,Z4031⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4125 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2083,(R u63 Z3139 63)⟩,⟨(R Z378 u136 136),(R u82 Z1322 82),Z2342,Z3895⟩,⟨Z634,(R u94 Z1646 94),Z2604,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 Z912 82),(R Z1903 u109 109),Z2874,Z4048⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4143,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1179 u95 95),(R u98 Z2160 98),(R u63 Z3270 63)⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),(R u63 Z2392 63),(R Z3914 u120 120)⟩,⟨Z777,(R u98 Z1737 98),Z2647,Z3988⟩,⟨Z953,(R u98 Z1950 98),Z2948,Z4066⟩⟩,⟨⟨⟨Z249,(R Z4163 u120 120),Z249,Z249⟩,Z1214,Z2231,Z3517⟩,⟨Z512,Z1465,Z2463,Z3932⟩,⟨Z793,Z1782,(R (R Z2721 u55 55) u181 181),Z4013⟩,⟨(R u82 Z1012 82),Z2008,Z3007,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,Z2041,(R Z3096 u188 188)⟩,⟨Z329,Z1271,Z2284,Z3774⟩,⟨Z600,(R u126 (R u94 Z1539 94) 126),Z2539,Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R u126 Z2788 126),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4129 u109 109) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1120 82) 94),(R (R Z2116 u107 107) u109 109),(R u126 (R u94 Z3222 94) 126)⟩,⟨Z399,(R u82 Z1334 82),(R u126 Z2367 126),Z3900⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u179 179),(R Z3974 u79 79)⟩,⟨Z922,(R u34 Z1910 34),(R (R Z2881 u55 55) u184 184),Z4053⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1184,Z2173,(R u63 Z3274 63)⟩,⟨(R u65 Z449 65),Z1397,(R u63 Z2399 63),(R Z3919 u79 79)⟩,⟨Z781,(R u98 (R Z1745 u66 66) 98),Z2671,(R Z3996 u107 107)⟩,⟨Z963,(R (R Z1979 u55 55) u167 167),(R (R Z2961 u123 123) u125 125),Z4070⟩⟩,⟨⟨Z275,(R Z1230 u120 120),Z2240,Z3633⟩,⟨Z522,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2470,(R Z3936 u120 120)⟩,⟨Z797,(R Z1798 u107 107),Z2727,Z4019⟩,⟨Z1027,Z2015,(R u63 Z3024 63),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4116 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1074,Z2052,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z336,Z1280,(R Z2300 u173 173),Z3816⟩,⟨(R Z614 u92 92),(R u126 (R u94 Z1545 94) 126),(R u34 (R u18 Z2561 18) 34),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1866,(R u127 Z2843 127),(R Z4040 u109 109)⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2134 34),(R u63 Z3233 63)⟩,⟨Z403,(R (R Z1363 u31 31) u155 155),(R u126 Z2371 126),Z3905⟩,⟨(R (R Z694 u30 30) u142 142),(R u98 (R u65 Z1694 65) 98),Z2627,(R Z3978 u79 79)⟩,⟨Z936,(R u98 Z1932 98),Z2912,Z4057⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4153,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1192,(R Z2193 u171 171),Z3327⟩,⟨Z471,Z1402,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3924⟩,⟨Z785,Z1763,Z2683,Z4004⟩,⟨Z970,Z1993,(R u126 Z2992 126),Z4074⟩⟩,⟨⟨Z287,Z1236,Z2262,Z3641⟩,⟨Z546,(R u94 Z1481 94),(R Z2482 u128 128),Z3942⟩,⟨Z817,(R u34 Z1810 34),Z2736,(R Z4023 u107 107)⟩,⟨Z1038,Z2020,(R u63 Z3031 63),(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4120 u107 107) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),Z2064,(R u63 Z3135 63)⟩,⟨(R Z348 u79 79),Z1286,Z2331,Z3866⟩,⟨Z619,(R (R (R Z1628 u30 30) u31 31) u160 160),(R u98 (R u82 Z2587 82) 98),(R Z3966 u79 79)⟩,⟨(R u82 Z906 82),Z1882,(R u127 Z2850 127),Z4044⟩⟩,⟨⟨⟨Z185,Z4138,Z185,Z185⟩,Z1161,(R u98 Z2152 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨(R Z429 u137 137),Z1381,Z2382,Z3909⟩,⟨Z706,(R u98 Z1731 98),(R Z2642 u123 123),Z3983⟩,⟨Z949,(R u98 Z1942 98),(R Z2935 u185 185),(R Z4061 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4158 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,Z2226,Z3489⟩,⟨Z497,Z1411,(R Z2458 u176 176),Z3928⟩,⟨Z789,Z1768,(R Z2696 u120 120),(R Z4009 u120 120)⟩,⟨(R u82 Z999 82),Z2002,(R u126 Z2998 126),Z4079⟩⟩,⟨⟨Z300,Z1248,Z2268,Z3697⟩,⟨(R (R Z564 u79 79) u107 107),(R u94 Z1529 94),(R Z2487 u128 128),Z3946⟩,⟨Z821,(R u98 Z1828 98),(R Z2748 u125 125),Z4027⟩,⟨Z1051,Z2027,Z3071,(R Z4103 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,Z2032,(R Z3092 u188 188)⟩,⟨Z314,Z1264,(R Z2273 u107 107),Z3765⟩,⟨Z595,(R u126 (R u94 Z1535 94) 126),Z2525,Z3952⟩,⟨(R Z827 u79 79),(R u98 Z1839 98),(R Z2778 u62 62),Z4032⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2088,(R u63 Z3140 63)⟩,⟨Z386,(R u82 Z1323 82),Z2344,Z3896⟩,⟨Z650,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2615 u55 55) u179 179),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z914 82),(R Z1904 u109 109),Z2877,Z4050⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4144,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1180 u95 95),(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨(R u65 Z443 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2394 63),Z3915⟩,⟨Z778,(R u98 Z1739 98),Z2652,Z3992⟩,⟨Z960,Z1955,Z2958,Z4067⟩⟩,⟨⟨⟨Z261,Z4165,Z261,Z261⟩,Z1216,Z2232,Z3553⟩,⟨Z513,(R (R (R Z1468 u30 30) u31 31) u157 157),Z2465,Z3933⟩,⟨Z794,Z1791,(R (R Z2722 u55 55) u181 181),Z4014⟩,⟨(R Z1021 u92 92),Z2009,Z3015,(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z2042,Z3111⟩,⟨Z330,Z1273,Z2293,Z3799⟩,⟨Z606,(R u94 Z1540 94),(R u34 (R u18 Z2551 18) 34),(R Z3957 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,Z2789,Z4037⟩⟩,⟨⟨⟨Z139,(R Z4130 u109 109),Z139,Z139⟩,(R u82 Z1121 82),Z2117,(R u126 (R u94 Z3223 94) 126)⟩,⟨Z400,Z1341,Z2368,Z3901⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2621,(R Z3975 u79 79)⟩,⟨Z924,(R u34 Z1916 34),(R (R Z2882 u55 55) u184 184),(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4148,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,Z2178,(R Z3290 u62 62)⟩,⟨(R u65 Z450 65),Z1399,(R u63 Z2401 63),Z3921⟩,⟨Z782,Z1746,Z2673,(R Z3998 u109 109)⟩,⟨Z964,(R (R Z1982 u55 55) u167 167),(R (R Z2964 u123 123) u125 125),Z4071⟩⟩,⟨⟨Z276,(R Z1231 u120 120),Z2242,Z3635⟩,⟨Z530,(R (R Z1473 u31 31) u157 157),Z2472,Z3937⟩,⟨Z814,Z1799,Z2729,Z4020⟩,⟨Z1032,Z2016,(R u63 Z3025 63),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4117 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1075,Z2055,(R (R Z3121 u92 92) u123 123)⟩,⟨Z342,Z1282,(R Z2302 u173 173),Z3823⟩,⟨(R Z615 u92 92),(R u126 (R u94 Z1546 94) 126),(R u98 (R u82 Z2577 82) 98),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,(R u127 Z2846 127),Z4041⟩⟩,⟨⟨⟨Z172,Z4135,Z172,Z172⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨Z404,(R (R Z1364 u31 31) u155 155),(R u126 Z2374 126),Z3906⟩,⟨(R (R Z695 u30 30) u142 142),(R u98 (R u65 Z1695 65) 98),Z2630,(R Z3979 u79 79)⟩,⟨Z937,(R u98 Z1936 98),Z2932,Z4058⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4154 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R Z2195 u171 171),Z3328⟩,⟨Z472,Z1404,Z2435,Z3925⟩,⟨Z786,Z1764,Z2693,Z4005⟩,⟨(R u18 Z974 18),Z1995,Z2994,(R Z4075 u120 120)⟩⟩,⟨⟨Z288,Z1239,Z2265,Z3644⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1499 u95 95) u125 125),(R Z2484 u128 128),Z3943⟩,⟨Z818,(R u34 Z1813 34),Z2739,(R Z4024 u109 109)⟩,⟨Z1039,Z2021,(R u63 Z3035 63),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4121 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),Z2065,(R u63 Z3136 63)⟩,⟨(R Z352 u79 79),(R u18 Z1297 18),Z2333,Z3868⟩,⟨Z621,(R (R (R Z1629 u30 30) u31 31) u160 160),Z2594,(R Z3967 u79 79)⟩,⟨(R u82 Z907 82),Z1888,(R u127 Z2852 127),Z4045⟩⟩,⟨⟨⟨Z186,Z4139,Z186,Z186⟩,Z1167,(R u98 Z2154 98),(R u127 Z3260 127)⟩,⟨(R u65 Z434 65),(R (R Z1388 u92 92) u95 95),(R u63 Z2385 63),Z3911⟩,⟨Z715,(R u98 Z1732 98),(R Z2644 u123 123),Z3984⟩,⟨Z950,(R u98 Z1943 98),(R Z2938 u185 185),Z4062⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4159,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2227,Z3495⟩,⟨Z498,Z1412,(R Z2459 u176 176),(R Z3929 u107 107)⟩,⟨Z790,Z1769,(R Z2699 u120 120),(R Z4010 u120 120)⟩,⟨(R u82 Z1000 82),Z2005,Z3001,Z4080⟩⟩,⟨⟨Z306,Z1251,Z2269,Z3703⟩,⟨Z565,(R u126 (R u94 Z1530 94) 126),Z2488,Z3948⟩,⟨Z822,(R u98 Z1829 98),(R Z2750 u125 125),Z4028⟩,⟨Z1052,Z2028,Z3081,(R Z4104 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
