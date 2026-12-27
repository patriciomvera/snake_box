import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573160 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (lf 11879686315) (lf 13893198023) (lf 139104933028053)) (node (lf 1204243) (lf 3825639475) (lf 16711885001) (lf 3162383)) (node (lf 6107127827) (lf 9150418326558640242840) (lf 1612345298024710182) (lf 3178821)) (node (lf 30239724199943) (lf 15503777927) (lf 139104396091597) (lf 3424627))) (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 63228026183699) (lf 136905641238713)) (node (lf 46732801122323) (lf 31339772796951) (lf 120960977617098) (lf 3195173)) (node (lf 981886983818403986) (lf 102816283967642) (lf 66527500754985) (lf 3244369)) (node (lf 1035927981531652230) (lf 15638143177) (lf 1974385) (lf 3383707))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 7852466261) (lf 139104597410012)) (node (lf 10268893319) (lf 35737953558581) (lf 139103053766869) (lf 3506479)) (node (lf 990879889489035404) (lf 95509714830349899516968988) (lf 1925227) (lf 3408225)) (node (lf 12416524425) (lf 113813212455051) (lf 1990771) (lf 1966192))) (node (node (node (lf 95118293049483) (lf 136355548954736) (lf 95118293049483) (lf 95118293049483)) (lf 11289668611578937106450) (lf 14161600663) (lf 1056833)) (node (lf 119309428007061) (lf 101717107974297) (lf 1585337443753328672) (lf 3359035)) (node (lf 4362346521) (lf 178126521466952) (lf 15772442795) (lf 3359083)) (node (lf 102815948431499) (lf 7315529805) (lf 68727597867123) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 5436465229) (lf 1135041812513849524)) (node (lf 5570224147) (lf 3825639445) (lf 136903761928345) (lf 3424537)) (node (lf 50031738707987) (lf 33539064487963) (lf 15638257831) (lf 3293509)) (node (lf 10846928735012546469894) (lf 5973286983) (lf 1080994218401956012) (lf 3342709))) (node (node (node (lf 11208417415) (lf 128655746220096) (lf 11208417415) (lf 11208417415)) (lf 792729753094504590) (lf 16309199059) (lf 136905574121656)) (node (lf 954862087250813074) (lf 1396146674501828630) (lf 1810525) (lf 3326245)) (node (lf 51129237069845) (lf 35738222026781) (lf 13282196226605859799080) (lf 3293523)) (node (lf 7046766631) (lf 1663051) (lf 62129454063665) (lf 3506559))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 1080969475564880044) (lf 14564368595) (lf 139104597410012)) (node (lf 819738705199775878) (lf 35737953558553) (lf 139103053766813) (lf 3162419)) (node (lf 157232310468630) (lf 35737953509409) (lf 58830516477995) (lf 3539297)) (node (lf 1400875) (lf 129207314800843) (lf 1666395641519816754) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 138555109113976) (lf 1171471) (lf 1171471)) (lf 100617462112403) (lf 118761350283414) (lf 3227907)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 63229100089443) (lf 3178813)) (node (lf 12886220952) (lf 14228750536) (lf 62129722712141) (lf 3178861)) (node (lf 129205167055019) (lf 15906480331) (lf 68727329415221) (lf 119857237147676)))) (node (node (node (node (lf 1543626759) (lf 105565599039546) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 7583965263) (lf 66528306077753)) (node (lf 10403094675) (lf 93091568025198314593337364) (lf 50033349713947) (lf 3490077)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 127008828350631) (lf 3342663)) (node (lf 100616656707719) (lf 5436416009) (lf 1974447) (lf 3449251))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 16309182611) (lf 2072701)) (node (lf 1677910023) (lf 101717107957911) (lf 6241869853) (lf 3326247)) (node (lf 121506840682651) (lf 68723570860077) (lf 136905372803273) (lf 3391835)) (node (lf 7046897705) (lf 58829979639883) (lf 13577380161131920359472) (lf 1425454))) (node (node (node (lf 10403029131) (lf 133056342933606) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 16443449557) (lf 8658067569)) (node (lf 88520954929301) (lf 35737953542169) (lf 995415378645057692) (lf 3391797)) (node (lf 1318945) (lf 11806492703664302850080) (lf 1630361895557480490) (lf 3424615)) (node (lf 32438747488267) (lf 981897982156300426) (lf 134706483716275) (lf 113259898847256))) (node (node (lf 3154239495) (lf 102816619585683) (lf 8120901717) (lf 3326211)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 15705358563) (lf 3350935)) (node (lf 1417385) (lf 1468216364308684806) (lf 68727060930637) (lf 3285391)) (node (lf 1417261) (lf 14832738445) (lf 13724918087124272185396) (lf 133051376877596)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 114912791199944) (lf 13872528070710125199416)) (node (lf 14161207443) (lf 16443187381) (lf 1558295504352788506) (lf 3473695)) (node (lf 120409073868947) (lf 102816283967642) (lf 66528037642343) (lf 3440975)) (node (lf 127005875298439) (lf 15638012103) (lf 1892559) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 131955220676686) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 5973385299) (lf 14020102025498824900668)) (node (lf 10256632912558071889926) (lf 101167352135830) (lf 8389369933) (lf 3359023)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 1117024664621465768) (lf 3244381)) (node (lf 15637749927) (lf 12175256455500821782538) (lf 16175145137) (lf 1687630))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 16443416725) (lf 1056889)) (node (lf 101715631349911) (lf 66524816023577) (lf 6241853521) (lf 3506487)) (node (lf 4362346521) (lf 12953518240) (lf 130307900334283) (lf 3178857)) (node (lf 10994520702001000833034) (lf 5436448843) (lf 134156727894194) (lf 131951596797976))) (node (node (lf 9961593105863866925062) (lf 837769598330101906) (lf 8120901657) (lf 3514795)) (node (lf 3959660571) (lf 136902151184553) (lf 57731273482279) (lf 3473729)) (node (lf 1368103) (lf 15503794375) (lf 13429788193594314162220) (lf 3482023)) (node (lf 4094042157) (lf 1504246261309063238) (lf 136905641320661) (lf 113261375242286))))) (node (node (node (node (node (lf 141838208024582) (lf 113261912113206) (lf 141838208024582) (lf 141838208024582)) (lf 11611234445) (lf 13893165199) (lf 139104933028021)) (node (lf 1812111379) (lf 4094074931) (lf 14564270233) (lf 3244303)) (node (lf 3959644171) (lf 9150449853405299277976) (lf 15638257891) (lf 3195205)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 139104396091565) (lf 3178869))) (node (node (node (lf 10134610055) (lf 113262583201856) (lf 10134610055) (lf 10134610055)) (lf 11879702699) (lf 1522266157712302098) (lf 136905641107641)) (node (lf 10182981059645553156114) (lf 31339772698647) (lf 120960977617050) (lf 3227941)) (node (lf 981886983818403978) (lf 102816283967642) (lf 66528037642281) (lf 3260753)) (node (lf 1384489) (lf 14564270217) (lf 62129722695761) (lf 3408255))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 132504104607917) (lf 5973385237) (lf 16980541676)) (node (lf 12282175639) (lf 31339772813337) (lf 121510733455517) (lf 3522863)) (node (lf 2214813719) (lf 1581121) (lf 59930565173323) (lf 3440993)) (node (lf 15637881001) (lf 129207314784459) (lf 64329148424243) (lf 1982578))) (node (node (node (lf 112710479093899) (lf 138554572243056) (lf 112710479093899) (lf 112710479093899)) (lf 11289920813158069854226) (lf 14497235142) (lf 3162371)) (node (lf 119309428072601) (lf 136901614297269) (lf 1585337443753263136) (lf 3391803)) (node (lf 106113677893785) (lf 1679561) (lf 1062978719843958954) (lf 3391851)) (node (lf 129205167038635) (lf 5436448781) (lf 66528306159701) (lf 102265050841116)))) (node (node (node (node (lf 9799024774) (lf 131953610063926) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 62127843434573) (lf 1135043461982617780)) (node (lf 3422773267) (lf 7852204085) (lf 1117012018828214424) (lf 3490073)) (node (lf 50031738707979) (lf 33539064422427) (lf 128108608413863) (lf 3342661)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 1974507) (lf 3252619))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 133605361361107) (lf 136905573990584)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 6241869909) (lf 3162407)) (node (lf 51131384569883) (lf 68723839311931) (lf 136905372803303) (lf 3342675)) (node (lf 3825606697) (lf 50033081294923) (lf 13577380161132188991568) (lf 3539327))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 1080969475564880040) (lf 14832804051) (lf 139104597410012)) (node (lf 1253401) (lf 66524816023607) (lf 139103053717661) (lf 3277107)) (node (lf 157232310468622) (lf 11806492703664571351088) (lf 1630362445917470794) (lf 3162467)) (node (lf 32438747504683) (lf 120410416439435) (lf 1666395641519685682) (lf 100065759117336))) (node (node (lf 3154239499) (lf 133602945179827) (lf 14497136790) (lf 3260675)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 194620672491619) (lf 3244349)) (node (lf 368681) (lf 1630279) (lf 62129722712109) (lf 3244397)) (node (lf 129205167022219) (lf 14832771277) (lf 68727597867093) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 113262180548666) (lf 2617368583) (lf 2617368583)) (lf 26941189349391) (lf 7583965261) (lf 66528305946681)) (node (lf 12013707411) (lf 12416622771) (lf 1558296054712647754) (lf 3359007)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 15503777959) (lf 3244363)) (node (lf 127005875314855) (lf 7047159881) (lf 1925351) (lf 3187075))) (node (node (node (lf 1188989886728839174) (lf 119860592590926) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 62125695688745) (lf 133605361344659) (lf 68727329366109)) (node (lf 3691192343) (lf 101717107859607) (lf 68725718605853) (lf 3162411)) (node (lf 121506572230805) (lf 68723570860061) (lf 136905372803241) (lf 3473755)) (node (lf 11879653543) (lf 50033081278475) (lf 16175177961) (lf 1490998))) (node (node (node (lf 11476770955) (lf 136354877866086) (lf 11476770955) (lf 11476770955)) (lf 32439150206995) (lf 14564368533) (lf 1056893)) (node (lf 101715094462613) (lf 66524816023605) (lf 1135028616763703452) (lf 3359031)) (node (lf 2214830105) (lf 106115288670369) (lf 15906726115) (lf 3457383)) (node (lf 58827831894059) (lf 1053955576194228362) (lf 134706483585203) (lf 119856968712216))) (node (node (lf 5301723143) (lf 133603213631667) (lf 5973385241) (lf 3350935)) (node (lf 1269787) (lf 136902151184565) (lf 16242229475) (lf 3375425)) (node (lf 1482921) (lf 1468229558448218118) (lf 68727060930605) (lf 3375473)) (node (lf 3288703019) (lf 1695823) (lf 13724936101522781667380) (lf 136349911810076)))) (node (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 1360113478899417102) (lf 1728595) (lf 13872528070710125068344)) (node (lf 12013756563) (lf 16443154581) (lf 121510733439179) (lf 3490079)) (node (lf 120409073868939) (lf 12550815914) (lf 62129454243913) (lf 3457359)) (node (lf 819750800968704134) (lf 13490512009) (lf 1892527) (lf 3416479))) (node (node (node (lf 109961364447366) (lf 133054732320846) (lf 109961364447366) (lf 109961364447366)) (lf 11216124826914795126824) (lf 6241820755) (lf 14020102025498824769596)) (node (lf 100615582834835) (lf 101167352037526) (lf 6241755165) (lf 3408175)) (node (lf 990879889489084564) (lf 68723839311917) (lf 1080992019110232232) (lf 3342685)) (node (lf 12416589993) (lf 12175328513094859710474) (lf 132507057856689) (lf 1785946))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 14564352199) (lf 8658034753)) (node (lf 119307817394327) (lf 94298575369917379513745432) (lf 6241853473) (lf 3522871)) (node (lf 270361) (lf 12953452704) (lf 130307900334251) (lf 3211625)) (node (lf 10994736874783114616842) (lf 6241755211) (lf 134156727763122) (lf 133051108442136))) (node (node (lf 95667109314694) (lf 1089971177462849682) (lf 12691900403601361141784) (lf 3547567)) (node (lf 6107144219) (lf 136902151184537) (lf 1612345848116297798) (lf 3506497)) (node (lf 30239724216359) (lf 13490512007) (lf 139104396091627) (lf 3506545)) (node (lf 3288702989) (lf 1504246261309063182) (lf 136905641320629) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 119858981978166) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 936862535504150670) (lf 1135043461982863540)) (node (lf 1812127763) (lf 7852171315) (lf 16711884953) (lf 3227925)) (node (lf 6107127819) (lf 1531963) (lf 128108608643271) (lf 3227973)) (node (lf 56628003266567) (lf 1646665) (lf 132507057627309) (lf 3277173))) (node (node (node (lf 11208351879) (lf 119859653066816) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 1522279351851835410) (lf 136904835801273)) (node (lf 86321931657363) (lf 30239992635415) (lf 120960977551514) (lf 3260709)) (node (lf 981886983751221386) (lf 35738222026805) (lf 13282160193960348811304) (lf 3162451)) (node (lf 3288670247) (lf 15638012041) (lf 62129722695729) (lf 3441023))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 132504104607913) (lf 7852499029) (lf 16980541660)) (node (lf 12282159251) (lf 66524279136309) (lf 139103053766861) (lf 3178801)) (node (lf 2214780943) (lf 35738222010417) (lf 59930565173291) (lf 3490145)) (node (lf 15637749897) (lf 120410282221707) (lf 63228563054643) (lf 2031736))) (node (node (node (lf 112711552835723) (lf 136355683172466) (lf 112711552835723) (lf 112711552835723)) (lf 11289920815357093109778) (lf 118761350283414) (lf 3187075)) (node (lf 119309428007049) (lf 106115288719529) (lf 1585337443484827680) (lf 3506491)) (node (lf 10805805208) (lf 1745097) (lf 1941613) (lf 3457387)) (node (lf 129204227498123) (lf 7315628109) (lf 66528306159669) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 1062946280693907596) (lf 5436465225) (lf 2039929)) (node (lf 5570256915) (lf 4094074901) (lf 1794139) (lf 3244315)) (node (lf 85232590957988797898440714) (lf 32439015923739) (lf 15504007367) (lf 3162439)) (node (lf 10847144912192706764806) (lf 5973352521) (lf 1974503) (lf 3375481))) (node (node (node (lf 13356032135) (lf 133053792796736) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 16309248211) (lf 1121530463204868280)) (node (lf 1237015) (lf 1396146124410372118) (lf 6241869901) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 136904835915977) (lf 3211609)) (node (lf 3288670217) (lf 58829174317131) (lf 13577380161132188991536) (lf 1245208))) (node (node (node (lf 5033517067) (lf 128658296356966) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 16443416787) (lf 3129472)) (node (lf 84628054252200188107210772) (lf 66524279136297) (lf 139103053652125) (lf 3309875)) (node (lf 157232310435854) (lf 11806492703664571351072) (lf 1630362445917470762) (lf 3309923)) (node (lf 58827026571307) (lf 129207314768011) (lf 1666395090623021106) (lf 102264782405656))) (node (node (lf 5301723147) (lf 102816485367955) (lf 14094483606) (lf 3285391)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 194621209362531) (lf 3277117)) (node (lf 434217) (lf 56630151028807) (lf 68726792478797) (lf 3309933)) (node (lf 1053937981860438154) (lf 15906513101) (lf 68727597867061) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 119859250413626) (lf 4764852231) (lf 4764852231)) (lf 26941189316623) (lf 7583965257) (lf 66527500640313)) (node (lf 10403111059) (lf 12148170901) (lf 1558296054712647706) (lf 3408159)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3342667)) (node (lf 100617059360903) (lf 14027399367) (lf 1925327) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 126457662455886) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 1089990970819895442) (lf 68727329366077)) (node (lf 3691175955) (lf 100617327796375) (lf 8389369941) (lf 3244331)) (node (lf 121506840682645) (lf 35738221977629) (lf 136904835670185) (lf 3490139)) (node (lf 12416524455) (lf 58829174300683) (lf 16175177937) (lf 1523770))) (node (node (node (lf 10403045515) (lf 138553901154406) (lf 10403045515) (lf 10403045515)) (lf 63225878454323) (lf 16443482325) (lf 8658067521)) (node (lf 119307280507029) (lf 35737953443865) (lf 1135028616763637916) (lf 3424567)) (node (lf 4362346525) (lf 106115221553312) (lf 15906726091) (lf 3506535)) (node (lf 58827026554891) (lf 1053962173263995018) (lf 133605898215603) (lf 126454038577176))) (node (node (lf 43433863536647) (lf 133602945163411) (lf 8120901705) (lf 3449251)) (node (lf 1946378259) (lf 136901614280857) (lf 16242262243) (lf 3408193)) (node (lf 1482925) (lf 13893181639) (lf 13429734148749316948012) (lf 3408241)) (node (lf 4094009387) (lf 44535523139599) (lf 13724936103172250435636) (lf 138548935098396)))) (node (node (node (node (lf 9597689991) (lf 133053390143546) (lf 9597689991) (lf 9597689991)) (lf 1360113478899384334) (lf 63228026200147) (lf 13872528070709319761976)) (node (lf 14161240211) (lf 1499191) (lf 121510733439131) (lf 3522847)) (node (lf 837755303000948874) (lf 12550815898) (lf 62129454243881) (lf 3490127)) (node (lf 1035923583082487942) (lf 14564335817) (lf 1695919) (lf 3539325))) (node (node (node (lf 109962438189190) (lf 136353267253326) (lf 109962438189190) (lf 109962438189190)) (lf 11216124835161333661736) (lf 7852433491) (lf 14020102025498287898684)) (node (lf 10268893331) (lf 100617260679318) (lf 8389369885) (lf 3440943)) (node (lf 990879889489084556) (lf 68723839311901) (lf 1117020816129196200) (lf 3318163)) (node (lf 11879653513) (lf 12175328519691929477130) (lf 132507057660081) (lf 1884262))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 14564352151) (lf 1056881)) (node (lf 101715094462601) (lf 94300641405253634983526424) (lf 5973352481) (lf 3211577)) (node (lf 532513) (lf 106115221553312) (lf 130307900137643) (lf 3309929)) (node (lf 10994736881380184383498) (lf 7315497035) (lf 133605831098546) (lf 136349643374616))) (node (node (lf 113261375774858) (lf 1089973376486105234) (lf 16711885013) (lf 3383707)) (node (lf 50031738724379) (lf 136901614182553) (lf 1612345848116297766) (lf 3522881)) (node (lf 56628003282983) (lf 15503843527) (lf 139104127639757) (lf 3539313)) (node (lf 7315267629) (lf 1504246261309030414) (lf 139104664576213) (lf 136351119769646))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 1712209) (lf 1117027414004367540)) (node (lf 3422740499) (lf 4094107701) (lf 136903762026649) (lf 3211543)) (node (lf 6107389979) (lf 33539064487979) (lf 15638257863) (lf 3260741)) (node (lf 56628540137479) (lf 5436416071) (lf 139104127393965) (lf 3309941))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 11745452199) (lf 14698586323) (lf 136905574121688)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 120410617757850) (lf 3309861)) (node (lf 1286173) (lf 35738222026797) (lf 13282196222757367775272) (lf 3277139)) (node (lf 3825541159) (lf 8560262142083443769480) (lf 62129722499121) (lf 3473791))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 1080961229026328744) (lf 6241820693) (lf 16980476124)) (node (lf 12282159239) (lf 35737953558569) (lf 121510733389981) (lf 3211569)) (node (lf 1812127759) (lf 35738221944865) (lf 59930564976683) (lf 3514795)) (node (lf 8560118009301034123400) (lf 129206375243915) (lf 1666395641519816786) (lf 2064508))) (node (node (node (lf 112711552966797) (lf 138554706460786) (lf 112711552966797) (lf 112711552966797)) (lf 102816619602099) (lf 14497235094) (lf 3195139)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 1859683) (lf 3522875)) (node (lf 12886220956) (lf 1745101) (lf 68727060930667) (lf 3506539)) (node (lf 102816082649227) (lf 14832738507) (lf 68727329415253) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 138550679928886) (lf 1006706695) (lf 1006706695)) (lf 1433647) (lf 62127843434569) (lf 66528306077785)) (node (lf 5570453523) (lf 7852236853) (lf 51133398212635) (lf 3391773)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 15504007335) (lf 3211591)) (node (lf 100617059377319) (lf 7047094345) (lf 1974479) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688749) (lf 14698569875) (lf 136904768684216)) (node (lf 1677910035) (lf 101717107957927) (lf 8389369947) (lf 3309863)) (node (lf 85837127663781805736280076) (lf 68723570860085) (lf 136904835915945) (lf 3359067)) (node (lf 7046832169) (lf 58829979623499) (lf 13577380161132188794928) (lf 1277980))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 14832836821) (lf 8658067577)) (node (lf 84628054252200188107210760) (lf 66524279136281) (lf 1135028616763703500) (lf 3326259)) (node (lf 157231907782670) (lf 11806492703664571285536) (lf 1630362445917274154) (lf 3342691)) (node (lf 58827831877675) (lf 1053962173398221003) (lf 134706483716307) (lf 105563317338136))) (node (node (lf 43433863536651) (lf 133603213615283) (lf 1777753) (lf 3293443)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 194621209395299) (lf 3309885)) (node (lf 160532187676712) (lf 56630151012359) (lf 68726792478765) (lf 3342701)) (node (lf 1053944579064422538) (lf 15906611405) (lf 66528305913909) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 12396716465226540220488) (lf 13872528070710125199448)) (node (lf 12013723795) (lf 16443154611) (lf 1558296054712582170) (lf 3440927)) (node (lf 120409073885339) (lf 102816351084699) (lf 1908841) (lf 3359055)) (node (lf 127005875364007) (lf 14564270279) (lf 1925295) (lf 3375485))) (node (node (node (lf 110511187370119) (lf 128656685744206) (lf 110511187370119) (lf 110511187370119)) (lf 62126769446957) (lf 1744981) (lf 14020102025498824900700)) (node (lf 3691175943) (lf 101167352135846) (lf 6241820701) (lf 3309867)) (node (lf 720662262378037388) (lf 68723839311925) (lf 1117024664621465800) (lf 3539291)) (node (lf 11342766217) (lf 58829979607051) (lf 16175177905) (lf 1572928))) (node (node (node (lf 11476787339) (lf 131957099724906) (lf 11476787339) (lf 11476787339)) (lf 63225475784723) (lf 14832803989) (lf 8658034801)) (node (lf 88520954929289) (lf 66524816023593) (lf 1135028616360984732) (lf 3473719)) (node (lf 270365) (lf 12953518256) (lf 15906726059) (lf 3539303)) (node (lf 58827831861259) (lf 1679437) (lf 134156727894226) (lf 128653061865496))) (node (node (lf 5301985295) (lf 133603213598867) (lf 5973286937) (lf 3482023)) (node (lf 1946378251) (lf 106115288604825) (lf 1892455) (lf 3440961)) (node (lf 12081004712) (lf 113812943986823) (lf 13429788191944845393964) (lf 3457393)) (node (lf 7315234859) (lf 43435743043599) (lf 139104933028083) (lf 105564793733166)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 63227623530515) (lf 136905641238745)) (node (lf 14161436819) (lf 31339772796967) (lf 121510733373595) (lf 3178789)) (node (lf 981870491076804746) (lf 12550750362) (lf 66527500755017) (lf 3539279)) (node (lf 1035927981128999046) (lf 15638077641) (lf 1080992568866095278) (lf 3359103))) (node (node (node (lf 109962438312073) (lf 138552290541646) (lf 109962438312073) (lf 109962438312073)) (lf 106114751783085) (lf 6241853525) (lf 139104664527069)) (node (lf 100615582834823) (lf 1515577) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 990878240020267148) (lf 95509714816837451367415836) (lf 1117024664621220008) (lf 3375457)) (node (lf 15637815465) (lf 120410416455883) (lf 1085497268139327664) (lf 1917034))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878437907) (lf 14564253847) (lf 8657969217)) (node (lf 119307817394325) (lf 106115288719541) (lf 1585337443753328720) (lf 3277113)) (node (lf 4362346525) (lf 696397) (lf 15772442827) (lf 3342697)) (node (lf 102816082665643) (lf 6241787981) (lf 2007157) (lf 138548666662936))) (node (node (lf 113261375774854) (lf 1482805) (lf 14564368537) (lf 3227913)) (node (lf 3959644179) (lf 7084382990303170461848) (lf 1612345848116068390) (lf 3547567)) (node (lf 56628540153895) (lf 13893165191) (lf 139104127639725) (lf 3391859)) (node (lf 7315365933) (lf 1504245711217672206) (lf 139104664576181) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae3d882350f6d 0xda2436c41107f1 0x304005486f873a 0x1a4e3d0869290e3) (w 0x11e43ea48738de6 0x1bca43bc51910eb 0x11e43ec48798f42 0x41c0a4487b90c2)) (q (w 0x212440f815d10fb 0x220602b807a90ff 0x1bf2441c1eb0015 0x11e43d646fd8cf6) (w 0x21d643a8852910b 0x1bdc443c7910f1d 0x222e44287c49113 0xda2446c39d0915))) (q (q (w 0x1e8435c488f8906 0x1e3c3c887429123 0x224e28c86168f1f 0x22564208107102d) (w 0x53444bc6930e7d 0x19f43cf864c9133 0x1cfa44dc78d0cfb 0x1e843cf489d8f42)) (q (w 0x2286326889f8e7e 0x1e8437048a389ca 0x229633b87528dc3 0x226c44948a78a02) (w 0x1ae643c86b89153 0xae2455c3c90941 0x1e843b948ad857e 0x16c00548af8f3e)))) (q (q (q (w 0x1a7633d869c9163 0x1a8c459c78b0ed5 0x22cc38248b58aee 0x862459c3610aee) (w 0x72418f48b78306 0x22ee10d80f31173 0xd4245ec8910ee5 0x12c43f748bf846a)) (q (w 0x226c30d48c1908a 0x230e3d4864c9137 0x1a62462c69b0cf2 0x1fba463c6bf0ef2) (w 0xca43f448c98652 0x2b415c48cb869a 0x233e060846a919b 0x574468c1070295))) (q (q (w 0x23560e9821a91a7 0x139446bc6150b61 0x1bcc39f877306a2 0x236e1be87bc91b3) (w 0x1b2246ec2770015 0x98c34f86c98f26 0xb2c15348df82de 0x238e195834a91c3)) (q (w 0x16b2472c2990c15 0x11aa473c2330a46 0x11aa474c395073a 0x231c0a548eb8a26) (w 0x23b61498278918f 0x1bca477c2050c85 0x1e2c34248f18dc2 0x23ce242862e8d0b))))) (q (q (q (q (w 0x1d0247ac2f102ed 0x1d1247bc7990f36 0x23ee37d88f98e8e 0xd7238dc7790e35) (w 0x1d1c38e48fd848a 0x1b5247fc6c10e3b 0x225c27146758cea 0x1e643cd86f48dab)) (q (w 0x44408a800a9203 0x2416089800a9207 0x1e843974907821e 0x1b92484c73f0e5f) (w 0x1e6c371490b8cf2 0x1cd2486c6950dc7 0x240c40a490b9216 0x19cc385490f920e))) (q (q (w 0x2a488c6a906c2 0x1e943264913885e 0x191c104835a8f4b 0x23d617b88f4922b) (w 0x245e26283bf0949 0x118a23fc47f111d 0x19dc35f488f885a 0x246e15f82aa9233)) (q (w 0x48609180090241 0x48e411859d0fed 0x1bcc369c7a10da5 0x247612683108fef) (w 0xaac36cc6790db1 0x19d434b491f8d36 0x1a6c36c82ac9243 0x1afc3bc87a68db3)))) (q (q (q (w 0x249610e89238c9a 0xd6a361c67b0d85 0x13141b44927847e 0x24ae3cd87989253) (w 0x18aa33cc6790d35 0x6e40bb492d890a 0x1b743ca86a0925f 0x8fc0bb46dd82de)) (q (w 0x99433686ca9263 0x1c041b0466d8d4a 0x24d617b81769267 0x19ce0b786730d51) (w 0xa261b082890e16 0x18aa354c3cb0949 0x90449849378bee 0xd5c100831a9263))) (q (q (w 0x18bc2fd892e9273 0x16418d492f8c56 0x224439f493b863a 0xd3a49fc21d127b) (w 0x79c005494191f6 0x251621784669287 0x176245ac8b502dd 0x1e8438b49478bee)) (q (w 0xff44a4c73f0e2f 0x25363cd87309297 0x253e32a864f105d 0x254642a852b10c5) (w 0x1a624a9c5f70c4d 0x255e1fe89558e36 0x25663308659105d 0xd6a4adc6591019)))))) (q (q (q (q (q (w 0x1a640a6495d8486 0x1c6235fc6bf0cee 0xf2c25047198f22 0xcac19487f492bf) (w 0xd3c43c879e92c3 0xca43f548798c9a 0xcf442e4963902e 0x146427f49658fda)) (q (w 0xb7636e82dc92cf 0x214a36ec2950155 0x1afc10e49698cb2 0x205c07c87ea8d7f) (w 0x1a6c3a387a892d7 0x1ea6462814c8d37 0x25b632e865910c1 0xae24b7c2670635))) (q (q (w 0x1dda4b8c0bb04e2 0x1e843b049738cee 0xccc0e983128ec3 0x5c40ba83008f43) (w 0xc7c04d827a92eb 0x1e443c049778636 0x129c1f383d28f03 0x9c418e49798946)) (q (w 0x20140c1884092f7 0xe9c213836892fb 0x26063c6861c92ff 0x5da4c1c2930639) (w 0x1bcc1a649858402 0x26263c98662930f 0x262e0b780030d3e 0x1dfa4c6c1cd03aa)))) (q (q (q (w 0x74c10f477f8f36 0x216c1658828931f 0x86c35c834e9323 0x199433180028d73) (w 0x199649587748cc7 0x1f723bac5e10b95 0xc4a4c9c2c90596 0x9141ab499591e2)) (q (w 0x207c0e987fc932f 0x266604a800a8ffb 0x18ea33dc67b0dcd 0x60c28046e78bc2) (w 0x267637087969337 0x1b5a4cfc4bd0c6d 0xb2c1a846d78cee 0x19de33b86f89343))) (q (q (w 0x1dda37cc5df0c81 0x177c32246778cee 0x130626089288eef 0x10bc25349298942) (w 0x114430349a38232 0x269e3fb82a8934b 0x119623f80bd08c9 0x1be24d4c2970c89)) (q (w 0x1d9237cc5c70aca 0x1b5c3a949ab8ef2 0x1d4e12d83108daf 0xd5a3b1c79b0ec5) (w 0xa5c13d49ad85ca 0x16f62de8588935f 0x191a4d8c4e90aa1 0x19ec18749b38aca))))) (q (q (q (q (w 0x22f645e821a936b 0x191a4dbc183054d 0x1e4c39249b988aa 0x20fa4ddc7010e4b) (w 0x8d43e049bd8bc2 0x270643587c0937f 0xae24e1c5670c79 0x182c2ec49c5849a)) (q (w 0xb3e167882e938f 0x6862ce85990341 0x11b423383970705 0x272e21684a69393) (w 0x1d424e6c5670b5d 0x9f415c49cf8f22 0x274e1ba836893a3 0x11b24eac3330fc9))) (q (q (w 0xda24ebc029005a 0xb420249d9889e 0xefc1b449db804a 0x27761bf846c877f) (w 0xc0a4efc24d0579 0x74c40849e182e2 0x158c2c984f293c7 0x18bc14c860889e7)) (q (w 0x5c412449e58c4e 0x13a441442498496 0x1be42a5424b904e 0x27a614982fe93cf) (w 0x189c31581c30a75 0x27b60df862e93d7 0x86a4f7c9ab0a9d 0x6d40ce49f19232)))) (q (q (q (w 0x27d615e89f38572 0xd8400189890e01 0x26262cb84f08e03 0x9644c549f78b36) (w 0x18409b49f9849e 0x27f64fb85d893f7 0xd6c1ac81bb0601 0x280627385d893ff)) (q (w 0x1902501c2730579 0xda42288a058b12 0xafc28b8628940f 0xc8a504c2ab09fa) (w 0x24440b74a0b84e6 0x28362c787b89223 0x19844184a0f9382 0x25042704a118ca6))) (q (q (w 0x134c1b384d49283 0x13563a3877a89a7 0x233a3bdc42d08cd 0x11542eb48cf88fe) (w 0x285621584a31427 0x285e29a84810c4d 0x286631381c30c55 0x286e236839708cd)) (q (w 0x2a336c66d02dd 0x287e0628a1d818e 0x128a510c89709c1 0x1772511c4a707ce) (w 0x1e6c34a4a2584e6 0x28a62f0889a944f 0x1e8a515c8a109c1 0x19342498a2d929a))))))) (q (q (q (q (q (q (w 0x28c632984af145f 0xeae1d583b30e01 0xf4a1d9c90d0625 0x243625184a100b6) (w 0x28ce15489210299 0x28d632a833d0699 0x28de14b85d30c0d 0x28e62a8830d0b99)) (q (w 0xd6251dc5670a95 0x289c3984a3d82c6 0x41c24b887d0e63 0xec407d8496944f) (w 0x1d943bc8732947f 0x1de614b831a8ecb 0x29060a5889709c9 0x125a521c0f90291))) (q (q (w 0x24242704a45895e 0x1a6c0a54a47892a 0x1bc438a469b8c9a 0x292600183bb0ce2) (w 0x176226ac4d50e89 0x10542d5474584e6 0xbe40bb4a4b8a36 0x293e20885aa949b)) (q (w 0x1392505c1eb1415 0x11e42704a51881a 0x29563d1864c94a7 0xaea52bc4bd1455) (w 0x28aa52cc19105d6 0x1e6c3d14a5b895e 0x18dc3ccc64d0f32 0x1c2e38583608f47)))) (q (q (q (w 0x18e252ec2e502ed 0x240431e4a5f8f2e 0x1e7c44e84de94c3 0x22760f588dc8f3f) (w 0xc54531c67b0f55 0x1bfc36d4a658c9a 0x193415487ab0db7 0x118c01584668dff)) (q (w 0x29a60b08a2a94cf 0x29ae533838308c5 0x225c0a54a6d88de 0x29c620885ae94df) (w 0xae4539c0290339 0x5cc5394a75856e 0x239430582b70572 0x22be457864c94e7))) (q (q (w 0x13ea53bc2ed02ed 0xb9415b4a798a32 0x29f604c82b894f7 0x29fe2fd826b0bb1) (w 0x189a382c70506c1 0xf1c2b14a818a56 0x19062fb86409507 0xc52542c6230571)) (q (w 0xdac2344a87820e 0x2a2e0df853a9513 0x18ea546c1b90a75 0x41c24b4a8f8bbe) (w 0x2a4e02383bc9523 0x1282384c70906c1 0x139c2eb4a958786 0x177414b860a952f))))) (q (q (q (q (w 0x275c15d4a998bae 0x22ce0fe88b29537 0x17c23c7c78f0c2d 0x6a42944a9d8f0e) (w 0x193254fc4fb0a02 0x26ec1b0479f8f3e 0x252e4a584e49377 0x128239ac7470e69)) (q (w 0x46c2534aa1889e 0xc44531864c9547 0x1c6638c875094c7 0x138a3a8c24302ed) (w 0x12bc44fc64d113e 0x2a9e0798494954b 0x28b63268a2d0929 0x2a554c1c306ad))) (q (q (w 0xdf42314aab812e 0x2abe1b583fc955b 0xada558c2c906a1 0x18aa559c2b90052) (w 0x24c36e4ab585d2 0x1b761a189c08127 0x283a449c6571125 0x2fc52c49c18686)) (q (w 0x239e32b88e6941f 0x23624a0c6611281 0x19bc00148d98cb6 0x19c633880028cdf) (w 0xa333c6670005 0x19ac00146698cd2 0x19ae34f816e8007 0x5ba34fc6a102dd)))) (q (q (q (w 0x1a940b746a18d46 0x5be353816e8d47 0xd82148c6d10521 0x1c1c1b046a58e06) (w 0x1a9e3d5864c86c3 0x1a3a326c7a70c99 0x1e6c148468f8f36 0x1a263c886888523)) (q (w 0x1a42345c7470d15 0x1e4c3a546918e8e 0x1c0e3c9870c8da3 0x1aaa340c7930d01) (w 0x1e4c35946ab8f26 0x199e3ca86668d67 0x1a9234fc7950d3d 0x1e2c33f46a58f2a))) (q (q (w 0x19a63c586688cff 0x1c12350c78b0d41 0x1dc439147058f16 0xe3b880028e0f) (w 0xd82351c7710d45 0x1cf439443618ee2 0x19be39e866e8e1b 0x1ac2384c73d0e11)) (q (w 0x1bc436746b18de2 0x19c637886708d9f 0x16f2378c44d146d 0x195447145bd87da) (w 0x1ca63298a5a8e47 0x2a39ec6531549 0x23b23a3c09f0702 0xd1430c474b8562)))))) (q (q (q (q (q (w 0x1e342d686390ee3 0x295433e89731256 0xca41a6478b8c9a 0x1e4e1c689108f23) (w 0x1e5628f85211221 0x27d23cdc05903d9 0x47a3d3c0070132 0x27418e47ab80b2)) (q (w 0x23b633e86f291c7 0x5da51bc8af0b5d 0x19bc3664a59848a 0x2a961218a5894b7) (w 0x112c5094ab78b7e 0x176422685dc9427 0x2aee4aa814a9573 0x26ac3264abd87fe))) (q (q (w 0x2b0619d8672957f 0x2a5a561c94d14a9 0x25cc2d74a978836 0x2b1e338874e958b) (w 0x176a564c8ed06a1 0x9345004acb8836 0x2b3612688ac9403 0xada51bc567146d)) (q (w 0x106c2514acf8366 0x2b4e218846c95a3 0x52256ac38108d9 0xeaa56bc8c30cf2) (w 0x1e5c31d4ad98842 0x29361798a4c95b7 0xffa476c8ed0699 0x170c31d4add8e36)))) (q (q (q (w 0x245447a83588b87 0x2b86056846a95bf 0x171a466c24d1199 0x19c43af4ae38bbe) (w 0x15d4384876c95cb 0x1d6c292476d83fe 0x1b1c11d4ae78d3e 0x15c448846c78d3e)) (q (w 0x9342e44ae98ae6 0x2bb62b7891095d7 0x1912577c8af0b55 0x106c2334af18c02) (w 0xd4433b85b095e7 0x3ec25984948cef 0x1e9e04f87a68967 0x11b257ac2e71479))) (q (q (w 0x1c3c1b94af7804e 0x152c0fb857895f3 0x2bf64dd842495f7 0xdca517c3b1145d) (w 0x10443cf4373802a 0x2c06338871095ff 0x2c0e26584cd06d1 0x1dba582c93506b9)) (q (w 0x5841a64b078ce6 0x2c2e2b386369613 0xdac586c41b08c5 0x10d2587c86d0926) (w 0x2c4623584630132 0x19c22bac76b0ae9 0xdcc1fc4b1380e6 0xa2c2f9437387f6))))) (q (q (q (q (w 0x10a42eb4b158c3a 0x2c5430b4b178bfa 0x2c66061846a962b 0xf4a58dc5ff0bb1) (w 0xa841304b1d87d2 0x2c8604c800a963f 0x1ce63828739097d 0x2a4e1fe8a9307f1)) (q (w 0x22ca591c0c715a9 0x14642d585b107ca 0x2c961b5846a9167 0x2c9e1f283db0a95) (w 0x118a594c6730ebd 0x23dc2704b2b86f2 0x23ec27048f78c76 0x2cbe5098a98965b))) (q (q (w 0x272a598c5e11615 0x23d451e4b33822a 0x2cde04980ec966b 0x62a59cc3a907f5) (w 0xc72357c66f0d5e 0xe042354b3b822e 0x2cfe36a8148967b 0xc7a5a0c24d0551)) (q (w 0x2d160f58b438226 0x2d1e06080bd0015 0x18ea5a4c32b10f1 0x27c4714b4b8c26) (w 0xb5c11c834a91c7 0x18ec2f685eb15d2 0x78c18f4b4d8c7a 0x2d462b885aa969f)))) (q (q (q (w 0x172a5a9c0ad15e5 0x2d5e1268b558836 0x226a5acc3a90949 0x9cc15b4b5b8bbe) (w 0x2d7e3bb889a96bb 0xda25b0c95507f5 0x76a5b1c4c70986 0x2d9635086b58d6a)) (q (w 0x97c2e54b6783e6 0x2dae208889e96d3 0x279a5b6c2e906ad 0x128c252841b0752) (w 0xaec149827c93cf 0xafc1a84b6f857a 0x120423e836896e3 0x2dd60638b3c96e7))) (q (q (w 0x121e244848706d1 0x21be22783eb10dd 0x2dde1b2853113c9 0x191a5bcc6090c55) (w 0xbec3174b7b8afe 0x2dfe195834c96fb 0x2e06235850b0575 0xd3a5c1c1110945)) (q (w 0xacc0cd4b858656 0x11ac28a8029036a 0x180c17186288337 0x66e0cd862e8567) (w 0x180c3224b8786f2 0x2e2e2be86469713 0x2e3633586b303b1 0x2e3e3d287810b8d)))))))) (q (q (q (q (q (q (q (w 0x25ec0054b9189d2 0x2e4e13882bc92f7 0x14bc5cac2ed0c5d 0x2e663018176972f) (w 0x2e6e29d81730c11 0x2b625cec53502ed 0x9c40054ad9883a 0x2e861338176973f)) (q (w 0x2a142ec4ba38326 0x2e9650c8176950b 0x2c3e38b872f161d 0x5225d3c58d09e1) (w 0xfa42504ba98166 0x13143204bab87de 0x10b45d58b72975b 0x2ec6139831c975f))) (q (q (w 0x2ece2fd826f0bb5 0x2eb65b98baf1759 0x190a5d7c58702ed 0x160c3214bb58bee) (w 0xda42c08640976f 0x158a320c42b0982 0x9cc53a4bb989ce 0x2ef60a384949777)) (q (w 0x2efe1b2860113d5 0x171c2e682850be9 0x2f062bf8642850b 0x18b2578caf106d1) (w 0x2c425e1c5df057e 0x19225e2c36506ea 0x1c3c1b84bc78de2 0x2f2627e86a50036)))) (q (q (q (w 0xdc438784130d49 0x2f361b284d09797 0x2f3e11b82390ce5 0x1486290817f09f9) (w 0x2a5e8c28111bd 0x13ea5e9c1190236 0x8ac2d64bd586d6 0x2f5e31483570a2e)) (q (w 0x2a725ecc2e906b1 0x26c2514a9d8e12 0xa3c2208a9c97b7 0x2f7e08d8a0a97bb) (w 0x2f8621880c508cd 0x10a42fcc5f90bad 0x18f45ee863697c7 0x2f961eb870097bb))) (q (q (w 0x9825f3c731029d 0x19a435a4be98d96 0x1a0c03c46b583ea 0x9342e64beb8cd2) (w 0x2fbe384878697db 0x2e0a5f8c1d70aa1 0x112421a4b838866 0x1e3e3c784e497e7)) (q (w 0x18ba5fac5810c8d 0x16225fbc52f05fa 0x16a41a84bf986ce 0x221c37984e50c3a) (w 0x230c3d2867d11f2 0x2fee26a85b08b53 0xc4a5fec8dd0639 0xdd4231490b9216))))) (q (q (q (q (w 0x29341ac4bff885a 0x300e301862a9803 0x2ada602c0b31465 0xc4a55bc5ff0c7e) (w 0x160c5264c078cf6 0x302e17c862e9813 0xd5a606c2090c85 0x11443044c0f8456)) (q (w 0x91a609c6291823 0x2ba260ac17302ea 0x125260bc5ed0bd6 0xa45904c1981fa) (w 0x306e1bf846a9643 0x307633586b303b9 0xa2260fc1e7063d 0x6ac0fd83e30886))) (q (q (w 0x2032096c12f025a 0x2abc235412f85b2 0x2032144c71703f7 0x29845c243e388f2) (w 0x298623889108887 0x2abe07f81030ce1 0x308616983370699 0xcdc1a6828b0c75)) (q (w 0x8b4118866a9847 0xcac4ca8b84984b 0x274e4e9846a984f 0x30a608081050cdd) (w 0x30ae19282d10699 0x30b6116823102dd 0x175a617c117063d 0xd6a618c4510892)))) (q (q (q (w 0x2fbc58a4c3382a2 0xbc61788358962b 0x230a5f7c2770639 0x17ec2ec4c358cc2) (w 0x2a5c51d4c3784de 0xc7c04d831a952f 0x30ee39f84e09873 0x52a61ec0fd0f41)) (q (w 0x70401f4c3f81f6 0x26744e1403f81ca 0x128a072c3330f42 0x5e410e47a18982) (w 0x27945cd89ea933b 0x2e6e2f3891093cb 0x18b2620c5650a99 0x1a84389462d8bbe))) (q (q (w 0x26664cc84669887 0x2c862318b2108d5 0x22f236bc6d70a01 0x128a45ec9cd03a6) (w 0xd3a622c369089e 0x2fcc2354995932a 0x175c14b8278988f 0x8140bb4c498bba)) (q (w 0x31362b786389897 0x1772627c42f1391 0xa5c2ee4c51885a 0x262a629c42d0bae) (w 0x9e42ee4c5583ea 0x311262bc42d18a6 0x2b1c2774c459446 0x2774224846a958f)))))) (q (q (q (q (q (w 0xde41b44c5986fe 0x5cc0da89d098b7 0x262a4e8cb6f033a 0x134262ec18502fa) (w 0x19143218c5f87de 0x318e27485c698c3 0x172a632c6b30cd5 0x1b0c10c4c678efe)) (q (w 0x31ae12d82a698d3 0xd5a558c2351561 0xe642354c6d8486 0x82c02f4c6f8742) (w 0x11bc5924c71840a 0x155c378864298e7 0x186263ac31f063a 0x9343ba4c778bc2))) (q (q (w 0x119c1bc8c4498f3 0xde42354c4588da 0x31f648b836898f7 0x1ed263fc48b08cd) (w 0x7444c54c8192c2 0x8242c44c838396 0xc3a642c3570c86 0x191a643c24f065e)) (q (w 0x5e44ef4c898b0e 0x322e274884293bf 0x1722646c4e9108d 0x17dc3a24c8f89d2) (w 0x2dcc2be86429923 0x2f040bb4c938bee 0x18ac50c8293192b 0x324e2fb85d91926)))) (q (q (q (w 0x1ea264bc0770f71 0x248c10f4c998166 0x326e03b87a89247 0x2ac264ec7291049) (w 0x5743db4ab18cbe 0x32864db87b0993f 0x1f9a651c42d0bad 0x1fba652c81301f2)) (q (w 0x1382653c81b01f2 0x197c4314ca9897a 0x32b620883fa9957 0x52a657c2351045) (w 0x19745274cb18d3a 0x26d64da86a6949f 0x1dc4114cb38656 0x32de33786b6996b))) (q (q (w 0x166c0cf4cb983b2 0xa2439f419f8452 0x32f60ef81769977 0x10d265fc943063d) (w 0x181a660c49d0896 0x191c661c64308aa 0x176455c88e4998b 0x33261cd803c998f)) (q (w 0x330e2bf8cc316f5 0x3a24dcc9b90c0d 0x16442c44ccb806e 0x191432181ed07de) (w 0x16440f648ef91de 0x115432382050b12 0xc6a666c8ef06ce 0x26e43024ccf8526))))) (q (q (q (q (w 0x12bc25887f48c0b 0x33460ef87b09373 0x1f22669c2df02ed 0x1f4a66ac7f308f2) (w 0x14f266bc84908f2 0x12c43f14cd998de 0x33762c3864299b7 0xfea66fc3b107f1)) (q (w 0x10c44e44ce18762 0xdac56e873299c7 0x65415e47338926 0xfe1d1803e95bb) (w 0xd8c1b3843518fd 0x334e1728cd298ff 0x26e43f484bd1095 0x20ee4de883a9373))) (q (q (w 0x17842f2879510a9 0x339e2f0885899cb 0x33a63e385e10f85 0x2e9a675c44f0c89) (w 0x30c454c4ba78b16 0x33be0dd898499db 0x1622678c4e9100d 0x177c5654cf387de)) (q (w 0x33d617c835c9597 0x33ce3218cf30c89 0x33de2338a670191 0x2c0c1f584c109a1) (w 0xe845464cf988aa 0x18ba67dc6290c56 0x18242288365151a 0xf7c3c94cfd99f6)))) (q (q (q (w 0x16ac0fc81ab050e 0x19442d686390c6e 0x33fe20884e28f27 0x8d4680c5190b59) (w 0xa040438b1e9a07 0x3416381866a963f 0x191a683c57b0c8d 0xfea67cc64319f2)) (q (w 0x34261d888c30e3a 0x14f2685c05b0239 0x190a29ec5bf0b1a 0x19845344d0d8c06) (w 0x29543b1854c94d3 0x4c40b24d0f83a6 0x344e1d884969a23 0x10d458880070705))) (q (q (w 0x19442b38aee9a2b 0x70c1d0853e95df 0x74c2a641c38c4a 0x345e1e6800a8c4b) (w 0x49268cc4a90c8d 0x19644344d1b80b6 0x166429d4d1d8ca6 0x229c3264d1f8b1e)) (q (w 0xba431748a789d2 0x904172835c9a43 0x174c04f827c9a47 0xec442e4d25852e) (w 0x34a614b82b69a4f 0x29aa695c7730b55 0xd5a696c4630732 0x8fc1ab4d2f9262))))))) (q (q (q (q (q (q (w 0xadc04b827c9a63 0x63c0bb4d338576 0x34de0168cc89a6b 0x34e601a80c101dd) (w 0x18ba0a9c1531751 0x2aaa5d4c4630732 0x34ee18e831f03ce 0x3ba69ec2fb06b1)) (q (w 0x200a69bc46b1a6e 0x19c269fc80b0822 0x16f26a0c70b00d6 0x27466045bd8412) (w 0xbc60b182f09983 0x2e1269ec1631a79 0x19444e64b858caa 0x1b9e32786e6939b))) (q (q (w 0x2b724e1c6511385 0x193c6104add818e 0x33fe32e8cfe9843 0x340a6a1c1751985) (w 0x19845844d038cae 0x2ea62408ba89613 0x22a2072c65101c9 0x193c51448a98cae)) (q (w 0x2bfe32e8afe9453 0x1e3a611c6551845 0x178c672478f8cb2 0x1e2e327878a99cb) (w 0x1f603e800500fd 0x2f1203fc65d1495 0x195c5984a4b8902 0x2f162628b8a9663)))) (q (q (q (w 0x2d22613c655184d 0x19546594b498caa 0x22f632888bc9967 0x21e2459c6571165) (w 0x8142c44d458652 0x25d64ba83569a8f 0x352602d849f07a9 0x2bda4e3cab9138d)) (q (w 0x6545b74af78046 0x14003811c9a97 0x35360ff8910823b 0x1ec26a7c4e909f9) (w 0x23e42704d518b22 0x355616f83569aa7 0x355e13e80070339 0xaea6acc38308d5))) (q (q (w 0xb8c53b4d5b8046 0x1c6638c83fc94ef 0x357642a851910d1 0x149a6afc0470cdd) (w 0xa5c15c4b299652 0x14644324d618c52 0x146442d4d6390a2 0xec424c4d65909a)) (q (w 0x35a61d885509acf 0x2d826b5c44d08cd 0x43c0054b618762 0x35be1218b6c9adb) (w 0xc726b8c0950639 0x5d44b7879b8f36 0x26b612289ac9ae7 0x331a6bac0c30571))))) (q (q (q (q (w 0x1d942a84d7784e6 0x35e62c186468ecb 0x35ee4e3819309e1 0x2eda6bec27316ba) (w 0x2d72302c5830c0a 0x217a6bfcbbb0366 0xd5a6c0c8630bc2 0x1bb26c1c96f0442)) (q (w 0x178440646ed8d46 0xbe412083569b0b 0xc7c02d811e9b0f 0x146430c4d899872) (w 0x36362168a669b17 0x3de07b80f50ce1 0x12926c7c0b10ce1 0xf345514d91822e))) (q (q (w 0x2a3e547862a9b27 0x19964e186651399 0x34826cac2730635 0xa415c4d9788de) (w 0xae26ccc27316ba 0xa601481911742 0x5da6cdcbcf0e15 0x33043224d9d9272)) (q (w 0xe5c4ec4d9f8de2 0x181a6d0c46708da 0x2fe66798cc517f2 0x2eac2c44da38532) (w 0x362624f8d889b4b 0xd626d3cd1106b1 0x946ad4da982ca 0xe7c1ce862e804b)))) (q (q (q (w 0x9cc13386089ab7 0x2fe41048cc49b57 0x36be1d484a69b5b 0xaea6d8c0c50571) (w 0x1b9a5d1c2b91746 0x18ea373c64f0f32 0x3482565c4951596 0x36ce2998c139826)) (q (w 0x2b6a6dac0c70575 0x30443174adb8cfa 0x96c1544db78c52 0x166c2ab81ec9b73) (w 0x1744e54dbb840a 0xbfc3154dbd80b2 0x77e0ef8c3885ff 0x36fe41a81831005))) (q (q (w 0x1ecc6e0c1830f79 0xaec05f81649b87 0x371607c87e8817f 0x18a26e3c14b11a2) (w 0x2e641ab86430b76 0x16ee1ab8243132e 0x1efa5ccc5f70c51 0x372e10f8dc983a6)) (q (w 0x37126e6c4e91081 0x30242dd4dc5820e 0x289e1d88a269813 0x2c42526ca4d0b75) (w 0x10640b283950992 0x163c1ad83eb176a 0x188431186010b7e 0x90c2dd82fb0c86)))))) (q (q (q (q (q (w 0x30243238c09149a 0x16ee32c889e8833 0x293632c84791455 0x1f8a604c6591145) (w 0x2cc3ea4dcf81f6 0x253451f4dd18306 0x37560c186be9ba7 0x375e10d88ff07f5)) (q (w 0x37662b283a90a9d 0x1a9a6edc67911a1 0x60c4294c6998d2 0x36842514ddd901a) (w 0x223a6efc42d1446 0x223a6f0c3990742 0x22626f1c395073a 0x379e67f8de580ee))) (q (q (w 0x31526f4c6510c99 0x37ae10e8219008a 0x238427e85df1401 0x221c33a89cf0c32) (w 0x37b61378b1a9403 0xd3a6f7c1e31b29 0xa2c0b74df1846a 0xba415b4df3834e)) (q (w 0x302e2978c0a9beb 0x21ae4df886b1055 0x2b226fbc5670c49 0x360c15b4df98596) (w 0x34c412081771742 0x7846ca4d8386ae 0x37f613985da9bf7 0x27826ffc09708cd)))) (q (q (q (w 0x12d438449e182ea 0x2c2616c8b089c03 0x2b02701c4db0c75 0x104c5a84ac1866e) (w 0x38165e7878896a3 0x381e25c84b50e15 0x17c61458e050be1 0x3802528c47514a1)) (q (w 0x17046994e018972 0x382e3a684ec9c13 0x2ca250aca1506d1 0x4c0c64e0d8362) (w 0x5da707c2190436 0x5c0c54e1183e2 0x385605b8c289c27 0x385e16682c50ce5))) (q (q (w 0x383e33586ab1c1d 0x62a70cc2d715d1 0x29ba70dc66b0d56 0x26ac2a64e1d81e6) (w 0x38863388e069c3f 0x388e238847515d1 0x28aa712c6a90015 0x261c33e87971696)) (q (w 0x10e421249878cfa 0x389e08186629697 0x15d2714c52b0c51 0x2b43d445758d42) (w 0x301e60386a68d43 0x2b2a715c15d11d9 0x8a2565c92b129a 0x2dc3314e2d82f2))))) (q (q (q (q (w 0xe961d2803c9c5f 0x194c08384af167d 0x38ce57e84949c63 0x366a71ac207026d) (w 0x12c460c4e378826 0x38ee0228bea9c73 0x19aa2fac43d0be9 0x177c5aa4e3d8d56)) (q (w 0x38fe2fb864496ab 0x227a720c6571b15 0xe2c2944e438962 0x19c2722c4fd0a02) (w 0xa9a0e8c74f03a2 0x2992723c2cd02f6 0xab2724c0ff04b2 0x262a725c21f028e))) (q (q (w 0xcc4725818102f6 0x3924532830f0206 0x19ec36d86c3190e 0x2dc4c54c878d4e) (w 0x3fc7134e49816a 0x38ba726c66b1c4f 0x12bc31d4e2f816a 0x26d60e989b49c9f)) (q (w 0x17d62e485f50b99 0x19cc368878909d6 0x17942e44e518cd6 0x394e3a6816f09d6) (w 0x19ba72ac22b0439 0x86272bc07100d6 0x27c13c4e598396 0x39762fe86449cb7)))) (q (q (q (w 0x16bc2d6838f0a4d 0x5ba293c1f903fe 0x13d428a4e5f9cae 0x41c5654e618b26) (w 0x1cc5574acb895e 0x399666382b89cc7 0x2b2a733ce011859 0x2a4248ec107123a)) (q (w 0x2c45574acb8762 0x1a94396847a9cd3 0x1cb60e9830e88f7 0x39ae67d829719f9) (w 0x2a2a736c4a91455 0x2a2e49b8b990742 0x2e6471f83a11605 0xe843154e6f926e))) (q (q (w 0x39c615986030a76 0x17ca58dc26b1635 0x17ce30c861d0882 0x15e2583cb070af1) (w 0x1d8c2a84e7387ba 0x39de2748e7594aa 0x19cc73cc75f1c89 0x39f60fe85749cf7)) (q (w 0x234273fc2351691 0x395c6164e8180ee 0x14643b88d009d07 0x180c69947718cb6) (w 0x3a1e2548b589d0b 0x1f8264ecc9d1061 0x296c1324e898596 0x21a4257884884cb))))))))) (q (q (q (q (q (q (q (q (w 0x7e00f80ec94b7 0x2d0a745c89909c9 0x1ca43dd4e8d83ce 0x19a4346810c9d1f) (w 0x1a363378c2c821b 0x992748c1e90f61 0x11bc61d42658116 0x3a4e25787ba9877)) (q (w 0xcfa74ac0f315ad 0x1bb6141833f8dda 0x19aa74bc33d0fcd 0xf5c1b44e998582) (w 0xda429a862e9d37 0x1ec465a87a89d3b 0x3a8667f87c09d3f 0x1ee2751c6530f8d))) (q (q (w 0x11bc5154ea59936 0x3aa620887c09d4f 0x80418f4eab8f72 0x24c43d84ead86ae) (w 0x3ac603487a89d5f 0xc72759c26f0f85 0x250c3d84eb58262 0x2b6e2578ada9287)) (q (w 0x4be4c9812f0f95 0xb3e4c982cf0f9d 0x21e275bc0770299 0xbd43154eb9846a) (w 0x317c5da4ebb8c06 0x17dc5d24c5f9c7e 0x22be45785b0974b 0x2ace559893b0015)))) (q (q (q (w 0xda275ec6610f6d 0x249275fcb0317ea 0x1c46a04ec18306 0x30fc210843907b2) (w 0xe3434e8495092e 0x227c3538a2b129a 0x350607d84b114aa 0x2e605c86670d0d)) (q (w 0x30b2343c2cb0f89 0x35043f64ec39852 0x1e6c18d4ec590b2 0x3b1e75588a28f37) (w 0x3b263e282cb0f65 0x157602e855d1639 0x29c258ecb9d06d1 0x1cf44124a71846a))) (q (q (w 0x29c426a8cfe973b 0x24422c80aa89ab 0x10445fd8cfe8123 0x29c674987c68157) (w 0x138a049c4590125 0xcf4431445994de 0x15408f4a6f8fde 0x1fbc07d884497f7)) (q (w 0x33fc47d88be9d27 0x3b2e331876891f7 0x1c2a766c7091859 0x24ca25bc4bb096e) (w 0x7c0ce4ecf88e2 0x3b4616b8ac0803f 0x2b5a769c33d0dcd 0x29c42704ed5820e))))) (q (q (q (q (w 0x3b66349873f1daf 0x301a76dc1931a65 0x84c4684edd83a6 0x230c5a48c070cf2) (w 0x309276fc1070656 0xafc15d4ee19c4e 0x3b8e10e835102f2 0x1b941a782130625)) (q (w 0x14ac3174ee58df6 0x18ec1f0876c8a57 0xf6424b46378c6e 0x12b452a889f129a) (w 0x3b9e6cc800a8edb 0x47a774cba114e9 0xc72775c005000e 0x7840bb4eed9742))) (q (q (w 0x3bc65608e069ddf 0x492779c0ad1935 0x1ed277ac005000e 0x41c3ff4ef7820e) (w 0x29e053813a9df3 0x216a77dc1b70575 0xa0c47047fd8ffa 0x38bc3ac4efd867e)) (q (w 0x3c067178c249dff 0x5dc781c57f1769 0x196c11a8df89e0b 0x3b7e32a8ede9e0f) (w 0x18aa75cc65f1d71 0x96c5314dab9b56 0x3c2e64b87b09e13 0x1252786c15f0f5d)))) (q (q (q (w 0x18aa56cc49715b2 0x153a787c2f50bf6 0x9bc18e4f119366 0x20dc2b388389e27) (w 0x3a2674487f29e2b 0x3c5e40182cb1079 0x1f9a78cc4c90c8d 0x57c6a24f1b82be)) (q (w 0x39bc3e14d458cc2 0x217425788429e3b 0x3c865cc87c29e3f 0x190a085c10b0cdd) (w 0x3ba791c31b0ba2 0x4240854efb9df6 0x291652283408217 0x14a274ecbbf1d39))) (q (q (w 0x1db4385452995ca 0x1c40a281470ce2 0x1744314414580d6 0x3c960ab87e495cb) (w 0x1f92543c1d3150d 0x12c451f4f278962 0x74c3b28a909e53 0x4141db84988ecb)) (q (w 0x206479487e29e57 0x3cb60c18d4e9e53 0x52a797c60502ed 0x3cce0ab8f3181f2) (w 0x217442b841910b5 0x3cde17d88f29e6b 0x20dc3f680771e65 0x55c6e34f339032)))))) (q (q (q (q (q (w 0x205441987e900ee 0x215c6c5885a9e73 0x362c40f4f3b909a 0x36fa6c5c8171036) (w 0x17fc5524f3d80ee 0x12c436a8c3e9e7f 0x3d066e487b48dab 0x55c3d74f438436)) (q (w 0x3d1e32c87c49e8b 0x21227a4c17519e5 0x216c43487f3187a 0x295c3d74c3d903e) (w 0x30fc79c4f4b8f8e 0x197432988629e9b 0x206c0e988569e9f 0x1f1c45e87c09ea3))) (q (q (w 0x208245ec7b50f7e 0x29645824f5391a2 0x30c59b8d7494b3 0x2cde03b8812960b) (w 0x325c1ab822b1179 0x30c15d48bd9d56 0x1b527abc1b31eab 0x55c5214f598822)) (q (w 0x3d767a687ae9eb7 0x19e479c8dc719b5 0x1f8a66dc8c3113e 0x19743e04f4d9e9a) (w 0x3d8607c87ae9ebf 0x86a212c7250849 0x329456b48c7918e 0x325c7558cda9ec7)))) (q (q (q (w 0x3d5c1ab4cdb92da 0x6cc1ab4f5785ce 0x18927b3c2bb1ecb 0x17fc6794f6989d2) (w 0xbc40bb4f6b82ea 0xc7449d811e9edb 0x3dbe0568ad69277 0x20aa7b8ca3d1e89)) (q (w 0x1f3a7b9c7d902c2 0x1f327bac15d02b6 0x3dde3e887d31d02 0x1f227bcc15b0f59) (w 0x29027bdc15b02ae 0x1f3403b841101f2 0x29063e487d90fa2 0x3df63e884791079))) (q (q (w 0x1eea7acc0771eb1 0x3e063da8f7f9d02 0x3e0e4248107103d 0x3e063a4869d1f01) (w 0x3a047c2c479103d 0x3dde66b8f7d1eee 0x3b5a445c88b09c1 0x11e44344f87891a)) (q (w 0x2cdc7a64f898fbe 0x3e167c287cc9e9b 0x20fa7c5c4bd0fe5 0x1fba7c6c7e7097a) (w 0x3e227c7c863097a 0x21a27c8c88b095e 0x3e447c34f8b9f16 0x3a3e74787c69f0f))))) (q (q (q (q (w 0x6cc0df8b5d1825 0x21ea7c8c2e502e6 0x13842718f7d0822 0x23f27cac8a11f27) (w 0x3c5441f48fd85ca 0x20fc78a863c9f2f 0x4f422b80a89f33 0x2b46f34457826e)) (q (w 0x2e9c53f81769f37 0x3e761218eaa94ff 0x1ac03880ff1c41 0x20e43d48ad7082a) (w 0x325c7558e8a9f3f 0x24dc1d08d1e9d17 0x326c7b14fa19732 0x3e8e63681769ec7))) (q (q (w 0xd5c1048f1902c9 0x111458a4fa586b2 0x22a420a83df110e 0x302451587a50a32) (w 0x18160ba8604962b 0x341a7d3c2471aa9 0x5dc16f8d731b4e 0x10643028ba1063a)) (q (w 0x13246d286469a0f 0xd646798d2502ca 0x9ac7d14da582e2 0x3ea62c68da794ea) (w 0x129c688cd110941 0x2c0638a9a9f57 0x10b41ac8fab079a 0x2a6e2c98a7504ea)))) (q (q (q (w 0xaec236802d1391 0x52444b8f929f57 0x225e25080f30952 0x37d47d6c50f0bb9) (w 0x2b962818ae49f5f 0x3ec66908507111d 0xaec7d9c51308d9 0x3ede22f85149f6b)) (q (w 0x328c7d8861f056a 0x3ebe2168faf15ca 0x129a7d6cfad056d 0x11bc7454897912e) (w 0xde42868a149f63 0xf1402d8fb1111e 0x3ebc7d68aab112e 0x28565918fb5015a))) (q (q (w 0x2aae107859f085a 0x3ebe1b2845114d5 0x157c47284550941 0x12827dcccc70bb6) (w 0x122c5b18c310abe 0x119c4e4811d06f6 0x3ee41588ddf08da 0x122a7dcc42d0b26)) (q (w 0x119c1bc850d1862 0x23927ddc2b108da 0x11544864faf9f5e 0x2aaa7dec8e506ce) (w 0x32c0ad8fa91536 0x10444514a9b841e 0x3ea61748fb89557 0xde402d8aa10915))))))) (q (q (q (q (q (q (w 0x377c23684670016 0x13c413a82b11646 0x3ea47de85d70bb6 0x32c54d82e9085a) (w 0x2a8621684a29537 0x116607984a908b1 0x223a7d4c4a70942 0x5241c186931876)) (q (w 0x225c07984a91752 0x31468b89cb0942 0x164c7d580ad018e 0x167a61dc2e5085a) (w 0x10b4172820f142a 0x32c54d89ad1876 0x34444e54a1582b6 0x2ea45f183bf085a))) (q (q (w 0x128254dc42d06b2 0x30c4509888f0802 0xba454d4be3885a 0x16642788be31532) (w 0x32c50a8595085a 0x18a4240853a942b 0x3ce254dc2e9156a 0x1d2434e8f4d10fa)) (q (w 0x2b47d88d2097c7 0x34945d48fab0a76 0x83c1748a751536 0xd5a61dc5930b16) (w 0x5dc0f285630412 0x81c09f4d118016 0x3ef60b28fb986ae 0xd8c0bb8359099e)))) (q (q (q (w 0xaec016846b0916 0x3e4a7dfcef5018e 0x3ee45f1c9b917c6 0x346c05684cf02ee) (w 0x2c68882bb078e 0x17540548fbf033a 0x162c1078a7504d6 0x10a42188c3b0b26)) (q (w 0x8341a98140878f 0x3cc59f4d1180c2 0x12a41a98f9d026e 0x2f8c0308d11041a) (w 0x83c4fa800b015a 0x1ee47c084e49a23 0x2ef479c4d1b9d56 0x1cfc34e872f1eba))) (q (q (w 0x26e45f18f930e92 0x11ac2378d1a8e5f 0x344406382bd005a 0x331c52e85610aa6) (w 0x2ef616f80a90b16 0x1cfc2728f8719ad 0x325c755814b0d26 0x2a0a5f1c13f01e6)) (q (w 0x7945f184cf07de 0xf442b141e580c2 0x80e10180670416 0x1ee439f848b0511) (w 0x3e4c1b18c971d56 0x80c5f184a9099e 0x1754158817703ca 0xb7c054872f177a))))) (q (q (q (q (w 0x106c2188429078e 0x30ec2c9858b0196 0x335a0f2c15b142a 0x3a2c7c28f891c62) (w 0x80e7d580ad1d56 0x325c755894b0f71 0x11b4233836b08de 0x80c7d785db0562)) (q (w 0x162c2c98c3b03ca 0x7960ad8a150196 0x80e1748c6d14fd 0x37d422e85091a41) (w 0xaea144c2e90572 0x2ad4314845d0a12 0x80c2cf82891a4a 0x141c231428985d2))) (q (q (w 0x187c7db43c79a42 0xad457285d7078e 0x80c2cf8fb51f5a 0x369a101c2e90512) (w 0x3b640a54289841e 0x2c1e78c7101e6 0x223401783630b7e 0x11bc01f845b0916)) (q (w 0xfe538888a805f 0x1841b184cf027d 0x8321e7c00b0706 0x7bc1b4858500ce) (w 0x3cc1e7800506f6 0xfc3a4869d0296 0x325c03e802f08d6 0x30f2017c243041e)))) (q (q (q (w 0x1a4c371873f14a6 0x291a0f7c9b90d2a 0x3ddc7a68f39020e 0x56c06589b903de) (w 0xf3e0ba8fa683df 0x163415b850f138e 0x4c41f3805e88b7 0x2f8c03e8201099e)) (q (w 0x5dc1ac806106ae 0x9ac0548fbf0016 0x10a421880cb08b6 0x56c101841b03de) (w 0x163450a81e5041e 0x1a747bb8e8a80fb 0x2f8c2548f930e92 0x2b4063800b00c2))) (q (q (w 0x331c52e850f057a 0x116e16f80a90b1a 0x38d2397cf531095 0xff43dc435386a6) (w 0xd8c29f851506d6 0x3aac64b8be3099e 0x14fe01f873f0e2e 0x1d1c523cc6f0a29)) (q (w 0x14fc033806106d2 0x175415782b102ee 0x1f416f80a908b6 0x10a421880cb0b1a) (w 0x56c101841b03de 0x1f650a81e5041e 0x5dc0548cd9005d 0x331c16f82af0562)))))) (q (q (q (q (q (w 0x1f42cf84f10512 0x106c218842903de 0x56c0f282030196 0x22f2017c20f142a) (w 0x118a03ec58d03ca 0x176c286860b08a2 0x1f416f8fbb198e 0x83c0f282030196)) (q (w 0x30c4535407d805e 0x1f42788a9906ca 0x83c0f28203005e 0x325c44c803e805f) (w 0xfc7c087b880fb 0x7be0ad80cb03cb 0x80e64b8c0f0d7d 0x163403e8fb11815))) (q (q (w 0xb940c982bb015a 0x3a2c5d385dc80fb 0x29ec497846f08ba 0xa2605682e502e2) (w 0x116e692845d1569 0x3a2c1228533038d 0xe0c01d846308de 0xa2415a845b1752)) (q (w 0xee17280ad018e 0x6e4144cd250c51 0xec15c82bb1f56 0xbc0f2807d05ca) (w 0xbe50a815b0196 0x1eec3da8a870f7d 0x3b5c01dc7490cf6 0x2084083884a80fb)))) (q (q (q (w 0x3484237807c83cb 0x93422d8ba91a3e 0x1654107859914ea 0x14fe23c87c488b7) (w 0x335235fc15b00fa 0x1afa3a3cf851eb6 0x166453a86bf849a 0xbc2ca8a15041e)) (q (w 0x56c50a802f08b6 0x226643e87ba88b7 0x3efa45ec53f1dad 0x3494054858f1536) (w 0x16640ce89dd18b2 0xae413a826b0576 0x2854065820f08b6 0x1664017445b805e))) (q (q (w 0x29fe2788cc694bb 0x29fa541c061027d 0x116c17482b114ba 0x1eea52ec02f0b2a) (w 0x1afc7324a7f820e 0x29742cc84f1142a 0x116c174802f0b2a 0x13c422e85dc88b7)) (q (w 0x5c453d8193125e 0x2db235fc59505ca 0x1f42378d21037e 0x1f62ca86bf049a) (w 0x52435fcef70f75 0x22f43a4869d14bb 0x28540ad80ad00fa 0xb947b3845b005e))))) (q (q (q (q (w 0x35ec53d402f88b6 0x35fc1ab407d82e6 0x116e6f78cd30b26 0x37ec18e80951439) (w 0x9cc22d8d7302ee 0x35dc28784f0917b 0x9cc15c8a0305d2 0x289245ec45b117a)) (q (w 0x13c46908a1588ba 0x64c0dc8d7d0572 0x35cc45e82e514f6 0x83c017827308b6) (w 0x14241e78c12805f 0xba41078a750b1a 0x3e4072445b9bea 0xbc22d40e5897a))) (q (q (w 0x22f671483ce88b7 0x22f250ec4a91441 0x3d0a45ec2e9041e 0x325c0a686991232) (w 0x22f42dc8a9a9443 0x9f414b8b6d0c52 0xbc174845b012e 0x22f60ad8ea488b7)) (q (w 0x22f253dcc9b1ef9 0x80a54dc0ad0b2a 0x16640bc80ad02b6 0x80e10782b714ea) (w 0x1f0c3e28a290f8d 0xbc22d853f15cb 0x2882101c203057e 0x8ac2c780ad02b6)))) (q (q (q (w 0xbc04b827d1aaa 0x25c13e8a9b079e 0x80e017820f0406 0x9f4285809f08d9) (w 0xae473583cf1826 0x304a22dc2e90576 0x2db2510c2e91ac2 0x83c510845b0b72)) (q (w 0x3554115892488b7 0x249664b82bb02f2 0x24217809b12f1 0x116c0f7892504fa) (w 0xbc2c582030572 0x163c4e441ef8b1e 0xaf4003809f0b1a 0x11bc572492596de))) (q (q (w 0x16340ce802d08d6 0x83c0f782bf124a 0x7be017820308b6 0x24964318a2910bd) (w 0x138427284111f19 0xaf404f8c449443 0x14fc7634a9b96de 0xbc101845b03de)) (q (w 0x26c54d4ae582b6 0x2b9254dcb6f057a 0xf3c6ab4ae58b32 0x226a1e7c2b90576) (w 0xf3c15f87c519d2 0xbc101845b0a7e 0x7be572820f03de 0x80e41081d310b9)))))))) (q (q (q (q (q (q (q (w 0x20fa1e7cc9b1071 0xf3c20888131f3e 0xf3e45084e109ca 0x12d4331840d1265) (w 0x116e1ef88631072 0x104420a8e21107d 0x1240a5445b88b6 0x2aac41e453f843e)) (q (w 0x1b0c29f48a190c2 0x1ac46186a70cf2 0x207415f8a288a7f 0x5e408182bb1042) (w 0x116c035853f0296 0x28ac05780b10cf2 0x22841e788c31146 0xb44e843cf82b6))) (q (q (w 0x3b6a22dc7a716de 0x26b40f748a182e6 0xf3c05688bc95cb 0x1ed42b38f68879f) (w 0x1efc3e087c30f8e 0x165452a87bd0ec6 0x22845728cfd079e 0xb9401781731a66)) (q (w 0x34843e243cf83de 0xb940b98d330372 0x7bc1e7847908de 0x35bc77441ef805e) (w 0x326c41e43cf85d2 0x29d46368ba0917b 0x226a5dec20f15cb 0xafc5f1cc9b1076)))) (q (q (q (w 0x56c05688bd177a 0x52a5dec20f079e 0x81418f80f3192e 0x230c20386790b7e) (w 0x336412187c51812 0x2ef457282df02ee 0x7bc2c683cf02b6 0x2ef62c7802f041e)) (q (w 0x304a61dc2671ae5 0x164c1748c3b0a12 0x31160568e8a987b 0x331e5de8c6d82b6) (w 0x1d243618e5506ad 0x5e464b8eab09ca 0x70c28a4d118576 0x7840058381167a))) (q (q (w 0xc7418f8271055e 0x1d2434e814b01e6 0x13d464b8eab09ca 0x331c68882df02ee) (w 0x56c01781ef0b26 0x249443041c3977a 0x70e2cc81c2924b 0x14ec1b283a116f1)) (q (w 0xba453a82671826 0x1f04674889296f3 0x19f43c687c50f7a 0x70c1078b791827) (w 0x70e0f7802f177a 0x2ef617281731b65 0x331e05685991d15 0x358617281711746))))) (q (q (q (q (w 0x304c6b9cf9116d9 0x7bc0e189ad1ac2 0x1c020e1c15b005e 0xffc1fe83d90096) (w 0x2c40a5846b06d6 0x22f403b80ad015e 0x11cc237815b1efa 0x22f623c80cb08ee)) (q (w 0x230c33c871d0b1e 0x7bc107858d079e 0x11341e34d618386 0x18ac1078c3b0c12) (w 0xf1e237859305d2 0x243c38d8b390949 0x12bc7c5869919ae 0xc146f3814d0952))) (q (q (w 0x182620880771f12 0x43466b80411225 0x52c7c984bd095e 0x1c7c38b869d0e7e) (w 0x119c235836b07fa 0x182405680af0162 0x3df45ba80770822 0x32c1e38f8910c2)) (q (w 0x7bc182802f02b6 0x35840e1847908de 0x2ce61be846a878f 0x16ba1e3c599078d) (w 0x85c10985011796 0x2f2e27485670a9a 0x2f2c6bdc59510b5 0x218405687a900e2)))) (q (q (q (w 0x29543b1867d0ee6 0x2f2e1f987a5139e 0x9342e684e91af5 0x11ac20d837f13ea) (w 0x1dfc45e8bcb08ce 0x230c52a86790e3a 0x2de47c4887510ca 0x32c1078d61078e)) (q (w 0x11bc0f7802f02b6 0x70c23c847708e6 0x20f26b0c9ad078f 0x2b406386090b32) (w 0x11bc6058ba310c2 0x35ea304c2e502e2 0xaec1b58179114e 0x1c7445e8bcb08d6))) (q (q (w 0x21d443288c30cf2 0x35843048d731f12 0x11dc23c83c705ca 0x7bc0e1846f08e6) (w 0xbe0ad80cb005e 0x160c0a68a1d0c8d 0x106441e817700ee 0xac45ad85d88387)) (q (w 0x2b40e18fa3057e 0x70e2c78ba71636 0x90c2df88e919f1 0x5dc66c81ef8b06) (w 0x7bc0bb43c78832 0x106466c8ba71636 0x70c1e341ef8b1a 0x26b45d38b1b0b1a)))))) (q (q (q (q (q (w 0x4c424e8eea8387 0x182633e8980878f 0x9f245ec4190f89 0x287604b89819352) (w 0x265e107899714e9 0x1a14019816d0145 0x20c20b87210cfe 0x3341c884470252)) (q (w 0x28744cb82bf019e 0x326c56b87a900e2 0xf7c25485a1015a 0x3eaa019c8c30d16) (w 0x26a413e87a70b1e 0x106479740a38572 0xcc05182df05ca 0x163451588a30952))) (q (q (w 0x56c01781c3041e 0xcc4d68d068067 0x56c065820f0386 0x11e445e4033805e) (w 0x175a019c02f0066 0x140c15d80a388ba 0x17dc5cc89370a12 0x122c1b18c848253)) (q (w 0x11ac7da8b171a4a 0xae415d85130a1e 0x70e2c98129198e 0x1dc59b81071065) (w 0x122a1c8c14d0292 0x11b41cb850d162e 0x3874541444788ce 0x3aac0b28c9709ca)))) (q (q (q (w 0x33843dc4503922a 0x325c38b87bb0f7e 0x12a4270873f1d56 0x66400581770a06) (w 0xb942cc8593057a 0xb7c21480a9085a 0x140e17484470862 0xfbc1b48379148d)) (q (w 0x175469286450c86 0x111c2148503055e 0x32c0e182e9198e 0x70e017803302b6) (w 0x31447d28da502ed 0x303467942af8b2a 0x19fe4628a5c8a07 0x28e2fb80a3126d))) (q (q (w 0x13c458d82af0cfd 0x1a160568c450b2a 0x10b4628855f112d 0x225e2a986468abf) (w 0x11841d38b8b06d1 0x225c2ee8ab908ba 0x139401884a9080e 0x1a2439f80cf09c2)) (q (w 0x157c1c886970d26 0x56c065820f0b3e 0x19fa2afc539015a 0x157c2ca84f118a2) (w 0xafc17482e50562 0x56c06580ad0d0a 0x157e0e1802f0066 0x21844248f590fe5))))) (q (q (q (q (w 0x3d940bb4685907a 0x167c7d58d251782 0x70c0178033041e 0x157c15c826b0576) (w 0x11b41cb848a84d7 0x2c5c2fb868988ce 0x225e2788ca3085a 0x276a45ec5f719f5)) (q (w 0x122c446836307aa 0xf56002837f1642 0x22f41ea8f650339 0x16542788897162e) (w 0x32c10782bb04d6 0x157c0e1802f0066 0xe5c2608b7a84d7 0x10b4233846d02ee))) (q (q (w 0x83c2cf8d1b072f 0xbc17282df0abe 0x56c01981c304d6 0x245628c8608912f) (w 0xf5615e83d513e9 0x1914254803b09c1 0xf541268d2502b6 0x13c458b8689085a)) (q (w 0x9ac17488970b2a 0x32c10781c30abe 0x23ac15d403b805e 0x1dc3d480ad0387) (w 0x166423781291efa 0xde474d89328253 0x111c23586630852 0x10405680af0162)))) (q (q (q (w 0x2f8403b800b0f52 0x4a41748f7d16ea 0x11bc0ad80cb0b32 0x29ea094c47708e6) (w 0x9ae056846f126e 0x5dc6f3857f1a31 0xba4172887b1efa 0x83c2cf826b05be)) (q (w 0x3d9453a426b815a 0x1b8c543824d056e 0xabc66b887d0d2a 0x83c49b8f8510b6) (w 0x13c458d80ad08de 0x1c1437542af8b2a 0x12541418341095a 0x253454383131c72))) (q (q (w 0x41c43e86950dc6 0x17740f88cd70836 0x1ff442d817718a2 0xba417282b11f0a) (w 0x16542788b1b055e 0xd0c10780ad04d6 0x255c7bb426b8c62 0x104421682af86d6)) (q (w 0x3df47d5846b00ee 0x157e237893710f6 0x11ac03b8411055d 0xb9443d8f7d072e) (w 0x167c2af82df05d2 0x1f12157c46f041e 0x33721cbc46f126e 0x10b41ea83691a4a))))))) (q (q (q (q (q (q (w 0x11ac2338b1706ea 0xe5c17482e502ee 0xabc2ca84f11636 0x11dc23c812904d6) (w 0x83c01d846f08e6 0xcc017815b0196 0x18ac2848e848077 0xcc63641299a42)) (q (w 0x1424144426b8b32 0x9ac15d82b91f6a 0x1624225864a8513 0x9f463f843502ea) (w 0x28121cbc09f1a4a 0x3ef41ac43d582ea 0xf5413e81770136 0xd9c2288453089e))) (q (q (w 0x22842c984670d12 0x140c6aa43d58572 0xf5404f8d2504fa 0xec06582b90512) (w 0xcc017859304d6 0xf5673686448513 0x2a6a2afc4270c0e 0x144e2af846d0a26)) (q (w 0xaf447589a507a9 0x33aa1eac593072e 0xf542338689134a 0xa2416f82e90a26) (w 0xec019815b0196 0x4a2135c26b005e 0x39a40a5412988de 0xeb433c870b029a)))) (q (q (q (w 0x8ac46a8dd70d82 0x216c03b841106ae 0x21ec7c28f7d0ffa 0x164c0ad80cb0252) (w 0x11e423b8473041e 0x335c5b08f768253 0x2432144cf7d00ee 0x191c3038587089a)) (q (w 0xde457043d58c8a 0xf5425484c11bce 0x3df442d84110512 0xba4172817710f6) (w 0x56c065812905be 0x166423c846f0b26 0xec019802f04d6 0x1e9c73689808253))) (q (q (w 0x83c62282b91f56 0x29d4003827c84d7 0x180c69981b9033a 0x7ea144cd210c56) (w 0x104446180ad0e3a 0x21ec7be80771936 0xba414441fb88de 0x83c763846f03f6)) (q (w 0xcc017815b0196 0x2dca0fdc1290076 0x2c03484050782 0x117c45187a9080e) (w 0xa2405680c7018a 0x6740d98b6c87ab 0xaec67d8d2513ba 0x83c0ad83d50572))))) (q (q (q (q (w 0x2b5c0798e2487ab 0x113605680c7018a 0xae44c087a717b5 0x5c4503444d889a) (w 0x1a240ce837506ce 0xe5c4ee846708da 0x19fc05682b90576 0x165451584a9089a)) (q (w 0x56c06583d5041e 0x1ea40388aae872f 0x106c23380ad15ae 0x1c243858787050a) (w 0x1dfc312855107ba 0x216c52a84e90ec6 0x3e1443a88650ffa 0x11e414483d58b2a))) (q (q (w 0xe5c237847308ee 0x83c318815b0196 0x118422e897e8513 0x3cc01889170946) (w 0x1a2c0568ad7019e 0x35ac30340319186 0xc43228397934a 0x144e0ad867e8063)) (q (w 0x2b41cb84a90c89 0x101c25480310a26 0xafc0ad88a31456 0xba4172853905be) (w 0x11e41ea40318512 0xc4237847308ee 0x4a40fd828905d2 0x56c065820f0076)))) (q (q (q (w 0xc6019802f0c62 0x66400588e30d11 0x1a740a480ad1406 0x2ed425484e10e92) (w 0x164c6dd8ccd0c8e 0x9cc18e805901e6 0xb94773403b9b2a 0x2c6c51281770f4e)) (q (w 0x1642cf8def0ac2 0x4a66ca8273063a 0x11bc5f08b750015 0x32c10781290076) (w 0x9cc18e805902b6 0xf1c005403b9b2a 0x8043d3864706b6 0x13c40f68a25040a))) (q (q (w 0x16401d85950b32 0x83c1398d95063a 0xee01780310066 0x3ed47d282710869) (w 0x18046228ba30572 0x164c1748b6d0a06 0xe5c6d0864483f7 0xc6c18f82b11b3e)) (q (w 0x33141ab8587040a 0x7ec144cdad17f2 0x7ee10785931876 0x82418f81310c8d) (w 0xe5e5d081650402 0x302c69085091bea 0x119a1e3cb6d17b2 0xc6c18f82b11b3e)))))) (q (q (q (q (q (w 0x2fe46628357040a 0x7ec23783c71b5a 0x7ee10785931876 0xba41e3cc451a21) (w 0x350c66983c687ab 0x7ec1ea820f0b3e 0x2dec0988b4e878f 0x6fc53a8ba102ca)) (q (w 0xba45b68bd91a42 0xaec0d98ba087ab 0x334c289c3570572 0xf547be8d431de6) (w 0x7ec1e3846f0b3e 0xcc0ad80cb041e 0x7ee01d802f0062 0x2db4174839714e9))) (q (q (w 0x3ac4202439797b2 0x191c2c485bd07d2 0x3484240845f1606 0xe5c0b881bf02ca) (w 0x2f642ca8599015a 0x2c0c323439796da 0x3e9410481651496 0x2db45ec83970a26)) (q (w 0x165461d828905d2 0x56c019803b041e 0xbc0fd80310196 0x19f43198d2a805f) (w 0x104428c88a915fe 0xce5de83ce8063 0x1eba01dc02f0f59 0x2082072c7b501ca)))) (q (q (q (w 0x1d2407286c311aa 0x1f045108c970f7e 0xd5c115858d0b32 0x39601d8593147a) (w 0xd620fdcf6d1e89 0x396072828982a2 0xd521cbc209048d 0x3ec40a43c782c6)) (q (w 0x14e60618d3687ab 0x9f401e829501d9 0x157e64b86a084fb 0xde40b1803d1609) (w 0x11ac21481930a72 0x30c5ba84670576 0x394017846f0f5a 0xde404f827c8a73))) (q (q (w 0x35d45ba846b08ce 0x228423787ad0186 0x39601780e50a72 0xaec016809f13a1) (w 0x30c6ba846b08ce 0x14e61bf819c84fb 0x3d2a2deca3d0075 0x672319c5bd1e8a)) (q (w 0x11ac15d867f805a 0x2c12375c46f0186 0x119c15d8429036e 0x11bc37581b78186) (w 0xec10785bd0c66 0x11bc13e45bd81ca 0xec10785bd0c66 0x15cc03f40e581ca))))) (q (q (q (q (w 0xb6c36f86a306c2 0x224c30485eb0bda 0x1dcc28c8b510f1a 0x146445742db8cfa) (w 0x29d46ab8d3286c3 0x1f042b38d008ae7 0x323a2dec7c70f7e 0x18ce42f88571b02)) (q (w 0x1ef236fc56719cd 0x2e0447945bd8b7a 0x1eb2375c4850186 0xbc072886585ce) (w 0x224e1998edc81cb 0x225e0178af50f59 0x1f4464d80ad03dd 0xb940bb86050b1e))) (q (q (w 0x39420c8da905be 0x23ae01788971ef6 0x1f440e985950fad 0x52c1268077062a) (w 0x2b433c867b0572 0x3dec56b88c30d4e 0x1f3444b87c901f2 0x12a47cd4957805e)) (q (w 0x1f445208647055e 0x3dec2c985950afe 0x5dc47587d9112e 0xbc4ab82df05ca) (w 0x395c36642af81ca 0xcb4131c14b04c6 0x29946038679010e 0x1f5c0e98ad71186)))) (q (q (q (w 0x3dec14e85c1055e 0x1f3444b87c901f2 0x317463442af805e 0x5bc2cc82330faa) (w 0x1dc0358e570fa2 0x29940a5808704aa 0x2b5c46181d30cf2 0xabc3ed8cc30fae)) (q (w 0xba4172817703e2 0x23ac3ec895705be 0x1f347bd87c901f2 0xabe44b80e5005e) (w 0x1f141738485126d 0x1a6a475c0e5055e 0x325c3da8f451ec2 0x29924abc8970b1e))) (q (q (w 0x5e40e9821f028e 0xae415d8f33049a 0x1a9c05686790d86 0x25fe3da8f631186) (w 0xb9c44b85930b32 0x10b466d4981855e 0x165417380c31f56 0x23ac30682af112e)) (q (w 0x329a4cbc98112ae 0x2992502c96b162a 0x11aa502ca051b92 0x30c15d81b70a72) (w 0x17043188a04836f 0x206c58a88168a73 0x9340db846f0a72 0x26044cb859f1aea)))))))))) (q (q (q (q (q (q (w 0xb9c44b8631041e 0x23ac07285c1055e 0x6de44b8f4512ae 0x14e6521887d0fd1) (w 0x9aa475cec51085 0xc52135c27d08de 0x74c0a380ad138a 0x20524abcdc70a72)) (q (w 0x255c3f1881d1a82 0x19ec461867911d6 0xb9c13548eb8d4e 0x6dc2c58981055e) (w 0x9ae0728595041e 0xb9c135858f12fd 0x39b24abc897055e 0x167c13e844d08de))) (q (q (w 0x39410788eb12ae 0x9ac15782e7112e 0x279a072c1b71302 0x3d1407241b789d2) (w 0x30ec6ce40e5912e 0x2d740c982730b26 0x28847c78a2a84d7 0xaea13ec67d0e7e)) (q (w 0x83c1738c3d0abe 0x159c3d142af81ca 0x1f142cc82ae889b 0x39401d82e704d6) (w 0x46c342426b841e 0x2c2ca858b1416 0xd7406d8d2100fa 0x35fc4b882b90372)))) (q (q (q (w 0x9cc5ae8d991776 0xb9c51e826b041e 0x3d5203ec0e50076 0xcc5bc817319fa) (w 0x1f1407282e7041e 0xce135803b00fa 0xcc0a88bd90f89 0x11bc06181c28067)) (q (w 0x28f42c6859904fa 0x35d203ec03b05ce 0x39401d82e704e6 0x2fc48c899c8373) (w 0x16c0a5800b0d32 0x82427980f3192e 0xd5c0f18b4f0456 0x28f42ca817706b2))) (q (q (w 0x83c53a826712e2 0xec17381b900fa 0x8ac2de40bf81ca 0x6e633e877306ae) (w 0x29d41338fa3017e 0x39401d82e7041e 0xea019c03300fa 0x3dc2019c0331eae)) (q (w 0xce01d803305ce 0x8043238459063d 0x91c1cb8eab192e 0xd5c107858d0b32) (w 0x394019835902a2 0x2b400f82ba80fb 0x7e5158ad708de 0x7a05fcd5b19f1))))) (q (q (q (q (w 0x24c18f84a901e6 0x24e410086470c86 0x1f45728247072e 0xd640a88357041e) (w 0x394019803b147a 0x1a6456288c0803f 0x367c59f814b1f52 0xc7c7558c9701e6)) (q (w 0x15942ab85550b2a 0x36c6908cc51b5a 0x8ac28982b7015a 0x5cc51e835902a2) (w 0x6cc5ae81bf02e2 0xd5c00f82450076 0xbc432803301ca 0x348406d8512803f))) (q (q (w 0x2112017c2e706b2 0x178445440339386 0x1f61f38d488077 0x21aa048c29b0121) (w 0x10643024093841e 0x70e04b8d7081cb 0x22fa123c2670639 0x19445a8426b8cbe)) (q (w 0xa6e329899e84fb 0x2ef2157c6571a01 0x198471544598832 0x5ae0b585268aab) (w 0x23ea293c65315b5 0x362418f45bd8cc2 0x1a6632f8b4c8d0b 0x393a432c65914a1)))) (q (q (q (w 0x1974055486b8ca6 0x225e32d8df88157 0x135245fc651146d 0x55c36a44d58cbe) (w 0x2306329891c8dab 0x213a475c1571a81 0x1efa319c8610c66 0x1efa47dc5ad0ace)) (q (w 0x9c623491d9a26 0x30546aa402795ee 0x255e10081ec9273 0x1e7a4b8c2df06b1) (w 0x145c2df479f9d56 0x128413a8d0a92ff 0xaba4c0c5dd0946 0x30e4482499792e6))) (q (q (w 0x28a46ae499d863e 0x26141ad499f8c12 0x21024e2c9711b2a 0x1ec24f3c7eb01fa) (w 0xc5f44a058b36 0x18244cf8d62940f 0x28762cb87b0933f 0x2492510c7930c31)) (q (w 0x295c3f1499f933e 0x2c5442a47e39042 0x290600f87b0946f 0xae415d82671a69) (w 0xabc3de4a479a62 0x29ee1b58ae094a3 0x2442541c5971481 0x221448a417d82fa)))))) (q (q (q (w 0x1ef40dc82e7057e 0x29aa0dcc7c50f82 0x2a0c0dc48858852 0x2a6e57487928373) (w 0x1282450c2e51141 0x3e41884ab9885a 0x2b6e2cd8a40958b 0x31ec1b441b98372)) (q (w 0x2b96595836895c3 0x1efa574c46f15e5 0x2cbc4c04af589d2 0x16445204981885a) (w 0x29d20dcc1b915ef 0x9345434a75959e 0x2c065808370959f 0x5da590c24106b9))) (q (q (w 0x2cae49389711a46 0x29040a8859d1d8d 0x259a595ca411656 0xaec597c36b02f2) (w 0x1eb406182e708d6 0x1e944e7847908de 0x14025a6cb2b0f7a 0x106c1b585cd13be)) (q (w 0x1f124efc46708d6 0x2c6c42f4b4d969a 0x5e40c788a702ee 0x11ac69882bb06d6) (w 0x215c43d80c305ce 0x2d3423784f1109e 0x6e452085971656 0x1b995ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(15,106115154051119),(18,101167351849095),(19,8929205998867360899207),(20,6899911046515666509959),(23,75264192429558412059443353),(24,38690238458684245210234959),(25,940906973449409311594649436220),(29,4612231017211802476632),(31,106394770402113081545064480),(62,128657693171867),(63,1657386792527913033),(72,134700644655253),(73,131954280636463),(81,9335174031210079256727),(83,8117382631936224346265),(85,4169432585602442068000),(92,1992356458997280227334),(95,1139547610761797816),(114,1139543762806513837),(123,224852074258438),(133,1824007880823758854),(134,27202970889757340920266758),(142,102265051635847),(144,119859250954395),(145,105558351282222),(148,5132051341127000919071551087108270),(150,386576056749472643801173466243810168381466),(151,1116992773347090489),(162,316940156218830872584342618127),(169,1288059731944095769),(181,911232676960712175905661231149),(183,222104838832168),(190,255041038339229630809367740455),(205,75264192600716640591069358),(207,55012618834602977764950150),(208,113811668656262),(219,7505387898412236316570225952514151),(220,1117019164378587264),(225,12550594707),(232,13097454030553205587974),(239,102816082665619),(242,1135026965348057115),(247,76473524293718743492919446),(253,869289297358037025),(257,9298212957725321977899),(291,102816619602074),(292,131954281685166),(293,8634112159971199967296),(305,5801051413295752063842172186869778),(306,34456525915544701768908806),(309,11806425149669892284448),(318,1657393389933232205),(322,921139219441970303187357958226),(324,12953518113),(328,126034796609696959604080660),(333,1711436585663037469),(343,13577348635934797389872),(345,1139547610493149365),(359,1116998270905163831),(365,21270183533374755887155677310042308632),(366,36269877760486248263516184),(376,106115020071065),(383,616567892008974100318041473176),(415,37478951172067865624117276),(425,58337496888945382551404692),(432,4722911480553876881456),(441,100957333674368742474727496),(456,86446239810705904330080278),(459,1080994214576505000),(466,128104380047494),(469,27506161805062804009533446),(473,1292566082363932698),(479,986404880519880904),(483,869295894964707481),(487,616566985831122729758635704488),(490,981886977240703003),(497,1116992769119141913),(524,139104932995265),(530,1751962932847730706),(545,2596457946921626782605488307961888),(547,76473708770187572375912598),(550,4722929496602325114972),(555,54407565547911714012545164),(556,9187568552321285021865),(557,599232500034174211926862971030),(562,945868085222645907),(573,4427619444241717592088),(575,14564294809),(579,136903761952921),(601,1558314196654506013),(603,224306613780509),(608,139103053766856),(617,138553297944732),(618,34156139315207796238442528),(633,1090000867967975594),(641,1139544862251368625),(649,7121285486749557293206),(656,13208413748962376736809),(659,68727262109756),(660,297139463225581012236298698758),(661,1121528813870317752),(668,10552519480646496944150),(670,74962293209714411527602344),(671,576486593377075211),(682,4362567736),(686,130305953980587),(687,927824544956538912),(697,599232499111769452597506064552),(698,33853944816841031007174696),(724,38690090848689112069111840),(733,66526628151328),(734,34155548960842945191600160),(737,940873120095320660024565923891),(760,297140974715081595626671513649),(761,7627107077052457967525339045756980),(762,921139219441970303187357696050),(764,1121529913046376658),(770,1139547061408899245),(772,576527279736946744),(786,13355929156955920621615),(790,1121523865061097589),(793,7505115550093248009750285254524978),(795,63140926257732844179407098236942032968),(800,76473745663681217957617864),(806,3473536),(817,213856219643910),(818,37783101309053563100954672),(819,216055242899462),(820,218254266155014),(821,213308745809960),(822,34456525915544702910005266),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3449143),(827,316946806048744554688024018976),(828,3514655),(829,3547451),(830,3383424),(831,1035937327380496551),(832,3186959),(834,995407130629849244),(835,136343804387383),(836,1117009269914534038),(837,3514649),(838,19646963250823611354791942),(839,3416349),(840,3514653),(841,3383583),(844,7708107968796173888456230609363004),(845,70370891874318),(846,3547423),(847,216057524879400),(848,83021718093838),(849,220455571390504),(850,216059672625224),(851,3539072),(852,990912328437547147),(853,3186983),(855,30829305680793252013359110),(856,3350823),(857,3186987),(858,32038784929753889262092294),(860,316932297315451575566866841614),(863,14631256091),(865,3547439),(867,4132304886632685076520),(868,3186995),(871,3350835),(872,3187043),(873,3383607),(874,576510785451433998),(875,1400676115538296870),(876,1292563332980850710),(877,3547447),(878,131953072807985),(879,73148645725928042867335277),(880,3383611),(881,3416379),(883,563016481593065532),(885,1121523313157791897),(886,37478951172067315868303388),(888,136355885244595),(892,111834973357709642949214290),(894,3547457),(895,576491542320398358),(896,3099395317538511470598),(897,3187015),(898,218258695880776),(899,3285329),(900,222656742391880),(901,224306009833544),(902,3318099),(907,3383631),(908,1616836251993292814),(909,3481935),(910,3514703),(913,11806479192865622130736),(914,3187027),(916,68725584363552),(918,11585037196439035723823),(919,86447494243346117275418638),(920,2842911),(921,60147454136610015368790030),(922,3514715),(924,37480131907821365445066780),(926,68725584298016),(930,1099011914909311159),(931,86447346525261848728248342),(933,837771247530205330),(936,1085473625149415592),(937,11585073225236054728730),(944,3383659),(945,3416427),(946,32342381650910975959195695),(950,576510785250131994),(952,7627097171416228316220263823319101),(954,13651153631026661179442),(955,16980344949),(956,134702725243050),(957,133605361385622),(959,3416435),(960,3449203),(965,37783396497502685851615297),(967,4464634540574997348384),(968,96718788228419618752167965),(969,63145794036037720617211347521329856569),(970,36573880323514957748928556),(972,3121280),(973,1053945129088696492),(975,1080977168857268312),(976,1139531116342476954),(977,576529479565672540),(978,3440768),(979,1035943925054292115),(980,70370891841550),(981,981878737481195666),(1009,76169189527148974479720480),(1019,2629943),(1022,9150639005139001606187),(1053,9298248997517256466510),(1074,1585333594590093344),(1077,1711436585662898236),(1078,1504264403250921542),(1079,14832836817),(1080,84122774159498),(1081,2629919),(1082,1117019161626460249),(1083,8486186887577791701081),(1084,576496490458251296),(1085,1117024659184681049),(1086,1288079525166710806),(1087,86447346669393527330840598),(1088,95668988403846),(1089,1058448728246075526),(1090,8966153566498688975048),(1091,3449209),(1092,3088705),(1093,12987624804170586619936),(1094,1117012018828288152),(1095,133605361385670),(1096,3383599),(1097,38690238395604159854518298),(1098,1035947773545725979),(1099,544971292731113504),(1100,1288149344155074582),(1101,576527280542253112),(1102,8966176068551625236614),(1103,70374918848544),(1104,8929264569304701395113),(1105,70374650413088),(1106,3481959),(1107,4722884455657577693222),(1108,544999334170386520),(1109,1058466873409683663),(1110,100617260548153),(1111,576522881690370096),(1112,111610833289350),(1113,61147003124512628533347499552801423432),(1114,37480722275684918531293224),(1115,11142297321521979711530),(1116,12550619179),(1117,11142675620042320863246),(1118,76473745663680668939780263),(1119,563012083009585200),(1120,126042102344546816096698427),(1121,3506304),(1122,2351232),(1123,1771099123350495248398),(1124,8855139778499468304443),(1125,6490910862178492698276088439570464),(1126,101167351095319),(1127,112163474841735),(1128,1288079525166710798),(1129,1288079525569585166),(1130,11142315338119512449038),(1131,911162559004888571988586995760),(1132,124523824041323385426673696),(1133,13893165158),(1134,1094477525801844870),(1135,34456378341592113233592338),(1136,11437526296992653131814),(1137,14161502355),(1138,1135043461982617785),(1139,13577348635934796931113),(1140,14027399318),(1141,576523980329312285),(1142,576496490458316832),(1143,1139544861848199306),(1144,2629947),(1145,136904768422041),(1146,106115288629401),(1147,38690238436154701194428448),(1148,3514721),(1149,111229809057301859507437616),(1150,1085473625350676640),(1151,2744623),(1152,3121473),(1153,120407060603014),(1154,842259452384133254),(1155,102814874558598),(1156,2892123),(1157,1562782060006162458),(1158,8634067138824709456076),(1159,707150362641645626),(1160,3099395317540793450536),(1161,120410684342406),(1162,4722911480553876947000),(1163,1139531116141191322),(1164,3481903),(1165,1396217593001721878),(1166,12766200791903456845850),(1167,1292563883072208918),(1168,2547999),(1169,576486593645559822),(1170,76171477310785256679997496),(1171,106114617548960),(1172,1139531116342493384),(1173,3416445),(1174,136905573728409),(1175,9187573042176412975271),(1176,106114953126063),(1177,213310893555784),(1178,869296444989079705),(1179,1139547611231617208),(1180,1080970025723404462),(1181,981887535050621074),(1182,2892079),(1183,1589797059895279630),(1184,3394597262067920928800),(1185,842267148361449518),(1186,120411019985043),(1187,1139547611231699122),(1188,2892111),(1189,38688873214956512068501518),(1190,3416411),(1191,136352327803005),(1192,9298280537558256320614),(1193,1139547611231748312),(1194,2744607),(1195,1053939631262097546),(1196,16644571265),(1197,136351656714294),(1198,132504104575136),(1199,990912328639307915),(1200,1134992872366907451),(1201,8486340029205837258813),(1202,9298212941231439749181),(1203,13208413754460270542886),(1204,136354877939814),(1205,1035930179346415643),(1206,16644964481),(1207,102816619602090),(1208,106115154485408),(1209,3481969),(1210,9150454355355390812312),(1211,1089973926376145066),(1212,8634062630277010899082),(1213,842273745968119942),(1214,8486484158686758821927),(1215,1085497266528452713),(1216,623996742166783319305625198748),(1217,102816753819802),(1218,98967926169768),(1219,38690238458672697787777056),(1220,15436898479),(1221,1918659564040838266886),(1222,32340684347767820887670790),(1223,11142315338119445266446),(1224,9150639008432972570679),(1225,1116976274834137143),(1226,316932297315501115712523730970),(1227,15680277460337686274096),(1228,972892978635948166),(1229,13208332681418425950255),(1230,102815746990214),(1231,5111781311528574055189794104475704),(1232,96718788480624496352821280),(1233,120410080764051),(1234,1117027414004408500),(1235,1445686270402904086),(1236,139102986346675),(1237,3481963),(1238,132504104657065),(1239,1103514961828012178),(1240,13355960682153647882282),(1241,16980344941),(1242,4722848401019082522671),(1243,11437445227251558137903),(1244,138553096110173),(1245,186372858675272),(1246,9298086821201158496334),(1247,131945757810735),(1248,95662746640433),(1249,14020088508102268911676),(1250,8965986917367544086688),(1251,9298276039463032750258),(1252,1035943376841785478),(1253,133605361270938),(1254,13577366650333239574576),(1255,3449191),(1256,599232499111764944048062873734),(1257,972894081637777558),(1258,7084252354570109820987),(1259,14094229639),(1260,121510599164104),(1261,936862535503896711),(1262,115462613680263),(1263,916183835901854593781913673826),(1264,1116998273120706712),(1265,7084387452663326171179),(1266,623997044361407791259610415304),(1267,8486484144393913065499),(1268,7084382990303103352984),(1269,9187577558973267247304),(1270,1121515066820534441),(1271,1914089222441615402),(1272,1914056233065988110),(1273,69519986937908557633470598),(1274,8486326530506415587462),(1275,1859759),(1276,17833685210871661313736710),(1277,6383294111765882896523),(1278,134156727500975),(1279,9150454355355659141272),(1280,69955552220664109067963232467118645286),(1281,1094477526070509718),(1282,1892398),(1283,17531416866987303042629638),(1284,7261870236196289693586831184281622),(1285,8966176068551893532811),(1286,1974350),(1287,100616656593031),(1288,16913006721),(1289,133605831188693),(1290,8966135552648190288023),(1291,136905573867689),(1292,136905573990569),(1293,14094508182),(1294,1925166),(1295,12282159242),(1296,4237653433547751752397817062144158583019479124),(1297,120410617782426),(1298,1094498968359362743),(1299,32342160285471893740584982),(1300,563016481593032760),(1301,70374918914080),(1302,576511335945879578),(1303,4722848418613416312911),(1304,68725584314442),(1305,2066283061724913516558),(1306,11806479192865420607517),(1307,5111736711228493786957809139253280),(1308,7505387856700126030729720984199195),(1309,13356005721448725102666),(1310,106115221397657),(1311,12765628834750780792861),(1312,106115154428032),(1313,1288061931168702486),(1314,57495520284459820070003692962251505690),(1315,7121285486749557317782),(1316,32039412254177976394006534),(1317,1121529362753642697),(1318,66526627758105),(1319,1657386792527921231),(1320,13577839532692562870320),(1321,12987084355170455519257),(1322,3408000),(1323,576529477686001693),(1324,8892199937223676919961),(1325,1135043460169924701),(1326,1288149352677900310),(1327,15200693646216236204092),(1328,36573289906100810423828520),(1329,576493741612089370),(1330,576493191252230170),(1331,14497235079),(1332,50583440990233),(1333,1035946675645563080),(1334,1035943376842195033),(1335,9298239962829606625341),(1336,16913219677),(1337,623996742240588306150480822446),(1338,8486331036855090684078),(1339,136901614297260),(1340,13208413754460270772294),(1341,14496096279),(1342,950360688727310483),(1343,14630215707),(1344,1121530463808970968),(1345,129205569773696),(1346,75264598406563314047271062),(1347,11585037213481465954351),(1348,118761349890119),(1349,76473745663680668939780273),(1350,1080992019110232231),(1351,940909693458982192140555878460),(1352,1558296054712582203),(1353,827043686533867342118183862342),(1354,1058466873409683661),(1355,896342341883292443312474710090),(1356,9298276039463033012434),(1357,4237642504136466491769222900821201007961079848),(1358,36272091640008665385730100),(1359,891425031574052344718489616454),(1360,133605428519066),(1361,986403780672577675),(1362,132504104632497),(1363,1558330689396105298),(1364,128106058088617),(1365,576522880616620064),(1366,127008090243279),(1367,224854087524358),(1368,96718234826095207838384153),(1369,842274297670418578),(1370,1121530462130938039),(1371,626471715551056930027127570625),(1372,133605428519114),(1373,184170345349134),(1374,2914918868503589240846),(1375,2973824),(1376,1842040971433844776),(1377,2842752),(1378,1414163272303001629),(1379,4206335084793312657414),(1380,576496490189815840),(1381,12765628834750780792891),(1382,100615380738099),(1383,11585361481452877209647),(1384,120960977158227),(1385,133603951558803),(1386,127007687098503),(1387,70370891874326),(1388,856689267197407851383156326406),(1389,127006546518144),(1390,100617260753031),(1391,1139531664957112473),(1392,1040450275407134870),(1393,1666466560019808338),(1394,1040450275407184076),(1395,33853797224871843798024232),(1396,10067058771),(1397,1666430276203339874),(1398,309517956997911143298609086504),(1399,563012083009781840),(1400,1139547609688015048),(1401,14496743507),(1402,128650578813027),(1404,1765467133854670854),(1405,7383693401798483610300883088785451),(1406,4206235996809310306322),(1407,62128581705807),(1408,2878016373705731555334),(1409,139103053611165),(1410,65289816507440175504367752),(1411,37480832969660159670714408),(1412,1441218405574606873),(1413,114852675792886373922201692),(1414,14497136723),(1415,124829560377607646350008394),(1416,1089990971088339142),(1417,1842015679511912458),(1418,316950131222090942203143323680),(1419,139104530219221),(1420,118760544854169),(1422,9187528003982458257580),(1423,1378133375638200343),(1424,869295894897696928),(1425,127007687368839),(1426,14496743495),(1427,1630361895557636173),(1428,36271648864101102147436584),(1430,1445725855304843296),(1431,13208765064919227703399),(1432,114852565094406983399596124),(1433,1094495119531548811),(1434,106114416091289),(1435,927843781712404495),(1436,127008090218646),(1437,120409074057373),(1438,127008089751687),(1439,4722780858017976107030),(1440,1396214294534086678),(1441,102815746990219),(1442,129205166907531),(1443,10268893322),(1444,562985691509030944),(1445,1522279352187379730),(1449,14496194583),(1450,1666466566462398514),(1451,1666447872617250931),(1452,120960977158219),(1454,1094477526137757862),(1455,9335043363591919697976),(1457,121510733349021),(1458,32038452888361113923944458),(1459,32038452901873012317683722),(1460,13651113095329265180691),(1461,576522880885055520),(1462,136902151168176),(1463,8929061901822569136274),(1464,11806749443478283223072),(1465,16711885004),(1467,9298280542513911234761),(1469,139103993299117),(1470,1121523865061171353),(1471,96718788498638895130804256),(1473,1094495670428213395),(1474,11806479192865622065184),(1475,75264192600716640591093934),(1476,139104932823221),(1478,17531343052985563827470346),(1479,576524531696156754),(1480,4722888963655520280658),(1481,842273746773524627),(1482,1121523865061089449),(1483,1121523315305275561),(1484,1139547611231748280),(1485,309520375144662246738926862376),(1486,8043645175990665609248),(1487,842273747645841542),(1488,842273747646120104),(1489,8523238036351483216022),(1490,9335174031209408135340),(1491,1974499),(1492,136903292166328),(1493,130306826453197),(1494,1139547611231641817),(1495,1139541011611418792),(1496,133603213631642),(1497,1121529911972421813),(1498,139104933011692),(1499,139104597450925),(1500,1062978718233084003),(1503,9335174029561080512725),(1504,139104597401773),(1505,1121523865060548665),(1506,139103993290957),(1507,9335169523761758757043),(1508,7261360160768925166130698052501575),(1510,995415378108162204),(1511,1842034374364004401),(1512,34456489031063754745643026),(1513,120409073868934),(1514,1612398074985767010),(1515,911199133549191296853885198444),(1516,136902151168160),(1518,63140926257734053179022696360545189960),(1519,8966176086144348250251),(1520,133605159788691),(1521,41875590720418919977025272420071899158),(1522,7563543412173241925638),(1523,190767012429838),(1525,2877899250978160459782),(1526,1666430276136091730),(1527,133603213394067),(1528,13355924648406880313355),(1529,1089990971155439762),(1530,139104395952333),(1531,1121523315305160857),(1532,76473708765688922161709228),(1533,981870491076804751),(1534,1094477524124123270),(1535,1094495120471482569),(1536,136902151078048),(1537,1139547609419415733),(1538,2066283061724913541134),(1539,576493741612023834),(1540,66526359715872),(1543,12953518129),(1544,1135041812513890484),(1545,76171477310785264599171160),(1546,131953543487662),(1547,37783396502006285545832488),(1548,12765561280206010277917),(1549,118761148563591),(1550,32038674276311596202786826),(1551,102816082509963),(1552,11806479223652350337056),(1553,114859759342597481028821024),(1554,1747432393037717551),(1555,37781330205425513064038426),(1556,222657211752454),(1557,96718788228419618550841369),(1558,1819489987075645487),(1559,120409073991837),(1560,133605831155925),(1561,12953452577),(1562,3506241),(1563,1121529913046163637),(1564,12550750355),(1565,1053945129424298158),(1567,1288079523354746894),(1568,1630433364417462314),(1569,181972664418344),(1572,8966135548799832473746),(1573,130304208887976),(1574,114852675792886373519163437),(1575,8486488675484553076870),(1576,133605831172274),(1577,133605831172277),(1578,18438037404183536125165574),(1579,8966135553747634798738),(1580,117111881121927),(1581,127007821758663),(1582,31131758528153741401669642),(1583,9335174031209542615196),(1584,1139544860774793372),(1585,13651113095330943262802),(1586,164380478373928),(1587,1878064824006098994),(1588,576487143736950822),(1589,11437499272096421175334),(1591,15638012054),(1592,8744666513181148037259),(1593,10067058759),(1594,9335169523211398766746),(1595,113643749973274493660758072),(1596,13651396827605965365330),(1598,9335038906177552973978),(1600,1135009371148263485),(1601,17833574512392270791196678),(1603,38690238179429178918953002),(1604,139102986543277),(1605,8634058074443668545626),(1606,8929205975224974860378),(1607,13651113095330943262770),(1608,9335174031210079281335),(1609,1139547611231772898),(1610,1139544861915381928),(1611,13824811023),(1612,576490991020875790),(1613,576504186167099414),(1614,9298140903427403153440),(1615,1572897),(1616,11437765008663691845682),(1617,134156727894235),(1618,927843788289327131),(1619,1080966175620202523),(1620,12987084357369210339357),(1621,1135039056150757441),(1622,1504264403250921486),(1623,7600923311624432263215),(1624,238046415110158),(1625,562985691509047338),(1626,927847080649941007),(1627,164378196393990),(1628,17531121683048928624328710),(1629,13024374176027196907534),(1630,842272098110234792),(1631,842269347921674374),(1632,133055739748507),(1634,1139547061408858292),(1636,109412682375302),(1637,65289410570967669760229511),(1639,102816753819818),(1640,102815948431406),(1642,1116978479696125980),(1643,1117012564556595289),(1647,12322906976431257542726),(1649,8966153560996902494342),(1650,623991297499098549949783703596),(1652,138554706436213),(1654,9298276039463033053394),(1655,101716906614955),(1656,8486321992267675230262),(1657,1139544862251368620),(1658,1121502421899878560),(1659,972892980448002194),(1660,139104060317896),(1661,9187577558973266985127),(1662,623997044361407791257462669479),(1663,1585329197416046624),(1665,111225640025577860217970735),(1666,179773641162792),(1668,4722848418062922276878),(1669,914332989407846546),(1670,139104932954293),(1671,4722852930459850465327),(1673,12765628834750780792858),(1674,599232500292505204447992463560),(1675,1058466322579603590),(1678,16913465473),(1679,128106997809320),(1680,1121523865061171383),(1682,134704335896755),(1683,9298212923638247186507),(1684,1103483076057931942),(1686,1049465171511754958),(1687,106115221586095),(1688,106115221545133),(1689,8929061902373466046630),(1690,824257699600760999),(1692,7969822195093433688199),(1693,842269347921715334),(1694,136902150955161),(1695,1080977172481056822),(1698,35738087718941),(1699,1080994218401956011),(1701,73146875099735434166681735),(1702,32946327979816186408239144),(1703,13208386729564038815782),(1704,1974318),(1705,1932114615060856864),(1706,106115154485424),(1708,8486475164689026433158),(1709,136903225057464),(1710,9298276032309361516649),(1711,1823999081979174918),(1713,9150675058121249792105),(1714,9150639029324163661929),(1715,12765628834200420999194),(1716,13355924648408021327914),(1718,842259452384067718),(1719,1121528811319910573),(1722,101167352135833),(1723,76171477315281164759933111),(1724,139104395952301),(1728,9298249016208954138736),(1729,869297544769233071),(1730,9150404784419448447030),(1731,136902151102633),(1733,7626800101776549144912080545464376),(1734,133605361385607),(1735,1841985993033531402),(1736,990912328102273181),(1737,1058466323049701515),(1738,133603213631658),(1739,1121523863517585497),(1740,1094477526137757831),(1741,34155253799430815851380785),(1743,9335169527059689398427),(1744,121510129402006),(1745,626472622319213125292392915116),(1749,623997043402050974995499638963),(1750,76473708765688922161709233),(1751,120410617364555),(1752,101167352135827),(1754,101167352037511),(1755,9298280542513306992820),(1756,11437499272096421175318),(1758,133605361016971),(1759,8486430115490425069607),(1760,126447528566823),(1761,126456051392551),(1762,119857236893723),(1763,10552519480646496944142),(1765,11142887295272121319438),(1766,8486484121854260568154),(1767,837755298705260571),(1768,8486186851289478258711),(1769,15385066493217537122333),(1770,31131869213123432084062222),(1772,1630433370859986986),(1773,1932094271880691726),(1774,9150620988537844391975),(1775,133605360877718),(1776,133606300934345),(1777,133605361328329),(1778,1589814102325461014),(1779,4169378535257940426774),(1780,28455182449),(1781,6125438744705404038538038238920710),(1782,1139544311555645621),(1783,1094503914618151085),(1784,96718788444595699669393440),(1785,1819518574713471015),(1786,1121502422369714342),(1787,109412398870107956040917039),(1790,1099011913835569335),(1791,118761350127763),(1792,222659493994568),(1793,114852675792886372311203873),(1794,1679904787778666545),(1795,224308761436232),(1796,6863017558368784269427),(1797,222109000056931),(1798,36271648864101102483046444),(1799,6125540256393235927987932551790632),(1800,12080971821),(1801,10847144907794660253719),(1802,1824007880555323415),(1803,1842038771873669164),(1804,2535600816102142037683230346780724),(1805,30829527068746484547903494),(1807,1914089222441812010),(1809,37783396483989686670753832),(1810,8117553794560386285702),(1811,213858971246598),(1812,1121530463808970936),(1814,792729753094307879),(1815,213858702778378),(1816,4612095889977903415318),(1817,7017996001001086570290467074949138),(1819,34155253821948813988233265),(1820,1558295504352665629),(1821,2877899264722257174534),(1822,162181455118376),(1823,139104933011676),(1824,13872496542763753201720),(1825,576510785451458589),(1826,891425031574052344718489354278),(1827,11437526291494759424041),(1828,2029376059480614297610),(1829,767614100285683728870908674075),(1830,2176950012070290743302),(1832,61479310120983581885907971940762877992),(1833,8195009592078595304595239553302568),(1835,222654258888719),(1836,11142099159290017587238),(1837,950361788171845811),(1838,139104530170069),(1839,1918673077040220094479),(1840,1089998668676251814),(1841,1842015682263474191),(1843,37782363281649782474809391),(1845,623997044361407791257462661287),(1847,1139547611231355037),(1848,626472924366146514227314466984),(1849,13429788193594314154028),(1850,576519582752784426),(1851,4722884455657577725994),(1852,1010267275345448851108805279782),(1853,7261399777570449922909246547361830),(1854,33853944816841031007215656),(1855,4612194960923368480800),(1856,10551947481162623344672),(1857,2398310943704054120463),(1859,120406858768459),(1860,9150404801458388541468),(1862,102816082534539),(1863,138553095553056),(1864,129205167022126),(1865,1080983767806246939),(1866,85220741349398),(1867,7600761188634916823101),(1868,14314966166514163875880),(1870,626472924366146531820909822121),(1871,62266764043574415167062038),(1872,1585399016404410400),(1873,2064513),(1874,927811895136878614),(1875,119305602301984),(1876,16106790991),(1877,16107814993),(1878,869297544769151130),(1879,106114953125934),(1880,78623671582742),(1881,102816485367922),(1882,995398333932773533),(1883,1288072927291637782),(1884,508942496047685664),(1885,1139547609419391129),(1886,1572993),(1887,1139543211104600221),(1888,4722830383871055749134),(1889,27505460707176517778759686),(1890,599233706930532178887803527200),(1892,136351656190009),(1893,200662080110598),(1894,25390246441301327309316143),(1895,1747463181846544456),(1896,15089999668772650590265),(1897,4612231017210392879133),(1898,576510784042172438),(1902,4722848401019082498074),(1903,4612095881731566329888),(1904,19647221518752543628550150),(1905,53175245572228331539964286925090848782),(1906,8681188242660230442564585647194127),(1909,119857237680263),(1910,842273747176325274),(1911,842272097841774731),(1912,4612104892779514535976),(1914,119859250946183),(1916,837769592356388891),(1917,65288783485260751829147798),(1918,421970740470230873575832562115997887414300),(1919,198465539989514),(1920,19647073944799953952104458),(1921,1139547611231772845),(1922,9335174031210683203752),(1923,4464621008333423632416),(1924,4722884429816101527578),(1925,13825851407),(1926,10469515297),(1927,1121529912375025817),(1928,13356582241024900415530),(1929,133603213615258),(1930,8855491110951476633678),(1931,9150512902143969075257),(1932,139104060399773),(1933,927827290380312609),(1934,1139547607271710834),(1935,1135035763588415581),(1936,1139547610493157490),(1937,9335147005764091469994),(1938,105563585773601),(1939,864776896603971648),(1940,104580717310647218387673146),(1941,1558304301049856011),(1942,108203104088588605979025455),(1944,1288061931168702478),(1946,8633945489401927565418),(1947,136904768495769),(1948,86446239810705911645421615),(1949,7626800101776696917023053826572344),(1950,8486430115488344629263),(1951,9335156016812576481457),(1952,128655343083563),(1954,1277985),(1955,2031745),(1956,1139544862251368629),(1957,1134992876594987040),(1959,16913399937),(1960,8855491099955487432747),(1965,157234122432534),(1967,1966209),(1969,62266542601580736218923030),(1970,106115221495975),(1973,1139544312495554741),(1975,83021718093850),(1977,1080969473886650401),(1978,12886147105),(1980,1245217),(1982,1117005967486820430),(1983,10552519438315299397664),(1985,1117012566838542363),(1986,1116994972370542650),(1988,1135043455740772441),(1989,1135043456009175133),(1990,1135020366264770638),(1991,1135039057962598493),(1993,871584749913088801013112733728),(1994,74962256181087484129280032),(1995,9298240005716868702286),(1996,7707939643711617773674649356976188),(2000,9335174031208804188328),(2005,8486448143090188738710),(2009,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573160,get4 s2573160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd646d682e51389 0x6e24b8c97106b6 0x9c46d841b995b6 0x2bde1b58a7895b7) (w 0x36c258dc4e913bd 0x146463b4b2b84ea 0x3e2443d878d0fb6 0x267c33e847910ea)) (q (w 0x176c2288688969b 0x10c45f08275018a 0x251606289448d13 0x2d3e418803b1059) (w 0x1f643ef8e7f0f9d 0x209c5a7882a96a3 0x1f5401d87da969f 0x2d3c16c87d90fbe))) (q (q (w 0x5843e6403b933e 0x89c3bc499f9022 0x27f46bb89c716ba 0x271a5a7c27313ee) (w 0x9cc50584f1048e 0x9cc4f98a02848f 0x282e2ce881293e7 0x1ca440a8e7f1049)) (q (w 0x17b43ca4b5b946e 0x8b460483df096a 0x2d24534889b0c12 0x213c40d87d905b2) (w 0x2d763d8882b10c6 0x1f445b0c32b1611 0x16740918813107e 0x1f625bacaab041e)))) (q (q (q (w 0x20ac431881b16c2 0x9c406289f496c3 0x1e2c1438e1896f3 0x1f3c2f08eb9169a) (w 0x3e2443d88770fb6 0xec23c847108ea 0x1e4a5c0c1b90f62 0x3e2443d87d70ace)) (q (w 0x1854309847908e2 0x2d3401d87730f2e 0x3dd45c047938cfa 0x2e060dc87930b2e) (w 0x2b40058e95048d 0x3dd45a7868913ea 0x91e0dc8b8104e6 0x1f3c5a8832b1c05))) (q (q (w 0x3e147c487970c26 0x1ec433e8b4d08f2 0x6e43c985970076 0x128c45884a08077) (w 0x2d6c254842d0d12 0x17040dc8b5d1456 0x3dd412387b10076 0x2dd45b0403b8372)) (q (w 0xec7ba867d0de6 0x2f3a01dc2470372 0x1c2c26d8b491842 0x1bcc3cb827d0d32) (w 0x37a4195867d12e6 0x3e2443d88770f9e 0x11e423884751f0a 0xee0dc82470076))))) (q (q (q (q (w 0x38045608c2d10f1 0x27d2123ca2b1c0e 0x1a66061846716ae 0x1e4e418882d0bc2) (w 0x185416b8d4d0b59 0x236413582870826 0x1e4c11a88779d72 0x1ec423a847108de)) (q (w 0x1dfc33e87730de6 0x2b04385487b94aa 0x357429185710dce 0x8d42d885af1ac6) (w 0x1e4e23787928ae3 0x21ec26d84dd0ae1 0x1dcc3d8847508e2 0x29543bf87930cfa))) (q (q (w 0x1a6442f44db8372 0x29543bf84db1b02 0x136e609846f0076 0x14642f085671441) (w 0x209c418882d1052 0x21446cd82ae8ae3 0x183c2f086df04fa 0x1e2a34cc47508e2)) (q (w 0x1b7e6b188590ace 0x3cec5e78e071661 0x9346ba82bf06a2 0x119c20d86df0b96) (w 0x11bc61086990186 0x1e343b986f308ea 0x29543bf867d0f2e 0x1b7e0618b1a8d33)))) (q (q (q (w 0x1a6442a886710ba 0x11bc0dc85970ae2 0x1e5c3c6877308e2 0x273c52a877f0cfa) (w 0x5742b846998f4a 0x1e5c3c6877308e2 0x6e434c85970cfa 0x215c20d8b908ae3)) (q (w 0x217c2cb80c308ce 0x136c2b8884f1b02 0x136e01d8c1308de 0x136c5a780c313e5) (w 0x1bcc43b45718076 0x11d4238867d0ee6 0xcac40e4699846a 0x1e2e30985e1069a))) (q (q (w 0x216615e809f16dd 0x239c2b385951051 0x37a416d882312e6 0x217e41388310062) (w 0xabc2d88415182d 0x19f43b985191152 0x21de48a82d70f8e 0x32c42f82350f7a)) (q (w 0xec3d8829d0372 0x159c0d5899690bf 0x20a416d89151bd2 0x282a16dc8271062) (w 0x2442018c8170062 0x105411c82371842 0x2d2437984b9096a 0xc433e8a2b1812)))))) (q (q (q (q (q (w 0x24541a488768063 0xc451b43498f7a 0x217c2cb82db0692 0x136c2e080cb053a) (w 0x1f040dc803b0ae2 0x61408486628063 0x9f44b384951266 0x230c4b988a50e6a)) (q (w 0x14646f48041095e 0x20c4408800b104a 0xd843de4109904e 0x42434c823509ba) (w 0x2f8423a84710f62 0x10b4235836b0836 0xc423780c308ce 0x6e401d857109b6))) (q (q (w 0x12bc51781228213 0x83c41888251052 0xaec5e78b7085b7 0x259c13e81790e16) (w 0x270a13ecc210a32 0x2104426832b095e 0x57413e4349902e 0x1dcc3cb89cf0692)) (q (w 0x11c433e87a50de6 0x11bc235836b08ea 0x104466f427d8186 0x230c38e859d107e) (w 0xb6c13e885d1096 0xdac20d81090b2e 0x30c233842d08d6 0x15c426d803108de)))) (q (q (q (w 0x5f2084c1b90076 0x13fc39181fd07ba 0x183c30985ed0c7a 0x149c3798797139e) (w 0x1ec4518867d0f4a 0xcac427847508e2 0x13ea0bec4af1036 0x273c307863d0a86)) (q (w 0x19f43d285270f2e 0x5f42cb88571462 0x206c422832b095e 0x4244158863109e) (w 0x11ac20d842d06d6 0xc423780c308ce 0x6e401d857109b6 0xee0dc87b68063))) (q (q (w 0x42618f81e11dd9 0x1f6a0bec3cb1069 0x9f63e487d311d6 0x1fac42088eb10a1) (w 0xd261ba8c7c85b7 0x130417580391609 0x59c77d40398212 0x12a4354416785d6)) (q (w 0x3b5442044db9046 0xb4c6a644dd902e 0x9ac681841305ae 0x3ae4379877311b2) (w 0x136a2b8c2350cfa 0x22a226dca2b1556 0x15c42388b150bc6 0x18c411a8361082a))))) (q (q (q (q (w 0xec01887bd0f62 0x22ca01dc1b9193e 0x125426c85ab0a86 0x11d423885190932) (w 0x15c6237846686c3 0x1eb201dc03b0f81 0x1a0449946998186 0x28ac03c84150956)) (q (w 0x2bda340caab1812 0x15c420d846b06c2 0x443b6868108de 0x3b544688107015a) (w 0x19e433e87731022 0x1e944e788c30e6a 0x11ac5978b6e8d53 0x11e43e780c31bbe))) (q (q (w 0x1aa441284db08de 0x18c441387a5139e 0xaba26dc0410012 0x2f3c339887903fe) (w 0xb5c16984450e16 0x19f43b989151152 0x1a0400884dc8d53 0x1aa440b884111a2)) (q (w 0x30245158413082a 0x1d1a340c8c30cf2 0x335a3a3c0ad0186 0x2b40618f8510fa) (w 0xa3c70285f28f93 0xafc30c834d06a2 0x5e45b782bb0b82 0xc42428c51912ce)))) (q (q (q (w 0x23640438bcf064a 0x24cc38584d90cc6 0x41c008876d092a 0x205c42084dd11a2) (w 0x11ac20d836b10a2 0x11c423a87c90ae2 0x104004868108de 0x19e433e878d0de6)) (q (w 0x1a9c33d88c30e6a 0x1292340c7a5139e 0x105425486a902fa 0x2aac6048a2b0826) (w 0x1f6c2748a3882fb 0xf3420d842d0fae 0x2b5c25284a30752 0x30c3a38f850992))) (q (q (w 0x1d8c4618679015a 0x214242fca550efe 0x18c442f846b06d6 0x19f43c686f30012) (w 0x11e423787a5139e 0x33fc743886c90ef 0x109c1b58349106a 0x21d4061857108d6)) (q (w 0x1a040be846f10ee 0x19f4461873f0e3a 0x83c0dc84db0c62 0x5f601d8031183e) (w 0x1bcc3c689cf10a1 0x48a26dc67d0f4a 0x209425885bb0822 0x48e08d81130fca))))))) (q (q (q (q (q (q (w 0x28ac20984150d51 0x323442146819812 0x5e41b085971406 0x106c1b5896714f2) (w 0x11bc7b7846708d6 0x1dcc39a89cf0d02 0xd8633e88c30f4a 0x16ec208859d1069)) (q (w 0xd843f588410962 0x6e4089811b0246 0x48e079820f0c62 0x3dbc235836b09b5) (w 0x1edc3de868108de 0xc431881b90246 0x5f407980090076 0x11ac59788588063))) (q (q (w 0x2c0628be10ae2 0x273c3db868108de 0x25ec01dc7bd0f4a 0x2092091c0310372) (w 0x15c43408a2b1e4e 0x12c4753846682fb 0x43c0be88410fd6 0x2c04e80950232)) (q (w 0xec09181b90062 0x3c92018c1b90062 0x574411403b82ba 0x5f626484a28247) (w 0x327a1b0c15d104d 0x1f0401884db8372 0x1a0603486a08063 0x30ac30483270f29)))) (q (q (q (w 0x19f437982d91612 0xc601887c48d43 0x105421c82811b35 0xd34515876d14c6) (w 0x351407e8e431c72 0x19f437983290962 0x1772354c8c30e6a 0x1252219c2750866)) (q (w 0x230c39a8a2b15d2 0x216656b80ad10a3 0x10d41b284491ab1 0x33140e48c4090ef) (w 0x21ee084831f02e6 0x1f9c1d889b30a95 0x26e43f884e90b1e 0x1fc2458c4a90962))) (q (q (w 0x11e407d827d0dbe 0x22c4515885908de 0x3b144e787810ec6 0x1ec43d28a5505b6) (w 0x13a443d87c684fb 0x1f0c3de8a550ec6 0x277a16dc7290f7e 0x1e044e784e90d32)) (q (w 0x18da34cc46f0f4a 0x3c7c42e889f0bc2 0x19f43cb85a10d32 0x1a6623a847108f2) (w 0x1a643df84e910f5 0x1f0c3de8a550ec6 0x1f3a16dc03105b6 0xb6a34cc4790f26))))) (q (q (q (q (w 0x1eec5d880310b16 0x1fa44dc8ed285b7 0x2de400546df9096 0x20c216dc2db0f27) (w 0xd3243dc82d1452 0x219c672835103f2 0x182444d86f3095a 0x21ec33e8a2b0e52)) (q (w 0xc42c882da90f7 0xb5c28f824685b7 0x17845148c210c2e 0x19f437987a5110e) (w 0x7fc2478c06848f 0x13a43128551160e 0x20c442a82d305ae 0x80c433887b1e3e))) (q (q (w 0x1ca452a87631042 0x1ec22a8ca2b095a 0x163c46186790722 0x2b426e487b815a) (w 0x21de43b89c889bb 0x1f1a458c58b0061 0x2a1c42e48d98e52 0x29942478f1091d7)) (q (w 0x19124cbc4a903a6 0x27d44e489b38de2 0x208443d858f13bf 0x28ac25487290062) (w 0x27d412688ea9417 0x20c435087df0186 0x20da350c4ad0956 0x934510c9971d02)))) (q (q (q (w 0x1a8443d858f13ea 0xc43948a2b1416 0x1a9c33d88c30cf2 0xb6c3d88a550ec6) (w 0x3b441a846a18372 0x1c2c3848c2d10f2 0x1bcc6108a31075e 0x136466f43af8cfa)) (q (w 0x20642c78813145e 0x214243dc8c30e3a 0x12bc4754a0b820e 0x28de353867b1416) (w 0x28dc2c78a211415 0x106c126836b10f6 0x1f242b889f508d6 0x230c33c803108de))) (q (q (w 0xb6c3d88a550ec6 0x27d4126899690f7 0x205c42684dd10aa 0x21ec3948a2b0d42) (w 0xb6c3d88a550ec6 0x3b54043814485b7 0x230c33c88eb0e5e 0xb6a0a2c6a70cf6)) (q (w 0xd4216dc0310b22 0x18dc3848613185a 0x3084518889f07b2 0x19f43cb86f3095e) (w 0xb6a26ec47508e2 0x399a16dc7bb1162 0x2d2461086e708ea 0x19f4379832b048e)))))) (q (q (q (q (q (w 0x184c700863a8c6f 0x2d24610834d185a 0x19f43cb86f30656 0x307c4bd46a188ea) (w 0x21ee02e831e8e5f 0x1e4c51584a9094a 0x23ae018859105b6 0x106c3e18ce90b95)) (q (w 0xc7402e824d094e 0xb6c3d28781063e 0x20a24bdc72f0f26 0x12a43c08763036e) (w 0x28ac3d28a550b16 0x59a4cbc827105a 0x173427487d70186 0xc74302824d1742))) (q (q (w 0x59e3d2878108de 0x1f0c0b3803910e9 0x129420d844b0992 0x11e423781b9094e) (w 0x23ac3c9887b0b16 0x1644018897b05b6 0xf3448940398062 0x106c5c784e91052)) (q (w 0x28ac25484a3094a 0x20b441886990bc2 0x59e41387a50f02 0x1f6a34cc2d917c5) (w 0x1f343ef87d50c6e 0x274405680c30d32 0xb6c0b380090796 0x1a660dc80390f62)))) (q (q (q (w 0x21545c28c211ccd 0x1a64489482d902e 0x28ac25484a3094a 0x318c40c469985b6) (w 0x18ec1958817103a 0x183c5ea487b8f16 0x13a40618b8f08d6 0x2154433885d0fbe)) (q (w 0x129420d84a910f6 0x1e5c379846f094e 0x1e943c089cf0cfa 0x13a431b881891d7) (w 0x1a8440e46378b8e 0x1a8431b882c8d43 0x1bcc23a878b10f6 0x1e943c0867d0f2e))) (q (q (w 0x80c4d8885c8c6f 0x3e123c5c85510ce 0x12a406186e70656 0x18dc20d84a30ae2) (w 0x23ac1d4878b0d42 0x1a8623c8a550ec6 0x11bc4a28d17094d 0x1a642c586a08f17)) (q (w 0xb6c01c81670f62 0x29f20b3c1b90062 0x16440b34699813e 0x6dc3eb41678062) (w 0x27420dbc7d50fb6 0x6dc06186a18f4e 0x12a42518b5f05b2 0x1e0416d89971456))))) (q (q (q (q (w 0x162c52a87630f4a 0x6e401c803102ce 0x30c42f8874836f 0x11bc4a2800b13a2) (w 0x15c426487468f4f 0x11e43d347db8946 0xb6c0b38039036e 0x2a8401cc0310b22)) (q (w 0x130c54c416785b6 0x119c3c5874709e2 0x230c2378679085a 0xb6c01c8bb11456) (w 0x1f6a0dbc1670952 0x230c5158679085a 0x6dc5d881670952 0x211a01cc2db0072))) (q (q (w 0x44c13e88250dbe 0xe401881b90f26 0x6de3e4857082cf 0x210442382471095) (w 0x1a82123c551104a 0x19e412381b70f92 0x6e40b387b11186 0xc42c880310b42)) (q (w 0x20c425e87e482cf 0x80c52b87ec848f 0x91c4b08c0703a6 0x3d2a13ec7e31456) (w 0x9f46a842db822a 0x3cc16d800b0222 0x224c3f2411197a6 0x9f640888311052)))) (q (q (q (w 0x20841018961180d 0x106c6a8827d0c6e 0x6e40798f6f0ae2 0x11bc4a2800b022a) (w 0x6e40b38bd30222 0x44645880390062 0x21da0b3c1f311bd 0xc40798f6f0b1e)) (q (w 0x22b45af427d8072 0x26c04a8a2b0952 0x446088803904fa 0x9f404a809d08cd) (w 0x2f4c088846f0072 0x16444fa41118072 0x3cc7b789d084fb 0x2544fa42db8b22))) (q (q (w 0x44401c82db0136 0x3652088c0310b22 0x27400582db80b2 0x13c40888039144a) (w 0x163c7b789de8aa3 0xc40798a2b0952 0x18de01c87bb11b2 0x9f20a2c1451041)) (q (w 0xc425481b71366 0x1f2442884af028a 0xe407986a70d3a 0x1ec43dd847108ea) (w 0xc42c886370aa2 0x26c04e85dc828b 0x33546a287ce84fb 0x8ac51584791f0a)))))))) (q (q (q (q (q (q (q (w 0x37846f185bf0186 0x1314260863f1b42 0x45425089810952 0x328c512800b00b6) (w 0x9f401881b9085a 0xe408884f1028a 0x5843d640399162 0xe626d80388223)) (q (w 0x3146ef41458f8a 0xd34566831088f3 0x2bc226dc6fb0dca 0xb42354551922e) (w 0x316421a89dc8c6f 0x1c01346a1800e 0xc8e0f38322804f 0x9d613a84310bb9))) (q (q (w 0x313a1e2c3c50941 0x287c56946df818a 0x24323a3c4f50016 0x7340b743c5878a) (w 0x128a3c5c8370e12 0x72418d47939332 0x213c0c188e08f4f 0x316c44747c99016)) (q (w 0x28644f485d88fb7 0x159c2a747e38c56 0x20b65688774903b 0x218a428c2cf1001) (w 0x212a42fc6570c9e 0x21ee42e883f1a26 0x2002019c0331085 0x224e65a88271baa)))) (q (q (q (w 0x22b6327865110c1 0x1cc4458c1070929 0x2b0c45848d990fa 0x213403b8ec091bf) (w 0x57441448eb9012 0x25160ae88249227 0x21124b0ceab0b75 0x5543f4497b96d6)) (q (w 0x265e56588449303 0x41c0e989c1184d 0x20fc41988371046 0x1cc454849998f62) (w 0x325c3df83b111a2 0xd9426749b18f76 0x106c51749b386c6 0x277e41f8a6b1383))) (q (q (w 0x16444cc89b10f61 0x344a4ccc4a9193e 0x60c49149b18e62 0x26662c589989247) (w 0x253446883f51521 0x1a9c52a873d0d3a 0x282e15f8a8e93d3 0x242e083890b1161)) (q (w 0x12a452a894d1239 0x237a48ec7b9020e 0x194c48e4a218836 0x3de417b81fa946f) (w 0x5440fdc95d06b2 0x12a43dc89e914fb 0x248a4ccc6531332 0x27a6402807703a6))))) (q (q (q (q (w 0x26663e389990f75 0x2bfc226860f15dd 0x10c413c460f8822 0xb340bf82aa951f) (w 0x1f440ad8f929543 0x11042068a9c9597 0x2a7604b874a8883 0x2b3632886551055)) (q (w 0x1a54460c6e31181 0x189c28285d695a3 0x19ec56785d895a7 0x344c3b2873709ce) (w 0x379a3b2c1070762 0x2472567c15b0166 0xbcc547491d8b26 0x2ad431585d70bb2))) (q (q (w 0x2ba65108a6a956b 0x27b617c89ed19e9 0x12a448e89b315d1 0x19444cc87c0923b) (w 0x2b4c231491d923a 0x1f1c48e87ba9333 0x2ba656e87b0923b 0x1eea42fc85f10d1)) (q (w 0x361c0bb4a37946e 0x20cc208884495ef 0x194c237879e960b 0x56c515479f8b16) (w 0x56c3ec4b098fa2 0x24720adca2b15fe 0x1e7e51b84a90f3e 0x5dc48ec2f71641)))) (q (q (q (w 0x28de0b182f1124e 0x28ea4cbc99710ad 0x56c3dc4b1b8762 0x1e7e3cf87c69643) (w 0x217427889c11531 0x28bc60c87ec9383 0x14e2597ca55129a 0x2cbc20d8467015a)) (q (w 0x233a5a6c8c30cf2 0x294c3eb4b4f86f6 0x230c51788f910b6 0x2d4653487d094a7) (w 0x1fba5abc4110b75 0x118c07e836b10da 0x253438e841b1a26 0xec452a88c3165e))) (q (q (w 0x20cc71c87e690db 0x2564091885896b7 0xec5a64b5d820e 0x2d764ac8b5d169b) (w 0x1fa442183291db9 0x1ec46e28b5d104a 0x2d764ac84a90b22 0x1f9c09186a91071)) (q (w 0x2d32354c9591046 0x20ca354c6a912b2 0x2d7401d86a912f6 0x1772354c9590952) (w 0x25ee2338c49012e 0x13c4458841b036e 0x253433c8a2b0b1a 0xc142548a551186)))))) (q (q (q (q (q (w 0x30c4bd41b792b2 0x6da5a6c41b08ce 0x25ea0dbc7bb193e 0x119c57280c309e2) (w 0x23e47c988b10836 0xc1452a88c3129a 0x1e7c26584cd0952 0x12a45108ae496bb)) (q (w 0x288626584cd12b2 0x25344588b4d1ee9 0x2884278830514aa 0x25643cf84a916ba) (w 0x2d5a354c1b70d52 0x20cc4248845128a 0x6de25481b70d52 0x1f9c57e80891485))) (q (q (w 0x1aa41fa8dc68d53 0x13843b6838d0872 0x23e4458849709c6 0x2954461894d0cf2) (w 0x2f407446a9820e 0x2bcc4584945814a 0x2bce1b18bcc9443 0x4404483f51491)) (q (w 0x22c4548876d008e 0x1cd40838ed511a2 0x1504461889f0cf2 0x1eec0db84a912b2) (w 0xd2e11a834a836f 0x31820dbcc9f036d 0x17dc4ccc9990896 0x3182524c79f036e)))) (q (q (q (w 0x29245a6c4f1162e 0x29263cf81b70bee 0x34b42ec84310e95 0x2c0c2968c6f09e2) (w 0x189c49b83051492 0x1d2e3cf81b70bee 0x2362524c44b18bd 0x16f450e48d9815a)) (q (w 0x23644198825108a 0xbd478248d9857e 0x14c463788d91eea 0x34b420d8a491606) (w 0x24dc254874b0b26 0x6dc2fb86271432 0x2b4c23441b78f3e 0x3ce432c88c485eb))) (q (q (w 0x1aa23a5c3051092 0x3cd2354c74b0b82 0x1d9632c883d0eca 0x2122354cf450d51) (w 0x2d323b2c6590eca 0x1aa246cc79f0b1a 0x2a3c4fe46a98952 0x1aa43d8859b14d6)) (q (w 0x3d24182896d0372 0x1aa63cf81b711b2 0x13c44fe8a8f0bad 0x2b9427848d98b36) (w 0xd941b185d713fb 0x1aa657986a89493 0x20cc42189e91081 0x27a646187351162))))) (q (q (q (q (w 0x1ec43b2801f0b1a 0x18c425485a10b22 0x6dc5818a490836 0x2d72547c6a90f3e) (w 0x1aa44b685031866 0x2b4e3cf81b7151e 0x139c5698d0f1085 0x236413c87b10bb2)) (q (w 0x2a3c7a4896d0372 0x15945818a490862 0x6dc3cf86a90c86 0x196441e4279860a) (w 0x14f455485be8d53 0x33e4524caa511b3 0x1e7c13c85ff0c7e 0x2d6a547caf3036e))) (q (q (w 0x55c7b14aa59586 0x3d6c3f64aa98fce 0x2aa4461886d0cf2 0x1ec43a5896d060a) (w 0x119c53580ad0b36 0x21b64b68b2e8e97 0x1fa4422815719fd 0x2a9433e873f10da)) (q (w 0x12a44b6874b0836 0x27f44bd474b951e 0x25b446f87ba90db 0x21b44fec41b11bf) (w 0x6e2552c363060a 0x1d2c5528aa992da 0x17f40db84a9151e 0x1ff23a5c79f04f2)))) (q (q (q (w 0x2122547c3050cb2 0x25344588aa58cb2 0x60c547821f0d76 0x25a4354895b00ee) (w 0x16442c687b113d2 0x12a4436841b11be 0x1d2c26685fd060a 0x16fa2fec2790f3e)) (q (w 0xe540bb86bb8486 0xe562c684631a5a 0x2a94458810717cd 0x2b403b83950836) (w 0x16444d687b103de 0x17f40dc896d0d52 0x18fc2ff874b1606 0x1e7c0db84a904f2))) (q (q (w 0x20e453c883483df 0x41c0a78077107a 0x230c3d28679139e 0x104438c8a7884f3) (w 0x2124422884100ee 0xdac27382791066 0x119c231897b015a 0x162c4b683050f62)) (q (w 0x27f40f785970b26 0x9e60f784a90b16 0x9e40dc858b12d9 0x16ea0f7c1b703de) (w 0x1fa4422841102ae 0x24d213cc8331092 0xe560b18a3d124e 0x14141b4844b08c5))))))) (q (q (q (q (q (q (w 0x2ed427883ef0a5a 0x2ad417981771782 0x17dc49b86271432 0x1e7c18281b703de) (w 0x7be78d8822836f 0x2564237803b1455 0x208a2fec4a9036e 0x3dd4515471996a2)) (q (w 0x12a44ac847f08de 0x17f40db879f099a 0x20ac0af87ee8bfb 0x1d2e51581ef15fe) (w 0x1c62436c8c91055 0x28ac23f8f7315fe 0x4bc1a848c988de 0x1aee2c186ba91bf))) (q (q (w 0x17f46308f3f11b1 0xfbc1f58af30f3e 0x24d60db844f09a2 0x55c3f38aff0fdd) (w 0x12a449a896d1456 0x28aa49ac1b708de 0x25a623784a91ef2 0xe844b48ab70ec9)) (q (w 0x18c4254848b111a 0x1ec42d081b7089e 0x11fc2fe879f0b22 0x6dc49a879f099a) (w 0x23e40ad8aca8bfb 0x17f43b2c96d1186 0x12a449a84cd08fe 0x17f63cf81b708de)))) (q (q (q (w 0x13342c5847f0ec9 0x1e7c25485fd126a 0x31822fec1b708de 0x17f43cf85f7089e) (w 0x12043cf8b03036e 0x20c20dbc1b70bfa 0x17f64a788690cb6 0x1d163a2827314e5)) (q (w 0x1f943b2cdd314a9 0x20fa3cfc8231052 0x177c54b488d9d2e 0x29542268a2f0ec6) (w 0x6dc3da444d8762 0x280c31b89f2926b 0x217e456885e8c6f 0x20fc3fa8a3f10b9))) (q (q (w 0x253e4ef885c915b 0x1fb24b4c4b30fcd 0x124c4b483b10966 0x12ce61f87e68927) (w 0x2002480c9011be1 0x277e65a88271246 0x33da4f4c26f1979 0x3a345fe49fd9bfe)) (q (w 0x1c667be871894e7 0x2a3e57e81011a25 0x11c423a87350812 0x1ca461a889f145e) (w 0x1edc3dc87bf0f8a 0xc7c4f4831c952f 0x284454b87c693d3 0x52c4d887be952f))))) (q (q (q (q (w 0x26c64d8814a954b 0xebc61281010849 0x11c423a833710b2 0x200c5158555112e) (w 0x170441e88371e2e 0x106c54443af8f62 0xec451783ff084b 0x13742388afc9513)) (q (w 0x52c0808a8910b6 0x102438d8679015a 0x230c64d846f071a 0x1704515889f0c9a) (w 0x106c39944dd80ee 0x280a399c46708d6 0x35b255ac199018e 0x2ade6ca8bb100b2))) (q (q (w 0x2062561ca2f1225 0x208a569c813145e 0xebe2fe883f075e 0x270451784dd1051) (w 0x2a6420d85fd075e 0x13c43a287b109e2 0xebc5618122875f 0x2a6420d859115a6)) (q (w 0x16840db84a90bfa 0xebe2c684f11426 0x248c725801504c9 0x28c42a185470a02) (w 0x2f746118a6b0836 0x273c48c846f071a 0x227c49586f30cea 0x1e9432688591456)))) (q (q (q (w 0x36fc29f8a550cfa 0x208c41b88351006 0x3c0226eca11107e 0x2024475853f8096) (w 0x28bc51884951936 0x253c5358c230836 0x253449586f308de 0x150e52a867d1456)) (q (w 0x3a7c1d880ad0e65 0x150c2378829196a 0x18342e084dd1456 0x115a26ec7b11422) (w 0x12a426e416982d2 0x133c1eb89b3036e 0x16342788a13075e 0x2a1226ecc9f0b22))) (q (q (w 0x31c55b454388ba 0x9cc51285430c6e 0xebc2c8893509ba 0x1eec2c684f109a6) (w 0x246445d8494875f 0x325c52a864d129a 0xfbc46c822b0f62 0x26cc68e84cf07d6)) (q (w 0x13c45098a990836 0x164425489350b1a 0x32643e844dd875e 0x2a243df45479006) (w 0x28ac64d846f015a 0x17f67bc864d0e36 0x3a8c7bc8c970a8e 0x164469e84a90f62)))))) (q (q (q (q (q (w 0x151e1d784d309ba 0x1ed42a389ad079d 0x6dc2c884dd0b1a 0x2a9a1d7c7bb075e) (w 0x137652a831d129a 0x151e7468d6d14e5 0x12a42e08c9f152d 0x22ee208885690b3)) (q (w 0x1dcc67f83471399 0x10443b3876111f2 0x20dc78a854c8ecf 0x1d9c33248d9907e) (w 0x1ec458d82350822 0x206441088111036 0x44c46e46659026 0x118a3b3c31b063e))) (q (q (w 0x241409b48eb8a1a 0x5845968ab0920b 0x208c41c88030fa2 0x215c55887d682c3) (w 0x1d846b488291012 0x13843a4873f0dfa 0xc7c22b81c902a2 0x139c508800b0226)) (q (w 0x43c5f7476188de 0xec445d410f8ec2 0x86a3b0c3ff07fa 0x58245dc76111fe) (w 0x12a455b87b1021e 0x12142378bb31422 0x2a92087cb7307e2 0x12a40798c9f192e)))) (q (q (q (w 0x5446f284e091ff 0x1ec40b088ff08ae 0xe0455a846d015a 0x2dcc1f8810f000e) (w 0x2ecc475846f090a 0x166c27386651422 0x6dc1d784d310b2 0x2b3c3eb410f8952)) (q (w 0x32c2475c80910ae 0x125439b8c9f192e 0xc7439bc4a901e6 0x43c20d85d50f62) (w 0xebc2cd84e70cca 0x231a087c4a9036e 0x19960498c9f192e 0xc72463cd1311d5))) (q (q (w 0x121458748eb93fa 0x273426a8773133e 0xec411a84110ace 0x2084408881b0f62) (w 0x270a26ac8131032 0x2ad455b48ff9202 0x253e2e987e29203 0x7840bb8bf719ee)) (q (w 0x2fbc18e831f11ba 0x2aa4cfcc37120e 0x267c26a49ad846a 0x253c18e499f8952) (w 0x2cf420d80c10e6e 0x13543d8899f14ce 0x12a426a89010952 0x253e4838bfc8e6f))))) (q (q (q (q (w 0x1ec40adc15b02c1 0x28442428ab708de 0x138448488c6933f 0x11bc0b080f31eea) (w 0x1c55a87b102d2 0xfc450884a9133e 0x28920b0c485186e 0x1cda0b4c2730a86)) (q (w 0x284c26784d502c2 0x12a442c859b021e 0x1eec1d784d3036e 0x2084226881a821f) (w 0x58642f88131032 0x2ff418f89831ddd 0xd6c1ac81bb120e 0x217c55f88d889ab))) (q (q (w 0x8ac64b88ba8a87 0x118c17b836b078e 0x1ec418f81c911d6 0x325c1b588ba8e6f) (w 0xf1c06a822b08da 0x122c0b182f7026e 0x17542a18737089e 0xc7c0e4831d09ce)) (q (w 0x60461447378f62 0x24643a684951c96 0x1934276894d0cea 0x200c2a18a550f4a) (w 0x58c529454390be 0x106c2a184d502a2 0x12a439b8a131532 0x72442f84f70b82)))) (q (q (q (w 0x9344a7831f00a6 0x2adc3d88907063a 0x253c18f81e102ee 0x1356483831d04de) (w 0x58239bc0b30f59 0xebc4d9859b09aa 0x134c08784a9036e 0x9343c5854289ab)) (q (w 0x106c26f84dd082a 0xf5c59e846d08de 0x2b2c47388cf0182 0x1cfc3b985ed0bd6) (w 0x3c5441c867d0f46 0x217c27b883f107a 0x3de464d45438702 0x217c59e80ad0182))) (q (q (w 0x11b420d8a2c8bd7 0x17ac227848b0182 0xe044d9885f01e6 0x12a42e08ab50a86) (w 0x113c060848a8a87 0xc022f5ca6708da 0x8041ad8ead02c6 0xc740f6826f02e2)) (q (w 0x1ec40028543063e 0x12a40db8161156a 0xebc08784d30b36 0x183c424416189aa) (w 0x20cc4258843108a 0x12a442f816109ab 0x249c6004161875e 0x150e6c389e90262))))))))) (q (q (q (q (q (q (q (q (w 0x1ee47a78c970bf9 0x17b625487b11a7a 0x20122fec7b50a86 0x24043e987fb159e) (w 0x20544228d3d0a86 0x43c0b085fd1066 0xebc26981b70952 0x217c2548ad2821f)) (q (w 0xf1e17b83c682c3 0x115c565815114a5 0x27a41378931078e 0x1cfc24a80f3063a) (w 0x217c52a867d129a 0x36fc7258802878f 0x213449188088a87 0x9342a18a2f00ee))) (q (q (w 0x3cc18f831d0392 0x253433a8919092a 0x1ec452a87a50c9a 0xfc442c83c70e8a) (w 0x6dc2548161099e 0x106c1d7885f09a6 0x13c45098a990862 0x12a442f84d5021e)) (q (w 0x12a42264161875e 0x206c32888131032 0x32ac41843c79042 0x48c51544d5959a) (w 0x24ac3b9807f17ba 0x20e441a8a550cfa 0x48e26a883f1e2a 0x150e53585d313d5)))) (q (q (q (w 0x215c48984110e79 0x17f422687c08bfb 0x218c0ae8b6a889b 0x135422684d51062) (w 0x284c26783d70246 0x43c0b0860d09e2 0x48e25485c1075e 0x27a4226c13106b5)) (q (w 0x48c2f68d871262 0x134c0db83c7186e 0x58408784f1075e 0x24ac28d8bdc8247) (w 0x194452a8aff15de 0x133c1eb84110ace 0x183450985c10952 0x2114421884b1066))) (q (q (w 0x5840918841075e 0x33fa087c10f09e2 0x165c087412382ba 0xebe78387b282c3) (w 0x1dc12687a7043d 0x213c40587c90306 0x13561658a00878f 0x17b6225844f14d5)) (q (w 0xa9a2fec58b021d 0x19d437f878b9ba2 0xf8c53447a78f4a 0xf8e09787a70f96) (w 0x209c4008851136d 0xf8e3d2867507c6 0xc6c20d85611531 0x12a418e80f3092a))))) (q (q (q (q (w 0x50c78383c68f4f 0x1bfc1538dbf1bba 0x193448c87a50cea 0x34e409a80ec8287) (w 0x2d1c01a8143057e 0x7ac0f1889d02ee 0x106c2ea84950ac6 0x29544a684a914d6)) (q (w 0x16a209ac26f049a 0x32846ee884f06c2 0x50e23787b1054e 0x3c5c1658aff10c1) (w 0x19d409a846f0286 0x1ec412683e30f4a 0x48c40541358952 0x4d43d341239006))) (q (q (w 0x23e40918a55129a 0x12a42f68d1d1186 0x7245dc84fc8247 0x20044ef85190306) (w 0x48c4158827105e 0x1ec468e87a5139e 0x17b426783ef07ce 0x164c4d9893509a6)) (q (w 0x48e0b085fd021e 0x2394010845f01cd 0x29ac2ed85eb0916 0x4cc48384950836) (w 0x12a418e80f30262 0x5447c941338bda 0x4d646188f913fe 0x1e9433a8dc1054d)))) (q (q (q (w 0x4d451e82bf0f66 0x2534099824d04de 0x1ec468e84a914aa 0x43c2c985fd1366) (w 0x58426989350246 0x4ce2b08d948247 0x164c4d985ed0e8a 0x11546fe4135821e)) (q (w 0x4d409141438896 0x1372091c93502c2 0x284453585430836 0x213c0c1880a826b) (w 0x11bc242815a82c3 0x1ec450884a9026a 0x29ac2e789ea826b 0x48c2c5813482b7))) (q (q (w 0x26cc2c989350b2e 0xbec22b4135821e 0x17ec24a80f306b2 0x29ac4f5841b0862) (w 0x227c237894d02a2 0x206c2088aff14aa 0x204c41086530b16 0xfc426981b70952)) (q (w 0x26cc2c985ed099e 0xf1e08781350246 0x78c09889ed02ed 0x150c2fd831b063a) (w 0x2c821f1c58b13d6 0x162c1f1846f1e9e 0x12a409a83c71a7a 0x164c4d9812309a6)))))) (q (q (q (q (q (w 0x286417f4135821e 0xbfe22584551766 0x133c5b9845513d5 0x24f467f43c79366) (w 0x2cdc0e4815d0436 0x204c254815b0ac6 0x206c2cb87b1046a 0xf8c2378afe87c7)) (q (w 0x204c40d88110952 0x17f41e383ef07ce 0x164c4d98123036e 0x220c2b143c7821e) (w 0x18dc0ad8be1018e 0x56c099816882b7 0x165c1f383ef1366 0x4d40a184cf0b16))) (q (q (w 0xf1c08781230b26 0x20843298a8282b7 0x5a41398ab282d3 0x4d40ad82e91656) (w 0x1eec08781b70246 0x48e60287d2821f 0x379c67f80ad1975 0x247c75b41358822)) (q (w 0x5a63cf882482b7 0x177436d80ad1681 0x28bc20d86a71b42 0x1d9442d43c78952) (w 0x27f42ee43e38fe6 0x253405a8e3287e3 0x2b5c3b6838d08e2 0x3ec2dd8a2b14aa)))) (q (q (q (w 0x1156419883d0fce 0x258222bc0b50ce1 0x227a24ac83d03de 0x1fba267c41102be) (w 0x227c4a68411147e 0xcd433544d394aa 0xd441a682370472 0x1d2403686fd1c5e)) (q (w 0x104467f8b3f0daa 0x134c3f6885701f6 0xec3cf83e30596 0x11543dd84dd92b2) (w 0x1704254858d0076 0x13522a1c7b312b2 0x1e9411585cf92fe 0x20d46df81ef112e))) (q (q (w 0x2564411883d1006 0x28ac20d8a6c83df 0x11c438045d5945e 0x138403a806f010e) (w 0x87447082ab0a3e 0x224436984d511f2 0xd4437986f70df6 0x17522f5c2cb0306)) (q (w 0x1f84404880102be 0x173c34b415f900a 0x60c2f58c3f0456 0x17543f6884d00ee) (w 0xcd44c643e387c6 0x1bdc35e834d043e 0x2d42df851709aa 0x56c1158231016e))))) (q (q (q (q (w 0xb2c03b81830bd6 0x1fa442188491082 0x57c01d816907c6 0x25642c887b103de) (w 0xfac1eb84a915e6 0x13c458b84d107de 0x29820afc10f0a86 0xd3430e833508ea)) (q (w 0x8dc11c86fd110e 0x33fc05587490e86 0x210442285190596 0x13743f48849104a) (w 0x13441eb803b12b2 0x125408784f1162e 0x5a6254854302be 0x1f8440084cf1015))) (q (q (w 0x12a40af849502d2 0x135437b415f92b2 0x14644018dbf04d6 0x2cc0ad4169906a) (w 0x3c5c0b4883883df 0x24c2f54169907a 0xf5c2548861109e 0x16f21ebc95902d2)) (q (w 0xf5c3e283e38596 0xf5e4ac81690952 0x201c40585191359 0x5a41eb880d092b) (w 0x165c26887b10b16 0x57c2c984a90bda 0x1edc7868af312b2 0x3c1c2c6883882bf)))) (q (q (q (w 0x232458643d7907a 0x16f44228857145e 0x2dac43044cf8596 0xf5c2c684cf09ab) (w 0xde44ac84cd0952 0x1ec4087815f1606 0xd321ebc7b30b36 0x8b437986db1dfa)) (q (w 0x225c33e86a70462 0x133e41e8f171b7e 0xb2c3df83c70f75 0x13c40878959099a) (w 0x16443d884cf0f8a 0x25640938631036e 0x6de08783d702be 0x1c643fc8b4f0a8d))) (q (q (w 0x3e52267c95902d2 0x215a26ec9590952 0xb2c1f18845078e 0x1ec426a84f10952) (w 0x133c26e8b4f0a8e 0x256426684a9036e 0x43c0af89351606 0x11c454741b787ae)) (q (w 0x16ec515894d0812 0x20344048a2f14aa 0x12a40db88051006 0x2c0c1c289590b82) (w 0x1f220dbc10f02be 0x1d3412684ef0dae 0x7ac089866f0642 0x11ac005836b0082))))))) (q (q (q (q (q (q (w 0x1f642188483169e 0x2cc05b80b51b42 0x213c0c1815b015a 0x170425482cb07c6) (w 0x1dc49f415b8a82 0x21846ee823519fe 0xf5c0ad849487af 0x165c3d8859302d2)) (q (w 0x133425481b70b16 0x57c49a8b0312b2 0x2b920adc15d021e 0x28bc20d8a2b08de) (w 0x20942c988231052 0x151c0568e9e82d3 0xb3c20d8b4f1b42 0x13c441483c7145e))) (q (q (w 0x1f3a0dbc8230952 0x32d456781350906 0x208c254858b1056 0x165c3d8810f1606) (w 0x13342548169036e 0x20944ac89350996 0x57c0ad8b031002 0x7ba09acc9f021e)) (q (w 0x56e42687d70306 0xc740f38eeb0015 0x57e21885d30636 0x24c41ab80e306b5) (w 0x31840af8a6b0916 0x166c4fb85ed1bda 0x38e0878935026a 0x57e679850312e9)))) (q (q (q (w 0x29220b4c96d1f29 0x37b426883eb07de 0x43c27885ed0b3e 0x7be22a8802836f) (w 0x215c03b84110da9 0x7bc13c84d30fda 0x16347a2896d0b82 0x12a407187b1036e)) (q (w 0x1cca071c935026a 0xe9c0ad84610762 0x5dc1ab81c1057e 0x190c5db85b30b6e) (w 0x38a0adc4f11bda 0x154c79140e395e6 0x1e2c51941b78ac2 0x10c42e9893a8383))) (q (q (w 0x86c6a986c083df 0xd641158151192e 0x11bc24588f506ae 0x7240f181ef14d6) (w 0x31841f783e70ac6 0x2c5c579896d09a2 0x165c2c587b1036e 0x24d425480e30b26)) (q (w 0x1452071c10f026a 0x27f406483a113ae 0xc742e885d3088e 0x17fc4ff813117de) (w 0x57e2c6837902be 0xd6c47a82010ecd 0x57c0b18a3d169e 0x2c220afcb03099a))))) (q (q (q (q (w 0x1eca13cc6a91efa 0x222c3a486db0382 0x56c09141c1992e 0xd5c15f81c112b6) (w 0x174c32185b50b6e 0x37b44ff815107e2 0x325c13c824d09e2 0x1f72091c5910f62)) (q (w 0x7044ad8c050cb2 0x5dc1228357057e 0x48c43783a10d76 0x2c0c2c887b1192e) (w 0x4c418e824d02a2 0x57c2788ded13fe 0x43c09a893501c6 0x27fc0a881690952))) (q (q (w 0x57c2788ded0952 0x24d4087813501c6 0x23d4100899c8247 0x58c51e8b4f06b6) (w 0x1a4c39f888a82b7 0x1ee46d080ad1d6e 0x27fc0a8813118ea 0x6dc3d8896d1bda)) (q (w 0x56c09185970b16 0x12a407184cd1606 0x38e0878935026a 0xbfa091c1bb1515) (w 0x17dc49a8c61089e 0x3182098c10f01c6 0x43c07185f70bda 0x4c4242899915e6)))) (q (q (q (w 0x4c608780e30bee 0x112c17a8eeb0191 0x30e45798c6113d6 0xbcc17d8c4b063e) (w 0xfbc5b989371432 0x24d409884190c86 0x4c608780e30bee 0x2d3c06980d91209)) (q (w 0x251c3f1827718de 0x39bc67984f10416 0x2dcc313852d0a62 0x333c0bb41358bee) (w 0x4d4649857f0ab6 0x17dc2668e6f142e 0x113418f41359606 0xbcc64a8c4b0a06))) (q (q (w 0x285c3138531026a 0x2ed45818b731cde 0x38c2fb8131099a 0x3652071c10f126a) (w 0x2e9c13a8bb10f56 0x4d616d8bb08263 0x57e55a815b8016 0x56a0dbc0e3126a)) (q (w 0x9cc0db859f15ba 0x4c607189350262 0x9d43a3850d1391 0x2434484310176) (w 0x2ee0718131000e 0xda40f68b4f13c1 0x365409a8add1b32 0x50c05d84cd156e)))))) (q (q (q (q (q (w 0x38c087893504e6 0x72433287b08177 0x165c5d88d9501e6 0x38c05d89350b16) (w 0x144424584688177 0x9d45c982e709e2 0x24ec0f78adb018a 0x50c1398c6115e6)) (q (w 0x25c447e89c48263 0x43c05d81311d6a 0x4c6071893504e6 0x7a42c585930251) (w 0x24d409882730636 0x2ee071810f0176 0x17dc6fe843102bd 0x24dc22e82b88253))) (q (q (w 0x4a42788def14ee 0x17dc64882731bfa 0x43c07180bb126a 0x38e41d883c8177) (w 0x205a087cdbf0559 0x373a094c7eb0666 0x3912098c14910fa 0x8c013414382f2)) (q (w 0x57e53d83fc804f 0x6de23984770e15 0x6ee1718d290c55 0x16ba0e0c2691b61) (w 0x1cfc3b984e307ca 0x31c60d41e98826 0x82e03b83fc83df 0x91620484ad09c5)))) (q (q (q (w 0x19c2134cc6f0a75 0x2343804275815e 0x69c10c42798876 0x5c0d38c54859f) (w 0x87410d80850092 0x1a74361814d0296 0x252427142db850e 0x74c5c2857685cf)) (q (w 0xbfe1678e0e85eb 0x1bf41a882db069d 0x334041814885b7 0x1b0c7714083815e) (w 0x2a3415d43338dfa 0xbbc235862f0732 0x23140a743a7890a 0xa5406f80a8829f))) (q (q (w 0x14c09f813d08a6 0x44c004831f063a 0xa560e98a6481bf 0x13ca1e3c4111295) (w 0x6545cf43d78d0a 0x1f21f1c2bb0572 0x216a03ec4050b2a 0x1cc424c43f189d2)) (q (w 0x11367658578888f 0x206a1e8c3e707a1 0x7dc189444f84b6 0x4bc428445383fe) (w 0x11566968626825f 0x2aec1fd44699502 0x122e6e287b488e7 0x4c629c81311029))))) (q (q (q (q (w 0x12562e487810f49 0x208a267c4a909c5 0x25cc46b44d19e2e 0x20fa269c64d1592) (w 0x8d456444d58ca2 0x14366338a5489bb 0x1932288c3c9094d 0x12bc270453993de)) (q (w 0x151e17b8a3c8a87 0xd5a282c5050c4d 0x19f452f455385e6 0x9ea2adc5670ca2) (w 0x21c336409f813e 0xa9c15582830ac3 0x8dc37e86db069a 0x158e56486a70472))) (q (q (w 0x13922bbc2830cd9 0xb0c132457f8822 0x5d43018cf28587 0x177c2b287708b6b) (w 0x173e3bc86428b7b 0x39122e8c1af15cd 0x1c74461429f853e 0x38a4608852a8bab)) (q (w 0x14e61d885388a57 0x52c0a680b701ed 0x17b63cc863c8bd7 0x20922fdcf41043d) (w 0x1c022fecebd1196 0x2a440448439008e 0x4439a876d1832 0x2b5c46186790296)))) (q (q (q (w 0x227c515838d01f2 0x180e1ec83b88bff 0x11400881cf1315 0x19e456b814b0626) (w 0x187652a86e31186 0x102e207840b0e15 0x103e1ad8cef06b1 0x18de32984bd113d)) (q (w 0x3c0fc828d1315 0xd4404180cd035a 0x17b2007c14d019e 0x17843d140838656) (w 0x128468584a2819b 0x5560aa8790819f 0x2952007c00f0699 0x260441241ad9d7a))) (q (q (w 0x207c1658810851b 0x205414685fc8bdb 0x2114083881a851b 0x19960228b648bfb) (w 0x862336c25b14c9 0xb7c6c14685846a 0x36e43fb8b7e8d13 0xc9c726814a8d2f)) (q (w 0x1a7405b82c1058e 0x1a9c3d48ac910f2 0x19aa35ec3431d7a 0x51c7178311064a) (w 0x1bfc7138e988d83 0x19ec4fc86c115ae 0x1b061a18ebd0d4e 0x1b02369c42715c1)))))))) (q (q (q (q (q (q (w 0xb1c36ac06d00e6 0xd3c1a886bd064e 0xd0c75e867d0de6 0xa9c183834c8d7b) (w 0xd0c75e81a50356 0x1bde0368e2e8daf 0x2408c88e312f1 0xde01b80ec8df7)) (q (w 0x2762076c09b17f5 0x3ae07380eb0746 0x20fa1d1c07707fd 0x15418f4719995a) (w 0x34c4100807b80f6 0x8c133817706ae 0x220403d42018562 0x1ee1008d870046))) (q (q (w 0x1ec64f8ebd0d01 0xd941d08daa8403 0x99c1398db70a76 0x1cc620888be8d03) (w 0x2e7a1e7c459079d 0x11243154743818e 0x1d1611a89cc8893 0x106475e803b15ad)) (q (w 0x5c408480f30226 0x1ef427484948e8f 0x125675e87bf0f86 0x14cc31485df0832) (w 0x9cc126874702ee 0xac43a180ad04ce 0x8323a3c58b0b1a 0x2dcc03285b90b0a)))) (q (q (q (w 0x36dc299817703c2 0x99c15882730e8e 0xf3c24a40658e86 0x19431585df0b16) (w 0x99c3a3852b049a 0x196158859104e6 0x211c1e7cc8f1085 0x14ae64787ec892b)) (q (w 0x125624a80fb0fe2 0x12543f580fb1081 0x3af40d68ad70efe 0x161675e88c2892b) (w 0x1d0c002811b0e5d 0x18a42ef84948b73 0x11bc3a5472f837e 0x12a46608af314d6))) (q (q (w 0x5dc34082090c8e 0x3af469d8e8d0e5e 0x934697859b0452 0x1415a80ad04ce) (w 0x16e43a181e70562 0x1ea22dcc06504e6 0x16e4034807b1d7a 0x1ec42cb8f79015a)) (q (w 0x8a40df868080f7 0x9cc6db82010b36 0x19415a82b104ce 0x1ea100c74303ce) (w 0xd6464f407b8186 0x167a2dcc2b102a2 0x133406f4681972e 0x4243408b7301bf))))) (q (q (q (q (w 0x13ca397cb450226 0x187c730859f03d6 0x13141f383ef18c2 0x39842cf436786ce) (w 0x1914323861f0afa 0xd9e5b9845f06ce 0x99c2c3868102ed 0x187e032807b041e)) (q (w 0x14b408d8b6d0929 0x16241b4831f0412 0x2b4126861f1a8e 0x18ac30085df0b72) (w 0x83c39783670c5e 0xad43a1806500f6 0x2c7230fc2b104e6 0x191c30f8b7b0afa))) (q (q (w 0xd9c31586010c5e 0x1ec10782670e5e 0x9cc15a874300ca 0x7ac1eb461f8562) (w 0x6fc1ab849487af 0x18ac2ef862f172e 0x215c4d888448d03 0x7a055c0770156)) (q (w 0x2ac41c82490cba 0x1a040bb820d0456 0xc7c079811b00a2 0x145c2dc80ad049a) (w 0x18fc1eb84a90c5e 0x187c15a83670c56 0x19403d820f0e5e 0x9cc3a182670562)))) (q (q (q (w 0xd5c75e8ea48157 0x2ac18b8109037e 0x9cc39783670c5e 0xac43a182b5015a) (w 0x16e4032807b041e 0xad60f0820c8157 0x3d3c2dc855f00f5 0xd3a03dc0ab00ca)) (q (w 0x20c2055c82b14de 0x20e21b3c863046a 0x14c18f455f995e 0x3adc4aa83a28c3f) (w 0x1a067a78a408c7f 0x99c1588d2f00ca 0x2bcc68f862e8e5f 0x46c0b2864701b6))) (q (q (w 0x4244c28b43072e 0x59206dc35906ae 0x34840178b7301be 0xd5c06d8171037e) (w 0x99c697872f06b2 0xac403d80650e86 0xe6403e8108805f 0x125206dcd5b0a6a)) (q (w 0x166406d84c11606 0x18ac2ef862f0b2a 0x4fc252849481b7 0x3cc18f805300ba) (w 0x3892029cebd15ae 0x14a06fc0050236 0x4f2054c0ad0152 0x125406881130c3e)))))) (q (q (q (w 0x36c06f80a900a6 0x93431585df0c02 0x16642ca85b9015a 0x9cc13382b1005e) (w 0x14e138874300f6 0x117c20283ed19f1 0x14c5b983630782 0x2b4758874300f6)) (q (w 0x14e0178ebd0b72 0x24c3e388fb0f81 0x145c75e867d0ee6 0x1ec413382b11b6e) (w 0x1ec2ca8273005e 0xbe03280530402 0x14e17685331b6d 0x14c15d8ba31cd5))) (q (w 0x99c139817705da 0x17944c64053805e 0x1ee3448d3480cb 0x7ac054c1c30015) (w 0x1ec0bb896f1876 0xf7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,435608955239042172246866945141269950808074),(15,106115154051119),(18,101167351849095),(19,133055537864839),(20,6899911046515666509959),(23,1121499123834839191),(24,9150666050926625734784),(25,940906974040123966614305194044),(27,65289410679054060817121415),(28,9150620989088540393593),(29,12886179873),(31,106394770402113081545064480),(41,9298280512273448853676),(50,2454461274771610029127131088437254),(61,477901379198506812508768231558),(62,8154397743114857177230),(63,1657386792527913033),(65,4722929492202868973627),(72,134700644655253),(73,131954280636463),(79,1089987120515678387),(81,9335174031210079256727),(83,8117382631936224346265),(84,102814471766150),(85,6490995067490967796555642650886176),(92,1992356458997280227334),(93,133605495619790),(95,1139547610761797816),(102,4722929499351238410332),(103,8117553796211801292946),(113,9298276038911934242894),(114,1139543762806513837),(117,66800678634040638034854036),(118,981883135527706767),(123,224852074258438),(133,1824007880823758854),(134,27202970889757340920266758),(135,6288116491816483782657345130455062),(136,10201079841),(142,102265051635847),(144,119859250954395),(145,76473745663680668939722921),(148,8486340029207381065789),(150,386576056749472643801173466243810168381466),(151,1116998272919207993),(152,10552519497145680920598),(153,1094503917302538423),(154,133603213631627),(161,891425033308082321392344514600),(162,1117019163707097216),(167,70370489188366),(169,1288059731944095769),(170,11806492703664504242205),(173,1094477526070345862),(175,12323397862743259406350),(176,8855473083357954695207),(179,282266651374322594358569009170),(180,9150666037730405482528),(181,911232676960712175905661231149),(183,222104838832168),(190,1139531116342124698),(205,75264192600716640591069358),(207,55012618834602977764950150),(208,113811668656262),(214,3408064),(219,224306345377817),(220,136352395354240),(221,1121515066753458342),(224,101167352160403),(225,12550594707),(232,13097454030553205587974),(239,102816082665619),(242,1135026965348057115),(244,15200693639616548700192),(247,118761148833927),(253,132504104468513),(257,9298212957725321977899),(261,1504246261309030447),(290,12987084338676909056032),(291,1135012669683376192),(292,131954281685166),(293,8634112159971199967296),(305,5801051413295752063842172186869778),(306,34456525915544701768908806),(308,1080992019109970070),(309,11806425149669892284448),(314,1841985993033465862),(316,28110587807869520008265734),(318,133605830647955),(322,921139219441970303187357958226),(324,12953518113),(326,96722109214379864847237176),(328,126034796609696959604080660),(330,4722848400468722704410),(333,1711436585663037469),(335,59822521210098784730594229708680224808),(343,13577348635934797389872),(345,1139547610493149365),(346,8707705472689860870283),(353,2312338313090069833496874815930374),(359,11142090152090762821673),(365,130870942632526845019684878),(366,36269877760486248263516184),(371,1508776250087964704),(376,106115020071065),(378,495504297567688632768814535452146192965664),(383,6125540257300004097690147737665578),(401,842270998598467723),(409,8782736489774992637541603795533838),(415,37478951172067865624117276),(420,9335038906177552965786),(421,96718788444595699669467183),(425,58337496888945382551404692),(432,126456722931745),(435,9298239982621621100591),(441,100957333674368742474727496),(456,86446239810705904330080278),(458,869293695874343065),(465,1504245711217672239),(466,128104380047494),(467,9187559539074044993686),(469,27506161805062804009533446),(471,6715159840511958048800),(473,1292566082363932698),(479,986404880519880904),(482,8634067138824709456011),(483,38689795588188994565046286),(487,916146359274931756155043266610),(488,995415378242396298),(490,981886977240703003),(491,73148720008355276995657867),(497,6899911046515867697290),(504,9150638968851158327395),(517,1837530776011939919),(519,106114953076896),(524,139104932995265),(530,118757322809415),(537,1094498968963309715),(544,297140974714973507587286859828),(545,2596457946921626782605488307961888),(547,1292583126337929242),(548,1121530461929758904),(550,307042983687456023622700843014),(551,8855274888140710928435),(553,1414190210337841178),(554,9187577553474769535182),(555,1842002485707882502),(556,9187568552321285021865),(557,599232500034174211926862971030),(562,945868085222645907),(564,9187577559522083487950),(569,2951834876848168452110),(572,1094495118256455827),(573,4427619444241717592088),(575,14564294809),(579,136903761952921),(581,119859250954267),(585,856725236946691794672770834514),(601,86445796863615929210372110),(603,224306613780509),(608,139103053766856),(615,1585388573459873824),(616,9150512907648506642489),(617,316949224232465717916732882976),(618,1135020364452995150),(621,8681324441756734285428465414176794),(622,4722875425365424463904),(633,1090000867967975594),(641,1139544862251368625),(642,9187577554025263595719),(646,576524531696025650),(648,1058466323049865370),(649,7121285486749557293206),(656,13208413748962376736809),(659,68727262109756),(660,297139463225581012236298698758),(661,916146356987535491015058538524),(668,4722852930459380867114),(670,74962293209714411527602344),(671,185710652966751841188820770839),(673,12987084357369412124704),(675,106114214764697),(680,76473745560086331094794394),(681,136902151151792),(682,4362567736),(685,563013732679901244),(686,130305953980587),(687,8855365002462174257199),(688,34456525915544702910005271),(689,2596430713750923623050349996458016),(696,14094090329),(697,599232499111769452597506064552),(698,33853944816841031007174696),(699,34456636623030742931537938),(703,12987084350772140957728),(706,3506368),(724,38690090848689112069111840),(730,1139547611030438069),(733,66526628151328),(734,7627097208897392872371151748735037),(737,940873120095320660024565923891),(743,1139540460647653546),(744,33853797224871843798065196),(746,2744448),(757,15090724712026558668814),(758,9150449853946866901047),(760,297140974715081595626671513649),(761,7627107077052457967525339045756980),(762,921139219441970303187357696050),(764,1121529913046376658),(765,11142887365091109683214),(766,1080983769819512859),(767,4722780864067102048285),(769,12175256457150223441930),(770,1139547061408899245),(772,576527279736946744),(775,38690238458684245478703183),(782,2596413366571885129873384928395282),(783,102814673117323),(786,13355929156955920621615),(790,1121523865061097589),(793,7505115550093248009750285254524978),(795,68724845707293),(799,2914918868504595922966),(800,76473745663681217957617864),(806,3473536),(817,213856219643910),(818,32038452888361113923944463),(819,216055242899462),(820,218254266155014),(821,213308745809960),(822,4722884429266077171738),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3449143),(827,316946806048744554688024018976),(828,3514655),(829,3547451),(830,3383424),(831,1035937327380496551),(832,1135039060446208174),(834,11142342363015744405542),(835,136343804387383),(837,3514649),(838,19646963250823611354791942),(839,3416349),(840,3514653),(841,3383583),(843,2596457949036250815727311991865366),(844,116010826260627),(845,70370891874318),(846,3547423),(847,216057524879400),(848,1089990970483851399),(849,220455571390504),(850,216059672625224),(851,3539072),(852,136353267327054),(853,3186983),(855,30829305680793252013359110),(856,3350823),(857,3186987),(858,32038784929753889262092294),(860,316932297315451575566866841614),(861,9335137996364538454189),(862,2914878330061172637728),(863,14631256091),(864,1318502717786347765770225310580742),(865,3547439),(867,4132304886632685076520),(868,3186995),(871,3350835),(872,3187043),(873,8523382169133624426646),(874,195614173428622344027323498511),(875,6491138615640113003696900110884896),(876,1292563332980850710),(877,3547447),(878,131953072807985),(879,8486488675486767669382),(880,3383611),(881,3416379),(883,563016481593065532),(885,1121523313157791897),(886,37478951172067315868303388),(888,136355885244595),(891,1751943689447596047),(892,111834973357709642949214290),(893,1053962723153895571),(894,3547457),(895,576491542320398358),(896,3099395317538511470598),(897,3187015),(898,218258695880776),(899,3285329),(900,222656742391880),(901,224306009833544),(902,3318099),(907,3383631),(908,100954604024644386245132302),(909,3481935),(910,3514703),(913,11806479192865622130736),(914,3187027),(916,68725584363552),(918,11585037196439035723823),(920,563012083009577008),(921,65287528696793287098974222),(922,3514715),(923,10200997911),(924,37480131907821365445066780),(926,68725584298016),(930,111225787599529898595065903),(936,1085473625149415592),(937,11585073225236054728730),(944,100954161428869262558674958),(945,3416427),(950,576510785250131994),(954,13651153631026661179442),(955,16980344949),(957,133605361385622),(959,3416435),(960,3449203),(967,4464634540574997348384),(968,96718788228419618752167965),(969,8117553799511946641542),(970,36573880323514957748928556),(973,1053945129088696492),(976,1139531116342476954),(977,576529479565672540),(978,3440768),(980,70370891841550),(1005,8966158071747785162956),(1022,9150639005139001606187),(1038,13356005721448724906026),(1046,916142128071627735384957280306),(1074,1585333594590093344),(1077,1711436585662898236),(1078,8855301932278463569979),(1079,14832836817),(1080,84122774159498),(1081,2629919),(1082,1117019161626460249),(1083,73148498570856949995421830),(1084,576496490458251296),(1085,856730678146176996341057290266),(1086,1288079525166710806),(1087,86447346669393527330840598),(1090,8966153566498688975048),(1091,3449209),(1092,3088705),(1094,9298086840439994327101),(1095,133605361385670),(1096,3383599),(1097,4665464298171224018782924482805782),(1098,1035947773545725979),(1099,544971292731113504),(1100,1288149344155074582),(1101,576527280542253112),(1103,70374918848544),(1104,8929264569304701395113),(1105,70374650413088),(1106,3481959),(1107,4722884455657577693222),(1108,544999334170386520),(1109,1058466873409683663),(1110,856730678146122925657738149979),(1111,576522881690370096),(1112,1558296054712647739),(1113,61147003124512628533347499552801423432),(1114,37480722275684918531293224),(1115,11142297321521979711530),(1116,12550619179),(1118,76473745663680668939780263),(1119,563012083009585200),(1120,15385679000908801212475),(1121,3506304),(1126,101167351095319),(1127,112163474841735),(1128,1288079525166710798),(1129,1288079525569585166),(1130,11142315338119512449038),(1132,896344759624742151614636867626),(1133,13893165158),(1134,1094477525801844870),(1135,792356585258758943291015036960),(1136,11437526296992653131814),(1140,14027399318),(1142,576496490458316832),(1143,1139544861848199306),(1144,2629947),(1145,136904768422041),(1146,106115288629401),(1147,38690238436154701194428448),(1148,3514721),(1151,2596457948433337581045924848066592),(1153,120407060603014),(1157,3394610782212651966506),(1158,8634067138824709456076),(1159,707150362641645626),(1160,3099395317540793450536),(1162,4722911480553876947000),(1163,1139531116141191322),(1164,3481903),(1165,1396217593001721878),(1166,869290946692645017),(1168,2547999),(1169,4722830383870988599310),(1170,76171477310785256679997496),(1171,106114617548960),(1172,1139531116342493384),(1173,3416445),(1174,136905573728409),(1175,9187573042176412975271),(1176,106114953126063),(1177,213310893555784),(1180,1080970025723404462),(1184,3394597262067920928800),(1185,842267148361449518),(1186,7969714102104837218440),(1187,1139547611231699122),(1190,3416411),(1192,9298280537558256320614),(1193,1139547611231748312),(1195,1053939631262097546),(1198,132504104575136),(1199,990912328639307915),(1201,8486340029205837258813),(1202,9298212941231439749181),(1203,13208413754460270542886),(1204,104579684157854059401461838),(1205,1035930179346415643),(1206,16644964481),(1209,3481969),(1211,1089973926376145066),(1212,8634062630277010899082),(1213,8966135552099978002614),(1214,8486484158686758821927),(1217,102816753819802),(1218,98967926169768),(1219,38690238458672697787777056),(1220,15436898479),(1221,1918659564040838266886),(1222,32340684347767820887670790),(1223,11142315338119445266446),(1224,9150639008432972570679),(1225,1116976274834137143),(1226,316932297315501115712523730970),(1227,856727051368718100774339076155),(1229,13208332681418425950255),(1232,96718788480624496352821280),(1233,120410080764051),(1234,1117027414004408500),(1235,1445686270402904086),(1236,139102986346675),(1237,3481963),(1239,1103514961828012178),(1242,4722848401019082522671),(1244,138553096110173),(1245,186372858675272),(1246,9298086821201158496334),(1247,131945757810735),(1249,14020088508102268911676),(1251,9298276039463032750258),(1252,1035943376841785478),(1253,133605361270938),(1255,3449191),(1256,599232499111764944048062873734),(1257,972894081637777558),(1258,7084252354570109820987),(1259,14094229639),(1261,936862535503896711),(1262,115462613680263),(1265,7084387452663326171179),(1266,623997044361407791259610415304),(1267,8486484144393913065499),(1269,9187577558973267247304),(1272,1914056233065988110),(1273,73450729886136376067539078),(1274,8486326530506415587462),(1275,1859759),(1276,17833685210871661313736710),(1277,6383294111765882896523),(1281,1094477526070509718),(1282,1892398),(1283,17531416866987303042629638),(1284,7261870236196289693586831184281622),(1285,940909693458729988909940834361),(1286,1974350),(1287,100616656593031),(1289,133605831188693),(1290,8966135552648190288023),(1292,136905573990569),(1293,14094508182),(1294,1925166),(1295,12282159242),(1296,12766119758996068589627),(1297,120410617782426),(1298,1094498968359362743),(1299,32342160285471893740584982),(1300,563016481593032760),(1301,70374918914080),(1302,576511335945879578),(1304,68725584314442),(1305,2066283061724913516558),(1306,11806479192865420607517),(1307,106114617417881),(1308,7505387856700126030729720984199195),(1309,13356005721448725102666),(1310,106115221397657),(1312,106115154428032),(1313,1288061931168702486),(1314,57495520284459820070003692962251505690),(1315,7121285486749557317782),(1317,1121529362753642697),(1318,66526627758105),(1319,1657386792527921231),(1320,13577839532692562870320),(1322,3408000),(1323,576529477686001693),(1324,8892199937223676919961),(1325,1135043460169924701),(1326,1288149352677900310),(1329,576493741612089370),(1330,576493191252230170),(1331,14497235079),(1333,1035946675645563080),(1336,16913219677),(1338,8486331036855090684078),(1340,13208413754460270772294),(1342,16174817313),(1343,14630215707),(1347,11585037213481465954351),(1350,1080992019110232231),(1352,1558296054712582203),(1353,827043686533867342118183862342),(1354,1058466873409683661),(1356,9298276039463033012434),(1357,4237642504136466491769222900821201007961079848),(1358,102266997989527),(1359,891425031574052344718489616454),(1360,11437526317883373985814),(1361,986403780672577675),(1364,136355549552823),(1365,576522880616620064),(1366,127008090243279),(1367,224854087524358),(1368,96718234826095207838384153),(1372,133605428519114),(1374,2914918868503589240846),(1376,1842040971433844776),(1378,1414163272303001629),(1379,4206335084793312657414),(1380,576496490189815840),(1384,10589525541744317792315),(1386,127007687098503),(1387,70370891874326),(1388,856689267197407851383156326406),(1390,100617260753031),(1391,1139531664957112473),(1393,1666466560019808338),(1396,100617260425262),(1397,1666430276203339874),(1398,309517956997911143298609086504),(1399,563012083009781840),(1400,1139547609688015048),(1401,121510666248348),(1402,128650578813027),(1403,1121502422168363180),(1404,1765467133854670854),(1405,7383693401798483610300883088785451),(1406,4206235996809310306322),(1407,62128581705807),(1408,2878016373705731555334),(1409,139103053611165),(1410,1080983771161509969),(1411,37480832969660159670714408),(1413,114852675792886373922201692),(1416,1089990971088339142),(1417,1842015679511912458),(1418,316950131222090942203143323680),(1419,139104530219221),(1420,118760544854169),(1421,109412398870107956041179215),(1423,1378133375638200343),(1425,127007687368839),(1426,14496743495),(1427,1630361895557636173),(1428,36271648864101102147436584),(1432,114852565094406983399596124),(1433,1094495119531548811),(1434,106114416091289),(1435,927843781712404495),(1436,127008090218646),(1437,120409074057373),(1442,129205166907531),(1443,10268893322),(1444,562985691509030944),(1445,1522279352187379730),(1447,112163676168327),(1449,14496194583),(1450,1666466566462398514),(1451,544997683493462048),(1452,120960977158219),(1455,9335043363591919697976),(1457,121510733349021),(1459,32038452901873012317683722),(1460,13651113095329265180691),(1462,136902151168176),(1463,8929061901822569136274),(1465,16711885004),(1467,9298280542513911234761),(1469,139103993299117),(1470,1121523865061171353),(1471,96718788498638895130804256),(1473,1094495670428213395),(1474,11806479192865622065184),(1475,75264192600716640591093934),(1476,139104932823221),(1478,17531343052985563827470346),(1479,576524531696156754),(1482,1121523865061089449),(1484,1139547611231748280),(1485,309520375144662246738926862376),(1486,8043645175990665609248),(1487,842273747645841542),(1488,842273747646120104),(1490,9335174031209408135340),(1491,1974499),(1492,136903292166328),(1493,130306826453197),(1494,1139547611231641817),(1495,1139541011611418792),(1496,133603213631642),(1498,139104933011692),(1503,9335174029561080512725),(1505,1121523865060548665),(1506,139103993290957),(1507,9335169523761758757043),(1508,7261360160768925166130698052501575),(1511,1842034374364004401),(1512,34456489031063754745643026),(1515,911199133549191296853885198444),(1516,136902151168160),(1518,63140926257734053179022696360545189960),(1519,8966176086144348250251),(1522,7563543412173241925638),(1525,2877899250978160459782),(1526,1666430276136091730),(1527,133603213394067),(1528,13355924648406880313355),(1529,1089990971155439762),(1530,139104395952333),(1532,76473708765688922161709228),(1534,1094477524124123270),(1535,1094495120471482569),(1537,1139547609419415733),(1539,576493741612023834),(1540,66526359715872),(1543,12953518129),(1546,131953543487662),(1550,32038674276311596202786826),(1552,11806479223652350337056),(1553,114859759342597481028821024),(1554,1747432393037717551),(1556,222657211752454),(1557,96718788228419618550841369),(1558,1819489987075645487),(1559,120409073991837),(1560,133605831155925),(1561,12953452577),(1562,3506241),(1563,1121529913046163637),(1564,12550750355),(1565,1053945129424298158),(1569,181972664418344),(1572,8966135548799832473746),(1573,130304208887976),(1574,114852675792886373519163437),(1576,133605831172274),(1577,133605831172277),(1579,8966135553747634798738),(1580,117111881121927),(1582,31131758528153741401669642),(1584,1139544860774793372),(1586,164380478373928),(1588,576487143736950822),(1589,11437499272096421175334),(1592,8744666513181148037259),(1593,10067058759),(1596,13651396827605965365330),(1600,1135009371148263485),(1601,17833574512392270791196678),(1603,38690238179429178918953002),(1604,139102986543277),(1605,8634058074443668545626),(1607,13651113095330943262770),(1611,13824811023),(1613,576504186167099414),(1614,9298140903427403153440),(1615,1572897),(1617,134156727894235),(1618,927843788289327131),(1619,1080966175620202523),(1620,12987084357369210339357),(1622,1504264403250921486),(1624,238046415110158),(1625,562985691509047338),(1626,927847080649941007),(1627,164378196393990),(1628,17531121683048928624328710),(1631,842269347921674374),(1632,133055739748507),(1634,1139547061408858292),(1636,109412682375302),(1637,65289410570967669760229511),(1640,102815948431406),(1647,12322906976431257542726),(1649,8966153560996902494342),(1654,9298276039463033053394),(1656,8486321992267675230262),(1657,1139544862251368620),(1659,972892980448002194),(1660,139104060317896),(1661,9187577558973266985127),(1662,623997044361407791257462669479),(1663,1585329197416046624),(1665,111225640025577860217970735),(1666,179773641162792),(1668,4722848418062922276878),(1670,139104932954293),(1674,599232500292505204447992463560),(1678,16913465473),(1682,134704335896755),(1683,9298212923638247186507),(1686,1049465171511754958),(1688,106115221545133),(1689,8929061902373466046630),(1694,136902150955161),(1695,1080977172481056822),(1698,35738087718941),(1699,1080994218401956011),(1701,73146875099735434166681735),(1703,13208386729564038815782),(1704,1974318),(1706,106115154485424),(1709,136903225057464),(1710,9298276032309361516649),(1711,1823999081979174918),(1714,9150639029324163661929),(1715,12765628834200420999194),(1716,13355924648408021327914),(1719,1121528811319910573),(1724,139104395952301),(1728,9298249016208954138736),(1730,9150404784419448447030),(1731,136902151102633),(1733,7626800101776549144912080545464376),(1734,133605361385607),(1735,1841985993033531402),(1736,990912328102273181),(1737,1058466323049701515),(1738,133603213631658),(1739,1121523863517585497),(1740,1094477526137757831),(1743,9335169527059689398427),(1744,121510129402006),(1745,626472622319213125292392915116),(1751,120410617364555),(1754,101167352037511),(1756,11437499272096421175318),(1758,133605361016971),(1759,8486430115490425069607),(1760,126447528566823),(1761,126456051392551),(1762,119857236893723),(1765,11142887295272121319438),(1766,8486484121854260568154),(1772,1630433370859986986),(1773,1932094271880691726),(1774,9150620988537844391975),(1775,133605360877718),(1776,133606300934345),(1777,133605361328329),(1781,6125438744705404038538038238920710),(1783,1094503914618151085),(1784,96718788444595699669393440),(1785,1819518574713471015),(1786,1121502422369714342),(1787,109412398870107956040917039),(1792,222659493994568),(1795,224308761436232),(1796,6863017558368784269427),(1797,222109000056931),(1798,36271648864101102483046444),(1800,12080971821),(1801,10847144907794660253719),(1802,1824007880555323415),(1803,1842038771873669164),(1805,30829527068746484547903494),(1807,1914089222441812010),(1809,37783396483989686670753832),(1811,213858971246598),(1814,792729753094307879),(1815,213858702778378),(1816,4612095889977903415318),(1819,34155253821948813988233265),(1820,1558295504352665629),(1821,2877899264722257174534),(1822,162181455118376),(1823,139104933011676),(1824,13872496542763753201720),(1826,891425031574052344718489354278),(1827,11437526291494759424041),(1828,2029376059480614297610),(1829,767614100285683728870908674075),(1830,2176950012070290743302),(1832,61479310120983581885907971940762877992),(1833,8195009592078595304595239553302568),(1835,222654258888719),(1836,11142099159290017587238),(1837,950361788171845811),(1838,139104530170069),(1839,1918673077040220094479),(1841,1842015682263474191),(1848,626472924366146514227314466984),(1849,13429788193594314154028),(1850,576519582752784426),(1851,4722884455657577725994),(1852,1010267275345448851108805279782),(1853,7261399777570449922909246547361830),(1854,33853944816841031007215656),(1855,4612194960923368480800),(1856,10551947481162623344672),(1857,2398310943704054120463),(1860,9150404801458388541468),(1863,138553095553056),(1864,129205167022126),(1865,1080983767806246939),(1866,85220741349398),(1870,626472924366146531820909822121),(1872,1585399016404410400),(1873,2064513),(1876,16106790991),(1877,16107814993),(1878,869297544769151130),(1879,106114953125934),(1881,102816485367922),(1883,1288072927291637782),(1884,508942496047685664),(1885,1139547609419391129),(1886,1572993),(1887,1139543211104600221),(1888,4722830383871055749134),(1889,27505460707176517778759686),(1892,136351656190009),(1893,200662080110598),(1894,25390246441301327309316143),(1895,1747463181846544456),(1898,576510784042172438),(1902,4722848401019082498074),(1903,4612095881731566329888),(1904,19647221518752543628550150),(1906,8681188242660230442564585647194127),(1909,119857237680263),(1912,4612104892779514535976),(1914,119859250946183),(1916,837769592356388891),(1919,198465539989514),(1921,1139547611231772845),(1923,4464621008333423632416),(1924,4722884429816101527578),(1925,13825851407),(1926,10469515297),(1927,1121529912375025817),(1929,133603213615258),(1930,8855491110951476633678),(1932,139104060399773),(1934,1139547607271710834),(1935,1135035763588415581),(1936,1139547610493157490),(1940,104580717310647218387673146),(1941,1558304301049856011),(1942,108203104088588605979025455),(1944,1288061931168702478),(1947,136904768495769),(1950,8486430115488344629263),(1954,1277985),(1955,2031745),(1956,1139544862251368629),(1959,16913399937),(1960,8855491099955487432747),(1967,1966209),(1970,106115221495975),(1973,1139544312495554741),(1978,12886147105),(1980,1245217),(1983,10552519438315299397664),(1985,1117012566838542363),(1986,1116994972370542650),(1989,1135043456009175133),(1990,1135020366264770638),(1991,1135039057962598493),(1993,871584749913088801013112733728),(1995,9298240005716868702286),(1996,7707939643711617773674649356976188),(2000,9335174031208804188328),(2005,8486448143090188738710),(2009,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db2068cddb1185 0x347401f40db847e 0x6cc0918d32807f 0x4261c78e0c81bf) (w 0x355206dc0db0371 0x36c0c78177044a 0xe842cd853a81b7 0x24c40dd82970c52)) (q (w 0x6e46fa82e90482 0x6e417480db06ae 0x48e33c8a5c81b7 0x197406dc0db1481) (w 0x165427880a2827f 0xaec6998b990a5e 0x20e47b282e502e6 0x20e2051c2e5027e))) (q (q (w 0x28c7a7413f89aa 0x28e06d896d01b6 0x24e42cc8fa10ae5 0x2aa405187b905d2) (w 0x34c42da817682cb 0x7ae2cb81bf85d2 0x1f1c55480a302ca 0x163c06d87c10ca2)) (q (w 0x36e68e81b88147 0x298a051c0a30f71 0x29d20b2cad7119a 0x99c16f8c3b0b26) (w 0x361c0df42019aaa 0x1f042cb865d0372 0x1f2138ca41037f 0x3ab40128647017e)))) (q (q (q (w 0x6cc33f819d0412 0x29d401782bb0a26 0x2db432e88390b32 0x6fc138896d05d2) (w 0x2fe34080258146 0x35541108e950631 0x2b415b818f02ee 0x2fc6988a4700a6)) (q (w 0x3d3c1748bd902a2 0x96051802501b6 0xaea05fc50b1519 0xba46fa80db805e) (w 0xae45d38a14837f 0x6fc497841900a6 0xba405180251ade 0x88422c807a8443))) (q (q (w 0x35bc02980290572 0x28c1748419037e 0x163c354407b804a 0x96012807b0372) (w 0xb6016802b1405 0x9f44fb850f13e5 0x1c0e182bd1762 0x4cc278407b84e6)) (q (w 0x28e13982bd0a1e 0x233c32384cd1dd5 0x10b43118303138e 0x37bc625859f03de) (w 0xb40cc81771b2a 0x289415e81b51762 0x9cc15c85d90532 0x1ec506802502b6))))) (q (q (q (q (w 0x89c6ca402d8146 0xb613982bd005a 0xb409a80c70151 0x28e0ba8976805b) (w 0x2632099cd470b12 0x36c15b415b80e2 0xd9421387a081b7 0x64417680da8333)) (q (w 0x6d60ca87b08323 0x3d420dfc52d0981 0x17dc2eb41c3846a 0x89e3298ca88443) (w 0x1b7a138c4c517e9 0x19545bf42b1800e 0xb9632f8df085bf 0x2a2181c6530a85))) (q (q (w 0x19742bf40a9826a 0xe632c80388633 0x2d3a1c7c95f0789 0x19740f4439786c6) (w 0xe8632988f683d3 0x1a5a1e0c65111fd 0x4fc7cc43c58caa 0xfb63298a56827f)) (q (w 0x2aa22cc65f0ced 0x19842d440ab9d7a 0xbd60fb82f4892b 0x261a1ebcb4507ad) (w 0x196430744d58cc2 0x143e32d8b5e8a17 0x144e1a18ebd069d 0xaec28a845f1729)))) (q (q (q (w 0x64e297819305da 0x245201cc60d0071 0x19741e3445f8cae 0x33632780cc878f) (w 0x39c2041c6550105 0x1974555451585c6 0xe9e06183a68a6b 0xc8a29dc4851b19)) (q (w 0xe3c00543238236 0xbc40b1840e8a87 0x15fe1f486468ae7 0x6e2198c3311899) (w 0x35a20dcc7c50cb2 0x5322d4c4990b8a 0x37141ea45b9815a 0x6e417480de87ab))) (q (q (w 0x63c3d840df82e6 0x14bc5cc88a0831f 0x37e06f81b905d2 0x6e205fc399017d) (w 0x7ac0dc439996da 0x3d7c520839901be 0x191c6608fb281bf 0x365418f81770412)) (q (w 0x8044c2831b005e 0xba406d81b3044a 0x7ae06f81b90732 0x13cc1eb849f07a1) (w 0x82432381eb0b3e 0x26140bb831f1b2a 0x36c0d982250402 0x941f9839901be)))))) (q (q (q (q (q (w 0x365a06fc1b905d2 0x6e457788a30a2e 0x941f98eab0f7e 0x37c3e387c11ebe) (w 0x3d7c00f87b10b2e 0x940a88bd8804b 0x10643e340258372 0x7a06fc1b9004a)) (q (w 0x946a880df0ca6 0x9633c8584803f 0x37e1958ad111a5 0x6ce3e980b31009) (w 0x21ea0dcc8ad1095 0x1440a041eb83ca 0x249a090c1250242 0x41c409412582c6))) (q (q (w 0x41c6b342019066 0xba66448176844b 0x17720c8c19102ed 0x4ea13bc43104ee) (w 0x29c444f41218242 0x349c42543999d56 0x20fc431871907a3 0xaac140826487af)) (q (w 0x3d3c1cc449f855a 0xeb61d689328733 0x2182279c5ed0ffd 0x14be405882b0596) (w 0x1b022e2c4b10bfd 0x21d429a45d9846e 0x21822f6c835109e 0xb7a2ffc83d0a6a)))) (q (q (q (w 0x18a6424860f8596 0x1f1a327c47f1289 0x12bc41f46518e7a 0x195e03b88388cab) (w 0x1ec232ac6551065 0x10447cb46598b3a 0x3d1232dc5b10b5a 0x110a32ecf7905e2)) (q (w 0x1c0c3ac44438656 0xcac12d88668cbf 0x208a330c313062a 0x2cca33bc82b0822) (w 0x104440d467f879a 0x299c1e687928d03 0x1df2344cab9085a 0x1b7443c46979962))) (q (q (w 0x13942068e068d53 0x7f433546df89c2 0xd340d5863d1846 0x1245b3463d869e) (w 0x4b238cc311061e 0x11bc6c6412d871a 0x20244d0885a8e5f 0x2ed43e147439052)) (q (w 0x1d2e2fb8a188e8f 0x1d363f383291045 0x1eca3b2c36b0415 0xb244124767803e) (w 0x3be440247718fa6 0xd34172852e8ef3 0x11bc181478b9d7a 0x1e665e484fa8f27))))) (q (q (q (q (w 0xd34271812d09c1 0x1a3c379873f069e 0xd3e19486950d26 0x2dda347c00719c5) (w 0x9bc207479f8b82 0x19aa137c31d063e 0xb041638c251cb2 0xf641f0854a8f4f)) (q (w 0x6c40d384fc8f57 0x1f262658e5c8363 0x205a329c6530f45 0x20223d1c81909d2) (w 0x74c45b47cb99e2 0x1f8e35b81dc8fbb 0x1eda0e2c1c50749 0x7c7ba43a5803e))) (q (q (w 0x7fc62183b88fe3 0x276c15d43b987ba 0xae202802b0fef 0x8e01580230fed) (w 0xae15f86dd1591 0x21023fbc0071a95 0x22f453847f99dbe 0x3af42168a2b0576)) (q (w 0x11bc06389dd003e 0x1fee2cc858f03de 0x8c3fd83bf0d41 0x12040638c59080e) (w 0x7c75e88a303de 0x3af401581ef08de 0x8e2c7820f003e 0xae1a8822b0419)))) (q (q (q (w 0xe942ce80230f61 0x1fc424281ee8047 0x31c4ee40238046 0xefe00f803a841b) (w 0x2d2444f85a70105 0x8d42698c088107 0x28ac309852689a7 0x33b4533452791da)) (q (w 0xb5c30a8a9a8c27 0x395c705461585a6 0x74c46a88b70fe3 0x395c49184ec8ff7) (w 0x8cc335816f0da2 0x74c6fb87fb045e 0xd9423e888489db 0x1fee71c87ec8da3))) (q (q (w 0x1e3a282c50508c5 0x1e3e2d285a71c46 0x296241dcc2b1c99 0x3642178c95d05e2) (w 0x103438548478992 0x6dc51588a30956 0x214646188f9048a 0xb5611882d51591)) (q (w 0x40456b80890931 0xfea24cc8c30e6a 0x128c1d484a905ce 0x133c25042e7894e) (w 0x11cc34983a90e7e 0xb9e17380f30296 0x18dc47686910259 0x4b625e88c307da))))))) (q (q (q (q (q (q (w 0x22d2239c30904c9 0xc2415444bd87c2 0x1a9c36d80b315ae 0x1a462088636899f) (w 0x6da42cc087196d 0xa2c476427584ea 0x217e5e78ac10ab6 0xe34238828f1221)) (q (w 0xd34304861903f2 0x19f437987a5110e 0x6540cb803890cf 0x23b418486fe832b) (w 0x65e1a18ebd15ae 0x153243ac3a91471 0x1732440c5671172 0x198c3828257083e))) (q (q (w 0x15e458387690ed6 0x540fe81af0b4a 0x87c634838b008e 0x229435386c31a9e) (w 0xf7452a877f0c9a 0x156a12bc4e91cea 0x175466f441f8bc2 0x1dae12f80b88bab)) (q (w 0x220e1958a0b05bd 0x1732442c4e91635 0x12b449948878116 0x84418744ad8956) (w 0x4f2445c25b18d6 0x74c643413d8992 0x93c12c84ec913b 0x227436189ab04b6)))) (q (q (q (w 0x1f6a12cc6a70c9a 0x13b626384c316e6 0x1f0a450cc510f85 0x368c67948ad9182) (w 0x22e610587b8916b 0x22ee12e82511319 0x2ea45ec4191d45 0x1f0a460c88f0b1e)) (q (w 0x370c10f45dd8bba 0xcb412a8310918b 0x231e11789f8865b 0x22f675e88bd1ebd) (w 0x3d1a464cb731d39 0x2bdc3d848bd917a 0x15f45b98c029197 0x216c68488488afb))) (q (q (w 0x1a3c3e148cd917a 0x20a420f882a8d1f 0x3c3443c48cf9062 0x22f440d882b10da) (w 0x28b43cb85c291af 0x170e45e867d14c6 0x1a6a471c04717d5 0x204a34dc8bd00ee)) (q (w 0x1a6c41f88331dbe 0x5444938f7491cb 0xd2e45e834a91cf 0x22ba475c8bd1935) (w 0x22f43d448af917a 0x1ec247bc0690f53 0x359442b47658eca 0x41c195831091f7))))) (q (q (q (q (w 0x206c53c881691fb 0x96c160871891ff 0x15f468647198356 0x1f0a2bec2f30b6a) (w 0x175c3e1442d885a 0x176e2ed87c28baf 0x1f0a303c5c10c0d 0x170427a48dd91ba)) (q (w 0xd4645e835089eb 0x10d213dc5c104f5 0x22f427244358b82 0x138645e84e089cb) (w 0x186a2fbc5f70f85 0x22f430b461b917a 0x186645e86188c2f 0x1f0a214c4290f85))) (q (q (w 0x10c43e1442b8856 0x174e2e987c28863 0x16aa2d7c8bd0b5d 0x22f42d645ab917a) (w 0x18e645e86388b5b 0x137a271c8bd09c5 0x22f431d44df917a 0x9ce13987c28c77)) (q (w 0x16c21a6c8bd0699 0x272c3e145b1917a 0x24162e089a49203 0x1f0a483c8bd1455) (w 0x22f437f49099532 0x244e2e08b108dff 0x19f248acb170f85 0x22f444d467d917a)))) (q (q (q (w 0x1a9e45e86a69137 0x29523d2c8bd0f49 0x22f4461491f917a 0x193645e864c9187) (w 0x1f0a493c8bd14c9 0x22f456b492f9426 0x24d645e8bdc9263 0x1f0a447c88f0f85)) (q (w 0x19043e14937975a 0x24e661887c28c83 0x292a49dcbff0f85 0x22f4615493d8b82) (w 0x25165c187c2927f 0x1f0a35cc8bd0d71 0x17044e8494998ae 0x253e62987c29297))) (q (q (w 0x228a4aac5c116dd 0x17044f248a3917a 0x256e61b87c292b3 0x229a4afc5c11981) (w 0x170467e48a7917a 0x25b65f787c292c3 0x1f0a4b7c8bd171d 0x36343e14947928e)) (q (w 0x25d665187c292e3 0x181244fc8bd113d 0x17046c046058b82 0x26066cc87c292ff) (w 0x33124c3cd950f85 0x17045fc49998b82 0x267e2e08d9e933b 0x1f0a4d0cc490f85)))))) (q (q (q (q (q (w 0x22f453149a59b7a 0x26c66f787c2935b 0x1f0a4d9cde30f85 0x37843e149b79bbe) (w 0x26d645e89b49383 0x1f0a43cc8bd10f1 0x22f42f949c59c7e 0x271e45e8c868be7)) (q (w 0x39da0b5c8bd02d5 0x22f463449cb917a 0x274645e8ee4939b 0x1db24ecc8bd1d81) (w 0x22f4603476d917a 0x277e45e8f9293b7 0x362a4bbc5c112ed 0x22f478449e1917a))) (q (q (w 0x27a645e8b1493cb 0x116a492c5c11249 0x1704072445b8b82 0x18ce2e0863281cb) (w 0xc2304c8bd0c11 0x10cc3e14031917a 0x136e45e84da8867 0x9a4f6c8bd1da9)) (q (w 0x170435040278b82 0x21de2e088768d43 0x1f0a0a2c8bd0289 0x9f43e1447988f2) (w 0x2ee05d87c284fb 0x237a491c8bd1245 0x25ec3e148df917a 0x27be55c87c292f7)))) (q (q (q (w 0x1f0a09ac1350f85 0x22f451647db8fb6 0x27de5fe87c293e7 0x912071c5c101c5) (w 0x22f416d4245917a 0x27f645e8ac885b7 0x3452199c8bd0665 0x8843e149ff8b82)) (q (w 0x254e4a987c28443 0x5524d7c5c1135d 0x22f43364155917a 0x187645e861c8cdb) (w 0x1e422b1c8bd0ac5 0x22f40074791917a 0x280645e8e74801f 0x171229cc8bd0a71))) (q (q (w 0x22f45eb45c5917a 0x4ce2e081329407 0x1f0a0a7c8bd029d 0x22f40b2402d805a) (w 0x282e5d887c282cb 0x2fca054c0a90f85 0x14ec3e14a118b82 0x1ee03d87c28a77)) (q (w 0xcc2286c8bd0a19 0x17040514331917a 0x17e62fc87c28147 0x1f0a509cf030f85) (w 0x1a243e14a15974a 0x9be13787c28d13 0x23b2354c8bd0d51 0x22f422148ed917a))))) (q (q (q (q (w 0xa5645e82948887 0x198250bc8bd1615 0x22f406846618b82 0x1d2e3a587c281a3) (w 0x1f0a36fc8bd0dbd 0x19fc3e1472f8e5e 0x9de13b87c28cff 0xd3a32dc8bd0cb5)) (q (w 0x22f431e434f917a 0x37e06f87c28c7b 0x1f0a3a1c8bd0e85 0x22f416a47c98f92) (w 0x286678987c285ab 0x1372512c8bd1db9 0x22f404144dd917a 0x134e45e84d28107))) (q (q (w 0x2142293c8bd0a4d 0x17043fb4851917a 0x28ae5ef87c28fef 0x20ea3bdc77b0f85) (w 0x22f4015483b917a 0x27e2e0809e8057 0x4b2309c6130f85 0x1b443e1412d917a)) (q (w 0x133e45e84ce8da3 0x1262173c8bd05cd 0x22f44ca4499917a 0x217e45e885e932b) (w 0x95a433c8bd10cd 0x22f42ea4257917a 0x220e45e88828bab 0x96244ec8bd1139)))) (q (q (q (w 0x13b43e14259917a 0x17062e088b489db 0x1f0a45ac8c10f85 0x3c3c3e148bd9ed6) (w 0x21b6436881a8f87 0x1bae17786eb074d 0x208c460c4e91ad1 0x16a2516c827104a)) (q (w 0x25b465f45a98762 0x28be33e879692db 0x186251cc42d12f1 0xb244764a3f8bc2) (w 0x19342748e1e9483 0x292641a8837148f 0x26ac29c8dcd0a99 0xa3c28645398c9a))) (q (q (w 0x1a9c33d82550e5a 0x292e71c87f28e5b 0x16b2529c5191a9d 0x1ce2084c5af0212) (w 0x5cc28a4a55896e 0x205c79687fe8a2b 0x105471b4a579032 0x297e796880094b3)) (q (w 0x20a2530c7850be9 0x204a52fc82714be 0xa52531c81b0a6a 0x26c2ed4a6584b6) (w 0x29a61e189ee8bb7 0x237a536c0111abd 0x2c1cb8993134e 0xc7c01d811b1126)))))))) (q (q (q (q (q (q (q (w 0x26843d8822b130a 0x16fc2c78591049a 0x163405680970d76 0x36844e089b31142) (w 0xa742608ba7085a 0x13242c1817102ea 0x1d1c2c18647098a 0xafc01546bb8b06)) (q (w 0x2614103862f0f6e 0x5d444f84070b7e 0x1a9c37e853102e2 0x160c25484c10057) (w 0x1382298c6bb01ca 0x1cfc254853108de 0x394264803b0cfa 0x18142c186470d76))) (q (q (w 0x257464f45318d76 0x160c01545bf82a2 0x12a42df8b030832 0x35e42668b731af2) (w 0xdd445a402b8c0a 0x3afc483846f0176 0xac32384a90f92 0xae29885bf0b06)) (q (w 0x191c5798cf90a79 0x90c20c858302e2 0x212229ec02b0a62 0xca447646bb9496) (w 0x1f2641187e71026 0x17d2449c32913c9 0x19cc3c2875f053e 0xa7e16082c70d46)))) (q (q (q (w 0x60c3c2c2311cf5 0x16844fe85910f62 0xa7c3d289cf03e2 0x190c2ef85c904a2) (w 0x160c0f886310b42 0x1e943c089cf0b7e 0x22d62c5860d15ea 0x20a46b481c912ed)) (q (w 0x204441484e9141a 0xa742c588b5104a 0x14f432689ab02ea 0x22d630287bd0a62) (w 0x279c3f58893104d 0x162c645829e9127 0x1e443a982cb01fa 0x7c431885a10652))) (q (q (w 0x1a9c33d86fd0b7e 0x224c3d28781139e 0x14c4015853d116a 0x14aa07ec53d0f6e) (w 0x160c32185df0b16 0x1e943c0889301fa 0x14f401588b504b6 0x22241a6402b8a62)) (q (w 0x163401540fd8c32 0x3f616580fc8057 0xac323858f0175 0xa9a015c5830a62) (w 0x20120f8c2a91c26 0x327a295c7ff01a2 0x165405d453d8cba 0x96c14a87be8b07))))) (q (q (q (q (w 0x25c4db45bf8f6a 0x9f64a488a104fa 0x190e32385b5175d 0x39a311c6231209) (w 0x3aac4514035806a 0x222605683328f23 0xd5a449c2cb0699 0xec442448b58526)) (q (w 0x32044ea883091bf 0x252651789c2920b 0x5924aec567148d 0x31c3fb4165857e) (w 0x264e52c889e930b 0x23da350c0c70d41 0x7c05687b70222 0x36c69248f78186))) (q (q (w 0x356c3178a8d056e 0x1eb416c87c50c56 0x4444fe8599057e 0x7c04980c308ba) (w 0x10142ce87b10f6e 0xade00f88f70b1e 0x1ed452e8107088d 0xe94088831f0f76)) (q (w 0x2c1e5805d00b6 0x23b202ec3a90836 0x17415b411185b2 0x26422e81ef0186) (w 0x1374408405d815a 0x48c46142b79036 0x176230805c8247 0x1ecc3de8f2d0f7d)))) (q (q (q (w 0x118645f87be888f 0x22fe4828c811021 0x4e247bc9ed0f75 0x18b43e2413982c6) (w 0x13a4529851712de 0x1e944e787bf088e 0x1b6c0c1891b0306 0x1f043de87b30d4e)) (q (w 0x163c2ce87b10b32 0x117402e841b015a 0x24162ca842d088f 0x246e2a581f71971) (w 0x269e00580c11ef1 0x127a223c595088d 0x1ec43d980711b86 0x1b6c18280410b3a))) (q (q (w 0x166435389310f52 0x26ce02e8447015a 0x26cc091c0ad0245 0x9643e349b3920a) (w 0x1f044e0c7b50f7e 0xaac15f8a3c93ab 0x16743d887bd0306 0x1a9c36d8c9f1e8a)) (q (w 0x1406480ad0b32 0x1744d987b30132 0x34e0698a3c9367 0x22c63da88b10f75) (w 0x26cc4d389050245 0xb0c15541238132 0x1ecc0c187ad055a 0x24c43d486db0086)))))) (q (q (q (q (q (w 0x16743d887bd0d4e 0xc14005800d0182 0x26405689a70246 0x111c4d9859900ba) (w 0x26635d881e80bb 0xad2091c1d31245 0x1860898c7100c2 0x72415acdc31399)) (q (w 0x187c089805f80be 0x44c3d8826f0126 0xda4031805e8587 0x5dc0e385370bf2) (w 0x58c124809300c2 0x33dc16180d901ae 0x23740898eb30f62 0x13c44bd8a670bba))) (q (q (w 0x100455685950b3a 0x68423183750806 0x1efa02fc05d14ce 0x1ef43d98183114e) (w 0x118c3d8836b00be 0x174556859d0b2a 0x1862b9831e80bf 0x60c156825b0f69)) (q (w 0x1e9433a87bd0f66 0x163c00f805e81af 0x18c0b1813680bf 0x35c27889a081b3) (w 0x36408985990b2a 0x1ec402f80d508fe 0x324056805d0b3a 0x137a02fc01f000a)))) (q (q (q (w 0x230c47c81210952 0x325c0a740d79d56 0x45423780d681b3 0x137a06bc1630226) (w 0x11bc75588c311f2 0x11fc03181390952 0x1406480d501ae 0xd72031c05f003e)) (q (w 0x8a43d840d5837a 0x32406e8a3c81af 0x23d206ec01f000a 0x58c06e80f113f6) (w 0x18c00f80050192 0x7c00280c901a6 0x90406c87b080c7 0x3cc0b182f706aa))) (q (q (w 0x3cc056814e81a7 0x8fc59a40d980c6 0x376002801f033e 0x3743d88c9701b1) (w 0x164056805f01a6 0x14064806300aa 0x14cc4794059803e 0x58c178805880bf)) (q (w 0x16600f80050192 0x11142f8406390e2 0x156c4a488ed10f2 0x34e25489c48193) (w 0x5d4171802901b5 0x36615189fc8053 0x376556805d1671 0x3072078c9cf0f49))))) (q (q (q (q (w 0x11bc441411383ea 0x4e61948ac48243 0x52a014c0290321 0x363a0c8c06d020a) (w 0x404589419f815e 0x6f605d89c48343 0x71e22884cb0c91 0x9260a488730699)) (q (w 0xb0e27d84250b99 0x2402178c40909c5 0xecc0a443558792 0x24d21e4c1070767) (w 0xd1c4c944018826 0x8e419f84b1068f 0x8c45834425846e 0x1e2a222c1fd046a))) (q (q (w 0x1372223c67d0de6 0xb6a228c83909a2 0x1372265c6a700ee 0x1bc33144df9d92) (w 0x124717406f80ea 0x3094037821f0d36 0xa9c44b80870506 0x584430852f0556)) (q (w 0x19d422884df1016 0x111c32689190f4a 0x26fc44b406f8686 0x282203ac8611016) (w 0x185a26fc0b7030e 0x13ee28f84fb0712 0x23b228fc71b0c99 0x1a74353416582ca)))) (q (q (q (w 0x14de71784ac8a67 0x241c33c840d0322 0x17522b9c8c31146 0x17c626c84ad0712) (w 0xffc333840d15f1 0x1ea438e80b707f6 0x10cc00543ff9186 0xaa449081488c2f)) (q (w 0x82c38e85848c3f 0x78e0f189768d77 0x1e2e415886d11d9 0x276c33c82131e61) (w 0x1fbc40d88c311ae 0x21c64158f0d10da 0x2284347859509e1 0x26b204ac09b012a))) (q (q (w 0x206c498878b0542 0x1d7c292409b90da 0x21b629789248f17 0x24644c78e831399) (w 0x5641e248738c9a 0x215a0acc2c90166 0x23e426d43c589d2 0x23e43c984669107)) (q (w 0x17f412d861e8f27 0x2bec6b4461f9036 0x64420b48d78762 0x12b43828e2f0e42) (w 0x2f423347058956 0x241619d87948e43 0x188a490c3f50295 0x49c1ea42998532))))))) (q (q (q (q (q (q (w 0x166004805887ab 0x17120f1c17503c5 0xc2c10d415782ae 0x1b0c0a585c58a26) (w 0x161435386790dfa 0x188e1e589008b0b 0x13c426b82210061 0xd942ca858f0b32)) (q (w 0x454067800506c6 0xb4311842d0012 0xf0440c436387e6 0xd96408881b1042) (w 0x18ec41882e510c5 0xc4437086f30f2e 0x17742ef824d06ca 0x13c42c787b10bae))) (q (q (w 0xec07985950b3a 0x22fc00480cf0952 0x10b41e583631252 0x4541f9802d003e) (w 0x1f021b1c5990c46 0x166441343659d72 0x20c441481d312ba 0x7c45f8eb91022)) (q (w 0x188e07c89da8baf 0x1ec42eb86a91055 0xefc2c783630b3a 0xefe2ca801f117e) (w 0x129c2ebc05d1295 0xd8c1e58009000a 0x17ea08ac1150d53 0x166408a45fb80d2)))) (q (q (q (w 0xc208ac3bf0b3a 0x1418f81e100a6 0x166402e800513ea 0x46c1e58aa30b1e) (w 0xc2029c59d022a 0x16642c7846b16e6 0x245c0cc805d0692 0xf2c002811b1546)) (q (w 0x1664354411580a6 0xe7423141e1822a 0x257c260837500fa 0xe742eb84a0873b) (w 0xf2c00480050b32 0x15408a805306c6 0x2202029c59d03c2 0x1efc3de89c109d2))) (q (q (w 0x1ec43d987c10f8e 0x1664480891f0ec6 0x16742ca80530796 0xd24474840480ab) (w 0x1294253844b00ba 0xf2c02a84a50982 0x2064307885a80ab 0x45642e88091052)) (q (w 0x275202ac58f00a9 0x4f418f85950b1e 0x15c2ce87b11e8a 0x1ecc0a88055009e) (w 0x11bc483404f80a6 0x1294254840308d6 0x1741e5804f00aa 0x1b0c6e185fa809f))))) (q (q (q (q (w 0x2a8c28885990d4e 0x1ec402983cb009e 0x1eca027c0550b3a 0x14c13e87b10b7e) (w 0x13c4027811b01e6 0xab2027c59d0b2a 0x1664027405384ba 0x15621684a2809f)) (q (w 0xf5a02bc27704f9 0x31cc1fe413d8a3e 0x117c639896683c3 0xec448d8d688693) (w 0x3c60788d4e86c7 0x9cc4c080a90571 0xcec16b866a8153 0x1bcc610887913fa))) (q (q (w 0x329c438439d8cfa 0xf2e1da8bf0877f 0x17bc05082530521 0x1a9434f832505a6) (w 0x2860c486ad0cce 0x291c2a684f90be5 0xd1433984450f12 0x19344d5832b064a)) (q (w 0x189431d85788313 0x186444d84f9087e 0x1da449982d30bde 0x2894045866318ba) (w 0x26ac33e8797136a 0xc9472442538c9a 0x12418842919036 0xa84498430f861e)))) (q (q (q (w 0x1e0414f43d7935a 0x27f42748327114a 0x2d2443c864d0f4a 0x1992201c857112e) (w 0x26b433680d1064e 0x13e616082c704b6 0x1b6c0eb86d70d81 0x1a9c33680d10de6)) (q (w 0x213c20185118cfa 0x144435e451f90ae 0x215c28f85991072 0x144419388ec8a23) (w 0x17f430f80b7108a 0x1d2c13445119036 0x278c414457992a6 0x175e0ae88108b7f))) (q (q (w 0xb9a0aec15d1061 0x95c52345ef8822 0x187e2488bec8bf7 0x4b619e812d10f1) (w 0x383219ec44f1015 0xd4418c82870726 0x113e379873f0a26 0x18ee3a988f11125)) (q (w 0x23e40c888650a6d 0x11d438046658cf2 0x138c1ec8047083a 0x52c5488e3909c2) (w 0x12c433c873511f2 0x3ec471849687b3 0x10763f384b30962 0x1ea2259c4a90a1d)))))) (q (q (q (q (q (w 0x19c4428450f992e 0x1ea40d089308d4b 0x19e40c88851033e 0xf6c44f41a19186) (w 0x230c38e840907f6 0x52c0398ad887b7 0x16bc0ff844e8d53 0x1df42d846d78b62)) (q (w 0xff2370c23505b6 0x2042380c761160a 0x1aa23a5c825020e 0x12b2382c9310e0a) (w 0xfec00a83890cc6 0x644080848f07f2 0x21f403980b8891f 0x241a3b0c19111a2))) (q (q (w 0x15ca3bec93308e2 0x19e40c88e2f1d9e 0x104438248719186 0x1cd433c8409081a) (w 0x69436347059186 0x225c4708325064e 0x14f40bb48bf9126 0x234622f87bc8a7b)) (q (w 0xaaa02cc0590015 0xd260c18349015a 0xde405e84c1019d 0xde6216888f0ef6) (w 0x162471c4851d75 0xd40bb4059817a 0x3de201ac0c111ea 0xd6a02ccf4500b2)))) (q (q (q (w 0x39a474c035040e 0x1192478c2f701aa 0x5dc033864f1992 0x164005809d11e2) (w 0x4ec0a0805111d2 0x19747a28f7902a2 0x19e17b80d480a3 0x332a06ac9031e89)) (q (w 0x23d209dc4830182 0x354075835b06a6 0x2d8c263813b00b2 0x1447a28f7902a2) (w 0x120c1cd846a81ab 0x3ac033803c81d7 0xf602c8f7902a2 0x20fa033c59911a1))) (q (q (w 0x19c05d8a2915fe 0x2c0c61987510f82 0xbec23784830f8a 0x39c07482bf05ee) (w 0x3de40a88059007a 0x144254865d1e8a 0x78c230403d81aa 0x2102033c0bb1d56)) (q (w 0x39c15f845f13e6 0x3cc254807d003a 0x3041bf846b08de 0x1664236841b10de) (w 0x19c060837f08d6 0x3bd469e87c10f8a 0x8ac1038243026e 0x197401a80d5003e))))) (q (q (q (q (w 0x54409d8b030f8e 0x3de401e8f4500a2 0x71200ec15106b6 0x86077846b0042) (w 0x121417d8b7d00c6 0x3de400e80a502a2 0x30402c40359e8a 0x29c4458403d9ef2)) (q (w 0x1665b18a6880a3 0xd2446d8eab1171 0x1e9438e86db139e 0x1f043e288c30d4e) (w 0x7c3d9846b06d6 0x38415f803d006a 0x5dc09287b114fa 0x3de400e828905ee))) (q (q (w 0x11fa00ecf450cba 0xf63bd842d1756 0x2422031c4310bb5 0x7464f406789e2) (w 0x29650d8368803b 0x118a04ec09d0869 0x2f434740d580ba 0x18bc05f8954817b)) (q (w 0x2fe0618b1905de 0x1f62070c67f0015 0x23cc23787d10a6a 0x39e15f801d0c5e) (w 0x170c2938c230881 0x12bc39e872910d6 0x247c495876d0656 0x1a9a074c67d0de6)))) (q (q (q (w 0x3be11a80eb85b6 0x4de4988b5313e5 0x143209dc2cd0c31 0x3044ee41418836) (w 0x27b41228870838b 0x24c20f1c67d0e7e 0x2b43bd420790e2 0xa2608089308487)) (q (w 0x560098015114d 0xbbe024804b1401 0x136a167c1ab059d 0x254a17bc735015a) (w 0x29020dfc9c5037e 0x10c00743538656 0xdfe2598906801f 0x3a1cdc3270a25))) (q (q (w 0x1dc434586790de6 0x230c33e89310f52 0x17e2007c825100a 0x3bc4520442b8856) (w 0x110639487de8863 0x53a230c3450e31 0x1ab4333806d0206 0x36e415682cd0316)) (q (w 0x53e35386db04b6 0x118e41a8535109d 0xb7a232c4151145 0x19f43798b4908c2) (w 0x39fc259c91f0dc6 0x32619580c8898f 0x11ca26dce3d03e1 0x29fc0b244738506))))))))) (q (q (q (q (q (q (q (q (w 0x872293c7b50656 0x125a0e1c21f0386 0x21c224bc89f07ea 0x91440f87ff10ca) (w 0x17c22edc8c311f2 0x193e2b985f99c5e 0x19e40c8880d10b6 0x3f40c6465d9186)) (q (w 0x1ab429285e3064a 0x199c3af870b184a 0x8c400b86710cc6 0xec424c866281fb) (w 0x19e40c888091266 0x12ac43281e31186 0x23e412284970cba 0x19e40a580731262))) (q (q (w 0xb5c4fe465d9186 0x6940eb86c08cff 0x19b463580b7064e 0x27b4068863b112e) (w 0x20f441b880309a2 0x1b6c41188130402 0x183c41f463b8d4e 0x208c409883d1006)) (q (w 0x13cc51488208d17 0x1a6c5024719903e 0x1954041883e8ea3 0x8e4724475f9072) (w 0x27b41938325008a 0x26b449386bd01a2 0x41c406886104b6 0x78c23a857290d7)))) (q (q (q (w 0x3442cd8f0a83c7 0x74c17f486f8f6a 0x207c279849485ff 0x78e0f189ec90e3) (w 0x113e208844f0b61 0x742cc886f0f75 0x102425c84e290df 0x19cc0db86de8813)) (q (w 0xb74168c40905a2 0x203a45cc2551163 0x113a468cb49112e 0x178c5b4444f8ee6) (w 0x198c38589310112 0x1dfc33586731c4e 0x1054038806b064e 0x6b416982d70826))) (q (q (w 0x137426980ef1d72 0x23c620884d291d3 0xc9c192823909b5 0x634024821e89b7) (w 0x8dc11c86d49213 0x113a36ac6bd0f52 0x3ba1cdc6f30736 0x1a6c3dc444f80ee)) (q (w 0x207c5ab881a9237 0x96c09c49259026 0x4e640f880d0fe6 0x86a4a4c2d70d8d) (w 0x1dc11a839b1122 0x20f440f88610ffa 0x23c440d48918f62 0x3f44c7497b9026))))) (q (q (q (q (w 0x40c07f823510ae 0x23ac432858507b6 0x1b0c27b80770ea2 0x3f633e873f0d4e) (w 0x3f44c9c8e91071 0x166c3d8889112f6 0x3f62c6859309ee 0x224625b8335179d)) (q (w 0x3f226dc4db1125 0x11c436f40fd993e 0x1b7e20488650e16 0x186463581a903e1) (w 0x227436f86b11c2e 0x6a612d85e10662 0x24cc79886f71485 0x32d450246b18e72))) (q (q (w 0x33fc23886b107b6 0x6a42c6882b0a6a 0x13dc43283a51002 0x20bc408886f091a) (w 0x1e3439f88231052 0x230c33c867d0f2e 0x164c07e87a50cea 0x55207ec599193e)) (q (w 0x1bcc07c832907ae 0x3cc02a41a98cfa 0x1ac648389310952 0xb9a37bc9450a85) (w 0x26524a2c0771d52 0x1d3441c81d3046a 0x26564a28837194a 0x269e21684c90ded)))) (q (q (q (w 0x1ec42168b23132a 0x26ce2c9886f0b36 0x3adc09f832b107d 0x1d243a0869d1256) (w 0x286c05680c313be 0x265437b84a916c6 0x166c3d8842d1646 0x3f443785931366)) (q (w 0x1bde64f858d0f6a 0x219423785d10c11 0xc9447c877b107e 0x30d40fc80ad0656) (w 0xb2c46881970aaa 0x2dc0a645d18f66 0x3e144d383788c13 0x206c438846f0e5e))) (q (q (w 0x1bdc07e859310de 0x269c04d43798b1a 0x11bc0798381092a 0x2b43bd89b708da) (w 0x1ecc165842d032e 0x1f1407e886f06f2 0x26e2c9858d0dee 0x12540d284751de1)) (q (w 0x158c44b85550a16 0x1ffc27988211036 0x90a1bcc8131032 0xb2c24a819708de) (w 0x26c1bc87b30ba2 0x1f1407e886f09ee 0x327c2c9858d0dee 0x398c498409b8b32)))))) (q (q (q (q (q (w 0x2dc22b40fd8f52 0x26c3db424381fa 0x11b405686b08137 0x3741be842d08de) (w 0x20f4227886086f3 0x206c59b80ee86fb 0x52c77085c488af 0x205479488128ac7)) (q (w 0x17463fd88428b8b 0x1bcc14682250f91 0xa3646187350cfa 0x1bde34d874d1449) (w 0x1ec43fb869910ed 0x174414682bf0dee 0x2b424584670836 0x1cd42e286790262))) (q (q (w 0x3476541319186 0x64401c88d70932 0x1ffc3d182450762 0x2054409881f1032) (w 0x230c33c867d0e7e 0x17464c28038851b 0xe4442486998f62 0x1fdc22d47c990fa)) (q (w 0x116e2358467028a 0x25523fdc5391491 0x5140038a1113ae 0x19e43e480ad08b6) (w 0x19720a2c09b1186 0x51440288030ef2 0x6b439a8763051a 0x18c404d858b1186)))) (q (q (q (w 0xca431141458b42 0x2e42548a4c851b 0x3cc1778085094a 0x16443d888eb0d36) (w 0xe4002800d07a6 0x207c40c87ff0f46 0x61412943299026 0x74c4c788650312)) (q (w 0x1fb43f9822d0462 0x3e408183db0b0a 0x26c34d807712d6 0x1b0c33e878d0e7e) (w 0x329437b41898d4e 0x35440c4c189106e 0x9c42c583290b42 0x3092129c09b028a))) (q (q (w 0xe4331885b0e5a 0xf4c1d180050032 0x3fc2c284a50752 0x1a6c03b80f30206) (w 0xf4e461871d11d6 0x74c27486f9148d 0x1e041e98837106a 0x1ec4486841b0f4a)) (q (w 0xca412984c90b22 0x26c0a282710b16 0xa340f9894884a7 0x351407c8155065a) (w 0x19f437987e10312 0x55640686a70cf6 0x243420d87770b8d 0x94c3e581550992))))) (q (q (q (q (w 0x162c3d287810652 0x168404d814504e2 0x1d340f187e8828b 0x171409c87530352) (w 0x230c39a829d0916 0x1bb20aac6a70cf6 0x230429086ff03e6 0x1e8c2ed88971126)) (q (w 0x207c40c84f3102e 0x1bcc14e88151026 0x1d8c3d289cf0cfa 0x554093809b035a) (w 0x1cd4083865c82ab 0x22fc42441899186 0x19f4379829d0312 0x78e12d87a50cea))) (q (q (w 0x48a129c63b1065 0x78c420884300ee 0x554129829d0312 0xbc2091c09b053a) (w 0x5bc3398709096e 0xa0c2e441e3866a 0x11c40f1833f0bca 0x21941bf852103f2)) (q (w 0x205c3d188971126 0x18c4409881f09e6 0x19f439f86f3053a 0x94e3d28781139e) (w 0x61c1e580b51315 0x65c192832702fe 0x3a2444988e109d2 0xa7409c87eb0fda)))) (q (q (q (w 0x1e9433a867d0de6 0x6a412d86a70cf6 0x106c3bb85ca830f 0xa363d28781121a) (w 0xa3426481870fcd 0x9c4129825b0352 0x162c0d687630246 0x1684318809b028a)) (q (w 0x72411441238b1e 0x61e0eb8bea828b 0x1092114c41b10e9 0x224c4f084710bca) (w 0x1ffc2798871112e 0x2b43fb803084a7 0xdf443f880d0f62 0x17f2138c8c30cf2))) (q (q (w 0x264a146c20111e2 0x1eca146c28d0d36 0x9c414687b10ba2 0x20f2178c09b0246) (w 0x512194c84910d6 0x39340a5866d00d2 0xc9c0bc8017034a 0x23841158197064a)) (q (w 0xca444b82cb1126 0xa7412d806f0f62 0x19f4379812305e2 0x1e9433a88c30cf2) (w 0x261401842f18136 0x389c036814a8653 0x23b4192866b1c5e 0x118411b8239016e))))))) (q (q (q (q (q (q (w 0xca440686bd0daa 0x207c41e837d0f62 0x19ec461867910c2 0x24fc05c43d38d4e) (w 0x1a6c2b1810301fe 0x17443d888eb0cae 0x1bcc14e8039001a 0x1b0c46186790cfa)) (q (w 0x22fa212c8390d4e 0x1094037880b067a 0x1e9433a867d0de6 0xc9470d445b8136) (w 0x238411b8239016e 0x96c44b86d51126 0x19f43798835100e 0x22ca230c7a50cea))) (q (q (w 0x14d467f886508e2 0x2964459448b8822 0xc942388475068e 0x134444b8893092a) (w 0x1744230848b1006 0x18c422d88e90f62 0x1bcc09187c50a82 0x1ed433e87730e7e)) (q (w 0x25ea1a3c5950136 0x9c42e887b1051a 0x9c6091809b053a 0xd1c31881550ffd) (w 0xc20aac27105e2 0x55404d81230d42 0x206c129881484e3 0x19f43c686f3103e)))) (q (q (q (w 0x29940c3866c84a7 0x41c06880b7016a 0x212442d887f101a 0x202a146c8c30cf2) (w 0x1daa178c52f0a22 0x1374543806b05b2 0x27b400a859d0f62 0x202440388050a56)) (q (w 0xa3417886a70cf6 0xfcc138863104a6 0x48c04d834702aa 0x19b40c3814a85b3) (w 0x2dc05a87bf1c9a 0xaa411b8239064a 0x225c1658f071126 0xa3417882d904b6))) (q (q (w 0x5541f9827104a6 0x19e433e86f30c62 0xd1c3d286751186 0x1a620aac09b0246) (w 0x1ec20c3c81f12f6 0x61a129c37d0652 0x1a62138c253084a 0x61c129827111d2)) (q (w 0x1ce20c3c1230136 0x1484238823703c6 0x219459388971126 0x204c49287ff14c6) (w 0x206440d88170f46 0x19f439f86f3103e 0x1cea129c7a5139e 0xf2c59384bf0486))))) (q (q (q (q (w 0x13a467f843f0352 0x218441e85ff101a 0x19f439f885310b6 0xf2c193829084e3) (w 0x13a40cb88ed0a42 0x213c42b852f1016 0x1d8c3d289cf1072 0x282146c09b035a)) (q (w 0x2c9c11b82390036 0x33fc4578a790796 0x1f2c52988650822 0x19f439f88091006) (w 0x1e944e785190ec6 0x1efc27482c28143 0xa4624a80ad08de 0x28412d82cb0552))) (q (q (w 0x9c414684610a32 0x18c40c3806f04a6 0x1e943c089cf0cea 0x48c1a381ad0ec6) (w 0x2860aa848d0136 0x1ac10b83b91401 0x294c75c82d305ae 0x1e8c15b80ef1a06)) (q (w 0x207c40c881b102e 0x1e944e7867d0ee6 0x6c41dc41878136 0x28042a6806b064a) (w 0x3bc2748eb909ba 0x214c42d88610ffa 0x94e3d887a5139e 0x114c222867f160d)))) (q (q (q (w 0x129420d80f30e5a 0x15341d483dd0942 0x3d4427484c91402 0x18c44278857077e) (w 0x6b43b186a70cf6 0xa3617f884c84e3 0x198c17a825f124d 0x19cc335876f1c4e)) (q (w 0xb5c035828d1a06 0xc94193858503d2 0x9c475c823509ba 0x16743d8818704a6) (w 0x1bcc14e8031001a 0x1a9c361867d0ee6 0x123404d81ad0ec6 0x34141b8418787e6))) (q (q (w 0x11d400d8237051e 0x148444b889313c2 0x13cc43888ff14a6 0x206c40b87a30ffe) (w 0x1e34379881f1032 0x94e3d289cf0cfa 0x1324138c7770b91 0x203409c84e904b6)) (q (w 0x1e943c0885310b6 0x136a09cc6a70cf6 0x96c44b82cb1e0e 0x19f4379884f100e) (w 0x65a16cc7a50cea 0x1ecc12d82cb0522 0x4e416c87c10a32 0x2841f9818704a6)))))) (q (q (q (q (q (w 0xd1c3d28781139e 0x2860aa809b0246 0x1f1a091c22b0289 0x39f209cc10701d2) (w 0x1f1a0a2c63905ae 0x185430c41558142 0x1e343cb847108ea 0x178433e88a90ee6)) (q (w 0x206c41088170a32 0x165441f4187903e 0x19f439f87730916 0x150442a886910c6) (w 0x1ec42ce83d284a7 0x2012148c8611cfe 0x1a62178c845098e 0xa442ca845b1cfe))) (q (q (w 0x162c04d818704a6 0x185217ac0a10a82 0x12d429788a908ea 0x23b416c87730f2e) (w 0x1784195867d09aa 0x61c129829105ea 0x162c2a080a10136 0x227c2b6841684a7)) (q (w 0x1c1c70086df019a 0xa4636586cd0d9e 0x11c43ca87ab113d 0x1c6430c833b1de2) (w 0xa7416588930a42 0x1724047829104c2 0x1e043b18c2109f6 0x1bf447c878d139e)))) (q (q (q (w 0x19f43d281ad0b42 0x1a9c2f088c312de 0x208440b87a3030e 0x17220c3c81f1032) (w 0x1532148c3311172 0xb7217ac1cf0ade 0xa4614882d10bd2 0x954168cc5d10e5)) (q (w 0x28944da810301fe 0xb7642d87b10ffa 0xa74148859d1079 0x23b40d587a50f02) (w 0x1b1a148cb490656 0x83c148880d0582 0x1d8c0d582f505ba 0x2d2447688f90f2e))) (q (q (w 0x230c33e84e9035a 0xcac2d0885310b6 0x284129818702aa 0xb4c0a242918136) (w 0x135447687970972 0x516195867d1692 0x289216ec0ff1315 0x5142c887b11c9a)) (q (w 0xb4c16b863903fa 0x19f45a488ed0f2e 0xcac2d08039001a 0x201c27d891085ff) (w 0xb4c16b83310f96 0x273c25c84b50596 0x23b40a2878d0f2e 0xcac33e87a509aa))))) (q (q (q (q (w 0xa442f082ff0bc2 0x94c0c385a102aa 0x381a0a2c09b0142 0x217c2b3815580fe) (w 0x216c43089c30523 0x19f43cb877310a6 0xca63c7885685ff 0x213c48884e909f5)) (q (w 0x12d40fe8329083e 0x308426a86390972 0xb7c0d582ff0bc2 0x273c3e3832b1692) (w 0x1e94379878d0f2e 0x26c0c381450cfa 0x2802050c2530142 0x17d4183854d1ce6))) (q (q (w 0xc9c339876f0f12 0x5163d28781064a 0x61e0e781fd0a99 0x5140d781a501e1) (w 0x7f627488ed13fa 0x24c40a58a6d1401 0x17d412f8309060e 0xc9c339816f0f12)) (q (w 0x1e044618679064a 0x7fc25e42538f4a 0xd1415785b103ff 0xbfe28c82d305ae) (w 0xc1e3d585690b55 0x1d2a050c0a10f6d 0x1872194c0f3094a 0x24c44d6808704aa)))) (q (q (q (w 0x5f411483288663 0x1d2c07c87e50992 0x1e943c0881101e6 0x20b2114c1ad0ec6) (w 0x33431c84a90612 0x33fa184c0f30bc2 0xd1e2088329891e 0x19121bec1ef0071)) (q (w 0x23821dcc6470b7a 0x12a402a417f82fe 0x3cc01c872f09c2 0x13c21dfc67d0e7e) (w 0x26c1df827d0b16 0xefe35f87c50142 0x33fc237893b0fcd 0x1e8425487ef120e))) (q (q (w 0x1cfc216805502fa 0x65415d43d38cfa 0x1ed407c83d2882f 0xefc05086bf01e6) (w 0x31c01c43bf8f8e 0x109605689b687a7 0x1af403682390bb1 0xc9c04382d0888b)) (q (w 0x289414a806b064a 0x20d441b814b03a6 0x230c498869b0cf2 0x164448d87b088a7) (w 0xbfc41a445b8b1e 0x195c34d82e504d6 0xbfe33e87730de6 0x1504299814b143a)))))))) (q (q (q (q (q (q (q (w 0x27f4091892688c3 0x65456e82bf049a 0x52c0348039082e 0x24c405688c30cf2) (w 0x118404d84530f62 0x1ed43e2845b0136 0x11143e04123877e 0x230c33c814b0022)) (q (w 0xee441a41959262 0x1ecc44981951072 0x1e343b986f30176 0x28404d81230cfa) (w 0xefc3da87c508b6 0xae42e986448247 0xdfc48382bf0952 0x2b41be820d08de))) (q (q (w 0x1f1409180391262 0x6561df809b0142 0x1f042ce83af0f61 0xefc22d8123032a) (w 0x2a091c7c70f8a 0x13c2168195841a 0xbfc3d8437d8866 0x52c2a085970f8a)) (q (w 0x226a17fc8c30cf2 0x177c3e28fab057e 0x11bc17f84f112ea 0x24c4056842d0ef6) (w 0x254494805b032a 0x2b421689b71436 0x26c3e3845b1262 0x16e09183bf0142)))) (q (q (q (w 0xf0c2ac81c70149 0x13c42608929019e 0x26dc3bd8a1b012a 0x284091842d04fa) (w 0x26c02d8931015a 0x16423f4095877e 0x9f43bd8a1b09e2 0x2cc3fa87df085a)) (q (w 0x254410880f0352 0x26c02d8931015a 0x16609183bf0142 0x1a2202dc5ef10c1) (w 0xc6467f846f0952 0x33e0438bd0812b 0x1ed2091c52700b1 0x19f437987790c1e))) (q (q (w 0x71e2ed8814832b 0xb7c4ed82d716cd 0x1b40e3832b11a2 0x1bcc61085410d36) (w 0x6540a589310cfa 0x48c46186790f8a 0x1a2a0cac0590c62 0x19f437981950b2a)) (q (w 0x65602c86310246 0x71e55085770551 0x38bc132817f0cd5 0x41408081c7016e) (w 0x1ca4237813682ff 0xcec0bf81c7895e 0x1ffc2798c211126 0x19d440f8817102a))))) (q (q (q (q (w 0x26c33e86f30f4a 0x5fe050812300b2 0x9963bc81070c51 0x445f587611009) (w 0x28941eb8087008a 0x24c44d689db0296 0xb7c09780cb04ca 0x230c33c817f0656)) (q (w 0x18c433e86f3022a 0x32e091819500b2 0x395c3318c2d0739 0x19f43798c2100d6) (w 0x130c1e680668247 0x1eb2033c7f30016 0x30c06380670222 0x11e44db890100aa))) (q (q (w 0x26c07c80f3085a 0xcac06580a10c62 0x22c2033c0590f6a 0x2e1414081ab03e6) (w 0x1b8c379873f0622 0x9241d986950d26 0x2af2061c32b0292 0x165c1d487b100ee)) (q (w 0x2d8c1b584f113de 0x286c2368613023a 0x30c05689b71392 0x10b414e863107e6) (w 0x11bc2ef83a08187 0x22ac3bd80630952 0x13c450f800b06aa 0x20f4027837d041a)))) (q (q (q (w 0x18e216832b0186 0x6ac169808702cd 0x23b449889ad13b6 0xcac14e80631692) (w 0x28404d87b500ce 0x2032031c0cb00b2 0x1ed419588ed0d0e 0x1eca033c05900c6)) (q (w 0x19f437980670c1e 0x16602c80630f6a 0x274a031c34f0295 0x1a40a5406788fe) (w 0x16602c87b68137 0x3444618735092d 0x3cac71740a19046 0x16600e80588187))) (q (q (w 0x32e2b483df0b55 0x17543dc40f98e16 0x244c1b587bf0f76 0x16431581118c02) (w 0x11642cd86dc823b 0x1f0428b811d057e 0x4740888626823b 0x1642c68eab0b26)) (q (w 0x11bc2c687908223 0x16341cc41118222 0xf6c25f41118222 0x10fc0a3811d8e76) (w 0x228c44f86d50486 0xf543bc8103020e 0x59e11c8350825f 0x206c405832b13c9)))))) (q (q (q (q (q (w 0x20820bfc5fd10c6 0x92640a81958e7a 0x3a02132c6811025 0x3a443142a98a66) (w 0x9943af81070822 0xb1c0b342d3960a 0xb5e039860882cf 0x1eec0de82d30ca1)) (q (w 0x44602c858d0222 0x198c0ec836f0745 0x235c0fb87690d66 0x1d8c12281910a96) (w 0x1cfc33c871d1402 0x230c1d881ad0932 0x204c3d188190cfa 0x51419841f7902e))) (q (q (w 0x273c3b181fd0362 0x20dc3d281ad09d2 0x51602c860d106a 0x41c0a2869b1aa1) (w 0x1684318858b03ee 0x29ac20d8a3085a7 0x11bc39e87a907ea 0x341d542ff8e52)) (q (w 0x1ccc4ff8383086e 0x2b40a38a6b08d6 0x1aa43cf810105fe 0x19e439a840d08de) (w 0x12bc461873d0e52 0x70217fc8211026 0x12bc2e141c185c6 0xbfc08387c70656)))) (q (q (q (w 0x1f1a169c05905a6 0x11bc51042e3837a 0x21f41818735015a 0x1ec434a874113a2) (w 0x41c2cb80df115a 0x37a1a7c4af0656 0x37e2c887b100ee 0x1b9420d80ad0f25)) (q (w 0x74c189890b0792 0x37c41b85910f62 0xd3c257832b020e 0xd3e056888281bf) (w 0xb4c3da80df05c5 0x37e3dd80590222 0x2872062c0c50d1d 0xd3c71842d388ae))) (q (q (w 0x2872171c41119fe 0x397a1a7c2d30552 0x24fc05782d5064e 0x1bac3d887d105ca) (w 0x27b406886f30b2e 0xb4c1a788390cfa 0x12640c8866285a7 0xec433c85f106de)) (q (w 0x230c45185d5113e 0x205c40982651032 0xe0c5df8912869f 0x1a943b04355870a) (w 0x4403688770102 0x27b40688679015a 0xdf61a7829d1186 0x94c11c81b113f9))))) (q (q (q (q (w 0x71c0b284e9139e 0x20d441c88370f4a 0x41c306898506fa 0x94a1bec059069e) (w 0x3ae40e3838389d2 0x20d441c883705aa 0x1ec41d382a90fa2 0xb4c1a7810706fa)) (q (w 0x37c02c81110c1a 0xb562278a1c85a7 0xd3e42583550e71 0x156c16f85171785) (w 0xd3a1aac32b15de 0x1644c28131024e 0x210c2748b2706aa 0x1d8c22787b105aa))) (q (q (w 0x6b4379846f087e 0x211433e88a3113e 0x20544208b051066 0x37c02c811105a6) (w 0x1a740af814c8263 0x57e39f87170e92 0xcac5c288ad0de9 0x20e411a89c5107e)) (q (w 0x2ec2cb87b10552 0x4c406f80590f6a 0x2ec4e281948553 0xbdc513419584ca) (w 0xb8c0838857132e 0x27143e3832b095e 0xb4e05d8195020e 0xb7c43e80cf11f9)))) (q (q (q (w 0x8dc37e869d0cf6 0x270c221879d0472 0x20fc32a832b1e2a 0xb4c4e288371072) (w 0xaa40ca829d0176 0x1eec09880df00b2 0x37e17f8814819f 0xa9c11581c91c59)) (q (w 0x96c27c86bd0cc2 0x2394407883f0f62 0x3440838069038e 0x1a9c33d87a50cea) (w 0x2efc1c289fe8263 0x2cc0cac46708f6 0x10fc1248931015a 0xd1c1228cff08de))) (q (q (w 0x206c3ff8a6304ca 0x1cfc30688151026 0x230c38e86790cfa 0x2041c283aa8493) (w 0xdac21a89ff07f2 0x11bc5df846b08ce 0x12ac3e084110a6a 0x230c39a871d092e)) (q (w 0x150409881070b16 0x34400880ad00b2 0x1144c5413193da 0x19b405a8325064e) (w 0x20e440181670ea6 0x34408380110262 0x19ec33e86f313da 0x52a098c58b0d4e))))))) (q (q (q (q (w 0x211416b8445025e 0xbc45828833100a 0x4c4097c8c30cf2 0x44402c858b0492) (w 0x1eea098c541019e 0x20fa09cc1bd0272 0xb4e0de82a9838e 0x1ed409c88330402)) (q (w 0x2082098c13100b2 0x99439e889f01a6 0x111443140d3902a 0x3440748011101e) (w 0x2714154810713da 0x3a606981070176 0x20540fb863101bd 0x15ca06fc5a100b2))) (q (q (w 0xc9c35b81db0be2 0x1d4c05a8e2f0cde 0x3a040c884970cda 0x440e381450f66) (w 0x19e408389ed01a2 0x1a9c33d88c30e6a 0x1f4a09cc0df0b42 0x11bc24280b5001e)) (q (w 0x106c40284690846 0x90c2ef843d0e56 0x13a41e583cf0b9a 0x20cc402884304b6) (w 0x1e0406f81391082 0x1640d687630f4a 0xc9c222851e801f 0x1a9c33d87b30ea6)))) (q (q (q (w 0x3444f68011020e 0x59c1c1875281bf 0x20d441c8803106e 0x183408381c701be) (w 0x1a9c33d867d0de6 0x11ec28d82c281bf 0x11bc21f8b27015a 0x96c36a80b309d2)) (q (w 0x211409788a3113e 0x21045828833100a 0x1d8c007824901be 0x1e940d689cf0f02) (w 0x33c08880590c1a 0x2d2c518400f8262 0x1c9c0de88210e52 0x12640c882d70006))) (q (w 0x206446183b10cf2 0x193a06fc8130ffe 0x203c41f81eb0322 0x71c33c873510ba) (w 0x2ec4e288c313da 0x6fc0df020e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(7,65894058092349049111322656),(10,517972787932028935),(14,33),(15,1581239),(16,8597155617033971507350),(17,136903090692231),(18,2351296),(19,119856365101171),(20,1121499123834781831),(21,139104395567159),(22,102816619053134),(23,1121499123834839191),(24,1117024664419754118),(25,940906974040123966614305194044),(26,16711688225),(27,65289410679054060817121415),(28,126456119214201),(29,12886179873),(30,1067473518478934130),(31,12987642871351694524448),(39,14698537099),(40,1558384024166547538),(41,11437499269896189689875),(42,120960977158258),(43,1017933924523991154),(44,16644571322),(45,614090803115345220282978926606),(46,14161666199),(47,1121528810715816089),(48,869297542957056153),(49,27807692193596025407225870),(50,2454461274771610029127131088437254),(51,954876934147481750),(55,614090803521155609590000640032),(58,74962256072979098611605536),(61,102816619323506),(62,8154397743114857177230),(63,1657386792527913033),(65,4612194975767178207264),(72,134700644655253),(73,131954280636463),(74,106394143082153009004273696),(76,104581233963612967367802962),(77,157239759601690),(78,981901281160552563),(79,950359589014364275),(80,510089328019528947775805063194),(81,842273197487636595),(82,116562327077014),(83,8117382631936224346265),(84,102816686727282),(85,792357796324581029851909455904),(92,1992356458997280227334),(93,121510666289266),(94,1035941174261735538),(95,616566683083127464639046238323),(97,117580801586356887660978199),(98,1035941176275001458),(100,309521281802300121991927521312),(101,13577312603838975025229),(102,563016481593196636),(103,65894058092349053674725408),(104,50031738748942),(105,616566683157004514573081329696),(106,118761148956823),(107,792727004046802990),(108,2398324453952643661847),(109,1121499123901980838),(110,15503917263),(111,5050899413141709558856770617303072),(112,8670956089283345170546),(113,9298276019114752237646),(114,1139543209829310579),(115,9187559540175099338776),(116,41377089686914506616177208580454752288),(117,292760367212527630),(118,981883135527706767),(119,508942495175147534),(120,517972787999858726),(123,224852074258438),(124,1010270297401720953201092100168),(126,1842015682263515158),(132,7464223873909382567510261274902572),(133,1824007880823758854),(134,27202970889757340920266758),(135,6288116491816483782657345130455062),(137,32038784983802034270830602),(138,6490995069910369124448569723273248),(142,8275530155530470405597851094843406),(144,7708108006273021775885082789634080),(145,309521582225676827615438168070),(146,869290946961055897),(148,8486340029207381065789),(150,562985689696935962),(152,71032435610622690215862304),(153,72544293987523164351414387),(154,102816619257970),(155,972828103154073626),(157,13872496542763148828713),(158,76171182126839191988830222),(159,940910601039015841510602686524),(160,116006262300722),(161,891425033308082321392344514600),(167,20106906165914918995887324693736341510),(169,1288059731944095769),(170,123324010967342509126901853),(171,6107389981),(172,4612203968122623287321),(173,32340684347767820887670799),(174,138551351017505),(175,13024374137544222441486),(176,8855473083357954695207),(178,6751801097942783492122),(179,11806425149669825126432),(180,9150666037730405482528),(181,111234457600773039487164461),(183,222104838832168),(190,1139531116342124698),(191,623994323392626722030972960833),(195,13355924648405873598509),(196,74962034712038670164516896),(199,100616656707630),(200,1288079526508888075),(201,1121523315976364201),(202,189339823388929322416183499396599710734362313562357784),(203,2398342472750273396758),(204,139102919499930),(205,75264192600716640591069358),(207,224851805790218),(208,50033080926233),(212,292766415063351325),(214,3408064),(216,1612345298024603689),(217,981884784526180375),(218,100616522227758),(219,224306345377817),(220,856730678146176996343205036124),(221,1121515066753458342),(222,1139547609553813618),(223,9335174024612539990130),(224,136901480063123),(225,747788327911460495553596801038),(226,115462613704839),(227,68725583904794),(232,13097454030553205587974),(239,102816082665619),(240,12323100630115722846222),(241,58487735732559294418277742332101263389),(242,1135026965348057115),(244,1855545174051389472),(247,118761148833927),(248,767611684168065468537604784168),(253,132504104468513),(254,492749472769627473792103545255422111186976),(255,37480722275687667914407976),(256,981897980947316763),(257,9298212957725321977899),(259,299608995484386136143211790362),(261,1504246261309030447),(262,115462613950599),(272,1139547610090717298),(274,12765628834200420999227),(275,1585335794216992797),(276,626455695180450689506892840987),(289,15089792469104259760138),(290,1585317101915709472),(291,1135012669683376192),(293,8634112159971199967296),(297,20605468108577185647626643623637221408),(299,2515303550009019421672902249234470),(300,4612194984013112729647),(305,5801051413295752063842172186869778),(306,1080977172749492282),(308,1080992019109970070),(309,11806425149669892284448),(311,869297543158382706),(312,13651730146204790308914),(313,102816619585650),(314,3283862732437419278342),(315,124257364500594),(316,28110587807869520008265734),(317,819754100241612915),(318,1017933924792713330),(322,921139219441970303187357958226),(324,50029926727699),(326,411099983824577139094696388581190034382892),(328,61147023387113378056996901323861721120),(330,481917599077490714),(332,134704738541683),(333,1711436585663037469),(335,4126125166683064173642484422395012804478689324),(343,13577348635934797389872),(344,1035948324644380819),(345,1139547610493149365),(346,1035927973074952234),(347,72542633564303475236790304),(353,7505377983706775189520537713655858),(359,1360118426701742121),(360,17780513692762464603753914555699445770),(361,616560033621860392948654669850),(363,1288072927828508679),(364,4868347812305061599175295669592096),(365,15975173128199684227086),(366,17833574498879821769162758),(367,11806479192865622130720),(370,11806425149670160719904),(371,8080619704192298385422),(372,1139531665762582696),(375,58830448975883),(378,13356005718149585920045),(385,1585335794418778144),(387,111234531356220838533414989),(388,7708231791210006797421539622346779),(391,1414163272303001611),(396,1585329197147611168),(401,986391134678147211),(404,58492806847479776049039025318490538011),(406,11585073224685896048666),(408,34760565187400778536714266),(409,1072111387911702669827462397966),(414,8855274924974552252467),(415,37478951172067865624117276),(419,7140235210873996099736209077829659),(420,886458764343973439813024407599),(421,11806425149670160793647),(422,1441187618913452064),(424,1441187618644951072),(425,4611978784842451255321),(426,53174170686215824254681170998230212640),(432,126456722931745),(433,60149737269758787654810196241998233606),(434,1080899648723738656),(435,9298239982621621100591),(441,100957333674368742474727496),(444,1040451924338294816),(447,9334597485234819104800),(455,1053963273782313099),(456,86446239810705904330080278),(458,869293695874343065),(459,13490135175),(461,8356649896469834601656662903619616),(465,1504245711217672239),(466,1499200),(467,1121528264047124633),(470,14315155332543531278408),(480,309519165923766780676683456544),(482,8855491060922825105507),(483,4169360520860974448654),(487,916146359274931756155043266610),(488,9298212975317508284491),(489,126456119353465),(491,2213875032562933694490),(492,71282305730281869811481579095928750086),(493,43435876941838),(497,6899911046515867697290),(502,68725382578205),(504,9150638968851158327395),(511,252563647029520803487534923786),(512,63140865398124028405534711678618968136),(513,39881586242154793436902133908132724768),(516,1585335793613381664),(517,1837530776011939919),(519,106114953076896),(524,139104932995265),(526,57494912096922703531031275544233787398),(527,4612231017211802509372),(530,120406858940439),(532,14295916658),(533,1121520566727778418),(534,14698569842),(536,309513120003275019682301870105),(544,9297843610326659235864),(546,279798327561775803252376461318),(547,614090802119094909275252056096),(548,1121530461929758904),(550,307042983687456023622700843014),(551,508950192964624416),(552,5030631855191235327246594361122848),(554,9187577553474769535182),(555,72543150073141387529150496),(559,544997684231733304),(561,8855473096551423475744),(562,62128313147424),(564,9187577559522083487950),(569,4206132396422405898246),(573,4427619444241717592088),(575,14564294809),(579,136903761952921),(581,7464798281412636652810498506088480),(585,856725236946691794672770834514),(586,4464621020978478514208),(587,104575478007445985117290511),(588,50032745381907),(591,6287829244992428595538186706436102),(598,213311497658440),(601,309519770349661499355042267168),(603,224306613780509),(608,139103053766856),(611,309519770608100567270501572640),(613,355820107911782432),(615,2250768520160596983833),(616,9150512907648506642489),(617,4464621016580431929376),(622,508942495779250208),(623,886458769066929894236673728519),(624,193520221224992),(625,193520221159456),(626,193519952724000),(630,9187519001732012286066),(634,15705333875),(636,19109802600150887121537648772040097818),(637,113652235457531251960594505),(641,1139544862251368625),(642,9187577554025263595730),(645,4612231016111888105551),(646,63779392602162),(647,113252852039702),(649,1441187618913386528),(650,9335174029561080242357),(656,13208413748962376736809),(660,297139463225581012236298698758),(663,9150666030035837517881),(664,1139543211574140983),(665,287),(666,62128313196576),(667,3431504264862177091594),(668,69521277926230652866912298),(669,1121516714007257202),(670,11544100897),(671,185710652966751841188820770839),(673,8634067138824708964486),(675,106114214764697),(680,76473745560086331094794394),(681,136902151151792),(682,4362567736),(686,130305953980587),(687,8855365002462174257199),(688,34456525915544702910005271),(696,14094090329),(697,3357703781616747544599),(698,33853944816841031007174696),(699,34456636623030742931537938),(700,76473745650164371559727218),(702,1139547611030102197),(703,139102986543307),(705,129207449108594),(706,58030837683970552075911182),(724,7343088965789655503642497999257626),(725,1657386792527921232),(726,1657386792527921200),(727,1657386792527724592),(730,1139547611030438069),(732,157240296472590),(733,66526628151328),(735,8633941019883402027051),(736,76473708756678421083684979),(743,1139540460647653546),(745,134704335839346),(746,481935193277063238),(747,105565598990369),(749,614074481251185410437558829079),(750,124258908258418),(757,15090724712026558668814),(758,74962256289203563610816544),(759,8080619722334240243726),(760,14315155337492139024463),(761,931043344219167655751412285492),(762,921139219441970303187357696050),(763,139104933027954),(764,264947279290085704173099343882),(765,307043890308155370335036063782),(766,1080983769819512859),(767,9150666037728257966112),(769,12175256457150223441930),(770,1139547061341233267),(771,1117027411990839411),(777,9298276030116109803634),(779,8338914710249687531634),(780,1693419988130267192),(781,1693419988130136120),(783,111832242766699426004688923),(786,13355929156955920621615),(790,1121523865061097589),(793,7505115550093174195750185911320626),(795,68724845707293),(796,1711436585663037500),(798,960756330244797690802749276192),(799,2914918868504595922966),(800,76473745654661923538010226),(801,76473745650166570851868840),(806,424),(809,68727262249052),(810,1135026966689980494),(812,1695790),(813,911200040096166714914433204272),(815,2957639),(817,213856219643910),(818,1062189127144403887106451308567),(819,216055242899462),(820,218254266155014),(821,213308745809960),(822,517946396431958042),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3449143),(827,1080977173152145472),(828,3514655),(829,3547451),(830,413),(834,11142342363015744405542),(838,19646963250823611354791942),(839,1035941174060408946),(840,563012081130143773),(843,202862043021326),(845,43433863675930),(846,3547423),(847,216057524879400),(848,981898530502271091),(849,220455571390504),(851,432),(853,3186983),(855,30829305680793252013359110),(856,986350996462764054),(857,3186987),(858,32038784929753889262092294),(860,19647258394225192691040270),(861,864735114222420015),(862,2914878330061172637728),(864,1318502717786347765770225310580742),(865,3547439),(867,4132304886632685076520),(868,3186995),(872,1121522765348323442),(873,8523382169133624426646),(875,560846487607681651635434110033070532198432),(876,1292563332980850710),(877,3547447),(879,15054128499943426088992),(880,34155991687204313244106766),(881,3416379),(883,563016481593065532),(888,136355885244595),(893,1053962723153895571),(894,3547457),(895,30790016974870),(896,827016490425869025852934111246),(897,3187015),(898,34759974986177008128753690),(901,224306009833544),(902,3318099),(909,3481935),(910,3514703),(912,118761349914771),(913,11806479192865622130736),(914,3187027),(916,68725584363552),(918,4243233067197262110767),(920,563012083009577008),(921,65287528696793287098974222),(922,3514715),(923,10200997911),(924,37480131907821365445066780),(926,68725584298016),(929,792356587177400500631468638240),(930,111225787599529898595065903),(931,139104932954226),(933,981890284365807643),(934,7600923335263932358715),(936,126998894870554),(945,3416427),(946,1504311688626307151),(947,1581110),(950,50032946708506),(952,8043645190834743615543),(954,13651153631026661179442),(957,120411019985010),(958,14315218387336159625248),(959,3416435),(960,3449203),(962,487304290122605574295806762269036482232358),(965,15053047625036465766440),(972,886396504000112935318688727112),(973,1053945129088696492),(976,1139531116342476954),(977,8634112156672665083962),(978,420),(979,960732746783178471124440047654),(980,2147663886),(981,1630361895557537869),(993,1121515066619011186),(997,8634112154473641828406),(1005,8523382169133691535474),(1006,91277847448039477437923375),(1009,14905446625006609326090),(1016,4206317070396749398031),(1020,569518309140589345071086034976),(1021,579425459663894030720105799722),(1038,13356005721448724906026),(1053,6490532023206920968054703158140934),(1059,1139531115805499549),(1064,1837518681048088601),(1068,1346604327673872390),(1074,1585333594590093344),(1075,2454429078053575525455006456414240),(1078,623996742055949712130306867288),(1083,69521278336081311319507059),(1084,35738154827808),(1085,856730678146176996341057290266),(1086,1288079525166710806),(1088,109414686451030577359183970),(1090,896306371617738378730550288463),(1091,13651108582383788711955),(1092,1072111384775679615552410804238),(1093,6369444173129812637842476311650351),(1094,9298086840439994327101),(1095,120411020378226),(1096,34155585822805895554670621),(1097,11806461178467179749408),(1098,1035947773545725979),(1099,544971292731113504),(1100,1288149344155074582),(1101,66528238829624),(1102,4612167936026800963631),(1103,6174670880),(1104,124259512238194),(1105,5906235424),(1106,3481959),(1107,517972787932479526),(1109,1058466873409683663),(1111,62129386946608),(1114,106115020251312),(1115,11142297321521979711530),(1117,284758549830683712087677796358),(1118,1139542662825025650),(1120,109412029908202684592807978),(1121,428),(1122,11142869348493576978446),(1123,2292058378761886241077369967296518),(1124,76473745650164370754699433),(1125,1121502422168338478),(1126,74962034874184199735730190),(1127,623994323982949520452337795132),(1129,1288079525569585166),(1130,11142315338119512449038),(1132,896344759624742151614636867626),(1133,13893165158),(1134,842271545871089778),(1135,9150566911256583331915),(1136,11437526296992653131814),(1137,139104932503705),(1139,96218878509089),(1141,43433863675926),(1142,35738154893344),(1143,1139544861848199306),(1145,136904768422041),(1146,106115288629401),(1147,119850727112726),(1148,3514721),(1149,9150666053128802877545),(1152,120410080493682),(1153,120407060603014),(1154,2535600813684069037527286506037300),(1155,6174736416),(1156,50184320121860138040179832348880232454),(1159,707150362641645626),(1160,3099395317540793450536),(1162,139103389261938),(1163,1139531116141191322),(1164,3481903),(1165,113252852039706),(1166,869290946692645017),(1167,416),(1168,10551902445167423258650),(1169,463901001343385614),(1171,32438948806682),(1172,1139531116342493384),(1173,3416445),(1174,136905573728409),(1175,124259646742642),(1176,2147696662),(1177,213310893555784),(1178,7707625170669437038695704552898632),(1179,1139547609621012594),(1180,124259378307186),(1182,1121516167875862643),(1183,11806208973589042167833),(1184,3394597262067920928800),(1185,842267148361449518),(1186,8855423559153001816096),(1187,1139547610090455154),(1189,569508639874179046496250413171),(1190,3416411),(1191,124259512262770),(1192,9298280537558256320614),(1193,1139547610493419634),(1194,6863013045421294633075),(1195,1053939631262097546),(1196,623997044287575771271648575603),(1197,1121520564580032626),(1198,4612203994514123972650),(1199,121510196109427),(1200,623997044287575753677314777203),(1201,8486340029205837258813),(1202,9298212941231439749181),(1203,13208413754460270542886),(1204,104579684157854059401461838),(1205,1035930179346415643),(1206,842269347921576050),(1207,63779392733266),(1208,120411019862130),(1209,3481969),(1210,134155586986098),(1211,842273197957398643),(1212,8634062630277010899082),(1214,8486484158686758821927),(1215,9298239943588489093232),(1216,842274297670066290),(1217,102816753819802),(1218,837770147750010995),(1219,102816619511922),(1220,15436898479),(1221,1918659564040838266886),(1222,32340684347767820887670790),(1223,11142315338119445266446),(1224,9150639008432972570679),(1228,1139547061005746291),(1229,13208332681418425950255),(1230,76473708756678420748140659),(1231,9335169510015111487603),(1232,8338874179505261527154),(1233,120410080764051),(1234,120407999996018),(1236,139102986346675),(1237,3481963),(1239,1103481976277581939),(1240,1058448729051603058),(1242,481918149437308975),(1243,120406859235442),(1244,138553096110173),(1245,186372858675272),(1246,9298086821201158496334),(1249,14020088508102268911676),(1250,139104932823154),(1251,4611951761045328355370),(1252,1035943376841785478),(1253,517972787932512298),(1254,26391433527334),(1255,3449191),(1260,463901001410535438),(1262,115462613680263),(1266,517946946456313882),(1268,37481165033591828967522336),(1269,9187577558973267247304),(1270,50031738748950),(1272,1914056233065988110),(1274,8486326530506415587462),(1275,842257801975742578),(1276,17833685210871661313736710),(1278,35737886392352),(1280,58830449360938),(1281,111230362982079015729111148),(1282,1892398),(1283,17531416866987303042629638),(1285,102816619380850),(1286,1974350),(1287,100616656593031),(1288,981904029939548275),(1289,1139547610694393970),(1290,9335174016363585175666),(1291,14020088509751939129436),(1292,102816485163122),(1293,14094508182),(1294,1925166),(1297,120410617782426),(1298,481918149437284378),(1300,563016481593032760),(1301,8670956105778502656114),(1302,7342801794834034060705374474338346),(1304,68725584314442),(1305,2066283061724913516558),(1306,11806479192865420607517),(1307,106114617417881),(1308,8634062628074497851506),(1309,13356005721448725102666),(1311,13872514559911175979064),(1312,292766964819165209),(1314,57495520284459820070003692962251505690),(1315,517973337956999210),(1316,70730646877534465519370282),(1319,1657386792527921231),(1320,13577839532692562870320),(1321,108203325485551235583762470),(1322,123315008812106704795304008),(1323,7261682063565781206096727329161263),(1324,4169342507561641214001),(1325,1135043460169924701),(1326,1288149352677900310),(1327,7261682063566002567025611843829807),(1328,990463861641951598581708652594),(1329,8855364999164310536224),(1330,4243233054552609906714),(1331,14497235079),(1333,1035946675645563080),(1336,16913219677),(1340,13208413754460270772294),(1343,14630215707),(1353,827043686533867342118183862342),(1354,1058466873409683661),(1358,102266997989527),(1359,891425031574052344718489616454),(1361,986403780672577675),(1367,224854087524358),(1368,96718234826095207838384153),(1376,1842040971433844776),(1379,4206335084793312657414),(1386,127007687098503),(1391,1139531664957112473),(1393,1666466560019808338),(1396,100617260425262),(1397,1666430276203339874),(1398,309517956997911143298609086504),(1400,1139547609688015048),(1402,128650578813027),(1406,4206235996809310306322),(1408,2878016373705731555334),(1410,1080983771161509969),(1411,37480832969660159670714408),(1421,109412398870107956041179215),(1423,1378133375638200343),(1426,14496743495),(1427,1630361895557636173),(1428,36271648864101102147436584),(1432,114852565094406983399596124),(1437,120409074057373),(1443,10268893322),(1444,562985691509030944),(1450,1666466566462398514),(1452,120960977158219),(1457,121510733349021),(1465,16711885004),(1469,139103993299117),(1470,1121523865061171353),(1475,75264192600716640591093934),(1476,139104932823221),(1478,17531343052985563827470346),(1485,309520375144662246738926862376),(1486,8043645175990665609248),(1487,842273747645841542),(1488,842273747646120104),(1492,136903292166328),(1503,9335174029561080512725),(1506,139103993290957),(1507,9335169523761758757043),(1511,1842034374364004401),(1522,7563543412173241925638),(1525,2877899250978160459782),(1543,12953518129),(1546,131953543487662),(1552,11806479223652350337056),(1553,114859759342597481028821024),(1554,1747432393037717551),(1556,222657211752454),(1558,1819489987075645487),(1559,120409073991837),(1564,12550750355),(1582,31131758528153741401669642),(1584,1139544860774793372),(1586,164380478373928),(1589,11437499272096421175334),(1593,10067058759),(1596,13651396827605965365330),(1601,17833574512392270791196678),(1607,13651113095330943262770),(1611,13824811023),(1614,9298140903427403153440),(1615,1572897),(1618,927843788289327131),(1619,1080966175620202523),(1622,1504264403250921486),(1624,238046415110158),(1625,562985691509047338),(1626,927847080649941007),(1628,17531121683048928624328710),(1640,102815948431406),(1657,1139544862251368620),(1661,9187577558973266985127),(1663,1585329197416046624),(1670,139104932954293),(1682,134704335896755),(1686,1049465171511754958),(1688,106115221545133),(1694,136902150955161),(1695,1080977172481056822),(1703,13208386729564038815782),(1704,1974318),(1710,9298276032309361516649),(1730,9150404784419448447030),(1731,136902151102633),(1736,990912328102273181),(1737,1058466323049701515),(1744,121510129402006),(1751,120410617364555),(1754,101167352037511),(1756,11437499272096421175318),(1759,8486430115490425069607),(1760,126447528566823),(1761,126456051392551),(1765,11142887295272121319438),(1772,1630433370859986986),(1774,9150620988537844391975),(1781,6125438744705404038538038238920710),(1785,1819518574713471015),(1795,224308761436232),(1796,6863017558368784269427),(1800,12080971821),(1802,1824007880555323415),(1811,213858971246598),(1815,213858702778378),(1821,2877899264722257174534),(1824,13872496542763753201720),(1826,891425031574052344718489354278),(1827,11437526291494759424041),(1828,2029376059480614297610),(1829,767614100285683728870908674075),(1830,2176950012070290743302),(1832,61479310120983581885907971940762877992),(1833,8195009592078595304595239553302568),(1835,222654258888719),(1837,950361788171845811),(1852,1010267275345448851108805279782),(1853,7261399777570449922909246547361830),(1855,4612194960923368480800),(1856,10551947481162623344672),(1863,138553095553056),(1864,129205167022126),(1865,1080983767806246939),(1872,1585399016404410400),(1877,16107814993),(1879,106114953125934),(1883,1288072927291637782),(1884,508942496047685664),(1889,27505460707176517778759686),(1894,25390246441301327309316143),(1903,4612095881731566329888),(1919,198465539989514),(1923,4464621008333423632416),(1932,139104060399773),(1934,1139547607271710834),(1935,1135035763588415581),(1936,1139547610493157490),(1941,1558304301049856011),(1942,108203104088588605979025455),(1944,1288061931168702478),(1947,136904768495769),(1950,8486430115488344629263),(1954,1277985),(1956,1139544862251368629),(1960,8855491099955487432747),(1978,12886147105),(1983,10552519438315299397664),(1985,1117012566838542363),(1989,1135043456009175133),(1990,1135020366264770638),(1991,1135039057962598493),(1995,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c02f8e111c99 0xf5c16382c1090a 0xd4c16f87d3057e 0x1bcc0de884b0656) (w 0x230c33c82d70cfa 0x37c40a88051066 0x212a06fc0e900bf 0x227c06484a9138a)) (q (w 0x37c58288451086 0x4c4007805f01a6 0x3e06780590c1a 0x6ec70486210c89) (w 0x10bc284895508ba 0x14b42608eab05ce 0x3c2cd87b100ee 0x1fba02fc0590b1a))) (q (q (w 0x12a42648ca700c6 0x33e2408b8680c7 0x33c26082e915e1 0x13d40c9805f0566) (w 0x164007859b0b26 0x34e03b86e080bf 0x1c7c233869d0b71 0x10441e383fd08de)) (q (w 0xcac04986b881bf 0x16427b89511ea2 0x164c2cd87b100ee 0x17e3da858d00be) (w 0x1ec402f841101a5 0x66a02fc5170b36 0x82c18c836b08de 0x8d416d871f0e92)))) (q (q (q (w 0x1ec403b87c10822 0x164c02f84f50b36 0x2bc202fc58d00b2 0x13d40c984c10c86) (w 0x34c29680ce81a7 0x2812067c4f50b36 0x164c067883f1cfe 0x1642c6805f1072)) (q (w 0x1f0202fc7b5001e 0x166c3d8807701de 0x1d344a040cf8b1a 0x8d44e284a90992) (w 0x6fc2cd846f0f62 0x34c064883e81a7 0x33c41b858d1072 0x18343da805f0b26))) (q (q (w 0x2e202fc00f00b2 0x11f453540cf9076 0x3406740d3884e 0x2b4118822d1296) (w 0x1614379810301fe 0x1dc33e869b11d6 0xa7415885910f62 0x33e007805f0f6a)) (q (w 0x1cc13c88870ce1 0x6dc0cf814d1262 0x11dc40c87a3164e 0x2c3e680410b2e) (w 0x227c1588985017e 0x19e413288a308de 0x1d8c3d287811186 0x16422b81ad0f62))))) (q (q (q (q (w 0x2f3c59480f88083 0x165c49f8477109a 0x8dc3d880bf0faa 0x33fc237843f0472) (w 0x213c231839b089e 0x1cfc37982b10c1a 0x3a82074c67d0ee6 0x3e633e873f0952)) (q (w 0x106c2ef8af512dd 0x2c2cb838f0c8a 0x10407482b101f2 0x2614007805f019e) (w 0x2c9445340f980b2 0x33fc483885708de 0x2442088c67d0e7e 0x171c1b681af0516))) (q (q (w 0x2d2416f84b505ea 0x218c27488a701e2 0x1e0433e86f310ae 0x78429a412f8f4a) (w 0x5e4088812f0822 0x27244aa85970836 0xac41ed87a9015a 0x4464c288c30e3a)) (q (w 0xcac31e8e2702c9 0x1cfc3798cff10c6 0x1b12097c67d0f2e 0x5940d5823b1c4e) (w 0xcac5a482df05ea 0x1bcc42b886309d2 0x2f3c70341318cfa 0x217449f84771692)))) (q (q (q (w 0x3f40db41398fae 0xd5459387df04ea 0x11bc05f813909d2 0x1bcc09884110a6a) (w 0x1b42cb812f0cfa 0x83c07c811100e6 0x3a40d687630562 0x3c02f80cf0082)) (q (w 0x2c441d40bf80b2 0x8d4118822d0fb2 0x1dc34d88eb0b0a 0x1bcc05f87b1074e) (w 0x33c02080590cfa 0x1063dc800f00be 0x150a058c9890441 0x2fe254846f12e2))) (q (q (w 0x13c44508a9d1751 0x135c5b180c701c2 0x31425189b71446 0x33e21680b10da2) (w 0x14d467f8095017d 0x3cc0b24095885a 0x206c431832b019e 0x10b406280b1012a)) (q (w 0x3c020859100be 0x2c602c867d0e7e 0x10b42fb893708d1 0x18fc1b5888e817f) (w 0x288c1d480ad16e6 0x33e21684a7136e 0xc4418a832b0405 0x162c27885dd049a)))))) (q (q (q (q (q (w 0x1b8c4a2842d017e 0x33c079814b0d2a 0x1ec43da8077085a 0x10402f80590162) (w 0x24dc22a4041801e 0x1ee202fc42d0bee 0x61c14f40418082 0x372a058c4e903fa)) (q (w 0x1a9c36180771b86 0x16443d8858b141a 0x2fe020858d0f6a 0x2152067c4b310b9) (w 0x1b5c43c40e19966 0x52a074c67d0ee6 0x19e416b8445155e 0x2d641ff40f99186))) (q (q (w 0x3cc08180ff00c6 0x132c34d8077046a 0x18e27b859b0f62 0x40c03883270d81) (w 0x59c53280ef1d72 0x20dc502867d0de6 0x1ecc2c980631072 0x3c05f80410f6a)) (q (w 0x27ac20d8ae280c7 0x3dc0a940fd94d6 0xe14385873908f6 0x20643d18b2701fa) (w 0x33fc3d8843f0b2e 0x206c22b82d708de 0x1234306881314c6 0x19e433e873f0c62)))) (q (q (q (w 0x1ecc3d287811186 0x2fc03181ad0ec6 0x44602c800f0082 0x389c0b087a718d5) (w 0x19d4265869b046a 0xb5c35386c30f4a 0x472097c8c30cf2 0x33fc22280f9087e)) (q (w 0x6a433e873f0a6a 0x3e6461867905ae 0x213c42b80b10805 0x4bc3d8859701f2) (w 0x273c318848d0c1a 0x6b43b187a50f02 0x133c3e840b180b2 0x232415f82fd11da))) (q (q (w 0x2dec5e28b8902ee 0x4760d487e70992 0x47441b84e904e1 0x2c441a87e70992) (w 0x1ecc08881a904b6 0x3c3d28781017e 0x18e02c80630082 0xb72058c0410f65)) (q (w 0xc3c16382c103e6 0xcac16f8cb313ca 0x19f437988630d7a 0x19e416b86a70cf6) (w 0x33a088c25b1186 0x1bcc22780f906aa 0x14d423784110cfa 0x12343da85930222))))) (q (q (q (q (w 0x3c05f80630162 0x29641aa411d80b2 0x12d43e882c1090a 0x131c0418b4905be) (w 0x204c41f883902b2 0x2c433e86f3023a 0x2c602c8063017e 0x47621f843108f5)) (q (w 0x4741c280d312b1 0x1024237816719fe 0x18344108a631036 0x1ecc33e873f0de6) (w 0x1bcc1aa84c681a7 0x14d423780f90cfa 0x123406981110822 0x59c14840d38f66))) (q (q (w 0x20e426380831692 0x34c41a8813107e 0x19f43b986f30f66 0x2fc03180b10107) (w 0x18e020800f00b2 0x62a058c1a70d5d 0x2fe33386ad192e 0x34e27283031609)) (q (w 0x14207cc1630041 0x230c39a84670836 0x11040d94051815a 0x144088c46f090a) (w 0x27143da88f70166 0x2812028c01f0176 0x27b4419811d91d6 0x4bc08e8812825f)))) (q (q (q (w 0x166c7bf87b0825f 0x1892098c8c30cf2 0x166c2b287b10fe2 0x3440e3883f0c8e) (w 0x4c44198201106e 0x2d42c980bb09ee 0x4c6097891f0ec6 0x4c440a85db1025)) (q (w 0x1d9c028801f025e 0x1f7c08381c680a3 0x177c31582fb0366 0x444233841b0b96) (w 0x2b43d28781003e 0x19e47408a04825f 0x1d9423541319186 0x6cc58284850b36))) (q (q (w 0x230c38e801f0262 0x2cc0978419015a 0x3e43f3412f84b6 0x55c17d848511e6) (w 0x2cc09788330fa2 0x1ed402888f7015a 0x3fc009814e81f3 0xe441568f830402)) (q (w 0x230c33c87a91262 0x4be12d87a50cea 0xb147298a6503e1 0x55c0e3834102da) (w 0x1ba43568131107a 0x11471786670cde 0x34433689e503ea 0x19d427b8343020e))))))) (q (q (q (q (q (q (w 0x2d412d87a50f02 0x13dc09787bb016e 0x1df2028c0f900a2 0x176c1448663095a) (w 0x219412282d70322 0x14440f88151026 0x230c39f867901f2 0x1463b3801f0cfa)) (q (w 0x14d467f843f097d 0x5ec0fc823d04b2 0xef44da898f11aa 0x1c5439d86c507fe) (w 0x3cc45578e270206 0x281403b869b07b6 0x1a9c39f86790d86 0xd0c12d867d1186))) (q (q (w 0x2dc05a848d09ee 0x119a07cc0510f6a 0x53c3e2412f8da6 0x24c4475807301fe) (w 0x3e43da84f70f52 0x17240e884ea80e7 0x20fc071889d138e 0x4c63d2878104b6)) (q (w 0x29940e58e571ca5 0x230c33c866d0296 0x1e9433a8e470f02 0x29c303413984b6) (w 0x6640b184c90c8a 0x4c409c80f3194a 0x2cc3e8859b0f62 0x14427b80b5016e)))) (q (q (q (w 0x29e0398813107a 0x3fc1668013017d 0x24c437f82ad0086 0x1e9433a80a70f52) (w 0x1cc41e881304b6 0x3cc3a8407389ee 0x2b40398051136e 0x12a43238f8c814f)) (q (w 0x1f444818907007a 0x11b42378381014e 0x2cc21689b70ef6 0xf60288073015a) (w 0x130c3ed40a7823a 0x1ac402a8a2308de 0x24c40798ca5085a 0x144039803d014e))) (q (q (w 0x24b45aa8466807b 0xab2039c2fb090a 0x96c6dc80ff0162 0x23ac03687b5014f) (w 0xb5c07c87a91262 0x19d4461867909ee 0x1cc3e840b18f4a 0x204c12d80ad0166)) (q (w 0x4c64b80a680e7 0x1ea449882ad0086 0x2c4409825b00e6 0x13dc3d286750f02) (w 0x37c3ec40b1807a 0x11b4242836b0b1a 0x2b4059842d0ef6 0x1442cd87b100ee))))) (q (q (q (q (w 0x1dc3d480b1007a 0x1dea05fc59b0f62 0x2b405987d1090a 0x166c3d880bf0a1e) (w 0x1d9c028803d0162 0x11fc097403d8b32 0x90411f853c80a3 0x5da058c15106ba)) (q (w 0x7401e40bf91ce 0xbe417980be807b 0x370472540bf85f6 0x74c3b3825b14ca) (w 0x1a9c36187a50cea 0x1bba06fc7bf007a 0x376425240f98cde 0x231a08ec4c91e32))) (q (q (w 0x7c13e412f8466 0x1ec406f803d09e2 0x17f412c81e48263 0x74c09789cc8273) (w 0x218c0e38844828b 0xa940358145029f 0x24c414a814b016e 0x4e646186790272)) (q (w 0x248c7258071025d 0x40c2fe87dd0306 0x1e9433a81d3112a 0x27e20a2c6a70d86) (w 0x49c04c85f3035e 0x1e1c20d81f90682 0x251c2ee89cd0dde 0xa94150806b1cae)))) (q (q (q (w 0x2d405b824d049e 0x24c414a8a250296 0x1cd409c8631028a 0x19f4461878d0cf2) (w 0xf427883430ece 0x1ec406f87bf03a6 0x262a04cc01d0262 0xb0c044828f0a3a)) (q (w 0x273c18885cd0b92 0x1a9c33d87a50f02 0x8447940df815a 0xc2442982fb090a) (w 0x25ac3ea856702c6 0x19f43cb803d10aa 0x108a098c7a50f02 0x4e62e685c9087a))) (q (q (w 0x2abc395813109d2 0x1e0405680b70166 0x96c07f81070f4a 0x15ac0e78a468263) (w 0x29c27485c91be6 0x36e415680130cde 0x19d410781310f52 0x3fc08187a50f02)) (q (w 0x137c001401384b6 0x177c21e84230e4e 0x18cc27485cd0b92 0x19d412d8013109e) (w 0xf43d28781139e 0x9f407f8103020e 0x2643df84f1003e 0x26ea009c03d0ece)))))) (q (q (q (q (q (w 0x10f44e184230972 0x25741e785cd0616 0x1e043cb825b09d2 0x1fc08380ff0f4a) (w 0x29e33e87730ace 0x33fc18586030a9d 0x1c547038033113e 0x1d8c33e87970e7e)) (q (w 0x2262019c567123e 0x1fc0198aaf016e 0x22542fe81e50ace 0x1efc08381030026) (w 0x230c33c867d0ee6 0x3cda009c03d0ece 0x4ea019c85304d2 0x247401985e10a46))) (q (q (w 0x1f5419781630cd6 0x13a442788550252 0x198c00187270272 0x96c33681f503ae) (w 0x7c246827d13ca 0x1e943c0867d0f1a 0x21040e388548253 0x148452d89068263)) (q (w 0x37c335846f0222 0x75c2e48e2f051e 0x96c33684e903ea 0x1e943c089cf13ca) (w 0x37e49880b3016e 0x1a0c7038cff00f1 0x153a03cc6690ce2 0x1fc03c8047008a)))) (q (q (q (w 0x19f43b9873f0ace 0x19e40a5891f0ec6 0x845be413b9186 0x2b400f811105f6) (w 0x2bf406189328043 0x21a44f4847508e2 0x55c3fa81630042 0x4ec42587df0eda)) (q (w 0x83c3df801f01be 0x2dc05a88c30e6a 0x4c40a789310166 0x2d405b80b30252) (w 0x13c40098931015a 0xf43b380990f7e 0x8601e87bc8027 0x33fc1f085a30f31))) (q (q (w 0xea4254854b113e 0x1e8425384a3070a 0x17342e4841b087a 0x19f439f825b09d2) (w 0x1d8c3d28781139e 0x3cc00f827d123e 0x14344a383008187 0x5d40b88d31024a)) (q (w 0xfa42c485df1a4a 0xc3420d8645094a 0x4740be84c91e32 0x7c01080c3194e) (w 0xf448f876309e2 0x8608387bb01e6 0xce4298d870065 0x148c63581a50b59))))) (q (q (q (q (w 0x1fac196866b059a 0x213c3ea8033146e 0x1c9c09c84e90a8a 0x7d40eb86630006) (w 0x9f44f2825b0cda 0x19f43b9801f091a 0x19ec3d287810cea 0x28dc3f540338d4e)) (q (w 0x30e42087d502ae 0x17d41a083d90271 0xa3c37487830e4e 0x75c2e48e2f0006) (w 0x96c33684e903ea 0x230c3d2878113ca 0x44649880b7016a 0x11c4065867114a9))) (q (q (w 0x33fc03688650a32 0x1cfc41988490a6a 0x1f42065c67d0ee6 0x32c112841d072a) (w 0x230c39a8679041e 0x21140c488388197 0x27144d0841b0196 0x22f42ce80bb0d1e)) (q (w 0x2cc01980c30222 0x52c05680b5016e 0x4c31880211262 0xd0c3b388c30cf2) (w 0x1efc01e84f1003e 0x2fc05840138132 0x4e00e80128043 0x11435a40338b2e)))) (q (q (q (w 0x444f2866d016a 0x1f64242846a8133 0xef41d18cad06d6 0x1cc1ed8aaf0e2a) (w 0x2b40a380b70166 0x1e943c088c30e3a 0x23ac08740b18206 0x20f40a0805a817f)) (q (w 0x6ac4c582c50516 0x248c4ec8c6b0396 0x1cac09c84eb0306 0x51c55780b10e9e) (w 0x1e042a0810301fe 0x165405f80b7091a 0x1e9433a825b0026 0x7c01e80330f62))) (q (q (w 0x1ec400985951236 0x1654039405b8066 0xeec52240738026 0x218442481e902ae) (w 0x2c47238c828163 0x1ba4389828700e6 0x84c331866918d6 0x2dc03581cb042e)) (q (w 0x52c4f2866d016a 0x16c53f869b1262 0x4c2a0834304b6 0x1cd433c867d0f62) (w 0x1e943c086751186 0x4bc45b405b8066 0x20d441c8073861a 0x23ac0388595017e)))))))) (q (q (q (q (q (q (q (w 0x3cc08184250f52 0x1a9c36187a50cea 0x2a5423f87d08163 0x11bc48384a91156) (w 0x2b4059877b085a 0x2c6058869b1262 0x13f47c185171e6d 0xa9c72684ef058a)) (q (w 0xc340e582330e9e 0x6cc49189d9155e 0x273c33a8147016e 0xf44be88950f4a) (w 0x1ca05fc107003e 0x2fc3d482ad00e2 0x40c44a85fd12fa 0x1e9433a801f020e))) (q (q (w 0x1ce01e86a70d86 0x20f205fc2d31065 0x36fc05f84fd0a32 0x1e944e788351072) (w 0x1ac56385950d36 0x24c40a580b5016e 0x7c02d80b100e6 0x19e43d880130a82)) (q (w 0x4e01e80331186 0x1d9a019c47508c9 0x1644009c01d0026 0x227408e885480b7) (w 0x392c4be818312d6 0x299412d80f3020e 0x1e9433a81d3003e 0x247c3b186a70d86)))) (q (q (q (w 0x248c4204073807a 0x30e0798147084a 0x41c061827d14b9 0x19e40e984f1003e) (w 0x1ec4039803d1186 0xf434d8a0c807b 0xa0c131403d8f62 0x28944988679010e)) (q (w 0x1eca039c8c3052a 0x7c3df805b007a 0x4e009858b0026 0x4a01ec0990295) (w 0x2c02009c7b5003a 0x22ea02dc0b7016a 0x19d43d482ad00e2 0x1c424f40998f4a))) (q (q (w 0x1f8a021c0430306 0x276402481f30cde 0x2d405b81471246 0x52c0258cac8093) (w 0x354033404b80da 0x19e1b4837508fe 0x1b6c0a480430299 0x95c4cd40438d3a)) (q (w 0x1cb4248831480db 0x30e353867b04aa 0x323a065c42f0e41 0x35641a883d137a) (w 0xdca036c06d0c49 0x882087c5f10e06 0x280208ec9471cb6 0x1e042e6841b1b5e))))) (q (q (q (q (w 0x83c0f641258f4a 0x4be0f387b08253 0x1ec20a0c20f0b3d 0x83c0ce41458446) (w 0x53e10789f4829b 0x30520a9c1df0f61 0xf8c3d84159841e 0x5b6107879a82cb)) (q (w 0x1ec20b8c20f12ad 0x25b43d841878646 0x8601087b08313 0x259a02cc01300b1) (w 0x4c3db418b86d6 0x18ac5aa8d2c8327 0x17c05d41998c5e 0x114089419b938a))) (q (q (w 0x44e40b89d9116e 0x137415f8f1d18c1 0xafc0cc419d8bee 0x60c29a82a708de) (w 0x209c415882304b6 0x1a9c36d80131022 0x16b20cfc7a50f02 0x39c28b88af03fe)) (q (w 0x8d433e87730c62 0x3ae40b384dd050e 0x67c33e86f31562 0x1f64242819881cf) (w 0xcf463582bf0592 0x67c073881b02c2 0x1e0435386db053a 0x15042ca819b0f4a)))) (q (q (q (w 0x772073c059143a 0x11400881f510b2 0x22dc63582a70556 0x39420b0c18313b2) (w 0xc9c635832502f6 0xd2c0b0881704b6 0x4c64f4161846a 0x44a073c0e70333)) (q (w 0x8d475c81670582 0x4c408881b056e 0x1a9c361867d0de6 0x143428b862c8227) (w 0x119c1b5841b09fe 0x1b6c15680ad08d6 0x66e3d289cf0d4e 0x2dc3358e270079))) (q (q (w 0x27f40cb81f9064a 0xf6353869d0aaa 0x1b020cbc4b30f8d 0x66a0cfc06b00e2) (w 0x1f7c0c1819b890a 0x39fc55882bf10aa 0x96c33e86f309ba 0x218c1958364834b)) (q (w 0x39c00987b7034a 0x1ed2089c5410226 0x64c0738541032e 0x7402c8113003a) (w 0x39e07387c68227 0x65e73f8edf1089 0x1ed40c980b101ce 0x2c6089829d143a)))))) (q (q (q (q (q (w 0x39e41886771739 0x71a058c01d0161 0x1ca2089c8250e96 0x1e5c37984af0242) (w 0x162c05841218cfa 0x20c425780a08163 0x28600988250e96 0x1b6c33d888b0e45)) (q (w 0x2c20d3c32b0dfa 0x8d42d640b18b26 0x4c03188108353 0x2a4a0d5c0130bae) (w 0x6de38a870b0712 0x1a9c34e804b0485 0x32a0ddc8c30e3a 0x8a408840cb890a))) (q (q (w 0x4c41388290496 0x18c088c6310162 0x33fa0e5c1ab0026 0x20a42b381bb02aa) (w 0x209c418882b1046 0x55633e87730e7e 0x55402c829d0105 0x4c05881ab0396)) (q (w 0x41c27c40838cb2 0x1dc201ec03d1086 0x23b44f58107090a 0x172412985df0662) (w 0x1e0412d860d09d2 0x1bcc0b386310f4a 0x2dc71d41078cfa 0x21f4469866d016a)))) (q (q (q (w 0x4c0838841112a 0x59c01e86a70d3a 0xf6058867d0de6 0x17f40fe834513c9) (w 0x1d8c42788570806 0xf2083c0b1123e 0x44408383f3127a 0x20c02c860d0c62)) (q (w 0x37c414403d8f6a 0x4c413882b0e96 0x792083c0b1053a 0x2c414e80df014e) (w 0x29c44a8130814f 0xa7408380cf02fe 0xf43da80830162 0x4c0078110807b))) (q (q (w 0x3c05040a78356 0x20c01e81ab014e 0x2132007c01d0026 0x215c42d88370916) (w 0xf633e87730e7e 0x213a041c2c70d8d 0x221441440a1878a 0x20c44158823104a)) (q (w 0x97453040a7904e 0x7d400a898d0d46 0xb9416081c30d0a 0xadc0c185190a3a) (w 0x295c40c88111036 0xa7400988170f46 0x1a9c361867d0de6 0x2c43d28781139e))))) (q (q (q (q (w 0x169431240cf801e 0x20a41258a5f0fba 0x37e14e88271056 0x1f5c0c182bf0335) (w 0x1bcc42b884d02c2 0x1e0412d86db0cfa 0x1d8c00780cf01be 0x1b0c3d289cf123e)) (q (w 0x183400980b10d4e 0x215c7838ab110b6 0x33c06f867d0de6 0x273c48f8763001e) (w 0x2c435386c30f4a 0xd1463541078026 0x96c4da81830fba 0x42c78c897c8223))) (q (q (w 0x4240b781810aca 0x8d426e81670d0a 0x44442782d912c6 0x29944da8325064e) (w 0x96c06f810703a6 0x1bcc14e8013019e 0x1b6c361867d0ee6 0x1d8c3d289cf0d4e)) (q (w 0x18c400780b1123e 0x4c06f8810819f 0x1e944e786a70d86 0x3c058891f0ec6) (w 0x33e00e80ce81bf 0x101c03484051025 0x70c1b583a907ee 0x60c4cd8a3b0e8a)))) (q (q (q (w 0x1e8c40c881b1042 0x1b0c33e8773102e 0x1d8c3d289cf0d4e 0x37c00780b1123e) (w 0x69408a4107819e 0x1bcc14e801310ae 0x37c00780b10cfa 0x382085c107019e)) (q (w 0x38612d81d30222 0x41c070801d0215 0x1b6c00780df019e 0x18a007c6a70d86) (w 0x3c0c985990026 0xcec084400f8332 0x13042a840638ace 0x215c11a8742819f))) (q (q (w 0xa742da811c81bf 0x37aa083c00f0162 0x121406e4109816a 0x41c50284f081bb) (w 0x1d1a085c0590162 0x247c3b186250aca 0x41c273810b0f7e 0x1ed400780b100b2)) (q (w 0x3243df41078f8e 0x3c02c87c10c1a 0x2c43da8193020e 0x39fc42e400f8332) (w 0x370c63540c990ae 0x41e35386db053a 0x42e0e6822d116d 0x1b208acd51001d))))))) (q (q (q (q (q (q (w 0x209c12581d30306 0x247c3b189cf1052 0x41c08a406d8f4a 0x66c3eb41078f6a) (w 0x1b6c36181830222 0x262a088c25b0d4e 0x40c72583270302 0x74c14a89b501fe)) (q (w 0x1b6c3618111109a 0x442081c25b0d4e 0x40a088c2c9057e 0xafc16082c9058e) (w 0x2c4009806d020e 0x45402c87b50c62 0x1d1c2d98f2080db 0x1b44a3811d0526))) (q (q (w 0x3c058829d09e2 0x42c14f406d80b2 0x3c2c6806c8207 0x27f419b878480db) (w 0x273c33e86f3069a 0xb1c73d41078f4a 0x42c08382c1023b 0x1e8c40b88210306)) (q (w 0x168400988191022 0x273c35386c3001e 0x556058806d0f4a 0x21744268111034d) (w 0x4540aa87b701c2 0x1b0c36d80590c1a 0x2c403680130d4e 0x8c42b040e1803a)))) (q (q (q (w 0x27f415382ab066e 0x1b6c33e86f3069a 0xa7413e41118d4e 0x38605880e109e2) (w 0x248c0858231033d 0x21741018855116e 0x2c403686a70d86 0x1b60c981150f6a)) (q (w 0x263c1eb80711c99 0x1fe409081831086 0x16435386c301c2 0x2d24118822d0656) (w 0x1b416f82c1022a 0x1ed4058867d0de6 0x1e2a036c1990326 0x163400740b19582))) (q (q (w 0x1b63d9800f80da 0x38600981131061 0x185a02ec05d0af1 0x1fc2004113809e) (w 0x12bc39e8729022b 0x205c41088150ace 0x1e5c3b988191036 0x4c2df41218cfa)) (q (w 0x281c3c385f482ab 0x586038806b1cae 0x3ae4077877f050e 0xadc0058081035a) (w 0x183400780130f46 0x8c3e086590b2a 0x5fe027806d00b2 0x2c0e9808105a1))))) (q (q (q (q (w 0xc9c035828d0f7e 0x13742c286c3064a 0x3c00986a71d72 0x13c01187c1046a) (w 0x1642ca806d0cb2 0x5fe0c9863102fe 0x6c44ae808102b5 0x1e8c410800b01de)) (q (w 0x1e944e78819102e 0x196426e8eb9050e 0x80c62e89cc82b7 0x39fc146808100d6) (w 0x56c0058585064e 0x3ae426e86c3050e 0x8d400780130d4e 0x16540c9817f0cb2))) (q (q (w 0x1b402c80230f82 0x1c407c4081809e 0xedc2b5825f0682 0xa54061815701a2) (w 0x20945008a47144a 0x20a40aa824b0e96 0x4c408882b104e 0x30e04086590b2a)) (q (w 0xa2421080870b99 0x3bc3bf828702c2 0xadc40a81ad1d72 0x3c009881b0f46) (w 0x19642ca80590c1a 0x22bc1c3837081a3 0x31740b7851d09fe 0x199c38787a5139e)))) (q (q (q (w 0x3e603580711cae 0x24c405783a70fad 0x16412f80ff052a 0x3e414640af8cb2) (w 0x13742c28287064e 0x3c00982351d72 0x1a9c361865907e6 0xb3c129831281f3)) (q (w 0x215c05085fd03fa 0x2bc07c884f1ea2 0x1a9c37187630d86 0x1643068013035a) (w 0x34432c859500da 0x18c4057c0810186 0x1fc2098b9a8187 0x6c425781cd0ca6))) (q (q (w 0x159c3a28eb9050e 0x1e8c15b881512ba 0x65c40c881b102e 0x1e940578773139e) (w 0x19642ca80130cfa 0x206061808101c2 0x13c402c80230225 0x20a43a58072815f)) (q (w 0x196400780131022 0xafc224819c8187 0x48426e85f70442 0x16430686591036) (w 0x24e45df40d189e2 0x3d442fe892681c3 0x251c12680e1033a 0x196406180d109e2)))))) (q (q (q (q (q (w 0x32202cc059015e 0x65c02c81e500e6 0x3c05780c301a2 0x1b42ca80810cb2) (w 0x1661438062801f 0x163c0cc8599001d 0x1b40208192801f 0x3a2007c00f0026)) (q (w 0x4e208823509a6 0x20fa007c199001d 0x3a020c7e707da 0x5141ab4063860a) (w 0x1b60078cd10b82 0x30e4039c9af19e5 0x3c03680a30636 0x13244d4899c8103))) (q (q (w 0x2c1a057c00f1676 0xce450083dd066a 0x2842908a471126 0x213c43087ef10ae) (w 0x229433e86f31016 0x4cc32540c38c9a 0x13240be89170de2 0x32600781171676)) (q (w 0x33fc1fb85eb096d 0x494126831c81a3 0x33fa070c00f09d2 0x224c43280e99122) (w 0x214c3f58835112e 0x1cfc37980e1100e 0x11fc01b40e18cfa 0x12a42628169168e)))) (q (q (q (w 0xea420d86471252 0x291c50085c70aca 0x7243d2878109d2 0x12c11b8e48806f) (w 0x20d444b81671262 0x9fc01b880710a6 0x267400585df0122 0x3cc08c85c119e6)) (q (w 0x1a7433e86f301c2 0x30c326871b0d4e 0x3c31881c9015e 0xde318803d0f6e) (w 0x13240be855d178d 0x3c08b88471676 0x2be07488968123 0x28740408659006d))) (q (q (w 0xde007812f19a2 0xdc01d80c90121 0x25da01bca1d0102 0x24600785650b9e) (w 0x293c11c84d110cd 0xc1c04885ab055e 0x26ac33e87730a32 0x224a048c4e90c9a)) (q (w 0x201c3f58835015e 0x1bcc3e280330122 0x3c617867d0e7e 0xce423881e28123) (w 0x224c290886506fe 0x21843f7852f0142 0x2444058839109e 0x229433e873f0de6))))) (q (q (q (q (w 0x18c401e87b70c9a 0x19640078c2f0076 0xde50e8081006e 0x153c25483a91b21) (w 0x214c42a8567019a 0x934319812509d2 0x19344d581171676 0x24600787a50f02)) (q (w 0x2be429895d10d1 0x217447d8991147d 0x19f43c6880910b6 0x29e4068880e8187) (w 0x13a44ae88d91402 0x1a9c34e867d0e7e 0xcc32689ab114a 0x215434888348193))) (q (q (w 0x17aa064c0c901a3 0x1b7c31b8a0107ea 0x202c41c88630142 0x1a7433e873f0192) (w 0x2bc43040c98d4e 0x2bc7a280c8815f 0x7243df80910f5e 0x30bc00740918cb2)) (q (w 0x2141778cb881c3 0x35c034814b0f52 0x5e400d822b03e6 0x14645298a790cb6) (w 0x1a7433e877309d2 0x18c32688a50d4e 0x2bb200dc0c901a2 0x1484128829b08e2)))) (q (q (q (w 0x25fc2048865044e 0x213c43180a10c66 0x1cfc00d880b1072 0x1934452867d0f2e) (w 0x33fa00dc7a50f02 0x6c41e88611f16 0x196407087af1e8a 0x24433e873f0f7e)) (q (w 0x203a00dca1d006e 0xde20f88cf1126 0x9343de84e90249 0x24600781171676) (w 0x1efa068c57d1195 0x1faa048c1c90122 0x3a64ae88350d22 0x18da07cc1c90f8e))) (q (q (w 0x3e443187ef1d56 0x1efc66880d10122 0x196400d8a1d0042 0x28c0684091801e) (w 0x38bc3c140d1801e 0x3cc20d8931050a 0x28041d484a50942 0x12c27484a9087e)) (q (w 0x20fc42a853519fe 0x1a7433e873f101e 0x1e04326871b0d4e 0x3a607480f98f4a) (w 0x1e207fc31f001d 0x443f08113816a 0x1a4408988028243 0x1faa089c0110242))))))))) (q (q (q (q (q (q (q (q (w 0x44c03f84150c6e 0x1cfc07480450ace 0x1f1c3e0867d0ee6 0x3fc079814b1262) (w 0x196404880e101a2 0x1a9c34e87bf0042 0x24600d860d143a 0x3a068c267001d)) (q (w 0x3a44007411384da 0x4ce46e800e8243 0x3a08dc11b001d 0x45c00741198232) (w 0x55618b800e822f 0x3a0abc31b001d 0xc74007415b8642 0x5fe03181dc82fb))) (q (q (w 0x7620c0c06304c1 0x9cc007419380c6 0x666668800e832f 0x243a097c12f001d) (w 0x30e4007419b80c6 0x67e551800e833b 0x32e20d2c95b001d 0x18c58f41a780c6)) (q (w 0x6ee4c1800e8357 0x3a0e1cba1001d 0x18c5c641cb9b26 0x7464c3800e839f) (w 0x3a0e9c9b1001d 0x18c19f415382a6 0x436031810c83af 0x3a09ac135001d)))) (q (q (q (w 0x364400741d993ee 0x5960b2800e83b7 0x3a0eec977001d 0x1bec007416d82da) (w 0xb6016800e83bf 0x3a0c3c187001d 0xbc00740db81b6 0x786505800e805f)) (q (w 0x3a051c0a3001d 0x9dc00741e384de 0x79e50c800e83cb 0x281a0f4ca2b001d) (w 0x220400741eb80c6 0x7c64c0800e83db 0x3a0fbc943001d 0x624007406180c2))) (q (q (w 0x7e65cf800e8313 0x3a014c029001d 0x211c00741fd9346 0x1ee03d800e83ff) (w 0x3a100c06306c5 0x18c024400f8152 0x2a603185768093 0x442021c0630085)) (q (w 0x18c0b0411180c6 0x58650e87be80c7 0x2b4262895f1b41 0x5f407989310c8e) (w 0xea468681fd04f6 0x13a45238a010aca 0x6c0b087bd0392 0xea425481da83fb))))) (q (q (q (q (w 0x159c524854f19fe 0x19f439f80e901f2 0x2482074c64d1356 0x12a412e889f021a) (w 0x49c08b81db024a 0x1a9c34e82d7091a 0x3e650083b50752 0x2ac51a8c230105)) (q (w 0x15bc07c87ef1f1e 0x213c43180a1148e 0x3a4405882b1072 0x7f433e87970de6) (w 0x6c3068a1d02c2 0x20e32c81c90122 0x25741d481ff02b9 0x1efc01d83611396))) (q (q (w 0x28740e480830f82 0x19c40db40838122 0x24c421f84bb016a 0x33fc20882d70096) (w 0x3fc41b80f30a6a 0x202442b87ed0cb2 0x1a7433e873f091a 0x384326871b0d4e)) (q (w 0x229c15282708157 0x2fac67f83f70952 0x1cfc2748a01008e 0x443d287810cfa) (w 0x2d4353869d0296 0x1ef407f80f31262 0x21e433b40f98f66 0x15ac0f981f50b5e)))) (q (q (q (w 0x1732092c67d0ee6 0x2d404380890f96 0x11409281a682c3 0x4405580f9024b) (w 0x584353869d0296 0x196407f80f31262 0x1e943c080e10076 0x12141cb80fc8157)) (q (w 0x28400580b30fb2 0x1e0449880ab1016 0x46408d80f30f4a 0x38401d865901fe) (w 0x1fb434888368157 0x1140d340f990ba 0x3e409280e8836f 0x4408b80ab0c1a))) (q (q (w 0x584353869d0296 0x1e0407f80f31262 0x4b43f740e98f4a 0x45c074882b10c6) (w 0x2ac32c80ff01e6 0x287400d80910106 0x45c27481ec81d3 0x1efc01d836102ba)) (q (w 0x20c05580e90f82 0x19344d5801b0122 0x2074434401b943a 0x55451c403b90b6) (w 0x13c409780839142 0x24650e801b0cb2 0x10b402b86130015 0x134475783568157)))))) (q (q (q (q (q (w 0x20d441e8e41057e 0x1cfc3c6809501d3 0x253c02f85df0cfa 0x13c43e0805712ea) (w 0x15e32c801b143a 0x1cfc3c6831901d1 0x13042bf892880bf 0x271204aca1b014a)) (q (w 0x24bc1c740e9893a 0x25d421680ab0c16 0x14d402040f9929e 0x46c099897108de) (w 0x1f0445080ff022e 0x24400d8a1d09e2 0x6e00e80570cb2 0x17b2010c021193d))) (q (q (w 0x70c2e682eb09d2 0x31c20d82bb049a 0x4bc0cc897915d2 0x1e943c08031036a) (w 0xf463c885a8083 0x25e40208ae90836 0x1e943c08031025e 0x1040aa8ae88083)) (q (w 0x4bc27880830062 0x10600d8a1d0cb2 0x7e4005811902b5 0x1a9c34e809a80af) (w 0x8ac1a887b68107 0x19f4379808301ae 0x26e15f8db48123 0x6d407f80f30122)))) (q (q (q (w 0x6c020801f0062 0xbb40c780da8083 0x7dc0e081768123 0x10404881990052) (w 0x46400541258036 0x13c0118056825b 0x464574800a80af 0x6c092815b030e)) (q (w 0xd4432382468233 0x35c254822b0412 0xafc7558083113e 0x46c0fc8165036a) (w 0x19f437980ff01e6 0x49402b80e1003e 0x24408c81c3005e 0x354400e801b0082))) (q (q (w 0x203c6c285c68037 0xfc442940418f96 0x7dc089899c80af 0x20e50e817d0332) (w 0x664041800700e5 0x20e07f8a1d02fa 0x202a08ccb310f8d 0x46201bc0371126)) (q (w 0x2bc08cc7c114e2 0x72433e87970f7e 0x1eac4824125943a 0x1cf4128861908e2) (w 0x18cc43680a110c6 0x2114405897f0a5e 0x26ac33e878d109e 0xdc3d287810c9a))))) (q (q (q (q (w 0x55635386fd0186 0x576403895d101d 0x20e041801b0249 0x159c39c88c110a9) (w 0xcc29c847107ca 0x18cc06a853519fe 0x19344d5867d0e7e 0x35605787a50f02)) (q (w 0x75a01fc163007d 0x159c2b5880f02ce 0xdc0aa80d50506 0x29c35386fd0192) (w 0x1fec057864d1356 0x20c07f40378186 0x17c2378a668107 0x1f0433e85df0ba6))) (q (q (w 0x79c0c48cf3003a 0x4960cc812102fa 0x27a41a38245040d 0x20044118825104e) (w 0x19f439f86a70d3a 0x55601988c30e3a 0x3fc32c80830249 0x23d44dc8168824b)) (q (w 0x3abc1ad8357007e 0x19f439f819903ce 0x12c03c8700807f 0x2f9203cc8331096) (w 0x1e41b487bf1e56 0x2d4235836b06f6 0x1bfc2378471015a 0x1a9c34e82cb092a)))) (q (q (q (w 0x230c39a871d0e7e 0x1e6019867d001a 0x34fc402873d101d 0x20f446f885a830f) (w 0x9340c380790076 0x10a401f80e702fa 0x7940fb86130836 0x13c40e480830f82)) (q (w 0x494090864d1356 0x3fc00e86590036 0x16a452988448077 0x3e5c06a8131054a) (w 0x61c3fd89310192 0x3cc03687bf015e 0x229446187350076 0x196400d864d1356))) (q (q (w 0x200a01fc1210392 0x1b640388051182 0x16ec2ef84a90c91 0x1e342d285a70c32) (w 0x20e203cc5650cfa 0x20e42788451182 0x1e644b82cb00f1 0x214c41e88c11091)) (q (w 0x28b4036808300f2 0xdc318803d0ff6 0x26ac0e48121007e 0xfe32c801b0c9a) (w 0x1b633e87970231 0x218441e8a5b19fd 0x1cfc3df808100da 0x6c32c8a1d0cfa))))))) (q (q (q (q (q (q (w 0x674039815680db 0xfe50e803f0146 0x69c0f981f50a25 0x52c05b804502c2) (w 0x61c01b80a71262 0x1e0450e806d007e 0x1e9437e869d1356 0x3cc00d86a70c9a)) (q (w 0x226a01bc6590076 0x1ee40b481b30be2 0x151c15f87b31c5e 0x153c08f8357008e) (w 0x664097814502ee 0x24c432689ab0392 0x3cc353869d0296 0x174c2b8805e807f))) (q (q (w 0x24c4056803f02ae 0x1efc45e803b01e6 0x287433e84f103ca 0x159432285df0f82) (w 0xdc00d80bb0c8e 0x12c29b403f8cb2 0x2124498807f19fe 0xfc429880d107a)) (q (w 0x1dcc38e86470aca 0x1f0405d869d0e7e 0x6c353867d1186 0xdc32c803b01e6) (w 0x38bc1d68bea807f 0x153c24a804708e2 0x26ac03c82cb016a 0x17e00880330c9a)))) (q (q (q (w 0x2d402f8237036d 0x52c3d98011112e 0x554353869d1262 0x17e3e08631007a) (w 0x24c467f804b0bf1 0x20342ff883d1092 0x1cfc38e87c100be 0x19f4461803d0d3a)) (q (w 0x196401f86310d4e 0xec0798a1d006e 0x199443d40378036 0x1cd409d884b107e) (w 0x24c405b80b51186 0xfc09d8868807f 0x1efc49880b7016a 0x1f0401b81870262))) (q (q (w 0xec079801b143a 0x1ce201bc01d0cb2 0x3f41c2870b01ee 0x13a4237843f164e) (w 0x210c29a82d719fe 0x201441988451082 0x19f439f86a70d3a 0x1e943c0864d1356)) (q (w 0x5f430f8a008077 0x1e943c0883709d2 0x10441948534807f 0x19f439f86a70d3a) (w 0xfa02fc8c30e3a 0xfe07f88350392 0x215c10082d71015 0x41401f805f0142))))) (q (q (q (q (w 0x2874318803b0202 0x19344d586a70d3a 0x10fc21182848077 0x33fc27487830e4e) (w 0x12c71780030a6a 0x20cc42288411086 0x1cfc353869d100a 0x584461871d0cfa)) (q (w 0x5f2001c7a50f02 0x12144718467013e 0x1a740a480ad0fa2 0x11bc0ca403f8d4e) (w 0xfc24b85350956 0x52c46187350c1a 0x1a9c34e8149015a 0x684401406d8eda))) (q (q (w 0x80442b40738166 0xfc03681910142 0x584008800300e6 0x183401d81490296) (w 0x1a9c34e8a1d0c62 0x1e943c0864d1356 0xdc32c81bd0cb2 0x2efc04e403b8036)) (q (w 0x1c143e8403f88ce 0x11bc3d984851146 0x440018073007e 0x18340a4814b015a) (w 0x1a9c34e80f30c62 0xec0de8659143a 0xe01b801b0cb2 0x38bc02d8759153d)))) (q (q (q (w 0xee24c82008023 0xf44274804b05ae 0x212c42a885d107e 0x1a9c34e8a1d10c6) (w 0x19344d588c30e3a 0x24cc359819280db 0x1cc425a807f03e6 0x33fc025895d0ace)) (q (w 0x211442088430812 0x1cfc353869d1066 0x230c38e867d0ee6 0x1e67cb8a4880e7) (w 0x1e4208808310ad 0x73c28e87988103 0x13a40fa828f0bce 0x3e5c41b813f0ca6))) (q (q (w 0x287402f8413106a 0x1934452867d0f2e 0x20e08284af0e7a 0x20e442b82d70401) (w 0x40408280830142 0x1a9c34e8a1d038e 0xe34040864d1356 0x1b406980730e7a)) (q (w 0x19340c3873f1356 0x17c2036ca1d0cfa 0xb5c67f84990cc6 0x20fc1e885350322) (w 0x1cfc353869d10ba 0x3e5c49a40818cfa 0x12bc1c684110826 0x1eec04083030e7a)))))) (q (q (q (q (q (w 0x1e5c39f860d0f82 0x1b450e81870cfa 0xdc00d80030cb2 0xe6a880370042) (w 0x21741e884e90075 0x64432689ab10aa 0xb0a010c6a70d3a 0xf4c574846f049a)) (q (w 0x210429a84e90a32 0x193445288331092 0xc43e087a50f02 0x11ac508846c806f) (w 0x13a453c836b07a6 0x1c3e0864d114a 0x1044087406d8062 0x20d423183b119fe))) (q (q (w 0x1c7439f803300da 0xce33e87c11186 0x15c1d8804b0075 0x1a9c34e8033107a) (w 0x19344d588c30e3a 0xdc018800d0f82 0xde318803d0067 0xee41b8f1f19fd)) (q (w 0x19f439f80370066 0x6c6a8801d0f82 0xce32c8a1d0006 0x2ba406281350015) (w 0xcc016819707e6 0xa40fb40338006 0x3cc0ad40298332 0xbe056802f1262)))) (q (q (q (w 0x35c01f82990a05 0x6d4013816501fe 0xa40178877000a 0x54c0bb4027943a) (w 0x9e0488515004e 0x20a017c0731095 0x3e5c03c81c700fe 0xde33e8773107e)) (q (w 0x2c6c2ea836f0041 0x26ac27480370822 0x1cfc01d802f0c9a 0x17c09840218cfa) (w 0x9c0178021106a 0x287432c801b0f82 0x746a880030066 0x31401481d08037))) (q (q (w 0xcc00d802d07e6 0x22d413d40038006 0x20240ae880a8037 0x1efc4ae87bc8043) (w 0x882013c7c70f82 0x2814001402981d2 0x11bc07d81368007 0x246464b88c4805f)) (q (w 0xa641ab40338c9a 0x27242ca817111de 0x25c003800908ce 0xc0be827b013e) (w 0xc2ca8032800f 0x72401340338392 0x3cb2003c033000e 0x203c42a885d1aba))))) (q (q (q (q (w 0x1e00381dc804f 0x159c50b85df1405 0xce17d87bf1372 0x267201bc0751055) (w 0xad201dc999040a 0x72400380030126 0x1a1479e821a800f 0x2574413403d846a)) (q (w 0x8401b80271e0e 0x193445280c3015e 0x1ea4024814a8043 0x1e00380fe807f) (w 0x193448c85950079 0x9443958138807b 0x16c4c68671110a 0x75404c8161016e))) (q (q (w 0x2574453851b0a3a 0x20a452f824b0306 0x193445288271062 0x213402c885480db) (w 0x94416082a680e7 0x42c08e810680f3 0x4a203fc0a110ae 0x39413d858b0012)) (q (w 0x2662004c0ff02fa 0xa040c0070af6 0x97472b40839b82 0x24642d8c2d11c2) (w 0x244049c5fb114d 0x193448c8923116e 0x2463d2867500f2 0x58405b82311319)))) (q (q (q (w 0x19e43d489d9007e 0x19d403c87811186 0x15c14f40978f4a 0x27f443c889703ea) (w 0x168404880970426 0x1e943c0864d114a 0x263472b821e8123 0xaac12e8c2d016e)) (q (w 0xb2c47088970346 0x244429884d02ee 0x18c4015808300f2 0x1e9433a864d1232) (w 0x15944cc40798006 0x84416d4083948e 0x1e43d9409d842e 0x1c00480810f6e))) (q (q (w 0x3bfc72240798006 0x17ec0d1809903aa 0x60c015899b02ee 0x209c40088290496) (w 0x193445286310b42 0x60c04987be8103 0x27f427481028147 0x28c04b82130f7e)) (q (w 0x246430685a10306 0x1e943c0864d114a 0x1132051c6310f7a 0x291c500818507ba) (w 0x29e3268919043e 0x162c04080a30f65 0xc00480790c1a 0x162c0034009800e)))))))) (q (q (q (q (w 0x230c33c803e80f3 0x186c1c980b0807f 0x1bcc3c688930c32 0xb1415340818596) (w 0x392404c40a384a2 0x14842fd81d5039a 0x229442e84e9114e 0x19d40c180a30c9a)) (q (w 0x14840b740af8f4a 0x7540e684e90cde 0x248c01f8161016e 0x1e0432688a50f52) (w 0x1e9433a81830146 0x1724126817c8163 0x1e943c087bf09d2 0x2be00180af0bc2))) (q (q (w 0x6bc0ea86711cf1 0x27644918161016e 0x13f43d287810f52 0x31632688a50306) (w 0x108a057c0af0f89 0x1d643ae87251852 0x143421c83930a4a 0xa8c1528a290c32)) (q (w 0x178433e878d02f6 0x6bc30c40c9816e 0x87410f898d059a 0x1ef2051c0c90146) (w 0x11c4c540af815e 0x291c50080150ade 0xf9413c40159246 0x7ac14186e70c72)))) (q (q (q (w 0x644534047811e 0x52c1778047030a 0x1e5c46186790f52 0x13ec3d287810b92) (w 0x19f43c6864d114a 0xa0c70386e6808f 0x1c403581eb0ce2 0x172427d808f008e)) (q (w 0x1f2c4068d851012 0x2bc4038041101e 0x1e943c688a50f02 0xc03c867d0c9a) (w 0xe2c1b840418012 0x3260c1899b09fa 0x31601f84e90189 0x19c43888af50191))) (q (q (w 0x564c680148193 0xab404582810362 0xe2c00889310556 0x20fc2748f2d114e) (w 0x1dc035858f106e 0x16840c180c500e2 0x19d432688a50c1a 0x1e43de80030f4a)) (w 0x1e00380410012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(3,69519950053416610862391328),(7,12349530226),(9,4169423571255422214176),(10,170160293283381512756893776260905404874758),(13,7121262966002171396211),(14,33),(15,1581239),(16,343045836792533033898247079309923414523936),(17,136903090692231),(18,2351296),(19,59488064592684095665710270027569963055),(20,9335174021863760420978),(21,139104395567159),(22,12281856078),(23,414381199470100509),(24,1117024664419754118),(25,517290347319416355584472141785112008171633),(26,16711688225),(27,74962256118053580946399264),(28,126456119214201),(29,76473708756678420748132467),(30,71032878224350629358592042),(31,3911173644627768246286),(33,130870426294833415283015702),(35,1393961290849892361498300627416598313674473486),(36,3911173644627768205335),(37,12323713132859117273099),(39,14698537099),(40,1040451924137287830),(41,11437499269896189689875),(42,120960977158258),(43,9150639029324633497699),(44,61147023404446352143336132103339712560),(45,2878016373708214689802),(46,626472924366146531821379772530),(47,508956790973792283),(48,106113409433753),(49,61479310120983581590543893979094728719),(50,2454461274771610029127131088437254),(51,116562125750425),(54,33801262141201574466861142507273270908667241553952),(55,614090803521155609590000640032),(57,500937519536141979012590058194505849839664),(58,74962256072979098611605536),(61,12282126450),(62,8154397743114857177230),(63,17979470804371517922789771790557897040264652943139777783578656),(64,68457777383740176401709983193253609504),(65,76473708486397017264545834),(72,22655962936967932606828479848983285371909691457568),(73,37480943641132245744697382),(74,1139531116476776598),(75,2609500278247919807192616559909675364126031886),(76,2332742040212813377453618920423446),(77,100616455118905),(78,15975173127649660035104),(79,950359589014364275),(80,8855491124144945102947),(81,154692997451845287455544066686776988208598058792518468164231741446),(82,116562327077014),(83,1382802750809044680330089144173297673814786058),(84,4206132396423546994706),(85,76171477238716122468008050),(87,623996741834759904638469070880),(88,38884584281564377715770664931352117262),(92,1992356458997280227334),(93,121510666289266),(94,1035941174261735538),(95,75263675979231004125823002),(97,5111781310923889784488783468453994),(98,318542514434572906367846973927594685366286),(100,59487699179979581556756908850320326662),(101,136903895752851),(102,563016481593196636),(103,9335174018014664786074),(104,12282405043),(108,2398324453952643661847),(109,136901547188390),(110,136904701501593),(111,53174150463260288632216846802960637984),(112,14698234013),(113,9298276019114752237646),(117,292760367212527630),(118,981883135527706767),(119,508942495175147534),(120,517972787999858726),(124,76171477274748770261057650),(127,1392794),(132,50179594204055519082160519977472548870),(133,91277847448042775972798509),(134,3320540048901900681222),(136,2535583470432526721493883951562784),(137,12148170899),(138,517290344743230911118925582303423395209297),(139,14698127515),(141,14698111115),(145,309521582225676827615438168070),(150,120406926246022),(152,9298194960917522022426),(153,98415552807026),(158,76171182126839191988830222),(160,1080992568866095151),(161,891425033308082321392344514600),(166,1035920284480225327),(167,8486326530504804843567),(171,1458346),(172,131953543487535),(173,11946770586),(175,13024374137544222441486),(179,11806425149669825126432),(181,111234457600773039487164461),(182,128654807236655),(183,222104838832168),(190,1458330),(191,1342130966025822218),(192,1378131176279400466),(195,76171182054774999269949472),(197,13208765039629923311654),(200,1288079526508888075),(205,86322065752154),(207,120410617757835),(210,136904365744242),(212,13577312604388730609711),(213,168229104672791),(214,3408064),(216,1612345298024603689),(220,856730678146176996343205036124),(221,12416622746),(222,1139547609553813618),(223,9335174024612539990130),(226,115462613704839),(227,68725583904794),(229,129207314825355),(233,129204898603122),(235,4575067278447493840924),(236,84671657459826),(239,128657558978707),(240,12282183794),(241,106113610760306),(242,15167807602),(244,1058466321237368946),(247,118761148833927),(248,101167351783538),(253,132504104468513),(262,115462613950599),(272,1139547610090717298),(309,11806425149669892284448),(365,15975173128199684227086),(375,58830448975883),(409,1072111387911702669827462397966),(420,886458764343973439813024407599),(435,9298239982621621100591),(444,1040451924338294816),(465,1504245711217672239),(466,1499200),(480,309519165923766780676683456544),(487,916146359274931756155043266610),(488,9298212975317508284491),(493,43435876941838),(517,1837530776011939919),(519,106114953076896),(530,120406858940439),(533,1121520566727778418),(534,14698569842),(547,614090802119094909275252056096),(551,508950192964624416),(552,5030631855191235327246594361122848),(559,544997684231733304),(569,4206132396422405898246),(575,14564294809),(579,136903761952921),(585,856725236946691794672770834514),(613,355820107911782432),(616,9150512907648506642489),(622,508942495779250208),(624,193520221224992),(625,193520221159456),(630,9187519001732012286066),(642,9187577554025263595730),(645,4612231016111888105551),(646,63779392602162),(656,13208413748962376736809),(660,297139463225581012236298698758),(664,1139543211574140983),(665,287),(666,62128313196576),(669,1121516714007257202),(671,185710652966751841188820770839),(673,8634067138824708964486),(681,136902151151792),(687,8855365002462174257199),(697,3357703781616747544599),(698,33853944816841031007174696),(705,129207449108594),(727,1657386792527724592),(730,1139547611030438069),(732,157240296472590),(745,134704335839346),(759,8080619722334240243726),(763,139104933027954),(770,1139547061341233267),(793,7505115550093174195750185911320626),(796,1711436585663037500),(799,2914918868504595922966),(800,76473745654661923538010226),(806,424),(809,68727262249052),(810,1135026966689980494),(815,2957639),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,3449143),(827,1080977173152145472),(828,3514655),(830,413),(834,11142342363015744405542),(838,19646963250823611354791942),(840,563012081130143773),(843,202862043021326),(845,43433863675930),(846,3547423),(847,216057524879400),(848,981898530502271091),(851,432),(853,3186983),(857,3186987),(861,864735114222420015),(865,3547439),(868,3186995),(876,1292563332980850710),(877,3547447),(894,3547457),(895,30790016974870),(902,3318099),(909,3481935),(910,3514703),(921,65287528696793287098974222),(922,3514715),(923,10200997911),(926,68725584298016),(931,139104932954226),(954,13651153631026661179442),(957,120411019985010),(960,3449203),(978,420),(980,2147663886),(993,1121515066619011186),(1064,1837518681048088601),(1074,1585333594590093344),(1084,35738154827808),(1092,1072111384775679615552410804238),(1094,9298086840439994327101),(1095,120411020378226),(1097,11806461178467179749408),(1099,544971292731113504),(1103,6174670880),(1104,124259512238194),(1106,3481959),(1107,517972787932479526),(1115,11142297321521979711530),(1121,428),(1126,74962034874184199735730190),(1133,13893165158),(1136,11437526296992653131814),(1141,43433863675926),(1142,35738154893344),(1146,106115288629401),(1148,3514721),(1152,120410080493682),(1155,6174736416),(1156,50184320121860138040179832348880232454),(1162,139103389261938),(1164,3481903),(1169,463901001343385614),(1172,1139531116342493384),(1173,3416445),(1175,124259646742642),(1176,2147696662),(1187,1139547610090455154),(1190,3416411),(1193,1139547610493419634),(1198,4612203994514123972650),(1200,623997044287575753677314777203),(1202,9298212941231439749181),(1204,104579684157854059401461838),(1207,63779392733266),(1209,3481969),(1210,134155586986098),(1212,8634062630277010899082),(1214,8486484158686758821927),(1215,9298239943588489093232),(1221,1918659564040838266886),(1222,32340684347767820887670790),(1229,13208332681418425950255),(1231,9335169510015111487603),(1234,120407999996018),(1237,3481963),(1244,138553096110173),(1250,139104932823154),(1254,26391433527334),(1255,3449191),(1260,463901001410535438),(1262,115462613680263),(1272,1914056233065988110),(1278,35737886392352),(1286,1974350),(1287,100616656593031),(1289,1139547610694393970),(1290,9335174016363585175666),(1297,120410617782426),(1304,68725584314442),(1305,2066283061724913516558),(1306,11806479192865420607517),(1312,292766964819165209),(1315,517973337956999210),(1320,13577839532692562870320),(1321,108203325485551235583762470),(1325,1135043460169924701),(1354,1058466873409683661),(1386,127007687098503),(1391,1139531664957112473),(1397,1666430276203339874),(1443,10268893322),(1469,139103993299117),(1470,1121523865061171353),(1543,12953518129),(1552,11806479223652350337056),(1553,114859759342597481028821024),(1554,1747432393037717551),(1556,222657211752454),(1558,1819489987075645487),(1582,31131758528153741401669642),(1586,164380478373928),(1593,10067058759),(1611,13824811023),(1614,9298140903427403153440),(1615,1572897),(1624,238046415110158),(1626,927847080649941007),(1661,9187577558973266985127),(1694,136902150955161),(1703,13208386729564038815782),(1754,101167352037511),(1759,8486430115490425069607),(1761,126456051392551),(1774,9150620988537844391975),(1781,6125438744705404038538038238920710),(1802,1824007880555323415),(1815,213858702778378),(1826,891425031574052344718489354278),(1828,2029376059480614297610),(1863,138553095553056),(1865,1080983767806246939),(1877,16107814993),(1883,1288072927291637782),(1884,508942496047685664),(1889,27505460707176517778759686),(1894,25390246441301327309316143),(1923,4464621008333423632416),(1942,108203104088588605979025455),(1956,1139544862251368629),(1978,12886147105),(1990,1135020366264770638),(1995,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573160 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x641c581af0a51 0x2645380f1043a 0x5fa003c0070f65 0x74003401198ca) (w 0x246460788b6800f 0x6ec0e487bd0c9a 0x106001800701fe 0x7243e0803d0f6d)) (q (w 0x1ecc020800301fe 0x5b414b8f48807b 0x25743df404182ea 0x44c0ac801a80f3) (w 0x9c03c81c902b6 0x9e020864d114a 0x148412e80710029 0x28442b86330162))) (q (q (w 0x9fc013886110c6 0x1e943c0864d114a 0x154a00ac7bd0082 0x16a00ac01502b2) (w 0x229c0ea80278716 0x1a141f980991e5a 0x1d413582c701be 0x1bcc2da87b700de)) (q (w 0x193445289190cfa 0x16c04c40758306 0x26ac036851d089e 0xe2c0ea87a50f02) (w 0x229c32688a51e5a 0x8401b805b8306 0x1ac00840218186 0x1a1404b81f500b6)))) (q (q (q (w 0x1b475c826b058e 0x26ac48c867d0de6 0x60c3d287810c9a 0x218c03f882a8023) (w 0x1d4010860d0022 0x229448c827f0306 0x16d442940118c9a 0x3ae413582cb00e6)) (q (w 0x444278827046a 0x19f43b986f3002a 0x1c001803d0f66 0x560c189cc8023) (w 0x42010c9f10c99 0x2d402940378b16 0x14e0dd8356807b 0xf403880770191))) (q (q (w 0x544ec80450306 0x1e9433a864d114a 0xdc00187bd002b 0x1ac34687b6808b) (w 0x9fc01e80c500e2 0x60c3d286750b42 0x1834022822b0aa6 0xdc0088007015e)) (q (w 0x1eda01ec0030f7a 0x1dc50640458122 0x1684001860d018a 0x541158053008a) (w 0x1ef40c1803d0c62 0xc01b8011000e 0x1ee2003c01d0f66 0x1c079869b0b2a))))) (q (q (q (q (w 0x178404040118006 0xb041518dea802b 0x9c453403782ce 0x193445287bf1e5a) (w 0x52c03587bd0306 0x1a7407989310d36 0x4400380030d4e 0xdc75c40078f66)) (q (w 0x208c41c855f04d6 0x1c449880b50b32 0x1b0c33e86f300ee 0x5ac0b740118d4e) (w 0xaaa013cc290eba 0x166464b4037842a 0x1eb201ec0070006 0xec04f8467090a))) (q (q (w 0x3cc02080ff02fa 0x1a7405680b30296 0x163400186a70f52 0x11606c821c8077) (w 0x1ecc003803d0075 0x218201dc0070b26 0xd9c11a8231002a 0xd0c228867d0996)) (q (w 0xf62c98006802b 0x20c45be850708d5 0x218c3ef80ef090a 0x30941608a3480a7) (w 0xed41d88e2f021a 0x1214235836b0746 0x11411a88570fb2 0x2dc05980b5015a)))) (q (q (q (w 0x8ac00d817c808b 0x77c07f81c90042 0x1eb469e80328037 0xce33e87970ee6) (w 0xcc7498d3d0fb1 0x1c7402287b70036 0x14c0a580f30dfa 0x2b405988c30cf2)) (q (w 0xf435386c30f52 0xce00180070076 0x6c20d89691065 0x121441184671a7a) (w 0xcc41c87d101de 0x2b405980f300a6 0x19e401d87a90296 0xf400188c30e6a))) (q (q (w 0x6e0018c97000e 0x262c20583b507f5 0x14342f285e30ce6 0x87c119822f054a) (w 0x288c0e4841b0042 0x230c38e805101fe 0x2b400186a70d86 0x218c43487df027a)) (q (w 0x2dc05980b510ba 0x17c025810c8043 0x230c38e86790d22 0x52c3d480b7016a) (w 0x28a019c8c30cf2 0xcc42b886112fe 0x19f43c686db0042 0x2d435386c309ee)))))) (q (q (q (q (q (w 0x52c07987a9016e 0x8600188c30cf2 0x18e409580610fcd 0x20f441187d1019a) (w 0x8441f8f9701c6 0x1ea40a580b301e6 0x19f43cb88c30cf2 0x325c00184f7002a)) (q (w 0xc01d80070036 0x263410f4015807a 0x8616082a30037 0x52019c46f0e65) (w 0x5ba00ac0070b1a 0x166400a403b9c2a 0x31ca003c7b3000e 0x23ac29a86bb015a))) (q (q (w 0x222447540158822 0x1a01ec0770d4e 0x30847614045874a 0x19c442880b88097) (w 0x3aa028c085020a 0x1f040018235192e 0xcca029c007074a 0x25ba02dc69d0b72)) (q (w 0x16340294047808e 0x29c108800880bf 0x1b0c04284e905de 0x63400d406d8d4e) (w 0x6e1188c250d56 0x39141c5865f06e1 0x1c410a88a71a9e 0x17a4575407589d2)))) (q (q (q (w 0x240bc8c5d057a 0x52c056808505de 0x8b411880750f52 0x1b0c461867909d2) (w 0x1e943c089cf0d4e 0x36c3ad814280eb 0xcdc15f81b10d3e 0x183443c89fd0676)) (q (w 0x291a03cc7a5139e 0x172410888ed0c6a 0x36c15e82bf049a 0x1b4177800902f2) (w 0x8b43de87bf09d2 0x1b0c3c080ad010a 0x1e94475869b007a 0xe9403b860d0d4e))) (q (q (w 0x1ee400185a10b16 0x1fe029800700be 0x309433786ab1211 0xca040c231185a) (w 0x209464e83b1095e 0x15242e440919062 0x5c0c083a3043e 0x309400d86c90032)) (q (w 0x25e0bf821e8037 0x2043598001002e 0x61168085184a 0x1e04461871d0035) (w 0x1dc35386c30f4a 0x2340458774802f 0x24c43d480710246 0x143200dc7a50f02))))) (q (q (q (q (w 0x48a040c0870112 0x178c766408780e2 0x162c02940898bca 0xb6c116806c8117) (w 0x1a6c475885b10a6 0xf2046c6a700ee 0x93420d850d0112 0x2194002817d12f2)) (q (w 0x230c47c803907b6 0x23434d80f300ee 0x1441e78840800b 0x5f412682db0112) (w 0xe41ed8865001a 0x1e0446188f9053a 0x1a9c03b88eb0f4a 0x234002869b01e6))) (q (q (w 0x1722002c0030b42 0x229c126801900ca 0x29c0e4821102b6 0x214177822d0462) (w 0x1ea40a582db01e6 0x1e0446186790d4e 0x24a006c4e90f4a 0x353a00cc213042a)) (q (w 0x17240418611013a 0x18140b6824d01a2 0x13a4006801913fa 0x20d441e883f106e) (w 0x1e944e78781000a 0x1684003808b0d4e 0x1fc02f800300a6 0x30840004005808a)))) (q (q (q (w 0x1b0c37e885305b6 0x10ec2ba80cc8003 0x6043ba842306be 0x30b4612870d0d92) (w 0x308416d822d0462 0x1e0414e800d8dfa 0x21435380770f4a 0x25a01cc8eb0d36)) (q (w 0x8b46128c5d0d66 0x64401ec6c305b6 0x43e28c210072 0x1dc475869b010a) (w 0x230c33c85a1053a 0x150400186a70dfa 0xf4082800c8003 0x1e0446186790296))) (q (q (w 0x1a9c37e8c210f4a 0x21c006c01b0102 0x20f4071801b0102 0xa742a08001106a) (w 0x631880030b42 0x1b342e481ab11d9 0x317433785e9066e 0xbbc1168009030a)) (q (w 0x216c429805705b6 0x1b0c03b87a50f02 0x23ac34d80850d4e 0x213400b82da8013) (w 0x1a6c04286a700ee 0x13a4023401791d6 0x5c006c5e1001a 0x1dc00485e11842))))))) (q (q (q (q (q (q (w 0x21a004c6a70dfa 0x38c006801b0102 0x40048835107a 0x17c02280050c62) (w 0x1c14e800300fe 0x23b2000c0530b42 0x36c52382bf0c6a 0x1d6c72281790422)) (q (w 0x273c30685e90d3e 0x1e4118822d0f4a 0x262ca8000800b 0x8d4427806d10ad) (w 0x1ea40a5805b045a 0x230c33c86a70c1a 0x3d40408930801b 0x68c0fa8deb03ae))) (q (q (w 0x33ec0a686850bbe 0xafc14380db02f2 0x1b0c26e8eb9046a 0x23c4b740178d4e) (w 0xa1c2ef80630b92 0x27f415f80db19f6 0x215c050801910f2 0x340388017109e)) (q (w 0x18c42c78599008a 0x8c306829d0006 0x43d287810012 0x16640004019800e) (w 0x53c0028aea8037 0x2b442b884f0142 0x1e043d4800d01de 0x5c43140058f4a)))) (q (q (q (w 0x16011800500e2 0x36c0a6817312c1 0x3600184dd057e 0x213c050807500f1) (w 0xc002800d10ae 0x163c011860d07e6 0x400c80450036 0xc2002c009000e)) (q (w 0x2600380050036 0x294c22f81790135 0x20bc41488271056 0x15144b2400d803e) (w 0x3fc07081a9133e 0x172c0e480570c22 0x5e412682190b9a 0x8d415f8db50572))) (q (q (w 0x1a9c36184dd1d72 0x1a843d287810ee6 0x19f4106841b018e 0x7bc237800d0f82) (w 0x1e944e785950012 0x1c00080030036 0x74000858f000a 0x13dc00984508003)) (q (w 0x1e001800580de 0x1ebc3dd84b1113d 0x52c07981e08013 0xb400180770002) (w 0x4e299800d8002 0x5e4fe822d0221 0x23aa007c001001d 0xc3d987b90e6e))))) (q (q (q (q (w 0x4a00dcf750033 0x292009c01b1eea 0x9342e986ff015a 0x191c322816d0b02) (w 0x4001802b122a 0x8e2cc80128037 0x2cc018c0430d4d 0xc3e78801104e)) (q (w 0x400983f3005a 0xc43ea40398046 0x11602481c6807b 0x1bfc038806b08e5) (w 0xb2452087a91262 0xc01e80010006 0x1ef201ec7370002 0x1a9c00080030086))) (q (q (w 0x861638020808f 0xfcc016803d0f65 0x4c01180390002 0x8e4ee800a8027) (w 0x1cf2009cf750025 0x464e84af022a 0x209433e87970ee6 0xb641888290ace)) (q (w 0xc6ee801710d1 0x1dc2f740398002 0x1460018835007b 0x1a9c47580431069) (w 0xfa021c0030002 0x7c00c403f80ee 0x28ca00cc5990026 0x18ac20282bf00d2)))) (q (q (q (w 0x14e12685d30936 0xc600080310005 0x1ecc00c8737008d 0xd5a009c013003e) (w 0x191c00d85b7057e 0x4e00e80128033 0x43e18a131429 0x72c5a340478026)) (q (w 0x4c242842d0ef6 0x2d1c3bd40578002 0x421681cb0026 0x1d5447c84e080b7) (w 0x304236836b1336 0x12a4055800b09ce 0x120c1e18a951252 0x14402d846f08fe))) (q (q (w 0x10b43e080bd0396 0xc02b80130002 0x162c2ca87b30b26 0xb840e9817680bf) (w 0x2c0f88a0f00c7 0x402f81e900f6 0x131454a405f8026 0x4216805b08fe)) (q (w 0x121402340658026 0x113c41f40478026 0x10c02480be80d3 0x40018015106a) (w 0x17c2a081870f82 0x11e2ca80470b26 0x1edc0238595000d 0x20c40228030800f)))))) (q (q (q (q (q (w 0xc4008827104a 0x1e00387c0808b 0x4c00782eb00c5 0x2102003c0070002) (w 0x2382007c833007e 0x1a01fc1830152 0xb2c6ee40078b16 0x1e00e8006808f)) (q (w 0x6fc24384c51389 0x152024c0130002 0x17e08b800109da 0x14e4a9839f00a5) (w 0x88450a84890c81 0x40d280130a62 0xf601e800280c7 0x22347c683c1107d))) (q (q (w 0x10b43e0803d106e 0xc009800101ba 0xf602f858d0092 0x14a024c1410005) (w 0x4cc244864506ee 0x17dc009804f019e 0xa421280490002 0x13c400089470442)) (q (w 0x67c1f384d68053 0x32c45081330a86 0x10ac009853b085a 0xa427880498002) (w 0x194c41f4053807a 0xea4033863f1f2e 0x288c1b585df0952 0x223c4ba80551202)))) (q (q (q (w 0xc0098485085a 0x109400084f10856 0x40148053022e 0x269407f4029807a) (w 0x1240cd813300a7 0x1234009853b1142 0xa4031800109e2 0x1c3db803d09e2)) (q (w 0x112c28240298f66 0x254c2968369125e 0x27143a383ef090e 0xf600080130bee) (w 0x32d4411815f09c5 0x4c24280dd0cee 0x209441884af0006 0x16441b40558052))) (q (q (w 0x137400a8eb90ee6 0x1f0403482350cfa 0x13dc306801301ba 0x154003803d0006) (w 0x6f200ac58d007a 0x4110848500ba 0xb4413403d8026 0x424018402d9056)) (q (w 0x246403880730306 0x3ac16382c10ee6 0x137475c867d0c9a 0xb43e08003046a) (w 0x5430684f1007a 0x2852016c0070052 0x694009802b090a 0x163c411402b8002))))) (q (q (q (q (w 0xc40a380ad0122 0x20944188827038e 0x1dc0104045808a 0x210c4be8833002e) (w 0x119c20d81b90926 0x10c05680b5016e 0xc32689190002 0xac00984850b1e)) (q (w 0x13c401589b909e2 0x20fc1e883a2802f 0x43402689228043 0x1dc34d83a31082) (w 0xe8a026c655095e 0x1c6c34d84cb0a7e 0x152410f40558c9a 0x36fc2808a31028e))) (q (q (w 0x20d44198837017e 0x840268c2300aa 0x11ac233836b0836 0x10c05680b5016e) (w 0x1bcc00984850002 0x24643d289cf0cfa 0x163c001864d0e36 0x5c09384f10056)) (q (w 0x1140d6894d1256 0x1c278802d0056 0x563d98029002a 0xc3e083790009) (w 0x42002c7b70002 0x21241608071004e 0x3c1c26e80ef02ce 0x1dcc379844709ee)))) (q (q (q (w 0x1edc00187c10cfa 0x16343d98015000a 0x4636c8eb6800b 0x4400bc0ad0129) (w 0x934000842d0006 0x13c5a380228043 0x209c0c180211046 0x421680130006)) (q (w 0x440238a328043 0x325c519401180ee 0x934001801109a2 0x1c27880011142) (w 0x448a842d002e 0x2284010800709e2 0x13c4000891503ca 0x460028007002a))) (q (q (w 0x4402781c50265 0x4c000842d1142 0x1ecc003800509e2 0x1c278800101f2) (w 0xca008c015000a 0x23341d8857309b2 0x216c424883d00ee 0xb2c00d4017815a)) (q (w 0x405d8003002e 0x13c4001804300de 0xc40858e48802f 0x59c42982c100d6) (w 0x37c78384dd01de 0x1bcc00b858f0f82 0xc32689190cfa 0x5400280070f6e)))))))) (q (q (q (q (q (w 0xea00bc7b30022 0x42c0e38c23058e 0x212452d80390062 0x1bcc429885b10d2) (w 0xc32689190cfa 0x8601b87a88037 0x2104098804b10a9 0xa011c67d0de6)) (q (w 0x8c33a8001007e 0x8c401080b5016e 0xb2c44b8893045a 0x6b449587b70036) (w 0x1e9433a867d0de6 0x1c0018011002e 0x163d98015000a 0x327c00280250019))) (q (q (w 0x408d8052800b 0x2c0608ad4800f 0x4c0ef842d000e 0x4a006c0010b26) (w 0x22008c00515be 0x3405d801102c6 0x4009858d1d56 0x16ba004c005003a)) (q (w 0xd5c079822b0d2e 0x15942ab88f501fe 0x1942c1864716f6 0x42c58eab0f82) (w 0x140018c97003a 0x30409940158026 0x10b400388a1012a 0x1e00089150026)))) (q (q (q (w 0x1c05d80190f65 0x2400a84f10282 0x14000801f0006 0x1f141a488da8013) (w 0xfac3d980ed00fa 0x4415f8157099a 0x1040f18359081e 0x245403387c10006)) (q (w 0x1e944e786750026 0x1c00f858f007a 0x242ca859909e2 0x2942008c0050002) (w 0x161c47a83570456 0x25cc48a80670aca 0xf43e087c50c9a 0x166427880070b1e))) (q (q (w 0x1400080090b2a 0xbc48340158026 0x5e00e87bb0f5e 0x58c00a86470952) (w 0x13c400380130022 0x1400485950b32 0x32c43ab899a800f 0x288c23680f306d6)) (q (w 0x2c23f84e70182 0x72c028805b0156 0x1ecc21680bd0f82 0x1c0098001003a) (w 0x3402b8003192e 0x262c58005003e 0x1c0098d3d0091 0x14004800d09e2))))) (q (q (q (w 0x400684f101f2 0x1400f80070012 0x1f1c39e800e8013 0x164c0c38eab0a82) (w 0x7c00380090006 0x2e2c5801d000a 0x184006c9b9002d 0x19e464b814b01e6)) (q (w 0x1c00480031186 0x142a007c0050026 0x1f043dd87b9095e 0xd43df87c70f8a) (w 0x240058005001e 0x3c0a881fb000e 0x2e2cc8009800a 0x714000812d03b1))) (q (q (w 0x13c0098001085a 0x1c00680018012 0x11ac0c587c4801b 0x370c01880ad0f82) (w 0x3a3c23787b30f7a 0x34f43d289cf0002 0x1400f8013001a 0x74003800b0006)) (w 0x90b1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h31 h55 h59 h61 h72 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u48 := (R (R (R Z3909 u8 8) u72 72) u112 112)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2573160 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4035,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1103 82),(R u119 Z1996 119),Z3003⟩,⟨Z406,(R u18 Z1290 18),(R u107 Z2257 107),Z3382⟩,⟨(R u15 Z631 15),Z1444,(R (R Z2620 u55 55) u59 59),Z3632⟩,⟨Z934,(R u107 Z1792 107),Z2793,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,Z2083,Z3112⟩,⟨Z469,Z1344,(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨(R Z667 u79 79),(R (R Z1498 u94 94) u125 125),Z2656,Z3691⟩,⟨(R Z969 u81 81),(R u98 Z1839 98),Z2859,Z3881⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,Z1213,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u107 Z547 107),Z1395,Z2361,Z3542⟩,⟨(R Z723 u94 94),Z1526,Z2700,Z3759⟩,⟨(R u82 Z1010 82),Z1882,Z2912,(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨Z281,Z4163,Z281,Z281⟩,(R Z1256 u17 17),(R u107 Z2211 107),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z607,Z1423,(R u48 (R Z2458 u47 47) 48),Z3589⟩,⟨(R u48 Z796 48),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u119 Z2739 119),Z3801⟩,⟨Z1057,(R u34 Z1917 34),Z2966,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),(R u48 Z2013 48),(R Z3016 u114 114)⟩,⟨(R u1 Z421 1),(R u18 Z1302 18),Z2269,Z3434⟩,⟨Z637,Z1453,(R u119 Z2627 119),Z3639⟩,⟨(R Z938 u17 17),(R u34 Z1801 34),(R Z2802 u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1176 u95 95),(R u107 Z2093 107),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R (R Z1364 u31 31) u59 59),Z2329,Z3496⟩,⟨Z678,Z1503,(R Z2673 u50 50),Z3704⟩,⟨(R u18 Z974 18),Z1852,Z2878,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1232 u72 72),(R u98 Z2145 98),(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z559 u79 79),Z1400,Z2365,Z3553⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1623,Z2719,Z3764⟩,⟨Z1023,Z1892,(R (R Z2934 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨Z300,Z4167,Z300,Z300⟩,Z1264,(R (R u107 Z2220 107) u123 123),Z3321⟩,⟨Z613,Z1427,Z2499,Z3598⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2756,Z3810⟩,⟨Z1064,(R u98 Z1937 98),Z2972,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,(R u48 Z2019 48),Z3086⟩,⟨(R u65 Z437 65),Z1311,Z2294,Z3456⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),Z2636,Z3651⟩,⟨Z951,(R u34 Z1812 34),(R u127 (R u119 Z2841 119) 127),Z3861⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1187,(R u107 Z2106 107),Z3177⟩,⟨(R u15 Z517 15),Z1370,(R u48 Z2333 48),Z3506⟩,⟨Z701,Z1509,Z2690,Z3735⟩,⟨(R u18 Z985 18),Z1866,(R Z2884 u55 55),(R (R Z3900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4155,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨Z592,Z1406,(R Z2377 u112 112),Z3564⟩,⟨Z777,(R Z1631 u31 31),(R (R Z2726 u55 55) u61 61),Z3787⟩,⟨Z1037,(R Z1900 u97 97),Z2947,Z3928⟩⟩,⟨⟨(R u15 Z317 15),Z1273,(R u48 Z2235 48),Z3327⟩,⟨Z617,Z1432,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3613⟩,⟨(R u82 Z906 82),(R (R Z1768 u33 33) u43 43),Z2767,Z3823⟩,⟨Z1076,(R u98 Z1949 98),(R Z2989 u50 50),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2059 u72 72) u112 112),(R Z3093 u59 59)⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨Z663,(R (R Z1494 u94 94) u95 95),Z2652,Z3683⟩,⟨Z963,(R u98 Z1828 98),(R u127 (R u119 Z2849 119) 127),Z3874⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,Z1200,(R u34 Z2119 34),(R Z3199 u61 61)⟩,⟨(R Z536 u43 43),(R (R Z1390 u95 95) u123 123),(R u48 Z2343 48),Z3536⟩,⟨Z719,Z1514,(R Z2695 u114 114),Z3745⟩,⟨(R u82 Z1000 82),(R Z1874 u33 33),(R u119 Z2892 119),(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R u98 Z2163 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z597,Z1413,(R u48 Z2446 48),Z3578⟩,⟨(R u15 Z783 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2732,Z3793⟩,⟨(R Z1044 u17 17),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125),Z3936⟩⟩,⟨⟨(R Z323 u8 8),(R Z1282 u81 81),(R u48 Z2242 48),Z3337⟩,⟨(R u15 Z621 15),Z1438,Z2598,Z3617⟩,⟨Z917,(R u107 Z1780 107),(R Z2779 u50 50),Z3830⟩,⟨(R u18 Z1087 18),(R (R Z1979 u47 47) u55 55),Z2994,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1108 82),(R u119 Z2003 119),Z3004⟩,⟨(R u1 Z411 1),(R u18 Z1293 18),(R u107 Z2258 107),Z3385⟩,⟨(R u15 Z632 15),Z1446,(R u119 Z2621 119),Z3633⟩,⟨Z935,(R Z1795 u97 97),Z2794,Z3842⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4067,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1159 119),(R (R Z2086 u33 33) u43 43),Z3113⟩,⟨(R Z484 u2 2),Z1349,(R (R Z2325 u111 111) u125 125),Z3491⟩,⟨(R Z668 u79 79),(R (R Z1499 u95 95) u125 125),Z2665,Z3692⟩,⟨Z970,(R u98 Z1840 98),Z2871,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1223,(R u34 Z2132 34),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u107 Z548 107),Z1397,Z2362,Z3543⟩,⟨(R u15 Z725 15),Z1606,Z2706,Z3760⟩,⟨(R u82 Z1011 82),Z1886,Z2922,(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨Z282,Z4164,Z282,Z282⟩,(R Z1259 u17 17),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3317⟩,⟨Z610,Z1424,(R u48 (R Z2459 u47 47) 48),Z3591⟩,⟨Z815,(R u98 Z1735 98),(R Z2751 u125 125),Z3803⟩,⟨Z1058,(R u34 Z1918 34),Z2968,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),Z2014,(R Z3017 u114 114)⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R Z2275 u112 112),Z3437⟩,⟨Z638,Z1455,Z2630,Z3641⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),(R u127 (R u119 Z2834 119) 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2096,(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u48 Z2330 48),Z3498⟩,⟨Z681,Z1504,Z2678,Z3706⟩,⟨(R u18 Z981 18),Z1854,(R Z2880 u55 55),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1233 u72 72),(R u98 Z2148 98),(R (R Z3229 u94 94) u128 128)⟩,⟨Z565,Z1401,Z2374,Z3559⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1628 u31 31),(R (R Z2721 u55 55) u61 61),Z3765⟩,⟨Z1025,Z1893,(R (R Z2935 u59 59) u61 61),Z3923⟩⟩,⟨⟨(R u15 Z314 15),Z1265,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3323⟩,⟨Z614,Z1428,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3601⟩,⟨(R u18 Z890 18),Z1746,Z2757,Z3813⟩,⟨Z1069,(R u98 Z1942 98),Z2977,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4053,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1132,(R u48 Z2025 48),Z3087⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R u119 Z2639 119),Z3665⟩,⟨Z952,(R u34 Z1813 34),(R u127 (R u119 Z2843 119) 127),Z3866⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z4104,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,Z1189,Z2109,Z3194⟩,⟨(R u15 Z518 15),Z1375,Z2339,Z3517⟩,⟨Z704,Z1510,Z2691,Z3738⟩,⟨(R u82 Z997 82),Z1867,(R u119 Z2886 119),(R (R Z3901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4156,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1241,(R u98 Z2158 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z594,Z1407,(R Z2378 u112 112),Z3572⟩,⟨(R u15 Z778 15),Z1649,(R u119 Z2727 119),Z3789⟩,⟨Z1038,(R Z1901 u97 97),Z2948,Z3930⟩⟩,⟨⟨(R u15 Z318 15),Z1274,(R u48 Z2236 48),Z3328⟩,⟨Z618,Z1433,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3614⟩,⟨(R u82 Z907 82),(R (R Z1770 u33 33) u43 43),Z2768,Z3826⟩,⟨(R u18 Z1077 18),Z1958,(R Z2990 u50 50),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1153 u31 31) u55 55),Z2064,(R Z3094 u59 59)⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2307,Z3465⟩,⟨Z664,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2653,Z3684⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),(R u127 (R u119 Z2850 119) 127),Z3875⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4111,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R Z1205 u8 8),(R u34 Z2122 34),(R Z3200 u61 61)⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),(R u48 Z2344 48),Z3538⟩,⟨(R Z720 u94 94),Z1515,(R Z2696 u114 114),Z3749⟩,⟨(R u82 Z1007 82),(R Z1875 u33 33),Z2898,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R u107 Z2198 107),(R u63 Z3271 63)⟩,⟨Z598,Z1415,(R u48 Z2448 48),Z3579⟩,⟨(R u48 (R u15 Z784 15) 48),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2733,Z3794⟩,⟨(R Z1046 u17 17),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),Z3937⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z1285 u81 81),(R Z2247 u43 43),Z3339⟩,⟨(R u15 Z622 15),Z1439,(R (R Z2615 u55 55) u59 59),Z3618⟩,⟨Z922,(R u107 Z1781 107),Z2781,Z3831⟩,⟨(R u18 Z1088 18),(R (R Z1982 u47 47) u55 55),Z2995,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R Z2006 u111 111),(R Z3013 u114 114)⟩,⟨(R u1 Z417 1),(R u18 Z1297 18),(R u107 Z2259 107),Z3415⟩,⟨(R u15 Z633 15),Z1447,Z2623,Z3635⟩,⟨Z936,Z1799,Z2795,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1162 119),(R (R Z2088 u33 33) u43 43),Z3117⟩,⟨Z486,Z1355,(R (R Z2326 u111 111) u125 125),Z3493⟩,⟨(R Z670 u79 79),Z1501,(R Z2670 u50 50),Z3697⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2872,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1226,(R u34 Z2134 34),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u107 Z554 107),Z1398,Z2363,Z3545⟩,⟨(R u15 Z729 15),Z1617,Z2707,Z3762⟩,⟨(R u82 Z1012 82),Z1887,Z2932,(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨Z283,Z4165,Z283,Z283⟩,(R Z1260 u17 17),(R (R u107 Z2218 107) u111 111),Z3318⟩,⟨Z611,Z1425,(R u48 (R Z2460 u47 47) 48),Z3595⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u98 Z1736 98),Z2753,Z3806⟩,⟨Z1059,(R u34 Z1922 34),Z2969,Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R Z1126 u94 94),(R u48 Z2016 48),Z3071⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),Z2276,Z3445⟩,⟨Z643,Z1464,(R u119 Z2632 119),Z3642⟩,⟨(R Z941 u17 17),(R u34 Z1810 34),(R u127 (R u119 Z2837 119) 127),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R u107 Z2102 107),(R Z3121 u123 123)⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u48 Z2331 48),Z3500⟩,⟨Z694,Z1506,Z2681,Z3726⟩,⟨(R u18 Z982 18),Z1855,(R Z2881 u55 55),(R (R Z3895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4153,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z588,Z1403,Z2375,Z3560⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1629 u31 31),(R (R Z2722 u55 55) u61 61),Z3773⟩,⟨Z1027,Z1898,(R (R Z2938 u59 59) u61 61),Z3924⟩⟩,⟨⟨(R u15 Z315 15),Z1267,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3324⟩,⟨Z615,Z1429,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3602⟩,⟨(R u18 Z891 18),Z1752,Z2761,Z3816⟩,⟨(R Z1072 u81 81),(R u98 Z1943 98),Z2978,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4055,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1135,(R u48 Z2028 48),Z3091⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3670⟩,⟨Z960,(R u98 Z1826 98),(R u127 (R u119 Z2846 119) 127),Z3868⟩⟩,⟨⟨⟨Z175,Z4108,Z175,Z175⟩,Z1191,(R Z2115 u97 97),Z3195⟩,⟨(R u15 Z524 15),Z1381,(R u48 Z2341 48),Z3521⟩,⟨Z710,Z1512,Z2693,Z3739⟩,⟨(R u82 Z998 82),Z1868,(R u119 Z2888 119),(R (R Z3902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4157,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1242,(R u98 Z2160 98),(R u63 Z3268 63)⟩,⟨Z595,Z1411,(R Z2379 u112 112),Z3575⟩,⟨(R u15 Z780 15),(R (R Z1653 u94 94) u95 95),(R u119 Z2729 119),Z3791⟩,⟨Z1039,(R Z1903 u97 97),Z2958,Z3934⟩⟩,⟨⟨Z319,Z1277,(R u48 Z2240 48),Z3333⟩,⟨(R u15 Z619 15),Z1436,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3615⟩,⟨(R u82 Z910 82),(R u107 Z1777 107),(R Z2776 u50 50),Z3827⟩,⟨(R u18 Z1081 18),Z1962,(R Z2991 u50 50),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1154 u31 31) u55 55),Z2070,(R Z3096 u59 59)⟩,⟨(R u65 Z450 65),Z1341,Z2309,Z3467⟩,⟨(R Z665 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2654,Z3686⟩,⟨(R Z966 u81 81),(R u98 Z1836 98),(R u127 (R u119 Z2852 119) 127),Z3879⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4112,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1208 u8 8),(R u34 Z2125 34),(R Z3201 u61 61)⟩,⟨(R u107 Z542 107),(R (R Z1393 u95 95) u123 123),(R u48 Z2345 48),Z3539⟩,⟨(R Z721 u94 94),Z1516,(R Z2697 u114 114),Z3756⟩,⟨(R u82 Z1008 82),(R Z1877 u33 33),Z2901,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R u107 Z2200 107),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z599,Z1418,(R u48 Z2453 48),Z3582⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z1657 u95 95) u128 128),Z2736,Z3799⟩,⟨(R Z1048 u17 17),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z3938⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R Z1286 u81 81),(R u107 Z2252 107),Z3341⟩,⟨Z628,Z1440,(R (R Z2616 u55 55) u59 59),Z3619⟩,⟨Z924,(R u107 Z1789 107),Z2787,Z3832⟩,⟨(R u18 Z1089 18),(R (R Z1983 u47 47) u55 55),Z2997,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),Z2011,(R Z3015 u114 114)⟩,⟨(R u1 Z420 1),(R u18 Z1299 18),Z2265,Z3424⟩,⟨(R u15 Z634 15),Z1452,(R u119 Z2626 119),Z3637⟩,⟨Z937,(R u34 Z1800 34),Z2799,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1168 119),(R u107 Z2091 107),(R (R Z3118 u123 123) u128 128)⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨Z671,Z1502,(R Z2671 u50 50),Z3703⟩,⟨(R u18 Z972 18),Z1850,Z2875,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1231 u72 72),(R u34 Z2135 34),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u107 Z558 107),Z1399,Z2364,Z3546⟩,⟨(R u15 Z735 15),Z1620,Z2710,Z3763⟩,⟨Z1021,Z1888,(R (R Z2933 u59 59) u61 61),(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨Z293,Z4166,Z293,Z293⟩,Z1262,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3319⟩,⟨Z612,Z1426,Z2488,Z3596⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R u98 Z1739 98),Z2755,Z3808⟩,⟨Z1063,(R u98 Z1936 98),Z2971,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4049,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1129,Z2017,Z3085⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),Z2285,Z3452⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),(R u119 Z2633 119),Z3644⟩,⟨Z948,(R u34 Z1811 34),(R u127 (R u119 Z2840 119) 127),Z3860⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,Z1186,(R u107 Z2103 107),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z513 15),Z1369,(R u48 Z2332 48),Z3505⟩,⟨Z695,Z1507,Z2682,Z3733⟩,⟨(R u18 Z983 18),Z1860,(R Z2883 u55 55),(R (R Z3896 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4154,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨Z590,Z1404,(R Z2376 u112 112),Z3561⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1630 u31 31),(R (R Z2724 u55 55) u61 61),Z3774⟩,⟨Z1032,(R Z1899 u97 97),Z2946,Z3925⟩⟩,⟨⟨Z316,Z1268,Z2223,Z3325⟩,⟨Z616,Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3603⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1765,Z2762,Z3817⟩,⟨(R Z1075 u81 81),(R u98 Z1948 98),Z2981,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,(R Z2034 u8 8),(R Z3092 u59 59)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨Z654,Z1490,Z2647,Z3680⟩,⟨Z961,(R u98 Z1827 98),(R u127 (R u119 Z2847 119) 127),Z3873⟩⟩,⟨⟨⟨Z176,Z4109,Z176,Z176⟩,Z1197,Z2117,(R Z3198 u61 61)⟩,⟨(R u15 Z529 15),(R (R Z1389 u95 95) u123 123),(R u48 Z2342 48),Z3524⟩,⟨(R Z718 u94 94),Z1513,(R Z2694 u114 114),Z3741⟩,⟨(R u82 Z999 82),Z1872,(R u119 Z2889 119),(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1245,(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨Z596,Z1412,(R Z2381 u112 112),Z3577⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u119 Z2730 119),Z3792⟩,⟨Z1043,Z1905,(R (R Z2959 u123 123) u125 125),Z3935⟩⟩,⟨⟨(R u15 Z320 15),Z1280,(R u48 Z2241 48),Z3335⟩,⟨(R u15 Z620 15),Z1437,Z2594,Z3616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R Z2778 u50 50),Z3829⟩,⟨(R u18 Z1083 18),Z1971,Z2992,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),Z2074,Z3111⟩,⟨(R u65 Z452 65),Z1343,Z2311,Z3488⟩,⟨(R Z666 u79 79),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2655,Z3688⟩,⟨(R Z967 u81 81),(R u98 Z1837 98),(R u119 Z2855 119),Z3880⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4113,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1210,(R u34 Z2128 34),Z3220⟩,⟨Z546,Z1394,Z2354,Z3540⟩,⟨(R Z722 u94 94),Z1525,(R Z2699 u114 114),Z3758⟩,⟨(R u82 Z1009 82),Z1880,(R Z2911 u128 128),(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,Z1254,(R u107 Z2205 107),(R u63 Z3273 63)⟩,⟨Z604,Z1421,(R u48 (R Z2456 u47 47) 48),Z3585⟩,⟨(R u48 Z793 48),(R u34 Z1723 34),(R u119 Z2738 119),Z3800⟩,⟨Z1051,(R u34 Z1916 34),Z2965,Z3939⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z1288,(R u107 Z2253 107),Z3353⟩,⟨(R u15 Z630 15),Z1441,(R (R Z2619 u55 55) u59 59),Z3620⟩,⟨Z926,(R u107 Z1790 107),Z2788,Z3835⟩,⟨(R u18 Z1094 18),(R (R Z1984 u47 47) u55 55),Z2998,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
