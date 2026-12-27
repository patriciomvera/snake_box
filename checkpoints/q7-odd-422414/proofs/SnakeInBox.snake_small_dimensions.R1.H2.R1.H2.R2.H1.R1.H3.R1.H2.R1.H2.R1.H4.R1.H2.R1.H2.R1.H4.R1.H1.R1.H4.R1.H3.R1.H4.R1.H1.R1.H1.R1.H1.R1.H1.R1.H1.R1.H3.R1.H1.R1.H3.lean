import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 132506789404873) (lf 141838208024582)) (node (lf 86321931657363) (lf 118211393151111) (lf 2007277) (lf 86321931657363)) (node (lf 106113677893785) (lf 132505178595529) (lf 3178813) (lf 106113677893785)) (node (lf 26941189316623) (lf 123709622509769) (lf 3408255) (lf 26941189316623))) (node (node (lf 11208351879) (lf 172627352502314) (lf 7584194637) (lf 11208351879)) (node (lf 5838921751) (lf 15638077641) (lf 3227907) (lf 5838921751)) (node (lf 56628540203047) (lf 1744981) (lf 3539279) (lf 56628540203047)) (node (lf 35737416622125) (lf 9150593986187708924056) (lf 85772107743256) (lf 35737416622125))) (node (node (lf 11476885643) (lf 12684992669) (lf 132507057856689) (lf 11476885643)) (node (lf 119307817394325) (lf 7315497035) (lf 3408159) (lf 119307817394325)) (node (lf 1035927981531652230) (lf 1761367) (lf 3490145) (lf 1035927981531652230)) (node (lf 1080969475564880040) (lf 1843297) (lf 136351119769646) (lf 1080969475564880040))) (node (node (lf 1204243) (lf 1745101) (lf 16712114389) (lf 1204243)) (node (lf 8117414157133615890572) (lf 114912858267791) (lf 3506479) (lf 8117414157133615890572)) (node (lf 11678351531) (lf 53332287348821) (lf 3506545) (lf 11678351531)) (node (lf 7852236853) (lf 1612345848116297798) (lf 126457662455886) (lf 7852236853)))) (node (node (node (lf 9799024774) (lf 100617260679318) (lf 136905372803273) (lf 9799024774)) (node (lf 954862087250813074) (lf 1035941177416278150) (lf 1941693) (lf 954862087250813074)) (node (lf 105563922071704) (lf 1080978823360118984) (lf 3440961) (lf 105563922071704)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3539327) (lf 1360113478899384334))) (node (node (lf 13356032135) (lf 21072592938) (lf 16175177901) (lf 13356032135)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 3449251) (lf 100615582834823)) (node (lf 10847144912192706764806) (lf 6241853525) (lf 3473751) (lf 10847144912192706764806)) (node (lf 62126769446953) (lf 23220338762) (lf 117657945423896) (lf 62126769446953))) (node (node (lf 112160656171146) (lf 11806208974138999439392) (lf 132506990739632) (lf 112160656171146)) (node (lf 972865490711134344) (lf 14832738507) (lf 3522847) (lf 972865490711134344)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3457383) (lf 3825606697)) (node (lf 3557187603) (lf 12987084341976047943712) (lf 123157516910646) (lf 3557187603))) (node (node (lf 10134659219) (lf 56630151028807) (lf 66528306077785) (lf 10134659219)) (node (lf 157232310435854) (lf 114363102478478) (lf 3359031) (lf 157232310435854)) (node (lf 4094009387) (lf 53332287348761) (lf 3277173) (lf 4094009387)) (node (lf 16443154611) (lf 128108608413863) (lf 126458199326806) (lf 16443154611)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 1117020816129196200) (lf 4764852231)) (node (lf 1677910023) (lf 7047028807) (lf 8658034785) (lf 1677910023)) (node (lf 434217) (lf 696403) (lf 3195205) (lf 434217)) (node (lf 97318524477583) (lf 136903762026649) (lf 1490998) (lf 97318524477583))) (node (node (lf 2885804043) (lf 4362575901) (lf 70926084153393) (lf 2885804043)) (node (lf 118209782145159) (lf 5302214667) (lf 3383707) (lf 118209782145159)) (node (lf 127005875314855) (lf 14832804051) (lf 3359067) (lf 127005875314855)) (node (lf 106114751783081) (lf 6510321693) (lf 136349643374616) (lf 106114751783081))) (node (node (lf 3154239495) (lf 106115557105825) (lf 203417436569682) (lf 3154239495)) (node (lf 10403070090) (lf 15906611405) (lf 3260709) (lf 10403070090)) (node (lf 15637749927) (lf 119311441649815) (lf 3441003) (lf 15637749927)) (node (lf 417811) (lf 123709622460577) (lf 113262583201856) (lf 417811))) (node (node (lf 12013723795) (lf 56630151012359) (lf 13872528070710125199416) (lf 12013723795)) (node (lf 4362346525) (lf 53331750412365) (lf 3506487) (lf 4362346525)) (node (lf 12684992683) (lf 53332287332377) (lf 3375481) (lf 12684992683)) (node (lf 1499191) (lf 1908841) (lf 131956428636256) (lf 1499191)))) (node (node (node (lf 10134560903) (lf 35737953443865) (lf 199018853187626) (lf 10134560903)) (node (lf 3691175955) (lf 14564270279) (lf 8657838145) (lf 3691175955)) (node (lf 1482925) (lf 118211795902611) (lf 3211591) (lf 1482925)) (node (lf 96768768688270) (lf 136903761928345) (lf 1835104) (lf 96768768688270))) (node (node (lf 13624254603) (lf 106115557073053) (lf 13577380161132188991536) (lf 13624254603)) (node (lf 1253401) (lf 13691871370) (lf 3211543) (lf 1253401)) (node (lf 127005875298439) (lf 16443449557) (lf 3490139) (lf 127005875298439)) (node (lf 132504104607913) (lf 123709890863261) (lf 123155772080156) (lf 132504104607913))) (node (node (lf 113811198697611) (lf 12953452704) (lf 2007157) (lf 113811198697611)) (node (lf 121508719730837) (lf 43435743043599) (lf 3211559) (lf 121508719730837)) (node (lf 368683) (lf 972895731106496662) (lf 3285391) (lf 368683)) (node (lf 1482805) (lf 123709555343520) (lf 131954281152576) (lf 1482805))) (node (node (lf 14161436819) (lf 127007486189767) (lf 16712106216) (lf 14161436819)) (node (lf 6510092321) (lf 62128917192777) (lf 3440955) (lf 6510092321)) (node (lf 15906250925) (lf 103972048106303450790821912) (lf 3219847) (lf 15906250925)) (node (lf 1396146674501828630) (lf 66527500754985) (lf 136355548954736) (lf 1396146674501828630))))) (node (node (node (node (lf 1138823) (lf 12282380454) (lf 132506789404841) (lf 1138823)) (node (lf 117108525703317) (lf 127007486173319) (lf 2007261) (lf 117108525703317)) (node (lf 123705863938201) (lf 132506252353743) (lf 3244349) (lf 123705863938201)) (node (lf 25841409253391) (lf 136904298930391) (lf 3441023) (lf 25841409253391))) (node (node (lf 13355835527) (lf 172627352502314) (lf 7584194605) (lf 13355835527)) (node (lf 84023517546404981246148614) (lf 14027399305) (lf 3293443) (lf 84023517546404981246148614)) (node (lf 56628003266567) (lf 5973385299) (lf 3359063) (lf 56628003266567)) (node (lf 35737416622121) (lf 6241804363) (lf 100065759117336) (lf 35737416622121))) (node (node (lf 13624369291) (lf 1581121) (lf 132507057660081) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 6241787981) (lf 3440927) (lf 7969714099905612644488)) (node (lf 1384489) (lf 48934106587159) (lf 3514795) (lf 1384489)) (node (lf 1080969475564863656) (lf 53332555800657) (lf 105565330604086) (lf 1080969475564863656))) (node (node (lf 5570207763) (lf 14228750536) (lf 16712114357) (lf 5570207763)) (node (lf 2214780943) (lf 113813078204559) (lf 3522863) (lf 2214780943)) (node (lf 11544125578) (lf 66526426882133) (lf 3391859) (lf 11544125578)) (node (lf 93091568025198314593337364) (lf 1612345848116297766) (lf 131955220676686) (lf 93091568025198314593337364)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 136905372803241) (lf 1105927)) (node (lf 954862087519248530) (lf 1035945575462789254) (lf 134156258083004) (lf 954862087519248530)) (node (lf 123156108116120) (lf 1080987069898653896) (lf 3522881) (lf 123156108116120)) (node (lf 1360112928808026126) (lf 136903762043033) (lf 1245208) (lf 1360112928808026126))) (node (node (lf 92369178402950) (lf 1548349) (lf 132507057627309) (lf 92369178402950)) (node (lf 118207768879239) (lf 1663051) (lf 3482023) (lf 118207768879239)) (node (lf 100617059377319) (lf 5973385237) (lf 3490135) (lf 100617059377319)) (node (lf 11216124826914795126824) (lf 1810525) (lf 123155503644696) (lf 11216124826914795126824))) (node (node (lf 1171471) (lf 11806492703664571351072) (lf 132506990543024) (lf 1171471)) (node (lf 972865490711117960) (lf 15906480331) (lf 3178789) (lf 972865490711117960)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3309929) (lf 7046832169)) (node (lf 434227) (lf 123709890961617) (lf 126456051843126) (lf 434227))) (node (node (lf 10403094675) (lf 56630687899719) (lf 70926621024313) (lf 10403094675)) (node (lf 19193315342) (lf 114363102445710) (lf 3408183) (lf 19193315342)) (node (lf 3288702989) (lf 66526426882121) (lf 3309941) (lf 3288702989)) (node (lf 12685058197) (lf 15571148998) (lf 131955757547606) (lf 12685058197)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 1117024664621220008) (lf 2617434119)) (node (lf 3691192343) (lf 5973352521) (lf 8658034753) (lf 3691192343)) (node (lf 160532187676712) (lf 712787) (lf 3293509) (lf 160532187676712)) (node (lf 96218744414351) (lf 136904298930377) (lf 1572928) (lf 96218744414351))) (node (node (lf 5033287691) (lf 11658630518499183001628) (lf 62129454063665) (lf 5033287691)) (node (lf 819738705199775878) (lf 5302214667) (lf 3162383) (lf 819738705199775878)) (node (lf 100617059360903) (lf 16443416787) (lf 3391835) (lf 100617059360903)) (node (lf 132503030849705) (lf 15101305045) (lf 100066027552796) (lf 132503030849705))) (node (node (lf 5301723143) (lf 12953551024) (lf 203417436569650) (lf 5301723143)) (node (lf 1286173) (lf 8707854109071898132620) (lf 3309861) (lf 1286173)) (node (lf 15637815465) (lf 118211661586583) (lf 3457387) (lf 15637815465)) (node (lf 100617462112403) (lf 123709823844560) (lf 117660629778496) (lf 100617462112403))) (node (node (lf 14161207443) (lf 12027664488512367419398) (lf 13872528070709319761976) (lf 14161207443)) (node (lf 6509830173) (lf 53331750412361) (lf 3522871) (lf 6509830173)) (node (lf 15906218155) (lf 66526963769417) (lf 3424633) (lf 15906218155)) (node (lf 31339772796967) (lf 66528037642343) (lf 136354475212896) (lf 31339772796967)))) (node (node (node (lf 11208302727) (lf 66524816023593) (lf 199018852991018) (lf 11208302727)) (node (lf 5838659603) (lf 15638012103) (lf 3162371) (lf 5838659603)) (node (lf 12081004712) (lf 14363033811) (lf 3408207) (lf 12081004712)) (node (lf 96768768655502) (lf 9150593986187843240136) (lf 1884262) (lf 96768768655502))) (node (node (lf 10403045515) (lf 12953559213) (lf 13577380161132188794928) (lf 10403045515)) (node (lf 48932092846101) (lf 1679437) (lf 3375385) (lf 48932092846101)) (node (lf 819750800968704134) (lf 14564368533) (lf 3539291) (lf 819750800968704134)) (node (lf 864788446912544936) (lf 15101304989) (lf 126454307012636) (lf 864788446912544936))) (node (node (lf 113811198697607) (lf 178126521466952) (lf 8121131093) (lf 113811198697607)) (node (lf 8117288054694580748428) (lf 1504246261309063238) (lf 3408175) (lf 8117288054694580748428)) (node (lf 385067) (lf 118761685827734) (lf 3375473) (lf 385067)) (node (lf 7852171315) (lf 1013430876934635680) (lf 136352327729216) (lf 7852171315))) (node (node (lf 1220629) (lf 113812943986823) (lf 16712106200) (lf 1220629)) (node (lf 35736342732825) (lf 123709085573325) (lf 3473723) (lf 35736342732825)) (node (lf 15906349229) (lf 123709622509781) (lf 3416479) (lf 15906349229)) (node (lf 1396146674501730326) (lf 66528037642313) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204359) (lf 12282380438) (lf 136904835915977) (lf 1204359)) (node (lf 117110136348821) (lf 127008023044231) (lf 2007229) (lf 117110136348821)) (node (lf 123708011454621) (lf 132506252353741) (lf 3350935) (lf 123708011454621)) (node (lf 1360113478899417126) (lf 123709622509721) (lf 3473791) (lf 1360113478899417126))) (node (node (lf 11208417415) (lf 21072674866) (lf 1639371844329504812) (lf 11208417415)) (node (lf 100615582834835) (lf 15638143177) (lf 3326211) (lf 100615582834835)) (node (lf 10846928735012546469894) (lf 6241820755) (lf 3408215) (lf 10846928735012546469894)) (node (lf 62126769446959) (lf 23220420690) (lf 105563317338136) (lf 62126769446959))) (node (node (lf 13624500363) (lf 35738222010417) (lf 132506789224625) (lf 13624500363)) (node (lf 972865490711134356) (lf 7315628109) (lf 3473695) (lf 972865490711134356)) (node (lf 3288670247) (lf 48934106488855) (lf 3539297) (lf 3288670247)) (node (lf 1466419) (lf 12987084341976316444704) (lf 113261912113206) (lf 1466419))) (node (node (lf 3422740499) (lf 1630279) (lf 136355885252788) (lf 3422740499)) (node (lf 19193397270) (lf 114363102478534) (lf 3211569) (lf 19193397270)) (node (lf 1417261) (lf 53332287348809) (lf 3424627) (lf 1417261)) (node (lf 12685058227) (lf 1612345848116068390) (lf 136353267253326) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 66524279136309) (lf 1117024664621465768) (lf 1543626759)) (node (lf 1237015) (lf 5436416071) (lf 3129472) (lf 1237015)) (node (lf 123158188531868) (lf 1728595) (lf 3547567) (lf 123158188531868)) (node (lf 97318524510375) (lf 136904298930389) (lf 1277980) (lf 97318524510375))) (node (node (lf 109962438189190) (lf 4362575925) (lf 131957301805228) (lf 109962438189190)) (node (lf 118209782161559) (lf 5302231115) (lf 3514795) (lf 118209782161559)) (node (lf 127005338443943) (lf 7852499029) (lf 3539287) (lf 127005338443943)) (node (lf 106114751783085) (lf 6510321749) (lf 126454038577176) (lf 106114751783085))) (node (node (lf 3154239499) (lf 11806492703664571285536) (lf 132506722107568) (lf 3154239499)) (node (lf 10470252690) (lf 14832771277) (lf 3195173) (lf 10470252690)) (node (lf 7046897705) (lf 1540278906820018198) (lf 3342697) (lf 7046897705)) (node (lf 3691405331) (lf 123709890961569) (lf 131953610063926) (lf 3691405331))) (node (node (lf 12013707411) (lf 56630687948871) (lf 66527500640313) (lf 12013707411)) (node (lf 1318945) (lf 113813011087502) (lf 3424567) (lf 1318945)) (node (lf 7315365933) (lf 66526426882073) (lf 3342709) (lf 7315365933)) (node (lf 16443220149) (lf 15571148966) (lf 136353804124246) (lf 16443220149)))) (node (node (node (lf 4764917767) (lf 66524279136281) (lf 7315677259) (lf 4764917767)) (node (lf 5838675991) (lf 7047159881) (lf 8657969249) (lf 5838675991)) (node (lf 1417385) (lf 5839151123) (lf 3342661) (lf 1417385)) (node (lf 792729753094504590) (lf 123709622395033) (lf 1687630) (lf 792729753094504590))) (node (node (lf 9597722763) (lf 106115557138589) (lf 70926083956785) (lf 9597722763)) (node (lf 963853893275631750) (lf 614411) (lf 3244303) (lf 963853893275631750)) (node (lf 127005875364007) (lf 14295916693) (lf 3440987) (lf 127005875364007)) (node (lf 132504104607919) (lf 123709890928797) (lf 105563585773596) (lf 132504104607919))) (node (node (lf 5301985295) (lf 12953551008) (lf 203417436438578) (lf 5301985295)) (node (lf 10478164998020239958036) (lf 1695823) (lf 3326245) (lf 10478164998020239958036)) (node (lf 15637749897) (lf 118761685926086) (lf 3178861) (lf 15637749897)) (node (lf 12081062034) (lf 123709823844512) (lf 123158187999296) (lf 12081062034))) (node (node (lf 12013756563) (lf 12027736546106405347334) (lf 136905641238745) (lf 12013756563)) (node (lf 4362346521) (lf 62128917192783) (lf 3359035) (lf 4362346521)) (node (lf 12685025453) (lf 53332287234073) (lf 3449251) (lf 12685025453)) (node (lf 31339772796951) (lf 62129454243913) (lf 131956831289446) (lf 31339772796951)))) (node (node (node (lf 13355786375) (lf 66524816023577) (lf 199018181902378) (lf 13355786375)) (node (lf 3691175943) (lf 13490512009) (lf 3187075) (lf 3691175943)) (node (lf 1368103) (lf 117661972979858) (lf 3457359) (lf 1368103)) (node (lf 96218677297294) (lf 8265118743802991411352) (lf 1966192) (lf 96218677297294))) (node (node (lf 11476787339) (lf 12953559197) (lf 13577380161131920359472) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 5436448843) (lf 3522845) (lf 84628054252200188107210772)) (node (lf 1035923583082487942) (lf 14832803989) (lf 3318163) (lf 1035923583082487942)) (node (lf 1080961229026328744) (lf 14832803997) (lf 131951865233436) (lf 1080961229026328744))) (node (node (lf 95667109314694) (lf 1679561) (lf 66528305913909) (lf 95667109314694)) (node (lf 8117414157133615939724) (lf 1504246261309063182) (lf 3440943) (lf 8117414157133615939724)) (node (lf 352267) (lf 118211594469526) (lf 3457393) (lf 352267)) (node (lf 4094107701) (lf 843875) (lf 117661569302606) (lf 4094107701))) (node (node (lf 46732801122323) (lf 127008023060679) (lf 136905574121688) (lf 46732801122323)) (node (lf 53330676293661) (lf 132505178595533) (lf 3506491) (lf 53330676293661)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3359103) (lf 8707709976289488486540)) (node (lf 1396146124410372118) (lf 13282196226605859799080) (lf 1396146124410372118) (lf 1396146124410372118))))) (node (node (node (node (lf 1204363) (lf 12282282134) (lf 136904835915945) (lf 1204363)) (node (lf 954848893111279762) (lf 963883583378350214) (lf 1941725) (lf 954848893111279762)) (node (lf 123708011454617) (lf 132506252353737) (lf 3375425) (lf 123708011454617)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3506559) (lf 1360113478899417102))) (node (node (lf 13355901063) (lf 21072674858) (lf 16175177933) (lf 13355901063)) (node (lf 118207768879251) (lf 15638012041) (lf 3350935) (lf 118207768879251)) (node (lf 10847144907794660253702) (lf 7852433491) (lf 3424599) (lf 10847144907794660253702)) (node (lf 62126769446957) (lf 23220420682) (lf 113259898847256) (lf 62126769446957))) (node (node (lf 112711552966797) (lf 35738222010401) (lf 132506990739664) (lf 112711552966797)) (node (lf 972861642219094152) (lf 14027432139) (lf 3490079) (lf 972861642219094152)) (node (lf 3825541159) (lf 1540279456911474758) (lf 3424615) (lf 3825541159)) (node (lf 3691421747) (lf 12987084341976316379168) (lf 117659958689846) (lf 3691421747))) (node (node (lf 5570224147) (lf 47834058006599) (lf 2039929) (lf 5570224147)) (node (lf 19193397262) (lf 936862535504150670) (lf 3391797) (lf 19193397262)) (node (lf 3288703019) (lf 66526963769431) (lf 3178869) (lf 3288703019)) (node (lf 12148170901) (lf 1612345298024710182) (lf 123159664394326) (lf 12148170901)))) (node (node (node (lf 2617368583) (lf 35737953558569) (lf 1080992019110232232) (lf 2617368583)) (node (lf 1677910035) (lf 5973286983) (lf 8658034801) (lf 1677910035)) (node (lf 123158188531864) (lf 5839167571) (lf 3178821) (lf 123158188531864)) (node (lf 97318524510351) (lf 123709622493337) (lf 1425454) (lf 97318524510351))) (node (node (lf 1138699) (lf 4362575917) (lf 1974385) (lf 1138699)) (node (lf 118209782145171) (lf 647243) (lf 3547567) (lf 118209782145171)) (node (lf 100616656707719) (lf 14564368595) (lf 3211609) (lf 100616656707719)) (node (lf 132503030849709) (lf 6510321741) (lf 131951596797976) (lf 132503030849709))) (node (node (lf 5301723147) (lf 11806492703664302850080) (lf 6644457523) (lf 5301723147)) (node (lf 10470252682) (lf 15906513101) (lf 3227941) (lf 10470252682)) (node (lf 11879653543) (lf 119311441748119) (lf 3391851) (lf 11879653543)) (node (lf 450611) (lf 123709890896033) (lf 136351656640566) (lf 450611))) (node (node (lf 10403111059) (lf 47834057990151) (lf 13872528070710125199448) (lf 10403111059)) (node (lf 2214830105) (lf 1712209) (lf 3473719) (lf 2214830105)) (node (lf 11879686315) (lf 66526963769429) (lf 3252619) (lf 11879686315)) (node (lf 1098981675319574676) (lf 15503769766) (lf 126458870415456) (lf 1098981675319574676)))) (node (node (node (lf 4765048839) (lf 66524816023605) (lf 199018853187658) (lf 4765048839)) (node (lf 47832447000599) (lf 14027399367) (lf 8657969217) (lf 47832447000599)) (node (lf 1482921) (lf 5839151123) (lf 3162439) (lf 1482921)) (node (lf 96768768688294) (lf 136904298930329) (lf 1753174) (lf 96768768688294))) (node (node (lf 11476770955) (lf 12953559221) (lf 13577380161132188991568) (lf 11476770955)) (node (lf 963870385950048390) (lf 113813212455051) (lf 3277077) (lf 963870385950048390)) (node (lf 127005338427527) (lf 14832836821) (lf 3473755) (lf 127005338427527)) (node (lf 132504104607917) (lf 15101305037) (lf 113260167282716) (lf 132504104607917))) (node (node (lf 9961593105863866925062) (lf 106115489988768) (lf 203416228479026) (lf 9961593105863866925062)) (node (lf 10478164998020239958028) (lf 44535523139599) (lf 3162407) (lf 10478164998020239958028)) (node (lf 1400875) (lf 118761685926038) (lf 3342701) (lf 1400875)) (node (lf 12215279762) (lf 123709823778976) (lf 126456722931776) (lf 12215279762))) (node (node (lf 14161240211) (lf 118211393167559) (lf 136905574121688) (lf 14161240211)) (node (lf 6509830169) (lf 62128917192781) (lf 3391803) (lf 6509830169)) (node (lf 11879686285) (lf 66526963769369) (lf 3187075) (lf 11879686285)) (node (lf 1396146674501828646) (lf 62129454243881) (lf 136354877866086) (lf 1396146674501828646)))) (node (node (node (lf 10134610055) (lf 4094058539) (lf 1941613) (lf 10134610055)) (node (lf 5838659591) (lf 14564335817) (lf 3195139) (lf 5838659591)) (node (lf 56628003282983) (lf 14228807826) (lf 3490127) (lf 56628003282983)) (node (lf 1450033) (lf 9150562459341049888920) (lf 2031736) (lf 1450033))) (node (node (lf 13624270987) (lf 12685058205) (lf 132507057856721) (lf 13624270987)) (node (lf 119307817394327) (lf 6241755211) (lf 3359007) (lf 119307817394327)) (node (lf 1035927981128999046) (lf 16443416725) (lf 3375457) (lf 1035927981128999046)) (node (lf 1080969475564880044) (lf 14832738461) (lf 136349911810076) (lf 1080969475564880044))) (node (node (lf 113259295359110) (lf 1745097) (lf 1675405039931916340) (lf 113259295359110)) (node (lf 8117414155484147122316) (lf 1504246261309030414) (lf 3457327) (lf 8117414155484147122316)) (node (lf 96218878664843) (lf 1777753) (lf 3482023) (lf 96218878664843)) (node (lf 3825639445) (lf 1892455) (lf 123159127523406) (lf 3825639445))) (node (node (lf 10182981059645284720658) (lf 127008023109831) (lf 16712007896) (lf 10182981059645284720658)) (node (lf 53330676293657) (lf 123709085573321) (lf 3522875) (lf 53330676293657)) (node (lf 1433647) (lf 119311441764505) (lf 3383707) (lf 1433647)) (node (lf 100617327796375) (lf 136905372803303) (lf 100617327796375) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ee2c781a50b25 0xba22fec29f04c5 0x222ffc2ed052e 0x15fc25f40ab8156) (w 0x18062ba84dc897f 0xfcc2f946038a8e 0xddc2d646058bde 0x18262bf85068c0f)) (q (w 0x17e42f883770b5d 0x183607c80e48c17 0x17ba285c4af0a15 0x15ca303c5f70c0e) (w 0x142628485738aea 0x11ba1c4c38904c5 0x7c004460f87e6 0x3a425f853e8c23))) (q (q (w 0x12c42be848c8c27 0x15f230ac5710963 0x185e246853f0afe 0x15fc27a46198792) (w 0x1526255854889eb 0x1854307461b87ce 0x187615084128c2b 0xbaa30fc1510825)) (q (w 0xfc0044621803e 0x189616385fc8c47 0x15fc2ad462785d6 0x12bc26446298afa) (w 0x18ae09081848993 0x16f2316c1a5049d 0x161c246462f8762 0x18ce26384ad0c63)))) (q (q (q (w 0xbaa31ac2310b79 0x234102463784ca 0x18ee07c80e68c73 0x61a313c62705d9) (w 0x3e42cc463d82b6 0x11b6236843c8c7f 0x14fc2ad824f0792 0x84c0fb46418a0e)) (q (w 0xa6c1f484108c87 0xa5c14f835a8c8b 0x13d627a85068c8f 0xfb2324c32f0c49) (w 0xe2c23f464b826a 0x193e2a185408c9b 0x96228ec55f0a39 0xc1c1ec46518372))) (q (q (w 0x147e2a1851e8ca7 0x6e432ac2370235 0x96412a865782ea 0x12a625484ec8cb3) (w 0x14fc298c57f0a61 0x19762bd84f68cb7 0x1564268465f8982 0x1fe03f8113096e)) (q (w 0x135412d84a70a29 0xecc17f8262896f 0x19861ea83d9076e 0x1232331c27f05c9) (w 0xbec1eb45838b06 0xe541c78263076e 0xecc13146658cc2 0xdfc1c44667876e))))) (q (q (q (q (w 0xe2625584de86ff 0x33606780070199 0x98a067c1fb0b85 0x15fc274466985f6) (w 0x13c625684f089d3 0x130c293c5750a4d 0x148a336c34b0cd7 0x12a426145238afe)) (q (w 0x138e25784e28aff 0x8ec337c1ad04ad 0x148e291853e8ce3 0x11ea339c4ad098d) (w 0x84c2f946758716 0xf1a33bc5c90baa 0x46a33cc4ad0a82 0x6b408d467b8362))) (q (q (w 0x62425684e08cfb 0x143c12d44ad898e 0x44c25384d4898f 0x13560d8867c894f) (w 0x13aa33ec1b504a5 0xc1c333467f8cba 0x1a0e2bd85328d03 0xc141e946858a4a)) (q (w 0x1184204866704c6 0xbaa343c47b08fe 0x124c2f6468984fe 0x123c24b85da8d17) (w 0xb7c28e84c48d1b 0x175424885da8d1f 0x126424985f28d23 0x12442e746918d22)))) (q (q (q (w 0x152429446938b92 0x13b630084ec8d2b 0x11fc0f681530235 0x95a300c17508f6) (w 0x180234bc23b036e 0x41c12a8259072e 0xcf406c808a8c03 0x1a3c07440d983d6)) (q (w 0x131407441eb8bc6 0x17219ec4df0956 0x137e17582e5007e 0x3a2347c1e50405) (w 0x1a406c466d8cda 0x36609a819c80d3 0x123412686090af9 0x182611885ba8afb))) (q (q (w 0x22a34cc3f307c9 0xcf40c4408b83ce 0xc6618c8356867b 0x112c22482a10821) (w 0x1a760f481d48d37 0x1a7e09581b10335 0x3a22c3c5430b0d 0xa9422646a18c66)) (q (w 0xb1c18546a3853e 0x1a9617582ed053e 0xc2a255c4ab0ab9 0x15922aec25f04c2) (w 0xb1c15c46a78aea 0x1122354c2eb05da 0x15c423946ab883e 0x1abe2bb849a8d5b)))))) (q (q (q (q (q (w 0x1ac608980010996 0x112a359c57b0ac5 0x16400446b5833e 0x71410046b780b6) (w 0x126c00046b9823a 0xa5c145449b893a 0x1aee01382ea893b 0xba235ec3890309)) (q (w 0x58a24ec2ed093a 0x15ec26d46bf82de 0x66a27bc4f70d83 0x16c235fc19d0d7e) (w 0x1702361c2110426 0xc0413145c182b6 0x12be25784fe8d8b 0x4f227fc67f03ed))) (q (q (w 0x11a4228467f829e 0x1b1e19c846488d3 0x154a2b1c6c10ac5 0x5d40cc45538abe) (w 0x53c0cc455f82e2 0x1b260e782248d83 0x153a365c15b0835 0x1b36275854f8af6)) (q (w 0x10b2367c30105d5 0x15d42a844438886 0x159620e85518aca 0x46a368c4af0445) (w 0xc0c1e946d38476 0x1b5e0d2859c8dab 0x81236cc5fb0b39 0x8542ed46db838a)))) (q (q (q (w 0xd5c14c82888dbb 0x9dc1ad46df86ba 0x15d42a346e18702 0x15d60ea82048a8f) (w 0xd72371c27f05d9 0x98a372c0250052 0x4640e146e7866e 0x1926324835a8dd3)) (q (w 0x111c22581530821 0xdec1c082628dd7 0x1bbe140835c8ddb 0x1ad2378c39304c5) (w 0xcc413146b5883e 0x70408a81be8de7 0x7061ee85d6837f 0x19a237ac5530835))) (q (q (w 0xc0c17246f785fe 0xbfc17d86f28df3 0x4357850e8df7 0x734358450f84b6) (w 0xc1c13141c7838e 0xf6416683d4839b 0x1abe1f88478860f 0x95225bc4b70225)) (q (w 0xa1a37ec25902ea 0x150c2b046ff8532 0xec01080088ac3 0x1c0e04a80e48e03) (w 0x1302382c1d30409 0x185c1e247078af6 0x1c2634185808c2f 0xab615682b10a1d))))) (q (q (q (q (w 0xac6381865f044d 0x11ba385c30907a5 0xffc226446f88b2 0x1c3e08082548e1b) (w 0x98a299c7070a65 0x1bc21cac395071e 0xc140e646f1871a 0x240af811a839b)) (q (w 0x98a383c137025a 0x1c4635184490856 0x672389c27f06b9 0x8426f46c18d82) (w 0xec174471585d6 0x196c1e247178086 0x15842a0465b874a 0x13c6278852a8a83))) (q (q (w 0x15fc0fc456183f2 0x1c6e17983c88e33 0x161e24685870a55 0x1604246471d8696) (w 0x145628a825a8b03 0x14aa332c1070cc9 0x28438e452b8a86 0x1c8625785888e3f)) (q (w 0x13ca391c48d0452 0x7e42c484f38a1a 0x9c1ab4725891a 0x8c172472786aa) (w 0x7c176472985d2 0x1cb608382548e57 0x11fa397c4f303f9 0xa241aa473186be)))) (q (q (q (w 0x1ca414547338e4e 0xe0c23d473585ca 0x1ce61c183d28e6f 0x80c10280250279) (w 0x1cf605080e48e77 0xf82314c6290919 0x1cc102473f87e6 0x1d0e203847e8e83)) (q (w 0xa1a3a2c13107d9 0x1d1e1f583ed0052 0xfba3a4c28307dd 0x11da30fc3eb0c3e) (w 0x84175474b87fe 0x1d3e0a8840e8e9b 0x14e2289c51304b5 0x1c8424645398a86))) (q (q (w 0x1c8605081f88a87 0x8923a8c2610611 0x6dc08d45438a86 0x1d5611582528ea7) (w 0x1c2624687090749 0x111a3abc27f06a9 0xcc4385475987fe 0x1d6e13282de8e17)) (q (w 0x1b62036c06d0115 0x123c307408b8486 0x190624986408c1f 0x2251c4a30001) (w 0x127c00044a5894a 0x62508000893f 0x44a250c4cb0225 0x133c08944cb899a))))))) (q (q (q (q (q (q (w 0x133e2688112899b 0x78a089c4d30225 0x144412d41e389ce 0x13462c4848c84b7) (w 0x78a246c5850919 0x143425e41e38af6 0x134e2bb8516897b 0x135a259c5770965)) (q (w 0x15e424f44d78aee 0x132e2bc84ca893f 0x212dc57904b5 0x15bc26640018ade) (w 0x133e2ac84ce899b 0x144a251c53d0945 0x141425244e78a7a 0x14160a88644894b))) (q (q (w 0xac2221c2cf0885 0x7bc08d42b181de 0x144616483d28a1b 0x92a289c6830751) (w 0x12c428345178462 0x156621386ea8a7b 0xae22b7c4290235 0xbac1728577807e)) (q (w 0x15ee2a9848c8af3 0x27c2c2c09b0949 0x191634185808b13 0x93a36cc0730639) (w 0x1424239475d8a7a 0x111c0cf83f1049e 0x5d40dd45098896 0x1d860a782028ebf)))) (q (q (q (w 0x18c43b1c67301c9 0x14f629e824a8ecb 0xfc001828b05d5 0x1cd43b4c2b90ecf) (w 0x1db60e286388ed7 0x99e13782670559 0x14a2137c4e70a95 0xf741a384170aa6)) (q (w 0x152e18982af04da 0xd2e1a5804b0c6d 0x6ae26584e50355 0x6f2272c2350235) (w 0x18de12c825502ea 0x2223a0c0790e81 0x1ae07080dd00d6 0x111a044c02306b9))) (q (q (w 0xefc13140e187e2 0x129c2ab43bd877a 0xd54039831e8edf 0x10041f5477186b6) (w 0x1dd613e83ea8ee7 0x1dde14d8297088d 0x1de616182bf05b5 0x46a3bdc0730011)) (q (w 0xafc20b477d847e 0x1b406342bf858a 0xfbc14d83ec8eff 0x38607083e08f03) (w 0xf5a142c28506b5 0x9b41a34783839a 0x32403480ca8f0b 0xdec1ea406984aa))))) (q (q (q (q (w 0xa5c3b840cb8f06 0x9f43b8478784be 0xc3422a427d84be 0x1aae0cf86aa8f13) (w 0x18c23c5c1d108a9 0xa409d46798cf2 0x98a3c6c3ed07d6 0xdf4131478f8812)) (q (w 0x10141f54791870e 0x1dd620287748f27 0x1e561f582990e8d 0xe661cc839104c5) (w 0x17f23cbc3ff08fd 0x11fa166c337059a 0x74435845fd8812 0x1e6e23184788f33))) (q (q (w 0x1e762c186a708a1 0x1ce23cfc4630235 0x1e123d0c2c70592 0x161e2c387a38626) (w 0x13923d2c09301c9 0xfaa3d3c70f0472 0xa6439a47a984fe 0xf741f047ab85ca)) (q (w 0xa04310835a8f5b 0x1ebe230847a8c43 0x1ec620583ff0279 0x114422b81db08bd) (w 0x1146230826283b7 0x31a23ec45908f9 0x1ece1458027003a 0xd241a3801504e9)))) (q (q (q (w 0x97c13b877084eb 0x1ede01e82e88f6b 0x195228cc25b0a31 0x6a425347b98476) (w 0x8409d47bb834e 0x1b9e16486e68f7b 0x1b123dfc2cb088d 0x15dc17546c585fa)) (q (w 0xe6a2bbc27f0cc6 0x15e21cdc25d04c2 0x188c17247c184ee 0x1bca310c62105d6) (w 0x12d402b46238592 0x114423d46f38002 0x10dc2a083c88f87 0x1f160ae841c8a83))) (q (q (w 0xc7a3a4c1390e91 0xa9430f47c7865e 0x9e43c947c987d6 0x1f2e0a7813a8f27) (w 0x93a3e6c2cf04c5 0x141c1e484730866 0x160c258864f0ae6 0xc4c1a444338c62)) (q (w 0x1f3e189834688e7 0x15e23e8c3f30879 0x71410147d38532 0x1f4e12e87d28fab) (w 0x199a3ebc46308f5 0x1f661ec83d70726 0x111a3edc4af044d 0x122a168c26305a2)))))) (q (q (q (q (q (w 0x111c0a984750ebe 0x1f7617d86f08ebf 0x111a3efc4a30ad5 0x67c12947e188ea) (w 0x45c08c81bc8fc7 0x1dee012877a8fcb 0x1fa3f3c28106b5 0x2ec19581df00c6)) (q (w 0x3541d2814902d6 0x14c4125824d01ae 0x151429f850b097a 0x8742e740638462) (w 0x2ee3ad835a80ff 0x3561ad832f0c4d 0x98a06bc6ef0502 0x44a0b5c3b9076a))) (q (q (w 0x1f2a0d0c1a10346 0x196a0efc0210322 0x6bc0cc432b8762 0x14c602c82ec897b) (w 0x6722a2c32f0639 0x19b232dc6c1027e 0x4b41f6466d812a 0x1b6619786d88eb7)) (q (w 0x1a161d48685068d 0x18c23e5c23504a9 0x54409f47e98932 0x1fb60ba844a8fd7) (w 0xd6a070c54901c1 0x1a6a3bdc3550ef6 0xd6a3f7c115035e 0x5cc08d47f18f8e)))) (q (q (q (w 0x192632482ea8fe7 0x1fd60d681b10f3d 0x4ea3fbc135040d 0x4ee1f583ef02a2) (w 0xd6a06ac0d506b9 0x1fe614086ef065e 0x88a27fc4ff0449 0x9fc1f744f789ee)) (q (w 0x4ee13f813a8ff7 0x81c09e81170ae9 0x48c08f86b08aeb 0x48e0e78454823f) (w 0x1152139c51904e5 0x138c0c245198d66 0x1ffe0e781f68ffb 0x9fc37186490e25))) (q (q (w 0xa9414d835a8c93 0x13de27b818a9003 0x200e010802307dd 0x1f52402c3a106ad) (w 0x12bc0c28223023a 0x9ec36747d589c6 0x201e1ff83ec8d9f 0xf541ec83b50ded)) (q (w 0x202e13c86669013 0xa2a406c29b0515 0x1024223480f8532 0x204e02a85949023) (w 0x150624a82f50a81 0x164a40ac0550d41 0x1b44268463f8c7e 0x66438081968da3))))) (q (q (q (q (w 0x205e198831e8e03 0x82609980a90411 0x174a143c781050d 0xc7240cc5d704da) (w 0x10a43f7481b8662 0x20064008410903b 0x201240fc2af05b5 0x201612e8261063e)) (q (w 0x66a410c3dd0b95 0x1d3a09bc803026e 0x208e23c847b054a 0x10e2412c2f5078d) (w 0x209e0d2843987e6 0xb72414c3ff0891 0x20ae15786310a3e 0xe9a416c1cd07a5))) (q (q (w 0xccc37b482f855e 0x1dc400282889063 0x56c20c4833863e 0x20de20383ec906b) (w 0x34241cc40504c5 0x904245483b8086 0x186c246483d877a 0xc4c1d2461b87ba)) (q (w 0xd9c1b685aa907f 0x16c41b485f29083 0xddc2d448419082 0x6c412c48438bce) (w 0x7a403c81d4908b 0x103c2228198908f 0x97c3a848498542 0x210442185ec8ea3)))) (q (q (q (w 0x169c1b485dc9083 0x212e0f482029087 0x11ec1ab88470409 0xd5414d8732909b) (w 0x6b411d8252909f 0x214e01e819690a3 0x81c101807103a9 0xecc216848a90ab)) (q (w 0x214c0cd485784c2 0x9741ca865290a7 0x216e181881290b3 0x21760a981510335) (w 0x2036406884905d5 0x212612e82b90bfd 0x1bda42fc0ef0f49 0xf62430c3d706f6))) (q (q (w 0x5e422148638dda 0x1b661a786d88887 0x1f2a432c077102d 0xc0440847cb8202) (w 0x1e1e14f87868603 0x1f4a433c0ef0e05 0x125441247d3853e 0x209e2478826904b)) (q (w 0x142230ac48f0c29 0xe1c3da45098926 0x1b06360880c870f 0x2223dac1730859) (w 0x4cc1034089803e 0x21a60b684b6901b 0x12da435c3dd07c5 0xfa43f544b78842)))))))) (q (q (q (q (q (q (q (w 0x8dc12947eb8052 0x58a437c11b10db 0x21ce022887182e6 0x21c60cb885310e1) (w 0x4f243ac30d0dbd 0xd6a43bc1d5000a 0x4ac34d42898512 0x7c1034879826a)) (q (w 0x21f605f810a90f7 0x127243fc1351045 0x1e6c08d4881808a 0x221643f82069107) (w 0x104a443c5270f9d 0x1c2a209c3ed0f02 0x128a385c25f04c2 0x136409247818066))) (q (q (w 0xa1e14383ee9113 0xea2445c4730bcd 0xabc20e488d855e 0x214c00f805e911f) (w 0x6e412948918336 0x225605682049127 0x11c244bc1b104a5 0x9c103447187e6)) (q (w 0x226e1a880b49133 0x11ea1b6c36d08e5 0x95244ec461066e 0x8443d489f8216) (w 0xa8414f847e90f7 0xe0c1cb80b49143 0x2296099819c9147 0x962453c0af0409)))) (q (q (q (w 0x73c0fc48a9820e 0x22b60ad81849157 0x19740ad81cf0451 0xf8a457c8ad09b6) (w 0x172c1ee88ad0c06 0x4842cd48af915e 0x22be45788b18b22 0x21a459c1d30405)) (q (w 0x163a043c1ef0182 0x1ec445940c1915e 0x42a0f7c0050236 0x39a3d8c2070152) (w 0x22be40984ad895a 0x67c39487b1023a 0x3040f7800901da 0xffc22283f1033e))) (q (q (w 0x11e420483bd0dce 0xf342c78893036e 0x94c12a848b08f6 0x21f42ba40c18cfa) (w 0x7bc0eb808683df 0x30400180070236 0x10241ff83cd077a 0x122c44e847908f6)) (q (w 0x224c12981b704aa 0x110423c40878cfa 0x114a043c253010e 0x73c1ee88350aa2) (w 0x75e1ff878c8183 0x7be22985630309 0x6dc449879f010d 0x15463dc808784a6))))) (q (q (q (q (w 0x130432e815b0445 0x121423c456381ce 0x21e2a880870816 0xf522a8c2af0bbd) (w 0x1b340fb47b18cce 0x73c1ee8121106a 0xb04193826e8d9b 0x114c148814b07fa)) (q (w 0xf8c1f3841d08ae 0xf740ad86cd030a 0x13bc2a985490712 0x73c0fb84eb0d66) (w 0x24c2d4426f8242 0x124433c44eb8142 0x20d4349857a89df 0x1862349c3dd0d9a))) (q (q (w 0x1a4c2f746cd8922 0x840b181988d27 0x15fc42f487d8006 0x2542e3489d8ffe) (w 0x1122275c4eb0b46 0x3dc2cc45c78912 0x61427687fe916b 0x17242f7815b0242)) (q (w 0x94a276c6930d56 0x11ac1f145c78b8e 0x13741c48547091a 0x484276818508d7) (w 0x17cc2e485ef07ba 0x163c0bf878d02b6 0x1a4e32a825489db 0x41c355c23704a9)))) (q (q (q (w 0x11ac45648b78236 0x1974114446b8242 0x17040e7818509b6 0x11ae09083dd08d6) (w 0x17dc10a88b70b59 0x48444e446b88d6 0x4142c5858d0b36 0x163c2358693020e)) (q (w 0x67c0dc81b7036a 0x13b42c880870b8e 0x6e40cf80870f1a 0x106a235c5c7036a) (w 0x111c174841f0556 0x18f4025885b1026 0x8a427d83890aa6 0x6d42c7819f02b6))) (q (q (w 0x6d439d81c50b8e 0x39a20dc5c70372 0x56c11444ed8ce6 0x22b426d865d113b) (w 0x6d42c783ed023a 0x171a45cc5c7033e 0x216c19e46578cae 0xe7c19d850c9177)) (q (w 0x12041e9829906a2 0x41c45d8447090e 0x23432b825501da 0x47445c81c5040a) (w 0x21c20d83ed07d6 0x6d42c781b7033e 0x11ac2cc85c70372 0x11ae3fe84d08837)))))) (q (q (q (q (q (w 0x7140e782030b21 0x56c0c28229023a 0x1604268865d09c6 0x163c2cf8491033e) (w 0x21c2e381b50836 0x143605081fa8837 0xcf232bc1a50499 0xc4c09147fd80aa)) (q (w 0x1b5c2fd85d88247 0x125c24985f88bf7 0x22e61dc83948daf 0x1c6a45dc2130eb9) (w 0x2a4103471b86e6 0xfee1fd8514917b 0x6140c3800f0251 0x4e00981268253))) (q (q (w 0x21761f6885d0825 0x4a625084d70251 0x49e25084d7024d 0x66245fc5530831) (w 0xffc23c48c180b2 0x23161cb847a9187 0x1342096c12d106d 0x9c424d47db8fb6)) (q (w 0x27424d48378942 0x232617d8394918f 0x65a153c2a70059 0x1bdc1e948cb823a) (w 0x233e1d883a4919b 0x117a468c0310de5 0x135c2504327864e 0x135e22c878888bf)))) (q (q (q (w 0x1e263c1838d07a9 0x234e1eb84430915 0x19e246ac48f08e1 0xa441fe48d78762) (w 0x1ac2148c3e307ce 0x231a1fec099013a 0x56c36848c78132 0x1bdc37883d88da3)) (q (w 0x1bc21dac3b50772 0x23661eb83d90772 0x115a46dc4610d89 0x128a193c453064e) (w 0x1132251c051009a 0x14bc1bc48dd8606 0x10ac3c7437984b6 0x115a215c44b089a))) (q (q (w 0x58c0cb452f87ba 0xa9423d478f90a6 0x237e3cd8463081e 0x10923b7c76f0849) (w 0x155c21248e18582 0x15407348e38582 0x1b2e15786ca91cb 0x81a473c12b10a9)) (q (w 0x84c2d948e9811a 0x184e30983c891d7 0x604476c19b0b1d 0x6060cf804b023a) (w 0x1cf2477c1970b1d 0x20a2478c0a10e32 0x167a0bdc17b02ea 0x20542ca48f386ce))))) (q (q (q (q (w 0x172c1ff85cc91eb 0x165417a859c91ef 0x1b0c03f85a291f3 0x1b0c36e85a480ff) (w 0x1b0e1a084ea8b47 0x3a206cc0d90b1d 0x15f2074c09500aa 0xd0c1d246dd834a)) (q (w 0x19ac23948fb8a72 0x18a6314843c8cd7 0x23f62cc84990b25 0x12e247fc14f0f19) (w 0x1d92051c0a3093e 0x12e630b863111f6 0x164247dc8f90c31 0x92c480c59f0426))) (q (q (w 0x155624d85549207 0x24162f384990ba5 0x1632483c4990b31 0x4c442a49098462) (w 0x243608e82069217 0x19e434182bd074d 0x2152487c3af0b02 0x69445d491182a2)) (q (w 0x125c36e49138926 0x24560e785428dbb 0x16fa48bc8130b1d 0x84c2f248eb91d6) (w 0xbcc30c49198b8a 0xc4c22b491b86ca 0xc3c287491d839e 0x247e07985b4861f)))) (q (q (q (w 0x1d62490c3b10b69 0xad41d44923884e 0x249e090886a924b 0x95a494c0a10b2d) (w 0x16323a9c6d30ea6 0x1dfc44a492b81e6 0x56c27b477f815a 0x24b631980e689ef)) (q (w 0x1d92497c2fd0895 0x6dc1294931811a 0x24d607b858a9267 0x179249bc26d0be9) (w 0x163249cc5a706ee 0x1c0c2c5493b8762 0x24fe3478854927b 0xd2a47ac09511e9))) (q (q (w 0x2542c186a10a4e 0x186447a82ef0697 0x1e5423f48f581ee 0x204c47c86129283) (w 0x23d61b488f48c27 0x94a4a1c2f50c31 0x18dc0de810b046a 0xffc4a042358232)) (q (w 0x11ae0ad846a9283 0x1c541ad832f0d89 0x187a389c71304fe 0x1f2613f87c904fa) (w 0x15d24a2c04d1259 0x1d063a082070052 0x1fea485c1171215 0x23430947138e26))))))) (q (q (q (q (q (q (w 0xccc3b8461381ee 0xd6a4a3c27f0eae 0x8ec499494984fe 0xeac237848a9267) (w 0x12fc2b9853f078a 0x94c22080e50986 0x167c32a841b07e2 0x11be48580871266)) (q (w 0x11ba25fc4b10d59 0xef4245446f811a 0x94c0f4889f0882 0x24cc102811b046e) (w 0x167a200c41b0802 0x11bc2004655810e 0x392200c3c11216 0x110420d446f811a))) (q (q (w 0x94c0f4848b0d5b 0x5442e3489f846e 0x754002813d0372 0x24c41028207113e) (w 0x5fc20086170756 0x1952200c0b901ee 0xe82200c40106ee 0xa661ab835d0532)) (q (w 0x94a1d0c3f3097d 0x171e101873b029e 0x1eba309c4010c25 0x189a32ac31f0db2) (w 0x1b4c12946d984fe 0x1b64025833d033e 0x19543ab837d046a 0x165c05787fb023a)))) (q (q (q (w 0x242c0bf808d0782 0x8d43e48596846b 0x23d407b80b90c26 0xcc424542358802) (w 0xc7c08c8237085a 0x1e442381d5100a 0x13ec0cf86bc8c27 0x1ee444e825302b6)) (q (w 0x47410281c51216 0x1f8c2354655840e 0x81c08e87b908d7 0x210a11ac2351216) (w 0x94c3b8819f0ffa 0x1214046811d07d2 0x118c230865510aa 0x19561af847f08f6))) (q (q (w 0x18f435ec4ed09c1 0x154129819f0da7 0x242c32a89390f72 0x165a32ac0f70172) (w 0x21023f1c47b128e 0x19541af87e30f92 0x23d405c83c1046a 0x140ea42358802)) (q (w 0x21540a8813d0e76 0x54623f847b08c6 0x18c4046851f0175 0x24e402a881505ea) (w 0xd7c1e0860b1082 0x5fc47d835f02a2 0x8d420080f70172 0xb9c15b87908177))))) (q (q (q (q (w 0x1a8417780090096 0x2c405783510c32 0x1a8232ac151011a 0x1454252809100a2) (w 0x18bc17c8455064a 0x186430b89450d66 0x53c129823d0b02 0x7543778061027a)) (q (w 0x116423188470576 0x81c0e288230f22 0x5442cb8655040a 0x158a048c17f01ee) (w 0x94c174822b0096 0x984003814f0572 0x1bbc14c8575027a 0x81410381c50c26))) (q (q (w 0x18641778765011a 0x2440bf83c10b2e 0xd5a048c0f70172 0x15ac0ed830d1262) (w 0x20d420e82c109ce 0x16041ee854f0d66 0x54442086070b82 0xd7c1b8837506ee)) (q (w 0x3dc05c83c10122 0x23d411a80bb02fe 0xb2c2bc40918802 0x2e613f86630896) (w 0x162a05dc7150ff5 0xd4437f40918122 0x71436840f7804e 0x5e40de41518406)))) (q (q (q (w 0x56c3ea84d0846b 0x1c1214cc22b033e 0x23cc2cb40a5814a 0x1f940f682528583) (w 0x31419a806c83db 0x1b6056889506ae 0x18a2062c0290279 0x21dc42a432587e6)) (q (w 0x53c0a844018e76 0x40438782590456 0x1c8a048c0910f4e 0x8140e2815182b6) (w 0x18c433980e5011a 0xfb2048c0911256 0x31a22ac13102a6 0xda42f544e7866a))) (q (q (w 0xda42cb45638b5e 0x5fc2fd43698b16 0x17060f886c28ad7 0x10e22fdc4970c59) (w 0xcbc3854439891e 0x18a6248871a8c27 0x1fc2316c4931175 0x185a044c0890046)) (q (w 0x10a4225462f9276 0x8dc3f282528cab 0x200408b89108d87 0x2442cc46d18836) (w 0x1c1604a858a8dff 0x18c4339893d0b2d 0x1c2e07686ff020e 0x95238ac6731279)))))) (q (q (q (q (q (w 0xe541ec471b8e16 0x162c077858c8f4f 0x1f8e1c787828fab 0x1b1c46947f187aa) (w 0xa6412c47fd87aa 0x104a14cc71b0e16 0x1c0c2d74413826a 0x1cfa2f5c5eb0e17)) (q (w 0x1c6e07283dd068a 0x16b2400c92b0b31 0x16c22f4c5e90e06 0x162a2f6c5ed0e06) (w 0x13921a5c5970696 0x96412a81b1035a 0x8e611c866e89cb 0x1f9442a814f0801))) (q (q (w 0x132440980e68cdf 0x45c47347e589a2 0x1bfe37f858e900b 0x204a036c38500d9) (w 0x1a26025885b0d12 0x2ee13f83030175 0x1f6a337c66f04a5 0x19bc115881582b6)) (q (w 0x1d8439d466f8b1e 0x1d8645a85aa8e77 0x23e2317c62f0b31 0x166430c82ef0696) (w 0xf821a5c0ed1082 0x18141ee80e5068a 0xb042f385f10bde 0x3b41a581010c5e)))) (q (q (q (w 0x160c2a386310ce6 0x165c04a87628583 0x25441f85a8812b 0x10e420f848b0756) (w 0x17a429c819f04a2 0x3b408386730bd6 0x160c2b9860f08b2 0x17ac40287b904a6)) (q (w 0x41c2f4848d0956 0x256318867301da 0x17a404a871b0b2d 0xb0408385eb0bda) (w 0x18c433980ed0cde 0x46a04ac5830a8e 0x211408d42c1900a 0x1aac33786710697))) (q (q (w 0x1aac1a54095812a 0x5413945738ce2 0xf741d680e507c2 0xbd417c859b07e6) (w 0x19cc30b86190586 0x16642c185470c62 0x2541a080ed0b3e 0x9ce33785730b3a)) (q (w 0x81c132811d0d31 0x162c05685a986b6 0x160c2a3837706be 0xdde04a82730b36) (w 0xf84132846f06b5 0x18c42c186730a8e 0xddc2f7860507ba 0x254076827306be))))) (q (q (q (q (w 0x115c35c83e686ef 0xd5c1ad830d04ca 0xdde1bb859e87cf 0x81c132811d0c35) (w 0x17d430580ad06b6 0xddc2b945e986be 0x19bc04a82730bd2 0x47447480e484e7)) (q (w 0xf343b843778d32 0x107c1bb848b04ca 0x21b442b819f0872 0x1164428811b046e) (w 0x185433985470956 0x3b43188583091a 0x254139859b100a 0xf9a139c59f0cde))) (q (q (w 0x1d943598547011a 0x166c1ee85810b06 0x9cc1af80ed012a 0x2562ce866f0ae6) (w 0x19cc076846f0da1 0x163c04a82990c62 0xdde355875284e7 0x9ce04a82730cb1)) (q (w 0xb021f3c0ed01c9 0xb060da881d10da 0x163a04ac09504e6 0x2543e482738fca) (w 0x15ce2c7829901da 0x95a139c7d504e5 0x95e1dd823d0ffa 0x1f2412b806d04e5)))) (q (q (q (w 0x163c14c86ab0dfe 0x104a036c0950ae6 0x1b604a806d100a 0x11bc38988e50bbd) (w 0xa6404884d10992 0x3b404a806d0b1e 0x95c344892c84af 0x1b42c7829901da)) (q (w 0x1b44858377012a 0xb8402f4257812a 0x214c0cd86550046 0x4d4436811b07de) (w 0x1b44858257036a 0x99439f4023812a 0x2561e0863e80db 0x21a212bc0230b25))) (q (q (w 0x209c17b821b042e 0x141c2ad86410bf6 0x9ce0d284b10dba 0x9cc1b7845b0c29) (w 0x163c0d2832505f2 0x8c04a82570b36 0xf0c20a843684af 0x9ce1f983a9074a)) (q (w 0xd7c1b383570b2d 0x95e12b859c8533 0xeb4192c4b3098d 0x1b3430b805705f2) (w 0x9cc03643779286 0xa642cb830d06b6 0x243c1bb835f06ce 0x1d94073808d001a))))))))) (q (q (q (q (q (q (q (q (w 0x14e433984b10ab6 0x175c2c185470c62 0x5b421c406d805e 0x14543dd84a70afa) (w 0x185410d8217065a 0x5b6258855b0742 0x39c1bb800d0ec9 0x18c433986cd05ee)) (q (w 0x1eec116822484e7 0xf0c24d864100ca 0x243c1d284c70a2a 0xc343b280e7001a) (w 0xdbc1b9846f0532 0x19cc258802f04e6 0x134425786310a72 0x15a036c02300da))) (q (q (w 0x5fc0364273864a 0xbe40b6406d84ae 0x5b6366861705ee 0x165c00480af0b51) (w 0x164c0b6835f06ce 0x8c2cd85830a8e 0x3e448f406d80da 0x3e607c85d682db)) (q (w 0x1b404ac0230129 0x246c02b406d8b3a 0x12940008515096a 0x167a000c00d0136) (w 0x8bc253405780da 0x97c197828880db 0x9ac2874257863e 0x11cc3e7809f0136)))) (q (q (q (w 0xc9602287b68513 0x175a196c3130a5d 0x24c42ba432f8c36 0x95c36f4377800e) (w 0x11cc00080e684af 0x19cc29583ad075e 0x5fc01786310c2e 0x16ea000c59706ce)) (q (w 0x7540f380df0c36 0xcbc2be822b040a 0x66401c8265033e 0xc9408e82e905d6) (w 0x24c412b820700b2 0x1b341d583b105de 0x79e00080070c2e 0x39c487800d04e5))) (q (q (w 0x11bc12b82d50eca 0x19cc0f3836f06e6 0x5fc01780070c62 0x61bb80230002) (w 0x79e10281c51139 0xa22139c55904c5 0xeb429c8313124a 0x12c429f83c5075e)) (q (w 0xcbe318852b0b2e 0x12741bbc04b01cd 0x9d415983a88783 0xa3426384d30936) (w 0x18423987cf002a 0x165c19780090626 0x431885390a56 0xf141d783ad0792))))) (q (q (q (q (w 0x79a197c4b10a7e 0x12bc1978009015e 0x79e2c7800109a2 0x11bc1ad87410531) (w 0x79c1af83670b2e 0x1baa0f3c6310ce6 0x15e4172825d0596 0xf26492849a865f)) (q (w 0x1f3c00a828d098e 0x24030831308e6 0x14ac29c83ad075e 0xd9c31886170c32) (w 0xae200ac0010b2e 0x1afc17485050f7e 0x105619780e70096 0x1b7c03cc079114d))) (q (q (w 0x19cc17780af082a 0x15c00486310c32 0x79e00081e7002a 0x105613082fd04e5) (w 0x2bc0f380790531 0x600080150012 0x7540f481e50915 0x1e640c85d0802b)) (q (w 0xa241d482af0bc1 0xeb424e81d58626 0xec017883b0b2e 0x14e4295800101a2) (w 0x185c30c82c30c62 0xba4498825683cf 0x4068803b1076 0x79e0f3861905de)))) (q (q (q (w 0x46c221823f0915 0x15d4095881d0e02 0x1c5c1998041040e 0xa6412b8865063e) (w 0x3341b385971262 0x15c00081e701a2 0x97415c83c0819b 0x7520f3c32f0516)) (q (w 0xeb40f38313124a 0x18c429c852b0ce6 0x185c30c82c305de 0x1bc03b8299000e) (w 0x165c02b8001019a 0x1bc03a88a680df 0x162a000c001019a 0x254000406f81fe))) (q (q (w 0xc3a03ac59f0003 0x16c35f4077862e 0xc7c377405b8266 0x22204ac0050ff2) (w 0x199c1e94089800a 0x103401582a8819b 0xdec1c082728057 0x199a07fc3030706)) (q (w 0x3ec2c6413384ee 0x75600182b881f7 0xbb20f3c3ff0f29 0x3ec2c542898572) (w 0xa662d185c281f7 0xe92161c0f10b19 0x1d82187c0e50a66 0x3bc2d24317926a)))))) (q (q (q (q (q (w 0x6bc2c740ef8b6a 0x1be0378598865f 0x11fa1e0c533105d 0x1542c744398816) (w 0x12d608288d88967 0x4043e582390695 0x174424985e48473 0x1a3436b85d88697)) (q (w 0x175407885b88a0b 0x29c061416d82da 0x1bc2c940818102 0x125424c85d880df) (w 0x14ec257889c814f 0x14be32f82288187 0x15662ce848f0b3d 0x17622b9c3810ccd))) (q (q (w 0x1fc12745758c6a 0x3be07d80ee8b47 0x162a07dc3c101cd 0xcdc39943c18126) (w 0x124c2cf45a98662 0xb0c2c945e98b26 0x1ccc2d488328587 0x17b600f88a48b53)) (q (w 0x22621a4c5610691 0x46a2b0c2eb0052 0x8409f46058872 0x182e378847e827f) (w 0x1e5a307c4c901cd 0x7c04446158706 0xcf608e833c8113 0xdc61b883750a29)))) (q (q (q (w 0x11ea182c3051245 0x74c45343759096 0xc66057831883a7 0x156c1e382c50875) (w 0x1f9a162c2f70a7e 0x15416f462f8162 0xbc41d783c68c6b 0x23e04784a485e3)) (q (w 0x190600180070169 0x1fb232ac1470309 0x11843a546598852 0x1d640bc870c8cbf) (w 0x4a632a81288cdf 0x11fc14d874f040d 0x3aa344c38b06b6 0x11fc01146338c66))) (q (q (w 0x1436254850c8d1b 0xfba2f6c5ed0169 0xc0c3374699826a 0x1b4618987088d73) (w 0x1f3a36bc1cf11e1 0xc4c1d446df8a56 0x14ce29983a88dd7 0xba4132804b0cd9)) (q (w 0x10962aa84248ddf 0x1b541db87c10ccd 0x18822aac8fd0606 0x18861aa835b00e6) (w 0x29c2f884970ba9 0x29c37b8620814f 0x29c37b83d30266 0x1ebc28241338aaa))))) (q (q (q (q (w 0x175c13785c28c43 0x1554310426f920e 0xe0c47e41338266 0x6441f745558266) (w 0x1964363848a8323 0x644310c1bb0232 0x109c22584470806 0x199c131827f0db2)) (q (w 0xc0c1bd838104e6 0x4cc2aa86910a0a 0x155623084768267 0x220237fc32502c5) (w 0x5840b1800300b2 0x17bc24c85d68e03 0x10a40b8848a8e13 0x1c4e405857882e3))) (q (q (w 0x151c2c788cb07c5 0x219c15884c302b6 0xac62dc85ab07ba 0xf8c0ad811d11dd) (w 0x14dc2578549044e 0xc4c1ee88cf0a76 0x241a38bc5d50b6a 0x1daa38dc5930606)) (q (w 0x1c3422684270812 0x110423f47538896 0x82c3b780c08ec3 0x30624c85c9041e) (w 0x170c1ee85651239 0x1004137815b0182 0x46c0b281af0b1e 0x1c2423d845908c6)))) (q (q (q (w 0xaec16483d3120a 0x102c15587670572 0xc043ac84470e6a 0x10bc38d87530ec2) (w 0x3062f484670266 0x1672137c2ab0dd5 0x164c06082bb892e 0xb26299873c8183)) (q (w 0x130a180c7d30181 0x3b42cb80e7110e 0x994333804b07ae 0x1a4418186f905d2) (w 0xc04060835f0266 0x1cd418282628acb 0x230a182c303071a 0x109c13186f98672))) (q (q (w 0xc042b287350eb2 0x1b1238dc1330182 0xac237cc0c10df2 0xfc4158c7170932) (w 0x20f411581750892 0xc0421481710916 0x30419c8133120a 0x1c0415841718e12)) (q (w 0x46c245822b047e 0xfc4205843f088a 0x5c4384890508f2 0xbf41cc82cd02e3) (w 0x1c6c37c86c50672 0x4cc0608301060a 0x19a405342b18aca 0x169437782e4860b))))))) (q (q (q (q (q (q (w 0xd7c09984970ba6 0xc143ec80ed072e 0xc0428280c1071a 0xac42ce82b1014e) (w 0x109c3af87528563 0xc16060813305fa 0x141418184150ed1 0xac418081330d22)) (q (w 0x1bbe3be81088acb 0x122a11fc23f0211 0x6bc0d984750dde 0xe5c3a98305088e) (w 0x1f6418086e70266 0x159406086f10596 0x164c24b859d0562 0xc04060838d0cd2))) (q (q (w 0xe440b846ef8aca 0x29c2b286250672 0x30415886e70266 0x220b8c6ef0602) (w 0xb242e480a50412 0xc4c24581e50c7e 0x6bc0d984750236 0xb2c182839d088e)) (q (w 0x1d9c3a982b904c2 0x29c48286e702e2 0x164c24c85650dde 0xaac18080c10266) (w 0xc4c34240a58562 0x15e40d9c26502e3 0x241437c8759084e 0xd7c0998691014e)))) (q (q (q (w 0x29415882ab0182 0x9940b88596814f 0x141401f830305d6 0x4cc130838d0572) (w 0xac415580c106be 0x18842254171814e 0x82628284470806 0x1a1413281910d51)) (q (w 0x112c10485970626 0xe5437382cb056e 0x4cc282839f0606 0xaac18080c106be) (w 0x5c405380a50562 0x46c12081088323 0x11d4203848b047e 0xb2c1cb82e307d6))) (q (q (w 0x29c15880c10de2 0x189a052c191014a 0x3041af80a50366 0x165c0b882b10556) (w 0x29605383d70266 0x5c405383010cd1 0x29c37380a4814f 0x29606083010562)) (q (w 0x1eaa053c68b0ba5 0x15e43c8880f03aa 0x107c07085288183 0xf74136854b0f46) (w 0x5740ac842481c3 0x4840e781ee8267 0x294378834a82e3 0x1bc42fb419191fa))))) (q (q (q (q (w 0x6ce47e85d70926 0x75647e838d0bd1 0x23f41e583d10f05 0x25c2e141d583aa) (w 0x25c2e741ef8b4a 0x7be0f784930b62 0x64415785130a49 0x9841bd80a70626)) (q (w 0x1b2a11fc8fd071a 0x138c2a981850d6a 0x56c1d4853b0a6e 0xfbc08e81350b1e) (w 0x1f3c0d981ef04ca 0xc4c11f87a308e6 0xe3c0c880a7055e 0xd7c130837b071a))) (q (q (w 0x8220c2c1d511fa 0x122a0c8c1d502fe 0x7be09a868f1096 0x16442c9862d0b3d) (w 0x1fe03f82988413 0x6bc08d81ef0411 0x67c0a981910b1e 0xf5c076844b088e)) (q (w 0x1e520c8c8fd03aa 0x7be13186ed054a 0x7bc1db84270321 0x6460c288fd014a) (w 0xe040d980e1014d 0xd7c0c8827304ba 0xd2c47e818503aa 0x23f437880a7814a)))) (q (q (q (w 0x172c1088248830b 0x11ca0c8c5d70b5a 0x142c29381910c72 0x7941d4853b0a6a) (w 0x178408d8313055e 0x11ca0c8c22b014a 0x47404683e30d2a 0x6ce0f2868f040a)) (q (w 0x25c10881cf0691 0xc4c1ee81b30b8a 0x29407085d10b4e 0x122c32c81910236) (w 0x67c1f8815308ea 0x1f64225844701da 0x6140f383b7084e 0x29c1c183970b2e))) (q (q (w 0x75447e835f014a 0x29e15d8592814b 0x73c27f40a5814a 0x616325858e81c3) (w 0x1ec20c8c84f08ed 0x20cc18d41b38ca6 0x17a434388fc83ab 0xb72052c0a5014e)) (q (w 0xeac28e83d305de 0xabc07380fb098a 0x1b14337811a814f 0x197c3a184630b2a) (w 0x102c2b740fb8e96 0x1eb42cd41e588fe 0x18f402582eb04ca 0x160c24685470712)))))) (q (q (q (q (q (w 0x11fc1f880a50b1e 0x181422581af033e 0xd320f2c7d703ca 0x3ec0f241e78626) (w 0x175428b85b881f7 0x236c23d41e5814a 0xc14440fb81f6 0x82607d859483df)) (q (w 0x8fe3a3829707d5 0x17420a9c1530819 0x12ac23642499232 0xd32139c48d0eba) (w 0x6943ae42898a56 0xac615782dc8533 0xd3215dc5190b01 0xb261d480eb05b2))) (q (q (w 0x1fc216cc6f50919 0x65a171c85902d6 0x1ba209fc199027e 0x40c1714197822e) (w 0x7ce0f9829085c7 0xbaa148c51f0c61 0xabc16c430183be 0xc161c4848c85b3)) (q (w 0x19c19180330a1d 0x14e448783a5074e 0x18c433980e7001a 0x19e430b82930eca) (w 0x340ac86b08527 0x1d9407382270062 0x160432e86310ce6 0xd841b285148637)))) (q (q (q (w 0xd26136871c8647 0x16a21a5c6fd0149 0x145a1a6c7390706 0x2942c040f181e2) (w 0xe062bd841c86f7 0x1342182c3050311 0x10a434d438f8e5e 0x94c33b4391822a)) (q (w 0x102e0e78722872b 0x10362c582150b3d 0x109612180a51259 0x231c112822d0941) (w 0x134425781c70eca 0x14c0e3c243014a 0x8bc107846d809e 0x141c126824f084a))) (q (q (w 0x93612180a50962 0x5240fb821f0495 0x124e12180a5028a 0xf5a27fc0930ec9) (w 0x2d2282c3bb0206 0x1662289c383118a 0xcb42ee451991f2 0xf742f745258bc2)) (q (w 0x14d613681e68a53 0x14de33087dd0fb1 0x152e37b87dd0f5d 0x154e17583d10d49) (w 0x17c22b2c0a50c61 0xccc18f45638ac6 0x1eba2b7c7c708f6 0x144c23d457b871a))))) (q (q (q (q (w 0x16a60a788548a27 0x1afa2e9c39708fd 0x4d414380031006 0x1a8c0e6839c8bbb) (w 0x230c3cb870d0672 0x2fc44d8552873b 0x181609a858e8bd3 0x4ac0f488510235)) (q (w 0x8c1038205110a 0x4ac3cf887e8c43 0x103a312c8510046 0x11e4152862787de) (w 0x13541ba81e901ee 0x18e601182030362 0x18e4329c93f04a5 0x1e3a312c6210c4a))) (q (q (w 0x21fa31cc11b0256 0x8c129893f090a 0x154c01385e88cb3 0x1fec01380b48bd3) (w 0x2fc152840f07de 0x1c412a83750f36 0x8c101893f10aa 0x1c43fa887e80e3)) (q (w 0x189432c81b10046 0xb1c17540718c42 0xfa42a942c785da 0x1886011847b08f2) (w 0x1b64132871d0b2d 0x2341af83390aa6 0x19cc21e85ea8aa7 0x1d5c25886310ab6)))) (q (q (q (w 0x98c18583330c02 0xfa417582c705de 0x154c34683f1080a 0x5d412a80ed0c42) (w 0x67c39d814f0236 0x1d92185c1ff0046 0xc2c046825901da 0x121624288228617)) (q (w 0x45c0f686210c6d 0x941858117027a 0x7fc24285c683db 0x198c418875683ff) (w 0x180445185130c82 0x174003803f0b32 0x163c04881ff004a 0x39201fc02303da))) (q (q (w 0x714046815b0a5e 0x163c01f820301da 0x7b449f825483db 0xe0c426403f807e) (w 0x1c5427e41ed8046 0x1f542cb815b0442 0x41411e825483ff 0x7fc115846a8443)) (q (w 0x8140e2811d0b1e 0xfc10381ed0c02 0x2442cc80230442 0xfe03885950b1e) (w 0x53c098848504a5 0xfc2ac811710aa 0x2462ac803e80e3 0x17a43fd818f0bd9)))))))) (q (q (q (q (q (q (q (w 0xa9405f88b3081e 0x21b43eb888510fe 0x1b0c35584630f36 0x1b9c16682e4817f) (w 0x1662098c4750916 0x11ec2418461119a 0x1b0c42a83e90262 0x113c1a341318f26)) (q (w 0x56c20e82290b2e 0xaac32e854f0a4e 0x22b416984db09ba 0x98c2cc835f0fba) (w 0xfac241846104ca 0x4c423c847f0f52 0x94c0cf823502ee 0x4743c9811b0476))) (q (q (w 0x1b0c2c788550802 0x125404880710b2a 0x189a01fc03f0b3a 0x221443f82a501ee) (w 0x4c6231879b0fae 0x21520bbc8510236 0x46a05fc135017e 0x5dc05f818f91be)) (q (w 0x244038803f10a2 0x2d41a884de807f 0x4f4062874c80e3 0x167c24885988123) (w 0x3160438023017f 0x4f608b89110835 0x199a062c0c5007d 0xc0c33083d70fa6)))) (q (q (q (w 0x74c058807082ef 0x1b1c0f4839f040a 0x106c220848b0672 0x112a038c08704a2) (w 0x1b5403882530912 0x5dc18186650cce 0x183c29d83a480e3 0x7a602585970626)) (q (w 0xba415580c3074d 0x2d410081c503d2 0x212205ac3030b1e 0x19fc05a800700ba) (w 0x9e413d8277089a 0x1b541d585790536 0x3b4038825d0fa6 0x314181866502ee))) (q (q (w 0x150a02ec595007e 0x21ba038c7650eda 0x18e205ac1b510a2 0x6d405a8117022a) (w 0x1d3a01fc03f00ba 0x1a8c416405d87d2 0xd9c1e240b584c6 0xb543c880fa8187)) (q (w 0x7a60978090818b 0x195a0f6c0870411 0x124400041ff892e 0x8061c685548003) (w 0x10ca104c4950589 0x101c3a242518932 0x6233800084f3 0x250a13dc48f0741))))) (q (q (q (q (w 0x2b434442c5892a 0xc36c877a85a7 0x4ec3fd880304fe 0x17fc3e682e885cb) (w 0xce608283d48617 0x167209ec13d0235 0x4142c64347886a 0x3b4369858e871b)) (q (w 0x17a1d0c253033e 0x214c0cd85dd0112 0xe840da82c1026a 0x4f2044c03f05aa) (w 0x167404482370476 0x226011859f091e 0x46c0cd81350721 0x15640da869f10da))) (q (q (w 0x12c02a858f0046 0x1a4a044c03f0112 0x22434b80890ca2 0x1002011c0230ab2) (w 0x46408a808990a2 0x244408d413d87be 0x19b41af87d708fe 0x8c30080ed0b16)) (q (w 0xe8608b85a88583 0xb0601f826d0581 0xb041d2c4950b31 0x1aac1d0811a8583) (w 0x4f4160825907d3 0x4ae095858e827b 0x62608e811b0312 0xb0608d890b0b35)))) (q (q (q (w 0x21fc07bc0f707dd 0x1f5c46f86c3110a 0xb54160811708c6 0x4f609e8023007e) (w 0x67c42a811d0959 0x8ec42882530b1e 0x4f41a580ed0232 0x17614d805c827b)) (q (w 0x744017883707c9 0x2421881670396 0x17bc012811d0312 0x242c45382050406) (w 0x89c08d81c50286 0x21b4115823b044a 0x50e24a803f04a6 0x62601183a1031d))) (q (q (w 0x46c23186750215 0x62601181891216 0x624428863d0b1d 0x151c1c48143033e) (w 0x130426184c50cba 0x3b424a85e701ce 0x1dc20a1c0d3027a 0x11fc3eb885500ba)) (q (w 0x165c011857b0706 0xfa202ec143027a 0x17409ec2590696 0xfc42884b280bb) (w 0x194c409812a8287 0x4ae1d0803f05aa 0x204c08d81310b1d 0x8c01f82d50256)))))) (q (q (q (q (q (w 0xe342ce805d0286 0x167424a8599027a 0x4ae08c885480bb 0x45c3eb80f711bd) (w 0x8c103803f05aa 0x94c242865281ef 0x22408d41318046 0x4c401183a111be)) (q (w 0xb5440983048113 0xfc2c7819f00ba 0x4ac0de403f823a 0x46a01fc3a1007e) (w 0xfc428813501ee 0x46a01fc0890742 0x94c436823b1216 0x8c0438089007e))) (q (q (w 0xfe30c85988047 0xaea044c2b10b29 0x1d8c2b240f78626 0x147c40980888257) (w 0x34601d80d08113 0x5b2098c6831119 0x17e209ec0ed01ba 0x50e2e685d90426)) (q (w 0x37a0c4c3b10525 0x2002068c03501a2 0xc920c7c3170f96 0x24dc2f141c58606) (w 0xcdc16682d08407 0xa4e3f0848a844f 0x22da158c487088d 0x218a160c671108a)))) (q (q (q (w 0xb4633383b70f0e 0xc161508445081d 0x183c29082df0b29 0xbbc0d6858f1026) (w 0xd2e1e983d501da 0x29448a89090b25 0xc1423f438d8b22 0xe8409a88548743)) (q (w 0x4641308465022a 0x9342ec43a1837e 0x12ac2c8843d0bc6 0xe8423f83f1091a) (w 0x119407682ef033e 0x29417d811904c2 0x5e41e9848b07aa 0x13ac19e43a182ea))) (q (q (w 0xc14409877107de 0xd2c23f858f04ca 0xe840118107035a 0x67c13082fb08ca) (w 0x3b424581150232 0x5d40bc83d307aa 0xa84228861c867b 0x13ac06742a1822a)) (q (w 0x33e052807f0b46 0x3b4067846f018d 0x134428584c909e6 0x4740d6802d014a) (w 0xfb43c687570506 0x97c08a819f0c3e 0xa84100833f0666 0xf543a8848b067a))))) (q (q (q (q (w 0xb60ba817907a6 0x12c32d80030d51 0x33e07687b301ce 0x13ac2d2836d0bb5) (w 0x29407680cf0b46 0xb8432d40cf8b2e 0x149c06783550e4e 0x13442c1850b0992)) (q (w 0x5bc0cf81ad014a 0x80419f833304be 0x1d44245833d0542 0x5d40bc83d307aa) (w 0x1564318402d805a 0xd5c27540cf8ce6 0x41c06783e7011a 0x804199802d037e))) (q (q (w 0xf54245833d0542 0xb60ba817907a6 0xb40b7c60b08c9 0xf4c19e82a10232) (w 0xb60ba81790916 0x176a0b7c11902dd 0x1d742ec85d708e2 0xa0e05284b10ae2)) (q (w 0x17642eb87d10bb5 0xfd425b42e1814a 0xd2e21e843b07ee 0x17dc253842107f5) (w 0x10f421d834b029a 0xb842be81dd0b3a 0x80424684ab0506 0x6fc325816f0642)))) (q (q (q (w 0xa840168023014a 0x11640b2819f067a 0xf5407682ef0916 0xb60ba817907a6) (w 0xc0c2c780890ac9 0xbbc01681af036e 0xecc41c402d87a6 0xc3a044c02d076e)) (q (w 0x29402e810709d6 0x3b418983410da2 0xc1401683ab07b2 0x45404486670812) (w 0x1dc42cb405d805a 0xecc333829b00ba 0x120c23b405d805a 0x39a02ec02d00ba))) (q (q (w 0x2262c78813019e 0x54c15480190055 0x2242bb82770dc2 0x6b41db81150cce) (w 0xb4408383cf01da 0x66016805d036e 0xeec084877f0719 0x1e1c1ec8771053a)) (q (w 0xb41d980190cce 0xae322882e8033 0xb62db82310ba1 0x130432e87550d91) (w 0x33e13286348113 0x8ca0a9c0230b21 0x674281804b084a 0x163c08e8147099a))))))) (q (q (q (q (q (q (w 0x7f40ee815702b2 0x894114889d1156 0x1304261865d0952 0x162a0b2c1cf01ca) (w 0x8c43ed416f81ea 0x5340a383e282f3 0x20a4167870c828f 0x6de1b38618829b)) (q (w 0x75a0dfc15b0c55 0x7764038829029e 0xa9a100c3030ad5 0xb8c2c5415582aa) (w 0x3d62c980f504ef 0x1ba141c0230b25 0x1342c2406f8046 0xa76011863e8537))) (q (q (w 0xa861da87dd07a9 0x22c3ae42a791b2 0x16e001805a8117 0x228423d833f04c5) (w 0x2441638399018e 0x4e4010805b0152 0x22f400d8029025e 0x8c052808a8037)) (q (w 0xa638185aa8043 0x14543b2829b0c1d 0xd841b285630412 0x1582045c4b109a2) (w 0x8c052861905de 0x294122808b10f6 0x165c141800b0046 0x22e00d805b0b1e)))) (q (q (q (w 0xa404586dd0e15 0x6c2cb82830042 0x16c2c785650ce6 0x2a410240218046) (w 0xa600288c50d3a 0x22e011808d0255 0x1b9c16580150409 0x5600283930de2)) (q (w 0x541e983ab074d 0x14e42a587290556 0x5604580230aca 0x5407682a701dd) (w 0x1aea00ac0290046 0x7a41034029803e 0xa602d87490052 0xa417e87910c5d))) (q (q (w 0xfc1b485988117 0xbbc045801b00de 0x5401180a50052 0xfe05880948053) (w 0x8601480150042 0x54010801b00dd 0x69413986cc802b 0xf5c46483d48037)) (q (w 0x16cc2e081648043 0xc02014c0ed0046 0x9fc3d487fb088a 0x1ef401280d680df) (w 0x1aa2045c7fb0276 0x2463fd827f0326 0x1c62015c02b0bbd 0x256049885f042a))))) (q (q (q (q (w 0x1452054c22b04a9 0x185c30c83ad05e6 0x18c432782f106e2 0x68c10c875c818f) (w 0x1d9403383a881af 0x82077c6310a72 0x26c164412b820e 0x3f446b412f862a)) (q (w 0xbb402286a881fb 0x23e04783708273 0x163a0c9c1070f4d 0xa4440f41e98d7e) (w 0x8261dd83d4840b 0x131a10cc1d10145 0x16ba141c3ad075e 0x124424a85b1010e))) (q (q (w 0xa6e1d2859c8523 0xa9e2e684950b91 0x222a148c2910b55 0x32a04bc5ab012e) (w 0x1f8a065c1b30ae6 0xaa642c81b30cce 0x292163c4e90975 0xa4405242c982a6)) (q (w 0x18ac30189268523 0x64c27542d18d5e 0xc0605280230196 0xd5a182c087017d) (w 0x964052430f908e 0xcf618182e8862b 0x199c2bc84870eed 0xcfe3408595076e)))) (q (q (q (w 0x22a1a5c41b0149 0x29401180ff0806 0x1324072408b8daa 0x15e413281e70a5a) (w 0x165c275839f04c2 0x1b5407682a50116 0x16540bb86650606 0x5fc011833f0696)) (q (w 0x292045c0a5010e 0x22e04580ff860a 0x94a044c08901c9 0x29435680a50912) (w 0x106c222825282ef 0x1af40c341e7814a 0xc0407543059026 0x138433980e701da))) (q (q (w 0xb540ad8813030e 0x67c07f83b70116 0xc060bb81e70896 0xc041eb80ed0609) (w 0x5dc0f3844b033e 0x3fc04582d502b6 0x29a0bbc0a50f72 0x96407683d100aa)) (q (w 0x3fc04584890896 0x22e05281770372 0x5dc04588930149 0x16f424a85b88117) (w 0x3fe0458558814f 0x29401188b10315 0x1164168417782b6 0x17d20b8c3dd02e2)))))) (q (q (q (q (q (w 0xfb20c5c5ef092a 0x22c14d41b991fe 0x9541e6848a83cf 0x8d40de805d08ea) (w 0x29401181b9080e 0x5c60b8859a837b 0x79c0de819f02b6 0x5920dec17f0116)) (q (w 0x94a0b2c5a10126 0x6f616480a5037a 0x5dc1f780cf0b29 0x13ec08e83890a3a) (w 0x56c0e7822309ee 0x33c1a38186819f 0x13ec1c4808b1026 0x33e0ad81cf0446))) (q (q (w 0x15ec07282e509d5 0x166a0bbc17f0046 0x5c42188187924e 0x199407681770b3a) (w 0x152433980cf0a6e 0x73c11184fb09fa 0xb24115808b02b6 0x3fc0f380a5037a)) (q (w 0x33e12980a48117 0x163c06781b50ab1 0x165a067c0a50116 0x3fe1af838308e6) (w 0x3fc0b8c7d70235 0x1f5407284c30a4e 0xf040d6889701a6 0x22c2c780cf0e5a)))) (q (q (q (w 0x225c0b840d3814a 0x294045858f019e 0x954082802881ff 0x34c07f83830b2e) (w 0x163c067872d035a 0xa616480a50116 0x166428c849503d5 0xfbc331804b04ca)) (q (w 0x55c08e8597033a 0xb2c11481fd08e6 0x12a42938443085a 0x1304261848b0cba) (w 0x42c04987a5077a 0xd7c12a818f0522 0x118c23c82a5081e 0x225c08d81cf0fae))) (q (q (w 0xa9c045858f035a 0x8c06780870052 0x19ac39e40d3814a 0x34c1c585970142) (w 0xa9c0c787d706be 0x8c0d680290236 0x21c045858f112e 0x29412980a5019e)) (q (w 0x22c33d858e8053 0x29401482370476 0x3b41e08088819f 0x96406780a51152) (w 0x2fc044c0cf014a 0x165c33a8290817f 0x114c22c873d10be 0x13f427c86730d4e))))) (q (q (q (q (w 0x8f4053822b0d92 0x73c067831501da 0x163c096818b07ba 0x21c11d811b0116) (w 0xa411b80bf0112 0x2940118591014a 0x2261db87128053 0x15601480551259)) (q (w 0x22e014850d0b05 0x12c052c0290d41 0x2fe13382dc814f 0x102c0e78183071d) (w 0xa412740cf8052 0x3fe01483c481a7 0xf1a085c029086d 0xa412541718052))) (q (q (w 0x60e014843c82ef 0x1c920c5c0290c2d 0xa438f41b58052 0x79e01484b0837b) (w 0x160a0f5c02909a1 0xa42c042298052 0x8de0148630846b 0x1c8a11dc0290919)) (q (w 0xa43b2424b8052 0x99e0148586849f 0x1862031c02900c5 0xa441542918052) (w 0xa9e014861a8537 0x19e2164c0290f39 0xa42a142cb8052 0xb76014857c85a3)))) (q (q (q (w 0x12e2172c02911ad 0xa448743018052 0xc560148914860b 0x12fa195c0290655) (w 0xa402b433f8052 0x1d6014807480af 0x1b42178c02905e1 0xa43ae43478052)) (q (w 0x3c601480f08697 0xc6a1b0c0290815 0xa427f431b8052 0xdb6014851686d3) (w 0x9ca1b8c0291205 0xa41a442738052 0xe26014892c8693 0xb621c0c0290701))) (q (q (w 0xa40c442d98052 0x30e01480c28313 0x1c21c6c0290c65 0xa415d40718052) (w 0x5e601481788577 0x5421c7c0290a79 0xa406b41518052 0xe4e014881481af)) (q (w 0xa62015c0290055 0xa400d42998052 0x3de01480f68037 0x3ba063c029018d) (w 0xa407e40ef8052 0x6de01481b681fb 0x164a014c0290409 0xe2c18742059202)))))))))) (q (q (q (q (w 0xc3e33a8895015a 0xc7a1cfc4a90451 0xe7c3ff43a18c26 0x8ec1ee88be873f) (w 0x107c16c43a58bc2 0x107c0ab83a502ae 0x7560ea8732874b 0x1fcc22083750825)) (q (w 0x242c0cd820706a2 0xf409a864b0d32 0x5820cdc17302c2 0xd4624481730cfa) (w 0x107c1a882d90ba1 0x11041f6435182ae 0x21406f43af90e2 0x171448c839e8767))) (q (q (w 0x55c20f835105b2 0x5841d78135023a 0x8fa1a8c3a502e6 0xffc386874b0f22) (w 0x109c1d7818d06a2 0x12040b98161074a 0xd462408478847f 0x171447b85410b91)) (q (w 0xd741c580b2873f 0xc1a887eb0ee2 0x8fc3da8261063e 0x5841d28135000e) (w 0x2840fe431f82e6 0xb642e241fd839e 0x165c0f584f303fa 0x107c08e8135063e)))) (q (w 0x5cc0b083a502ae 0xd7c148859883fb 0x9543eb851901da 0xb3c24387390912) (w 0x7f4143823f0f6a 0xe9409687f30006 0x12ac17302c2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035928528602734689),(9,10847144907794660253719),(10,136903090692231),(12,1013428677844017325),(13,36574175444396339576037408),(16,1013430876330262681),(17,1581239),(20,5369356358),(21,123159127523420),(22,927847086824210493),(31,118211393020039),(42,5301985312),(43,9150666050926625734753),(45,113811735830663),(46,1121520016770343085),(49,13023815696137291300893),(52,8154433764212744593544),(53,544757697290793403921059741836),(54,1842007985816502312),(55,8892371093253319475377),(56,12281413664),(58,1117019163707097185),(59,3210107309380807507974),(60,8486466157489234174016),(63,1116998272919207993),(64,65289927079803932852248712),(67,16712081601),(68,1040455223813472463),(69,47832514355238),(71,29319734988387194905903110),(72,8523364149784896430218),(74,544965794837274649),(75,846818694612989590738297348151),(81,25993897478173524536410118),(82,2147663886),(83,9596829718),(84,12953321533),(85,968358042658816138),(90,8892344074404670046384),(92,8892371093253386789040),(93,8892371098751414689966),(95,826970243478623977606033326094),(96,9187514495932623872204),(97,12987052816778924843040),(98,9187564034428946186432),(99,1837521979582971929),(101,132506252402848),(102,123709555343560),(103,30239724060687),(104,66497856761722834556936331),(105,1441187618644951072),(106,968387732626915470),(107,292759817054060569),(108,1040432130646196270),(112,32989107380262),(116,10551929466763308433433),(119,4966318099),(120,175926222979101),(122,1085491218140602401),(123,7785340978),(124,1035933474257379361),(125,9187564034978701901902),(126,53331683188765),(127,1585320401323098144),(133,1657386792527921232),(137,222104838832168),(143,31131758528153741401669642),(145,203417436479543),(147,30829527068746484547903494),(148,6125540257300004097690147737665578),(149,1013430876330533017),(150,136904701239465),(151,12766687287315572318227),(152,27985068111),(153,4132561606654650630150),(155,127005405601927),(156,113812742430862),(157,8523364149785366216838),(158,67707963330606158870315041),(159,8486322025807343861928),(161,9150666030035837517881),(163,1612345298024603689),(166,1121528813870227632),(168,409647),(169,1581110),(170,15637487750),(178,702645108444758044),(181,123709890822301),(182,123158188490785),(183,10201079841),(184,1585320401323032608),(187,1441187618913452064),(188,4362420253),(189,1121528813870096557),(192,3288653839),(193,1657386792259289136),(194,127558852468782),(195,1612415117415604271),(196,6509821981),(197,53332488683552),(199,123158255804449),(200,75264635318065312367788238),(201,1013424279059439769),(203,131954281717937),(205,8744797140662032359563),(208,1819489987075645487),(213,4132304886632685076520),(217,132506252411040),(218,30790016974870),(219,544988887064903712),(220,1044962119358226606),(222,48384350666807),(223,1360143716006101039),(224,126456722907200),(226,1085491219147350155),(227,19647073908766208124076038),(230,132506252378321),(233,118209782390931),(234,8486475169637634523336),(235,9187564043223361241256),(237,13726043988679308509266),(238,9187564045975428710574),(239,100067437764751),(241,126034796609696959604080660),(242,96722330575292252660629536),(243,413),(244,91268995694638),(245,432),(246,136905372663886),(247,932357286340444295),(249,59822521210098784730594229708680224808),(254,9187546015080218157195),(255,11806425149670160719904),(256,8301976199303757439023),(257,8855473096552094556231),(258,136352328237113),(260,123709554950301),(268,25993897599771264566771718),(272,15101075613),(275,1085495068377948360),(276,420),(282,416),(283,428),(284,106114617417881),(285,424),(287,132507057635499),(292,9150512907648506642489),(293,409642),(294,355820108381552672),(295,262166),(296,36574175444400737622622240),(298,9187546015081694584971),(299,8486470661086043586694),(301,216059672625224),(307,56630755123279),(311,23221330007),(313,36574175408367542557081632),(314,846849518089030855946956030024),(315,132506251927576),(316,136904701305001),(317,544997684231733304),(318,127008090284233),(321,213311766110280),(322,1040450275608019079),(323,1040449175492542598),(324,1932092074401251350),(328,53332220182560),(329,75264524664624667032158396),(332,508942495779250208),(333,5369356302),(334,15033884705),(336,9187491973536373014685),(339,6912786470),(340,132506251952281),(342,3099408829990284967942),(344,132506722214096),(349,7785300018),(351,199018182058061),(352,1013416030775804057),(353,12886179873),(354,508960090113040416),(355,2547993),(356,7785431122),(357,53332488618016),(358,14832836817),(360,491570),(361,9187559539076192723097),(364,7248404522),(366,35738154827808),(368,911198831170329078187952701488),(369,132506251927705),(370,53331682918429),(376,1585320400450592800),(384,53332488675360),(386,6510190624),(387,123709555318944),(389,1067469673812541582),(391,136903627563161),(394,491575),(395,15033630753),(396,972895731307700371),(397,270244567629168658),(401,1837521980254511180),(402,114363102224523),(403,13726043988679308247090),(405,436897547869749277),(406,203416564064306),(407,132503030833198),(412,1013430876934512797),(414,1085491219147604110),(415,66527433523256),(419,753751),(420,463919145969901590),(421,35737886392352),(422,75264118786712700137881800),(432,450602),(436,3691249689),(438,1441187618644819997),(440,11807033199941621612576),(442,1121515066753458342),(443,19194306592),(444,36271058496239748084465688),(445,3408064),(447,119311441690777),(448,6577274922),(451,136903627759817),(452,262158),(454,180238),(455,35738154893344),(456,1117025214175510701),(457,491567),(458,74961665804228828026634297),(460,136903761952921),(461,1117015867454570701),(462,9187564043225508741272),(463,338959955762401782808588941636105488744480),(464,1080987619788701842),(466,130307564617899),(473,66498779238556251163148428),(478,14832697501),(480,10200997911),(484,1752090476061802502),(510,2029376059480614297610),(518,136349642858551),(522,9150670554527864299720),(525,16175136961),(533,9187564032779745624237),(540,136905372663977),(545,15906513073),(554,127005875380393),(559,162181455118376),(564,13651135607830917881938),(566,23878683261840679887962127),(569,188022394642454),(574,136904768684149),(585,792375319291987964199147216928),(589,213856219643910),(590,8486466158039661658246),(591,216055242899462),(592,213308745809960),(593,222654258888719),(594,224851335921670),(595,224853617901608),(596,3449143),(599,3547451),(602,1121520016233603229),(606,1085463729074946190),(611,213310893555784),(612,3547423),(613,216057524879400),(615,220455571390504),(617,3187015),(618,106114953126063),(619,203426094538802),(623,936862535235518598),(625,3547439),(626,106114617442461),(627,7969952822571901829256),(630,28789964814),(631,544988887400448032),(632,2810167),(633,3547447),(634,2629947),(642,123709018054809),(644,596758433233301074223644999712),(645,3547457),(647,3099395317538511470598),(648,1013428677374484683),(650,224306009833544),(652,131956429406289),(654,3481935),(655,3514703),(657,2892119),(658,13651626560120932646962),(659,3449175),(660,126458870390880),(661,3514711),(664,932356186829086859),(665,19260915786),(666,1540287703248658454),(668,3514715),(674,119311374639250),(675,3449191),(676,3481959),(677,136904298864847),(679,3416427),(680,123159127523403),(686,131956429463761),(687,103915594293390),(690,3506368),(695,16711835794),(698,1080969474155085885),(700,114363102494918),(703,2547999),(708,224855966539786),(745,136904768757913),(765,11806425149669892284448),(766,136905372664009),(770,127005875298350),(771,9150621011629736509529),(772,1035913683047817277),(774,157236672864278),(776,83022926962826),(778,1121528813870391511),(785,121510196502728),(788,12987052816778052313120),(790,544971292731113504),(794,1504246261309030447),(796,824257699667894444),(797,157236672864270),(799,15033958433),(801,11437526296992653131814),(803,118211527385238),(804,1040449725315334286),(805,127558852468911),(806,136904768675993),(807,3514721),(810,11142090152090762821673),(813,8486322025257252274310),(815,1121528813870317781),(818,123708951240857),(819,15101305032),(823,1121528813870252205),(825,3514655),(827,9150593972441799458873),(831,1035925232752582790),(832,132506252452049),(833,3416411),(835,136905372737752),(843,132504104575136),(851,3449203),(852,113812742193290),(857,3416435),(859,113811198722191),(860,9187564043226247192749),(864,576949579437753854169768378502),(866,132505379938511),(867,136355885293748),(868,21072674871),(870,544988887132012576),(871,1085481323139809415),(875,47832514355232),(877,12282150963),(878,508942496047685664),(879,235851150450758),(881,1040449725315760270),(882,118211594215559),(885,23220379722),(888,136904298930380),(889,2877899250978160459782),(891,123709286916303),(893,1013431426354913487),(895,114363102232747),(898,10201260055),(899,8523206506205483950226),(902,1121528813870252208),(903,106115489833113),(904,8892375597952793968813),(912,1396163716999209010),(917,932356186828890247),(920,16712007769),(923,136905574064343),(924,1121520017039089872),(926,157236001693728),(927,13208413754460270772294),(928,8486452642841458229398),(929,136904701575337),(939,1040450275608510671),(941,127558852403369),(952,118761685942470),(953,132506654941382),(954,136904701567177),(955,132506990485703),(956,1504253408134668358),(957,972895730300936330),(960,1823999081979174918),(962,12618036865563303231567),(963,14430118089),(964,1121528813467697312),(965,203417436438547),(966,1044962119358202024),(967,96768768704678),(968,136903762043084),(972,1918691091438729510918),(973,16712007861),(976,1121520016703463627),(986,131957301805227),(993,136903694844104),(994,199018181902347),(995,14564352146),(996,1117024664487125199),(999,188022394642502),(1001,14564319433),(1002,10470228001),(1003,16711876789),(1004,136904298856608),(1007,205060126621702),(1012,28723388481),(1015,9150670557827942441133),(1017,130304208887976),(1019,127005875363990),(1023,170428060852262),(1024,15033663521),(1026,12282355881),(1027,136905372786854),(1028,1013428677307007133),(1030,100617059221639),(1031,1035947225669755014),(1032,1121528814205796553),(1033,13824811023),(1035,14832787602),(1037,121510397894802),(1038,1117025214175502509),(1039,183623811194950),(1040,126456051818550),(1042,12987016787981905813536),(1043,111225640025577860217970735),(1044,1121528814205984944),(1046,1085491220020134100),(1050,199018853187631),(1054,1099008064873668765),(1060,113812943519882),(1063,8597218685024632193230),(1065,96768768655499),(1066,12282396838),(1070,9150666051475844939918),(1072,8302025744398761451680),(1073,1013428127618662560),(1077,196819561537574),(1081,15906463915),(1082,8486470661086043488339),(1084,74962293209700666021634215),(1086,792729753228730503),(1089,136904768323752),(1092,14462490573459618586630),(1094,23220338767),(1095,199018181943338),(1096,927838292006977687),(1102,21072592943),(1104,16711819465),(1109,170428060852246),(1111,927767914671816736),(1112,126456051392551),(1113,100617462005907),(1116,1013431426757140633),(1120,932341891634380939),(1121,136905574195431),(1123,213858702778378),(1127,190222021836829),(1128,2877899264722257174534),(1130,13872496542763753201720),(1132,1121520016233332893),(1133,1121531013564604623),(1134,1085495068646301872),(1135,1121528264047108264),(1136,1639371844329496620),(1137,1837530227933798444),(1138,157235464757280),(1141,9150404801458388541468),(1142,96768164479022),(1144,391843957598208032),(1148,131955220553809),(1158,12282150951),(1161,4464621008333423632416),(1163,13825851407),(1166,203416228519991),(1168,864776896872423488),(1170,23220338699),(1172,14361747479),(1173,10469777441),(1175,1085497266461581488),(1177,16174817453),(1183,12685074598),(1184,1121528813870301390),(1188,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f5a18fc361073d 0x95409e831f06be 0xfb4143819b0e72 0x107c09687f303fa) (w 0xc1d283df02ae 0x5cc0b080370082 0x1ed416784870912 0x9243ff413d847e)) (q (w 0x13cc12982d90b8a 0x4d40c6819b83d6 0x8fc09e885d023a 0xf41d28157083e) (w 0x4f6244817302c2 0x4740c684790335 0x4f41f8864b07da 0x107c0b084890902))) (q (q (w 0x58c1d2817302ae 0x18c0b8413d82e6 0x176c2df83b10656 0x148c3e740638be6) (w 0x30e1d883670186 0x17542e4823101c1 0x1f3a061c0c3072a 0x73c1b3864309e2)) (q (w 0x30c2d985b90b6a 0x5b4461831300c6 0x4d438385970766 0x120424384890dc6) (w 0x71401b8041000e 0xbb413282ef0616 0x10fc20d8873007a 0xc942218853023a)))) (q (q (q (w 0x5cc0b08163027a 0x30e0bc85b880c7 0x30c07e82a70b75 0xb1c05e40c38b26) (w 0x172c2d6860703f6 0xd5c03f808d054e 0xcec19a808301da 0x37c06e863900f6)) (q (w 0x127406280c30766 0x106c429811d00c6 0xbbc21f844304ca 0xc940e282ed0616) (w 0xc0208037007a 0x109c0b1816110e6 0x5cc0ab8489090e 0xb3c37f4037827a))) (q (q (w 0x5cc09e80370f6a 0x17cc46785be806f 0x10608383c0807b 0x237a031c3f310d5) (w 0x14ac11b407b822e 0x166447c82908107 0x30e0e781b4817b 0xe6a06ec1cf02a1)) (q (w 0x20c23940df876e 0x38601986ea8107 0xa34141849b01ce 0x26c04f86cd0316) (w 0x8dc29c86730106 0x4144308338827b 0xee417f886282a3 0x546082815102d6))))) (q (q (q (q (w 0x12d20b0c00d0f01 0x18fa0b1c1050542 0x6cc076816d8d2e 0xac4245417381da) (w 0x20f412082a5053e 0x63608c86c70852 0x37c13182a50561 0xcfa06fc2cd066e)) (q (w 0x122c0ba844907e2 0xd7c363859f01be 0x37e214811902e6 0x5b406f80ed0195) (w 0x1a5c10240cb81da 0x32e06581f101da 0x3b43c486810fb1 0x32c043863e81bf))) (q (q (w 0x20b2065c0cb01be 0x122c23081cd0526 0x37e12084290776 0xa4427181bf0bdd) (w 0x6bc2c7878d03d6 0xa4c38882ef033e 0x4540f8835f08ea 0x10a424584610196)) (q (w 0x5ce3c381d482db 0x165c07bc1cf01ed 0x75a0b9c2d502e6 0x5d608a8829035e) (w 0x1a9c0ea81230b2d 0x5d40b982291022 0x11840b681ed05aa 0x10a40f8848b08b2)))) (q (q (q (w 0xef2091c0df0482 0x25a0b6c1230bfa 0x165c114818b0a4e 0x5b41af87910732) (w 0x37c09183ab077e 0x37e0c680978196 0x10a41de87770ee5 0xd5c046824e8247)) (q (w 0x122c22c80f682db 0x3de21482410246 0x32c07b816d0b2d 0x464232833301be) (w 0x904091848b012e 0x6fc2fb40df8852 0x18b40df85d681ef 0x67c0f584e301ee))) (q (q (w 0x37c40e83910b1e 0x25e04b80cb1266 0x43206fc4e706ad 0x37a07bc933012e) (w 0x30a06fc28502aa 0x11240e680df011a 0xe1400c83910896 0x16fa00cc42901ee)) (q (w 0x2484177836d0a12 0x7ac285818b0522 0xd9c1a1803c81bf 0x1a0c0f288ab01be) (w 0x7ac11a850b09e6 0x3742c7403d8b2e 0xa1c08e808a81bf 0x112c01e85970606)))))) (q (q (q (q (q (w 0x10a40d787ef026e 0x6449980970196 0x284127401981be 0x24cc1028018807b) (w 0x8c41c7401983e2 0x422045c5d10b6e 0x664998019012e 0x25c1c7823102c9)) (q (w 0x24cc0f8807f0196 0x16d404a85a480ff 0x24cc0e7807f0bb6 0x60414d407f812e) (w 0xd2c04584f30ffe 0xb942ea408b83d6 0x17ca04ac5b50552 0x84c47582a901fa))) (q (q (w 0x32c0f880950116 0x1fc00c8933012e 0x1fe0d780de8033 0x24401ec03d0b2d) (w 0x2302024c04902fa 0x13b427e408b82be 0x8ac2af86c90096 0x3742c7808b0092)) (q (w 0x112c177801905fa 0x32c214807f0722 0x55c1b04019812e 0x640ba8115027e) (w 0x1fc06f842903e2 0x15340f983268033 0x83c26784a70ad2 0x4c0fb40498416)))) (q (q (q (w 0x109c497401383f2 0x2460c7863e80ff 0x2563ea83bb062d 0x25407682a300d1) (w 0x64c40083cb0586 0x20041db82c30cce 0xc4c13a4069812a 0x25e1098176812b)) (q (w 0x42a065c289046d 0xd9c12840df85de 0x2c440640f78426 0x164c0b780a68163) (w 0x29e0568023011a 0x3f607680db0585 0x392053c0a705d9 0xc3415581098a66))) (q (q (w 0x4360b785928217 0x2b405380230216 0xd407e40a7811a 0x10c06d40358076) (w 0xf5414e40398072 0xee2a2881b01da 0x93a01cc1030071 0x23403980a70076)) (q (w 0x99418680ca8077 0xec1a9808d0b2e 0xb84102834a8077 0x156c18182ef0402) (w 0x61c2c8404383ce 0x7c01381ee814f 0xc74130803b016e 0x18342ed401f80e6))))) (q (q (q (q (w 0x2de03986b6804f 0xfc4164847d0b3d 0x151c05383dd00c6 0x166c2c881210452) (w 0x2302053c58f0b3a 0x4ec03780590272 0x16409c865a8197 0x15743bd80cb0282)) (q (w 0x98401d80250af2 0x7c1a783530ee2 0x16409c819c804b 0x164406780ea8197) (w 0x32c2c782370ce6 0x7c0128353011a 0x1cac00440258076 0x98403980250572))) (q (q (w 0x7c1a783530ee2 0xd4c05b86a8804b 0x144415c40b7803e 0x1b8c05340cb85ce) (w 0x32c18182fb0572 0x1cc05b8611061a 0x7c1a9834f0076 0x1bec1ec40a7804a)) (q (w 0x10a05bc1070256 0xf54076858f0276 0x10e00186f70662 0x2dc021881707a5) (w 0xec05380030166 0x7c1a7802500e6 0xbb2021c0730ade 0x42401a82c30072)))) (q (q (q (w 0x1bdc31183350256 0x14c417582ab05fe 0xc059804300b2 0x7c1a98025014e) (w 0x1cc186808d0076 0x2cc11e870e803f 0xe32012c0230006 0x2aa01ac58f1026)) (q (w 0x2fc16f4025804a 0x1d5c00f89488073 0xf4a01dc383003f 0x8c411240438112) (w 0x22602780e680e7 0x163a053c3690b55 0x6f42cb40ab8f1e 0xa62059c26504fe))) (q (q (w 0x90c02a85e30492 0xd8c15683a8816f 0xa0a05fc31306d6 0x19cc1798089118e) (w 0x32e11b82910316 0xf0c141828f0051 0x36e4598854819f 0x3ae0fc857f01c9)) (q (w 0x1f2207ec3850c7d 0x1592083c01f0716 0x1e12084c6350a3e 0x147c29582db0746) (w 0x178c2fa8203046e 0x8dc28f80388217 0x22e4010403985de 0x3aa010c1031012))))))) (q (q (q (q (q (q (w 0x21c0624115839e 0x31643e878e810f 0x342079c0f30311 0x3d41614007800e) (w 0x20140e140d18c7e 0x142c1b840f58046 0x3742c8411983d6 0x8ea091c58f0243)) (q (w 0x1f12095c86b0a92 0x7240f141378566 0x8b410b845d00fa 0x136424f825b0996) (w 0x7d4127407d824a 0x1a9c024412585a2 0xd2c1ee822f0a92 0x18b416e823b0452))) (q (q (w 0x84404981148277 0x57424981c6827f 0x7ac1b0850709e6 0x17d409d814183ce) (w 0x178c0a0824c82cb 0xe3a0a0c165020e 0x4fc2d78141045e 0x23c42cb8115013a)) (q (w 0xeac1a34115839e 0x85404980ea827f 0x13d404b4141839e 0xdcc287416d8d92) (w 0x5c415e80330622 0x39c1d388cf01fe 0xec433985390c9e 0x5be40980a481ff)))) (q (q (q (w 0xa0a063c4a5018d 0x14c05141718936 0x28e04480e701ca 0x8b411781450355) (w 0x5ce04b862d0c86 0x24aa048c0910235 0x2a418a41758472 0x1f5407684e48153)) (q (w 0x204c049838c82ef 0x163c3ea831702a2 0x8c2c8858b02ee 0xe84012835882ef) (w 0x5ac14b82a30102 0xf541ec815105c6 0x1a41ea4025870a 0x3b40bb8025070a))) (q (q (w 0x740aa40258b32 0x48200ec0c906b6 0x5d4034c58f0046 0x18fc012c177004a) (w 0x3b41ec863e8103 0x3e42f740c9804a 0x32401280fc81f3 0xf52064c025021a)) (q (w 0xd7c00f40fd870a 0x55618383088243 0x5ae323838501da 0x23418a82470185) (w 0x43416182e302d6 0x30e0128593004a 0xc3440f81310a35 0x4c61ad835704ca))))) (q (q (q (q (w 0xe140618591015a 0xbbc012810d0b2a 0xb0a056c0250c7e 0x94061c10d0042) (w 0x960648081015a 0x3e0078011054d 0x1b7a008c1490ca9 0xa0a040c7e9027a)) (q (w 0x1f3c146809509a6 0x8dc0c582910a56 0x2b625e858e812b 0xbcc3c2808900ed) (w 0x1324293851d0ef2 0x8ec0c58291013e 0x9b41a481eb0452 0x2061b3808080ef))) (q (q (w 0x93c18285890645 0xb142fa4095812a 0x27c1e440c98bc2 0xc4c18082830136) (w 0x165c1b28367004e 0xd7c09f83da804f 0x8dc29580ed0f9e 0x2540708388827b)) (q (w 0x1cf411b85390b92 0x3862cb82370ce6 0xe9a09fc45f0025 0x163a0a4c2cb05ae) (w 0x2343fb416b80aa 0x231c0674175849e 0x2242e780cb8196 0x5ca067c2370ce6)))) (q (q (q (w 0x3bc24d4177839e 0x19cc04484c7055e 0x33c1d68629046e 0x93c32782f10292) (w 0x8dc33980e700a6 0x10bc0bb8590819f 0x164c2c7808d0fee 0x15428384f30b3e)) (q (w 0x3440f3824f03d6 0x5f60a2813e82ef 0x44c0d0821b0695 0x7440e5822f0946) (w 0x163c257889d0726 0x17940ba81eb0712 0x16620c0c1770ba2 0x1343248597012a))) (q (q (w 0x93c1c4808d0096 0x5d42c7817707be 0xaac19e40958302 0xe24341804b0dd6) (w 0x25405d859706f6 0x71a04ac18102ea 0x274117814502ba 0x5b431683610ffe)) (q (w 0x17942e28249049e 0x2ee0f584f30ba2 0xbf4148837f014d 0xd7c2c880b905de) (w 0xf7c070801f00de 0x112c0ef83ee80df 0x2cc2bc82eb084e 0xc0c021835f0b22)))))) (q (q (q (q (q (w 0x5dc04a80bb00de 0x1be09085968087 0x5aa021c0d10085 0x5d42c7409582ea) (w 0x2542f185e50036 0x25602185990a32 0x8b401881a907f9 0x9341c4824f045e)) (q (w 0x17e40e782d10496 0x10c2ce40a78b9e 0x23409885968167 0xb1412781b706be) (w 0x10c05380b305ea 0x71a05cc0950b2a 0x18b402780e18352 0x3ac117809d0712))) (q (q (w 0x17cc2f881cf02da 0x2e42ef85c90cee 0x245a04ac0950086 0x45205cc38902ea) (w 0x2e408ac5cd0286 0x8bc07041218086 0x14c2c881190c5a 0x29c0908389009e)) (q (w 0x3f2070c0430172 0x169c2cb83bb0206 0x5b40a088f1005a 0x17942e28249039e) (w 0xb604a80b901c2 0x8bc04ac15b0251 0x17ec0ff81a5042e 0x5d428584e30b1e)))) (q (q (q (w 0x16740f883df03d6 0x942021c0430b3e 0x16442cc80f700de 0xb4059859f040a) (w 0xf04075406f8086 0x7c2c88385039e 0x165c36b8590803f 0x10c0168205003e)) (q (w 0x22342ca401f80de 0x165c18982370a72 0x7a016c01f004a 0x30c00f40438c7e) (w 0x7e2c98043005a 0x26c28a806d0635 0x93c18283ad05f2 0x85c10d8301036e))) (q (q (w 0x116c3c5402d8cee 0x126c28a824f00ce 0x8bc35984a1094e 0xbdc17c8051009a) (w 0x1b741bd82170436 0x6e14c801b0712 0x8bc11681a9027d 0x69c0d4846c8087)) (q (w 0x178a028c24d014a 0x10c04b401b8036 0x19e0ac82228087 0x1b609a80db0011) (w 0x141c118812501e1 0x1542f2406f83ce 0x2ce2a886ea814b 0x1d0205cc0b10001))))) (q (q (q (q (w 0xd6c1ab8075101a 0x36c44685de81b7 0x8dc29c8357061a 0x1f1c372820681b7) (w 0x4ca002c075000a 0x223c077841700a6 0x177c01582bf0712 0x36c00285290aa2)) (q (w 0x19cc21780e5011a 0xa340b84005846e 0x14ac1c487cf009a 0x14e148818b046e) (w 0x9c03a880d0b1e 0x23411b85390ce6 0x165c127809b013e 0x8dc29c80b3003e))) (q (q (w 0xdec2a780050b2e 0x33c2e24005803e 0x8dc29c80050b92 0x8dc29c80ce800b) (w 0x23940b9407583e2 0x73c05d80750be6 0x19cc0f3850703e2 0x1d611484a9046e)) (q (w 0x4ca002c42f000a 0x341c0841701de 0xde2059c24f0712 0x9c04782950682) (w 0x994148832107c2 0xba417682ef0d8a 0x153c05982ab056a 0x3433985390a8e)))) (q (q (q (w 0x8a41bd83050096 0xe24127823707ba 0x23e217801f0bee 0xbbc14081b70b2d) (w 0x105415c82e905da 0x19cc1bb80030d9e 0x7c04780010aca 0xe8c2344001800a)) (q (w 0x99427786cd07c2 0xaac17482ed05de 0x151c353854f0166 0x12c114837b060a) (w 0x42e588210712 0x10bc00f8599011e 0x55c0ca4001800a 0x22741b0804b0b1e))) (q (q (w 0x7ac25781cf0712 0x12a40cf8643023a 0x23c0e782290c5a 0x2342047c001000a) (w 0xd8406e800f0132 0x23c2f78389049e 0x1416a801f0002 0x23440680568003)) (q (w 0x29430685cf0b1e 0x6a002c2370ce6 0x2042cb401b80aa 0x23e05385e48103) (w 0x6a404e822d024d 0x14404b8643034e 0x17842e581cf0c5a 0x8a425481e70a0e)))))))) (q (q (q (q (q (q (q (w 0x2e400d858e814b 0x7c0f880050102 0x1d42e640058002 0x231c127401b8002) (w 0xafc13884c700fa 0x69c0d4813707c2 0x9cc1b783f307ba 0xb1441280a500c6)) (q (w 0x23c314801b05ea 0x14fc00280b70176 0x153c114854703ce 0x1600f800106f6) (w 0x9c041809b00a5 0x16c01f858f0b2e 0x14e433980570016 0x1400f8001046e))) (q (q (w 0x37446883608017 0x173c1c4809d0132 0x6e11b86730c1a 0xbc15580ef0de5) (w 0xb540bf86a905da 0x87410c40278096 0xa6444e804d005a 0x3c13280270b1e)) (q (w 0x20841c4824f0e7e 0x12bc11485470b96 0x2c00d811503d6 0x400f800505aa) (w 0xd8446880e6801f 0x244c0fc809d0132 0x45400781cf0426 0x1416a800b0036)))) (q (q (q (w 0x8a425482370ce6 0xc4426340058002 0x9a415f80ef0936 0xac2a88137111a) (w 0x2e11b85390bbe 0x108c11681d1023d 0x209c36e889d009a 0x3c013858e801f)) (q (w 0x18c13280170016 0x17bc2f8873f0712 0x156c00285290be6 0x12bc114854703ce) (w 0x41bd854f03d6 0x244c0214001803e 0x172c0e7862d0426 0x12a40f385070bea))) (q (q (w 0x23841c040058452 0x15b4193821f0832 0x8b411784a70aae 0x4aa005c2290d4e) (w 0x2c0a5800f828a 0x6e1ee838f0696 0x93c07381610701 0x15b419381d1043e)) (q (w 0x8b411784a70226 0x8a435382370ce6 0xae1e088aa804f 0x162c016c2e30b19) (w 0xbe1188001043a 0x16ec0d583f9001d 0x664003805e801f 0x214208803711ba))))) (q (q (q (q (w 0x45c1dd80b504be 0x3143c78879084e 0xac00785910c72 0x67c11484a9085e) (w 0xb440e817f0696 0x20d44718380800f 0x166c1ee815b094e 0xd2c003858f0346)) (q (w 0x8c4116822f005e 0x10bc2cf80010456 0x1e00f837b0a9e 0x59c018800d0f31) (w 0x5e407280e700e6 0x12bc11b86730b1a 0x86c10b82dd03d6 0xe3c10e8277071e))) (q (q (w 0x1e2cf8001000e 0xd1a007c41f01bd 0x60a016c0210216 0x165c2cd802d07e6) (w 0xf54177835f070a 0x16341dd81030a0a 0x156c10e82450b16 0x2222017c23103ce)) (q (w 0xf7426583e1002e 0xfcc2fd81a900c6 0x122a00bc5750c12 0xd7c22c83d3001e) (w 0x166c1f9827b11aa 0xac00b83bb0b3a 0x79c2b8855b0a0e 0x8ac11485470952)))) (q (q (q (w 0xbc1a5822f045a 0x9ec0168596801f 0xbbc2cd835f070a 0xeec081850507aa) (w 0x8c4017800f0b1a 0x25c0388590801f 0x1c2cf8001001e 0x164c00f81e70a0e)) (q (w 0x1940e5831a8003 0x522003c24f05a2 0x3e11b85390762 0x13c0d481a7038d) (w 0x16c2c74017849a 0x14d404f80be8057 0x14ac3398267025e 0x2016c2370a72))) (q (q (w 0x38c01c402f8c7e 0x4bc133813d0652 0x179413683470a6a 0x14ac33985970bee) (w 0xde01282370a72 0x165c016801f0b35 0x40178037004a 0x40618595003e)) (q (w 0x197c1314001805e 0x22bc2c7402d8f22 0x53c3cd811b035e 0x1dd4016814d033e) (w 0x4403811d07fe 0x1652016c0011282 0xbe13280298052 0xd1412740378ee2)))))) (q (q (q (q (q (w 0xda014c2910052 0x165c000847b08c2 0xb428c85990052 0xd7c01680bc8053) (w 0x6a406940298052 0x284028402d841e 0x203443a8596806f 0xb5c2c786eb0752)) (q (w 0xe2402a8539011a 0x1a01cc237049e 0x153c00d81470016 0x8a41bd83dd0a8e) (w 0xfe00084670bc2 0x12f40ab86db0495 0xd7c3eb84390236 0xa44046804b0b1e))) (q (q (w 0xe4127838900aa 0xa4000842f007e 0x18406380a28073 0x234006804f04ae) (w 0x8dc12783890ce6 0xd2a021c1f10682 0x151c01381a9028e 0x178c114807107ba)) (q (w 0x119c05880430bc2 0xf7401340438002 0x178c06b86dd009b 0xb4c02a85a70bc2) (w 0xa423380430b1e 0x1f3a021c0390002 0x145419180c904d6 0xcc006809b094a)))) (q (q (q (w 0x93c1c48305075a 0x14ac29c83010dd6 0xa40218597046e 0x522019c5990072) (w 0xfc2c880890196 0x14e4339824f0712 0x59201cc42f046e 0x1644364822f002e)) (q (w 0x93c00681eb095e 0x13436440178712 0x17842f185c5005a 0x79c2838467002e) (w 0x401c81eb095e 0x5e2cc80330052 0xce136890d054d 0xe61f083f7004d))) (q (q (w 0xfe1c283690b15 0x199c1ea804101c9 0x8dc339803f04fa 0xf60118591007a) (w 0x8ca00ec1010039 0x3c28084d503b2 0x5a42cc88c70332 0xc54025858f02ae)) (q (w 0xe2404488e506c2 0x3e11b86730486 0xe2c326801d0b6d 0x3c2ef85a701e6) (w 0x23405080930b2e 0x4a00ec03d049e 0x8cc088820d01ba 0x3c2f285df01e6))))) (q (q (q (q (w 0x231c24f850109b2 0xd8418a81690062 0x12a41ef82430712 0x27404c81cf0452) (w 0x54c00e803d049e 0x4e0258388801f 0x2842cb808d0c92 0x3e0a9824f001e)) (q (w 0x8c2c880ed0151 0x6b4048400f801e 0x7607682590362 0x16b407982390b75) (w 0xc9c07f82328063 0x231c0f085010ace 0xf740b4815d08a6 0x1a9c18a81cf06c2))) (q (q (w 0x27404c82370452 0x24c018803d849e 0x3c1218153049e 0x1a400e80690b32) (w 0x7433283c0803b 0x4e4001865a8063 0x7ea001c0230d52 0xc2c788b1081a)) (q (w 0x13cc132838d0096 0xd7c2cb81eb037a 0x8440481510782 0x8c2c8810502c6) (w 0x93a001c00f003a 0x3e01185910062 0xc00786650fa9 0x88400e4003803a)))) (q (q (q (w 0xf041608122801f 0x164400e8023049e 0x10412740318046 0x8c0188591003a) (w 0x1f5416080348063 0x942cb85910142 0xc007803101da 0x6ea001c01d0046)) (q (w 0x1642c7400f82fe 0x8e0af858e803b 0x163a018c17f09bd 0x1b042c740358abe) (w 0x1060bf81d6807f 0x163a021c17f0cfd 0x1d6c2c7404d825a 0x14e31c858e809f))) (q (q (w 0x6e202ac17f03b9 0x22c2c7405782fe 0x16e07a858e80b3 0x163a02fc7f70b1d) (w 0x22442c74061900a 0x196036858e80c7 0x165a034c0b10b1d 0x10143e14025804a)) (q (w 0x1ce001800080db 0xb0a03ac0030b25 0x213a03ec0ed0412 0x20623f847b09ae) (w 0x20e1c387910f85 0x432042c0030c7d 0x20203ec07d072e 0xc06140818706))))))) (q (q (q (q (q (q (w 0x8bc116817c8113 0x13cc1c7834b0ffe 0x11fa045c1cf03d6 0x1752036c39900da) (w 0xf600185d7007a 0x119c1ee8027000d 0x1e0f38507005a 0xd8404c809d11a1)) (q (w 0x7ac26480e50c76 0x6c1228314805b 0x8d42a785f50276 0xb400385ee811f) (w 0x119c01e808f05aa 0x5c01e402d80e6 0x2472016c02d0006 0xb401280f907ba))) (q (q (w 0xb611486a70006 0x17d2002c0050bed 0x842dd403d87ba 0x22c108806f0b5a) (w 0x14404089288043 0xf41ee85e1000a 0x8a435381cf03e2 0x116439b8596800b)) (q (w 0x7040008453065a 0x8a435380030bae 0x119c003808e807b 0xb401e802100e6) (w 0xe0c0c84007839e 0x165c01b85248043 0x23c11486a7039e 0x116403984670042)))) (q (q (q (w 0x1422b8453061a 0x164c11486a7039e 0x16001802d000e 0x6001807d0001) (w 0x1606e8005005a 0x162a003c003003d 0xc0144021820e 0xf7c04582110042)) (q (w 0x165a010c00500ea 0x132401080298e7a 0xec014402183d6 0xc340178354805b) (w 0x11ec17784590576 0x1dd41c1866707a6 0x13240168029039e 0x14003802103d6))) (q (q (w 0x7a010c085000f 0x14001802100fa 0x552002c0dd000e 0x67c05540079142) (w 0x1e441ce401f823a 0x15c213874300da 0x861ff80550082 0xd2a014c0670091)) (q (w 0x13cc00c87ff003e 0xa200fc00503d6 0x7ac25783dd0016 0x73c11a854f0a8e) (w 0x2e10782290d4e 0x1cc233842f0b36 0x7e03a801f000a 0xa608d84631185))))) (q (q (q (q (w 0x1400f8019009a 0xa200fc0dd00e6 0x640f88021009e 0x66002807307fe) (w 0x940f584f30e41 0x3e2010c1cf003e 0xc01085930016 0x1cc2338005085e)) (q (w 0x6400f8001003e 0x1600180d08003 0x1642005c32f0855 0x1f7c0ed40198002) (w 0xc4c04d83ad124a 0x93c11486a70602 0x11c087806a803f 0xc3c010c3bd04c2))) (q (q (w 0xd42cb83870106 0x3402585b5003e 0x46c127838901e6 0x119c00185d50382) (w 0x14e400c807b00c2 0x15d2006c073046e 0x8430483dd0072 0x20c18780d504ca)) (q (w 0x151c2338003070e 0xd4127808d0452 0x1ec1c4804b0236 0x1cc00c807100c2) (w 0x9bc24e400d801a 0xe24025800d0b2e 0x8dc29c8019002a 0x164029400d80e6)))) (q (q (q (w 0x23b4011805a803f 0x8630280d903d2 0x76010801d00c9 0x1cc0068019002a) (w 0x17400f400d810a 0xa2a00fc6f10572 0xba400f825d0f42 0x1ec2a5811b05d6)) (q (w 0x7e030802b001a 0xe0c1c3854b0199 0x1cc009801e8043 0x2124145401f8032) (w 0x30c00f40238d52 0x72006c00d0006 0x3600680190056 0x114056803f1105))) (q (q (w 0x34015849d0046 0xadc0e98008803b 0xbf400582e90236 0x3400e808706fa) (w 0xc07d80130056 0x1cc03082d5001a 0x201c03940098032 0x640048605001a)) (q (w 0xc061863e8013 0x9a004c0090017 0x138c0ad83dd0022 0x8bc04a800d83d6) (w 0x1b7414c84e3045a 0x1cc233800103d6 0x16740048075034a 0x4404480850023)))))) (q (q (q (q (q (w 0x11d449f848a8023 0x1fc2138043088e 0xa441d582ef0182 0x2400c80150316) (w 0x4400180fb06be 0xe4a009c2d500e6 0x4c2f7801b001a 0x119c1bd854f00ea)) (q (w 0x440018009085e 0x236c245400d80e6 0x46c214866f02f6 0x1e6c3e9822704f2) (w 0x341ff82d501f6 0xc03980190022 0x1c3422a800e801b 0x203c018400f8d72))) (q (q (w 0xc0c16a80fb0042 0x6400a8011001a 0x3c004800300e6 0x1cc00480190006) (w 0x2c008800d0606 0xc00b80748013 0x242ca400b8012 0x99408e82a6801b)) (q (w 0x641c1835b040e 0x11fa007c00b00e6 0x2c1c183a1109e 0x6400780af0012) (w 0x1652007c59b00e6 0xd22008c0090066 0xfc4008808d0e62 0x8ec2a483dd07c2)))) (q (q (q (w 0x165c004859504da 0x166c0398019001e 0x464098388801f 0x17c031819710a9) (w 0x6430280090006 0x3e0048011001e 0x1a008c0e90b15 0xb0c08688d9072e)) (q (w 0x3b400480030c7e 0x2152003c00f00e6 0xfc41f2811d06ea 0x152403b835f08fe) (w 0xc3c2cb80790476 0x17442e185d50bae 0x3e00480010006 0x3c0048003002d))) (q (q (w 0xe5c3438006801f 0xd32007c073001e 0xe0c00380090bfa 0x93c04682568027) (w 0x4c0e6831900d2 0x641c180070012 0x93a00ac0730016 0x3e00785970e0a)) (q (w 0xbbc0094015802a 0x994001800d0212 0x240b7808d06b6 0x1cc0058383002a) (w 0x15943398010801b 0xe00480030b2a 0x1642004c00d001d 0x1c1ff8001030a))))) (q (w 0x2430a800a8003 0x165a006c00700e6 0x42e9800d0006 0x1c004807307fe) (w 0x1400340018016 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h31 h55 h59 h61 h72 h79 h92 h95 h117 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1388 u92 92) u95 95),Z2679,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z486,Z1790,(R u126 (R u125 Z3208 125) 126),Z486⟩,⟨Z815,Z2043,Z3598,Z815⟩,⟨Z1135,Z2254,Z3882,Z1135⟩⟩,⟨⟨(R u65 Z126 65),(R (R u29 (R Z1468 u13 13) 29) u31 31),(R u53 Z2756 53),(R u65 Z126 65)⟩,⟨(R u15 Z531 15),(R u98 Z1837 98),Z3321,(R u15 Z531 15)⟩,⟨Z935,Z2117,Z3688,Z935⟩,⟨Z1184,Z2275,Z3918,Z1184⟩⟩,⟨⟨(R u65 Z237 65),(R u126 Z1546 126),Z2898,(R u65 Z237 65)⟩,⟨Z604,(R u34 Z1911 34),Z3462,Z604⟩,⟨(R Z969 u81 81),Z2170,Z3762,(R Z969 u81 81)⟩,⟨(R Z1233 u72 72),Z2435,Z4032,(R Z1233 u72 72)⟩⟩,⟨⟨Z406,(R u98 Z1739 98),(R u126 Z3003 126),Z406⟩,⟨Z723,Z1991,Z3542,Z723⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2224,Z3831,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨(R u18 Z1306 18),(R (R Z2615 u55 55) u59 59),Z4108,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1393 u95 95) u123 123),Z2690,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z509 u66 66),(R Z1795 u97 97),(R u126 (R u125 Z3212 125) 126),(R Z509 u66 66)⟩,⟨(R (R Z824 u72 72) u79 79),(R Z2060 u72 72),Z3616,(R (R Z824 u72 72) u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3886,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R u126 Z2794 126),(R u65 Z130 65)⟩,⟨Z546,Z1850,Z3333,Z546⟩,⟨(R Z941 u17 17),(R u34 Z2128 34),Z3721,(R Z941 u17 17)⟩,⟨Z1200,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z3929,Z1200⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R Z1627 u31 31),(R (R Z2907 u119 119) u128 128),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z616 u92 92),(R u98 Z1936 98),Z3467,(R Z616 u92 92)⟩,⟨(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3789,(R u18 Z981 18)⟩,⟨(R u29 Z1241 29),(R Z2460 u47 47),Z4041,(R u29 Z1241 29)⟩⟩,⟨⟨(R u65 Z434 65),Z1752,Z3085,(R u65 Z434 65)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2008 u111 111) u119 119),Z3572,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2230,Z3847,(R u18 Z1081 18)⟩,⟨(R u82 Z1323 82),Z2630,Z4118,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,(R Z2697 u114 114),(R u1 Z101 1)⟩,⟨(R u15 Z517 15),(R u34 Z1802 34),(R u63 Z3270 63),(R u15 Z517 15)⟩,⟨(R u18 Z891 18),(R u57 (R u45 Z2070 45) 57),Z3633,(R u18 Z891 18)⟩,⟨Z1161,Z2265,(R (R Z3901 u8 8) u72 72),Z1161⟩⟩,⟨⟨(R u1 Z206 1),(R u29 Z1503 29),Z2877,(R u1 Z206 1)⟩,⟨Z558,(R u45 Z1867 45),Z3341,Z558⟩,⟨Z952,(R u98 Z2148 98),Z3733,Z952⟩,⟨Z1213,(R u45 Z2333 45),Z3938,Z1213⟩⟩,⟨⟨(R u15 Z317 15),Z1646,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u15 Z317 15)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1948 98),Z3493,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1000 82),Z2205,Z3805,(R u82 Z1000 82)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2479,Z4067,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u65 Z446 65),Z1765,(R Z3093 u59 59),(R u65 Z446 65)⟩,⟨(R u15 Z780 15),Z2013,Z3578,(R u15 Z780 15)⟩,⟨(R u82 Z1107 82),Z2236,Z3858,(R u82 Z1107 82)⟩,⟨Z1341,Z2647,Z4137,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1411,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u65 Z116 65)⟩,⟨(R u15 Z524 15),(R u98 Z1827 98),(R u63 Z3274 63),(R u15 Z524 15)⟩,⟨(R u82 Z910 82),Z2094,Z3644,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2269,(R (R Z3909 u8 8) u72 72),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1540,(R Z2881 u55 55),(R u65 Z227 65)⟩,⟨Z565,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3424,Z565⟩,⟨Z963,(R u98 Z2157 98),Z3739,Z963⟩,⟨Z1226,Z2370,Z3952,Z1226⟩⟩,⟨⟨Z342,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2965,Z342⟩,⟨Z716,Z1971,Z3500,Z716⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z2220 u123 123),Z3823,(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1288,(R (R Z2486 u111 111) u128 128),Z4075,Z1288⟩⟩,⟨⟨(R u65 Z452 65),Z1778,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u15 Z787 15),Z2028,Z3593,(R u15 Z787 15)⟩,⟨(R u82 Z1115 82),Z2247,Z3868,(R u82 Z1115 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2656,Z4163,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2680,(R u65 Z24 65)⟩,⟨Z498,Z1791,(R u126 (R u125 Z3209 125) 126),Z498⟩,⟨Z816,Z2045,Z3601,Z816⟩,⟨Z1141,Z2255,Z3883,Z1141⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u53 Z2757 53),(R u65 Z127 65)⟩,⟨Z536,(R u98 Z1838 98),Z3325,Z536⟩,⟨Z936,(R u34 Z2119 34),Z3716,Z936⟩,⟨Z1187,(R u45 Z2281 45),Z3923,Z1187⟩⟩,⟨⟨(R u65 Z238 65),Z1606,Z2901,(R u65 Z238 65)⟩,⟨Z613,(R u34 Z1916 34),Z3463,Z613⟩,⟨Z970,Z2174,Z3763,Z970⟩,⟨(R Z1234 u72 72),Z2446,Z4035,(R Z1234 u72 72)⟩⟩,⟨⟨(R u1 Z415 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z3004 126),(R u1 Z415 1)⟩,⟨(R u15 Z729 15),Z1997,Z3543,(R u15 Z729 15)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2226,Z3835,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨Z1311,(R (R Z2616 u55 55) u59 59),Z4110,Z1311⟩⟩⟩,⟨⟨⟨Z88,Z1395,Z2691,Z88⟩,⟨(R Z510 u66 66),(R Z1796 u97 97),(R (R u126 Z3229 126) u128 128),(R Z510 u66 66)⟩,⟨(R (R Z825 u72 72) u79 79),(R Z2063 u72 72),Z3619,(R (R Z825 u72 72) u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2259,(R (R Z3895 u8 8) u72 72),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),Z1500,Z2795,(R (R Z188 u66 66) u72 72)⟩,⟨Z547,Z1852,Z3335,Z547⟩,⟨Z948,(R u34 Z2132 34),Z3722,Z948⟩,⟨(R Z1205 u8 8),Z2329,Z3931,(R Z1205 u8 8)⟩⟩,⟨⟨Z300,(R Z1629 u31 31),(R (R Z2909 u119 119) u128 128),Z300⟩,⟨(R Z617 u92 92),(R u98 Z1937 98),Z3488,(R Z617 u92 92)⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3799,(R u18 Z983 18)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2472,Z4044,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z1754,Z3089,(R u65 Z437 65)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R Z2009 u111 111) u119 119),Z3574,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u18 Z1088 18),Z2231,Z3848,(R u18 Z1088 18)⟩,⟨(R u82 Z1331 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z4120,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,(R Z2699 u114 114),(R u1 Z102 1)⟩,⟨(R u15 Z518 15),(R u34 Z1810 34),(R u63 Z3271 63),(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u57 (R u45 Z2076 45) 57),Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,Z2266,(R (R Z3903 u8 8) u72 72),Z1167⟩⟩,⟨⟨(R u1 Z207 1),(R Z1526 u62 62),Z2878,(R u1 Z207 1)⟩,⟨(R Z559 u79 79),(R u53 Z1868 53),Z3382,(R Z559 u79 79)⟩,⟨Z960,(R u98 Z2151 98),Z3735,Z960⟩,⟨Z1215,(R u126 Z2367 126),Z3944,Z1215⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u15 Z318 15)⟩,⟨Z671,Z1955,Z3495,Z671⟩,⟨(R u82 Z1009 82),Z2211,Z3806,(R u82 Z1009 82)⟩,⟨Z1264,(R (R Z2482 u111 111) u128 128),Z4068,Z1264⟩⟩,⟨⟨(R u65 Z447 65),(R Z1768 u33 33),(R Z3096 u59 59),(R u65 Z447 65)⟩,⟨(R u15 Z781 15),Z2016,Z3579,(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),Z2240,Z3860,(R u82 Z1109 82)⟩,⟨Z1343,Z2652,Z4139,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1412,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u65 Z117 65)⟩,⟨(R u15 Z525 15),(R u98 Z1828 98),Z3317,(R u15 Z525 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3682,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2270,(R (R Z3912 u8 8) u72 72),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u126 Z1541 126),(R Z2883 u55 55),(R u65 Z231 65)⟩,⟨Z581,Z1905,Z3432,Z581⟩,⟨(R Z964 u81 81),(R u98 Z2158 98),Z3741,(R Z964 u81 81)⟩,⟨(R Z1229 u72 72),(R u126 Z2371 126),Z3955,(R Z1229 u72 72)⟩⟩,⟨⟨Z345,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u57 Z2968 57),Z345⟩,⟨Z719,(R (R Z1979 u47 47) u55 55),Z3538,Z719⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R Z2221 u111 111) u123 123),Z3826,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u18 Z1297 18),(R Z2487 u128 128),Z4077,(R u18 Z1297 18)⟩⟩,⟨⟨Z459,Z1779,(R (R (R Z3120 u92 92) u123 123) u128 128),Z459⟩,⟨Z789,Z2039,Z3594,Z789⟩,⟨(R u82 Z1120 82),Z2250,Z3875,(R u82 Z1120 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2664,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2681,(R u65 Z25 65)⟩,⟨Z504,Z1792,(R u126 (R u125 Z3210 125) 126),Z504⟩,⟨Z819,Z2051,Z3613,Z819⟩,⟨(R (R Z1151 u31 31) u55 55),Z2256,Z3884,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R Z2779 u50 50) u62 62),(R u65 Z128 65)⟩,⟨Z541,(R u98 Z1839 98),Z3327,Z541⟩,⟨(R Z938 u17 17),(R u34 Z2122 34),Z3718,(R Z938 u17 17)⟩,⟨Z1191,(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z3925,Z1191⟩⟩,⟨⟨(R u65 Z239 65),Z1617,Z2904,(R u65 Z239 65)⟩,⟨(R Z614 u92 92),(R u34 Z1922 34),Z3464,(R Z614 u92 92)⟩,⟨(R u18 Z971 18),Z2179,Z3764,(R u18 Z971 18)⟩,⟨Z1235,(R Z2458 u47 47),Z4038,Z1235⟩⟩,⟨⟨(R u1 Z420 1),Z1746,(R (R Z3015 u114 114) u121 121),(R u1 Z420 1)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R Z2005 u111 111) u119 119),Z3546,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨Z1076,Z2228,Z3837,Z1076⟩,⟨(R u82 Z1319 82),(R (R Z2619 u55 55) u59 59),Z4112,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1398,(R Z2695 u114 114),(R u1 Z99 1)⟩,⟨Z512,(R u34 Z1800 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z512⟩,⟨(R (R Z827 u72 72) u79 79),Z2064,Z3620,(R (R Z827 u72 72) u79 79)⟩,⟨Z1156,Z2261,(R (R Z3896 u8 8) u72 72),Z1156⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u29 Z1501 29),(R (R Z2802 u114 114) u117 117),(R (R Z190 u66 66) u72 72)⟩,⟨Z548,(R u45 Z1854 45),Z3337,Z548⟩,⟨Z950,(R u34 Z2134 34),Z3724,Z950⟩,⟨Z1210,(R u45 Z2330 45),Z3934,Z1210⟩⟩,⟨⟨(R u15 Z314 15),(R Z1630 u31 31),(R (R Z2910 u119 119) u128 128),(R u15 Z314 15)⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1942 98),Z3489,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z985 18),(R (R Z2196 u47 47) u59 59),Z3800,(R u18 Z985 18)⟩,⟨(R u29 Z1247 29),Z2474,Z4046,(R u29 Z1247 29)⟩⟩,⟨⟨(R u65 Z440 65),Z1763,Z3091,(R u65 Z440 65)⟩,⟨Z777,(R (R Z2010 u111 111) u119 119),Z3575,Z777⟩,⟨(R u18 Z1094 18),Z2233,Z3849,(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4122,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1404,(R u53 Z2706 53),(R u1 Z103 1)⟩,⟨(R u15 Z519 15),(R u34 Z1813 34),(R u63 Z3272 63),(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R u45 Z2077 45),Z3641,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2267,(R (R Z3906 u8 8) u72 72),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z221 65),Z1538,Z2879,(R u65 Z221 65)⟩,⟨(R Z560 u79 79),(R u53 (R u45 Z1872 45) 53),Z3385,(R Z560 u79 79)⟩,⟨Z961,(R u98 Z2152 98),Z3737,Z961⟩,⟨Z1217,Z2368,Z3946,Z1217⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u15 Z320 15)⟩,⟨(R Z694 u13 13),Z1958,Z3496,(R Z694 u13 13)⟩,⟨(R u82 Z1012 82),(R (R Z2217 u111 111) u123 123),Z3810,(R u82 Z1012 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R Z2484 u111 111) u128 128),Z4070,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1769 u33 33),Z3111,(R u65 Z449 65)⟩,⟨(R u15 Z783 15),Z2019,Z3589,(R u15 Z783 15)⟩,⟨(R u82 Z1113 82),Z2241,Z3861,(R u82 Z1113 82)⟩,⟨Z1344,Z2653,Z4154,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1413,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u65 Z118 65)⟩,⟨(R u15 Z529 15),(R u98 Z1829 98),Z3318,(R u15 Z529 15)⟩,⟨Z917,(R (R Z2112 u97 97) u109 109),Z3684,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2271,(R (R Z3914 u8 8) u72 72),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u126 Z1542 126),(R Z2884 u55 55),(R u65 Z232 65)⟩,⟨Z588,(R u34 Z1906 34),Z3458,Z588⟩,⟨(R Z966 u81 81),(R u98 Z2161 98),Z3756,(R Z966 u81 81)⟩,⟨(R Z1231 u72 72),(R u126 Z2374 126),Z3957,(R Z1231 u72 72)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u98 Z1735 98),Z2981,(R (R Z347 u72 72) u79 79)⟩,⟨Z721,(R (R Z1982 u47 47) u55 55),Z3539,Z721⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z2222 u111 111) u123 123),Z3829,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u18 Z1299 18),(R u57 (R u53 Z2499 53) 57),Z4103,(R u18 Z1299 18)⟩⟩,⟨⟨Z469,Z1780,(R (R Z3121 u92 92) u123 123),Z469⟩,⟨Z793,Z2040,Z3595,Z793⟩,⟨Z1126,Z2252,Z3880,Z1126⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2673 u50 50),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2682,(R u65 Z28 65)⟩,⟨(R Z507 u66 66),(R Z1794 u97 97),(R u126 (R u125 Z3211 125) 126),(R Z507 u66 66)⟩,⟨Z822,Z2054,Z3614,Z822⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3885,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R u126 Z2793 126),(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1841 98),Z3328,Z542⟩,⟨(R Z940 u17 17),(R u34 Z2125 34),Z3719,(R Z940 u17 17)⟩,⟨Z1197,(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z3928,Z1197⟩⟩,⟨⟨Z293,Z1618,(R (R Z2906 u119 119) u128 128),Z293⟩,⟨(R Z615 u92 92),(R u98 Z1932 98),Z3465,(R Z615 u92 92)⟩,⟨(R u18 Z972 18),(R (R Z2191 u47 47) u59 59),Z3787,(R u18 Z972 18)⟩,⟨(R u29 Z1236 29),(R Z2459 u47 47),Z4039,(R u29 Z1236 29)⟩⟩,⟨⟨(R u1 Z421 1),Z1751,Z3071,(R u1 Z421 1)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R Z2006 u111 111),Z3564,(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2229,Z3842,(R u18 Z1077 18)⟩,⟨(R u82 Z1322 82),(R (R Z2620 u55 55) u59 59),Z4115,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1399,(R Z2696 u114 114),(R u1 Z100 1)⟩,⟨(R u15 Z513 15),(R u34 Z1801 34),(R u63 Z3269 63),(R u15 Z513 15)⟩,⟨(R (R Z828 u72 72) u79 79),(R u57 Z2067 57),Z3632,(R (R Z828 u72 72) u79 79)⟩,⟨Z1158,Z2262,(R (R Z3900 u8 8) u72 72),Z1158⟩⟩,⟨⟨Z194,(R u29 Z1502 29),Z2859,Z194⟩,⟨Z554,(R u53 (R u45 Z1866 45) 53),Z3339,Z554⟩,⟨Z951,(R u98 Z2145 98),Z3726,Z951⟩,⟨Z1212,(R u45 Z2331 45),Z3936,Z1212⟩⟩,⟨⟨(R u15 Z315 15),(R Z1631 u31 31),(R u57 Z2932 57),(R u15 Z315 15)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u98 Z1943 98),Z3491,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z997 82),Z2200,Z3803,(R u82 Z997 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2476,Z4048,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1764,(R Z3092 u59 59),(R u65 Z443 65)⟩,⟨(R u15 Z778 15),Z2011,Z3577,(R u15 Z778 15)⟩,⟨(R u82 Z1103 82),Z2235,Z3854,(R u82 Z1103 82)⟩,⟨(R Z1337 u92 92),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4135,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1407,(R (R (R u53 Z2721 53) u55 55) u61 61),(R u1 Z104 1)⟩,⟨Z522,(R u98 Z1826 98),(R u63 Z3273 63),Z522⟩,⟨(R u82 Z907 82),(R u57 Z2080 57),Z3642,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2268,(R (R Z3907 u8 8) u72 72),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u126 Z1539 126),(R Z2880 u55 55),(R u65 Z226 65)⟩,⟨(R Z564 u79 79),Z1882,Z3417,(R Z564 u79 79)⟩,⟨Z962,(R u98 Z2154 98),Z3738,Z962⟩,⟨Z1223,(R u126 Z2369 126),Z3949,Z1223⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z1656 u95 95) u128 128),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z323 u8 8)⟩,⟨(R Z695 u13 13),Z1962,Z3498,(R Z695 u13 13)⟩,⟨Z1023,(R (R Z2219 u111 111) u123 123),Z3817,Z1023⟩,⟨(R (R (R Z1287 u81 81) u93 93) u121 121),(R (R Z2485 u111 111) u128 128),Z4073,(R (R (R Z1287 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z1777,(R (R Z3118 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u15 Z784 15),Z2025,Z3591,(R u15 Z784 15)⟩,⟨(R u82 Z1114 82),Z2242,Z3866,(R u82 Z1114 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2654,Z4156,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u29 Z1452 29),Z2753,(R u65 Z125 65)⟩,⟨(R u15 Z530 15),(R u98 Z1836 98),Z3319,(R u15 Z530 15)⟩,⟨Z924,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3686,Z924⟩,⟨Z1182,Z2273,(R (R Z3916 u8 8) u72 72),Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z1545 126),Z2897,(R u65 Z233 65)⟩,⟨Z598,(R u34 Z1910 34),Z3460,Z598⟩,⟨(R Z967 u81 81),(R u98 Z2163 98),Z3758,(R Z967 u81 81)⟩,⟨(R Z1232 u72 72),(R u126 Z2375 126),Z3959,(R Z1232 u72 72)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u98 Z1736 98),(R (R Z2991 u50 50) u62 62),(R (R Z348 u72 72) u79 79)⟩,⟨Z722,(R (R Z1983 u47 47) u55 55),Z3540,Z722⟩,⟨Z1052,Z2223,Z3830,Z1052⟩,⟨(R u18 Z1302 18),Z2594,Z4105,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z483 u2 2),Z1789,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z483 u2 2)⟩,⟨Z796,Z2042,Z3596,Z796⟩,⟨Z1129,Z2253,Z3881,Z1129⟩,⟨Z1381,Z2678,Z1381,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
