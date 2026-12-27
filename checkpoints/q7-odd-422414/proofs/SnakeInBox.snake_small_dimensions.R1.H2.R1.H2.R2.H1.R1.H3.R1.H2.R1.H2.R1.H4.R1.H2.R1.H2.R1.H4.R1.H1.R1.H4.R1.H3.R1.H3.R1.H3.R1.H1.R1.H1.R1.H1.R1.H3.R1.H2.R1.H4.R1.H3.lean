import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s1864028 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (lf 8633913990596238000266) (lf 53331750412305) (lf 136904835801273)) (node (node (lf 43433863553039) (lf 138553901154406) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 53332287332377) (lf 3391789)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 7181492323) (lf 3441003)) (node (lf 1253521) (lf 7047159881) (lf 110016824868412175078228012) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 139104597410012)) (node (lf 26939175854089) (lf 3825655859) (lf 136903762026649) (lf 3350935)) (node (lf 7969822186296669536392) (lf 9298010295745849426076) (lf 1612345848116297798) (lf 3473779)) (node (lf 1417385) (lf 12175202411205714526218) (lf 1925351) (lf 136349911810076))) (node (node (node (lf 900812294652559497) (lf 123159127523406) (lf 900812294652559497) (lf 900812294652559497)) (lf 11745419407) (lf 7852499029) (lf 3547567)) (node (lf 12013723795) (lf 66524279136281) (lf 14094516378) (lf 3408207)) (node (lf 12550660251) (lf 811075) (lf 108807751456828358694338600) (lf 3441021)) (node (lf 127005875298439) (lf 5436448781) (lf 132507057660081) (lf 136350046027806))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 16174686377) (lf 1540279456911376406) (lf 3408159)) (node (lf 17044108140551) (lf 9150418326558640242840) (lf 16980353181) (lf 3440993)) (node (lf 8117414155484147122316) (lf 56630151012359) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 15637815465) (lf 1504246261309063182) (lf 139104933028053) (lf 15704809578)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 62128917192777) (lf 136904768684216)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 93091568025198314593337364) (lf 66526963769369) (lf 3162419)) (node (lf 31337759301641) (lf 12685107381) (lf 1876069) (lf 3342701)) (node (lf 319523) (lf 14564270279) (lf 139104396091597) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 1728595) (lf 1139544861982818492)) (node (lf 10035389073414974177288) (lf 101717107957927) (lf 8265118743802991411352) (lf 3260741)) (node (lf 32437539397651) (lf 450607) (lf 15638257831) (lf 3375481)) (node (lf 1876141) (lf 13758980235) (lf 1892527) (lf 95668115193886))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 16443416787) (lf 3375377)) (node (lf 14161436819) (lf 12416639157) (lf 68725987057741) (lf 3539279)) (node (lf 1286173) (lf 1745097) (lf 136905372803273) (lf 3383707)) (node (lf 1384489) (lf 14832738507) (lf 203417436569682) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 136354475212896) (lf 42333143965709) (lf 42333143965709)) (lf 3959857203) (lf 119311441649815) (lf 3178789)) (node (lf 47832447000599) (lf 11584825526706189451290) (lf 9298167940976408625308) (lf 3539297)) (node (lf 10671579279) (lf 118210990497927) (lf 15906726059) (lf 86871619387416)) (node (lf 1400875) (lf 14027448523) (lf 1117027413064843444) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 15369420854) (lf 89070240874630) (lf 89070240874630)) (lf 90673421238059478307651596) (lf 123709085573321) (lf 68726792364093)) (node (lf 113810124955783) (lf 16443154611) (lf 119311441764505) (lf 3522871)) (node (lf 10330573011789929414664) (lf 139100906021045) (lf 958565) (lf 3441009)) (node (lf 1368227) (lf 15638077641) (lf 9298240007368016167084) (lf 10469531676))) (node (node (node (lf 1122313) (lf 138550948364346) (lf 1122313) (lf 1122313)) (lf 97318524510375) (lf 12470386349580669698066) (lf 3260675)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3375433)) (node (lf 10537361555) (lf 12685090993) (lf 66528037642343) (lf 3473785)) (node (lf 88858040197222780681601030) (lf 15772246155) (lf 1657386792527921232) (lf 113260301500446))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 11879702701) (lf 14564368533) (lf 3473689)) (node (lf 46731190542357) (lf 16711622839) (lf 68725718491165) (lf 3408215)) (node (lf 51131384569869) (lf 1876181) (lf 8855486620552901755048) (lf 95667175669776)) (node (lf 7046832169) (lf 15906513101) (lf 2007157) (lf 13825761358))) (node (node (node (lf 918820095555379338) (lf 15705350250) (lf 918820095555379338) (lf 918820095555379338)) (lf 102816619602099) (lf 118761685827734) (lf 3309861)) (node (lf 118209782161559) (lf 102816351084699) (lf 193520556802128) (lf 3424615)) (node (lf 10671595665) (lf 963883583378350214) (lf 1941613) (lf 102264782405656)) (node (lf 96218878664843) (lf 113813078204559) (lf 66528306077753) (lf 113261375242286)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 132506252353737) (lf 1711436585126035516)) (node (lf 7600842263877932630150) (lf 16443220149) (lf 119311441666201) (lf 3277117)) (node (lf 10268893321) (lf 16980091061) (lf 2007269) (lf 3539313)) (node (lf 10773348927599370633250) (lf 1663051) (lf 1974507) (lf 15369207836))) (node (node (node (lf 92918464454791) (lf 15704342595) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 5973385299) (lf 3416479)) (node (lf 5570453523) (lf 100617260679318) (lf 120960373571738) (lf 3162443)) (node (lf 102815008776339) (lf 12617973936) (lf 66527500754985) (lf 3219847)) (node (lf 127005875314855) (lf 6241755211) (lf 16175177905) (lf 15369224222))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 16174686383) (lf 9003002018649834406036) (lf 3277083)) (node (lf 954862087519273109) (lf 16711622837) (lf 16980353237) (lf 3539287)) (node (lf 10478164998020038606860) (lf 56630151028807) (lf 59930565173323) (lf 117657408552976)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 8389566549) (lf 15033720928))) (node (node (node (lf 43431850270731) (lf 16913309820) (lf 43431850270731) (lf 43431850270731)) (lf 837768498751226002) (lf 53332287348761) (lf 3309863)) (node (lf 100615985488007) (lf 103366643761306) (lf 15101305041) (lf 3309929)) (node (lf 1843359) (lf 5973286983) (lf 68726792478797) (lf 123155503644696)) (node (lf 129205167055019) (lf 1712209) (lf 1693419987324829752) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550143057966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695749628042) (lf 62127843434513) (lf 136905574121688)) (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 3825639445) (lf 66526426865689) (lf 3506477)) (node (lf 7896026202252887867526) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 1843353) (lf 7047028745) (lf 132507057873069) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 8855446076609906966672) (lf 139104597409980)) (node (lf 26939175837705) (lf 3825655847) (lf 136904298930377) (lf 3547567)) (node (lf 1269787) (lf 483383) (lf 1612345848116297766) (lf 3506547)) (node (lf 1482921) (lf 12175328511995280900106) (lf 1925327) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 15369617486) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 102762974726248130400632852) (lf 3383707)) (node (lf 14161207443) (lf 66524279119897) (lf 1810525) (lf 3440975)) (node (lf 12550627475) (lf 630857) (lf 136905372803303) (lf 3473789)) (node (lf 6715398561535624495238) (lf 7315496973) (lf 1085497268139327664) (lf 138549069316126))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 3440927)) (node (lf 47830836387863) (lf 1531963) (lf 139103322218709) (lf 3473761)) (node (lf 1302559) (lf 56630687883271) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 12416524425) (lf 1504246261309030414) (lf 139104933028021) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 4094009357) (lf 62127843385361) (lf 1121530463204868280)) (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (lf 12416622771) (lf 66526426767385) (lf 3391797)) (node (lf 48929945346057) (lf 12685107373) (lf 827491) (lf 3285391)) (node (lf 352291) (lf 15638012103) (lf 139104396091565) (lf 95667980976156))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 3154468903) (lf 5839167571) (lf 3162371)) (node (lf 10035389090457605750796) (lf 101717107957911) (lf 9150593986187843240088) (lf 3293509)) (node (lf 32437539397643) (lf 450591) (lf 15503777959) (lf 3408249)) (node (lf 1876149) (lf 129206375243915) (lf 1695919) (lf 100066161770526))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 62125695672337) (lf 14295916693) (lf 3457297)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 53332555702301) (lf 3277139)) (node (lf 15944730714125) (lf 1876169) (lf 136905372803241) (lf 85771570872336)) (node (lf 3288670247) (lf 15906480331) (lf 203417436569650) (lf 12215148598))) (node (node (node (lf 9887797121270329483274) (lf 138553498501216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3691405331) (lf 118761685926086) (lf 3195173)) (node (lf 100615582834835) (lf 103916399648939) (lf 1843297) (lf 3342691)) (node (lf 10671546511) (lf 127007083520135) (lf 130307900137643) (lf 10939990040)) (node (lf 58826892337163) (lf 114912858300559) (lf 1135041811574325428) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 132506252353743) (lf 1711436585663037532)) (node (lf 113811198828687) (lf 12685090997) (lf 123709622509769) (lf 3211577)) (node (lf 10330573028832560988180) (lf 139100906021037) (lf 1876195) (lf 3457393)) (node (lf 1400995) (lf 15638143177) (lf 8855504637150434525356) (lf 113260167282716))) (node (node (node (lf 13745036271623) (lf 14362001475) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 14430150867) (lf 3293443)) (node (lf 1204243) (lf 101167352135846) (lf 14832787611) (lf 3424585)) (node (lf 102814874558603) (lf 1548473) (lf 62129454243913) (lf 3506553)) (node (lf 100617059377319) (lf 1053955576194228362) (lf 1657386792527921200) (lf 117658348077086))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 11879702697) (lf 16443482325) (lf 3490073)) (node (lf 954848893111279762) (lf 101717107875993) (lf 15101305045) (lf 3424599)) (node (lf 10478020865789331144716) (lf 125358554317000) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 7046897705) (lf 14027432077) (lf 8389599349) (lf 14362001443))) (node (node (node (lf 918828891648401546) (lf 16108003440) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617462112403) (lf 118211594469526) (lf 3326245)) (node (lf 100615985488019) (lf 846779546229620890) (lf 193520556769360) (lf 3457383)) (node (lf 1302685) (lf 1035941177416278150) (lf 68727060930667) (lf 10201096216)) (node (lf 102815948431499) (lf 13893197967) (lf 1693419988130267224) (lf 117659421818926)))) (node (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 132505178546321) (lf 139104664527069)) (node (lf 1187857) (lf 16443154581) (lf 136903762043033) (lf 3309885)) (node (lf 14563877015) (lf 12684992669) (lf 1892455) (lf 3359091)) (node (lf 1384611) (lf 58829174317131) (lf 1974503) (lf 126454307012636))) (node (node (node (lf 756688309946753158) (lf 16643981379) (lf 756688309946753158) (lf 756688309946753158)) (lf 96218744414351) (lf 7852433491) (lf 3449251)) (node (lf 10403094675) (lf 1515577) (lf 14765670554) (lf 3342667)) (node (lf 10671579283) (lf 581699) (lf 57731273269289) (lf 3375485)) (node (lf 100617059360903) (lf 7315497035) (lf 16175145169) (lf 126454441230366))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 11879686289) (lf 1761367) (lf 3490077)) (node (lf 1237015) (lf 12416524441) (lf 14832803997) (lf 3318163)) (node (lf 10478164998020038557708) (lf 56630687899719) (lf 59930565173291) (lf 123154966773776)) (node (lf 11342766217) (lf 1695823) (lf 8389566517) (lf 1876003))) (node (node (node (lf 43431850270727) (lf 128658296356966) (lf 43431850270727) (lf 43431850270727)) (lf 1482805) (lf 48934106505241) (lf 3162411)) (node (lf 118208171532423) (lf 102816283967642) (lf 15101272273) (lf 3342697)) (node (lf 1286297) (lf 7047028807) (lf 68726792478765) (lf 15369175064)) (node (lf 129205167022219) (lf 62127843434573) (lf 136905641238745) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 62128917192781) (lf 136905574121656)) (node (node (lf 96216999387275) (lf 136355146301546) (lf 96216999387275) (lf 96216999387275)) (lf 7852204085) (lf 66526963769417) (lf 3522863)) (node (lf 1253401) (lf 68723570745373) (lf 126459139874978) (lf 3506539)) (node (lf 1843345) (lf 99135754527527676485877768) (lf 139104127639757) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 3288719403) (lf 8855446076609906933904) (lf 139104597278908)) (node (lf 44531361882121) (lf 3691405335) (lf 136904298930329) (lf 3178821)) (node (lf 17044376608787) (lf 483375) (lf 1612345848116068390) (lf 3539315)) (node (lf 1876137) (lf 13893214411) (lf 1925295) (lf 10603487262))) (node (node (node (lf 1812045835) (lf 126457662455886) (lf 1812045835) (lf 1812045835)) (lf 1450033) (lf 14564368595) (lf 3408135)) (node (lf 12013756563) (lf 66524279021593) (lf 68725987057749) (lf 3457359)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 136904835915977) (lf 3506557)) (node (lf 8486285992611741450374) (lf 100344827939109294114947084) (lf 7852548179) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 128657893703776) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 119311441748167) (lf 3473695)) (node (lf 30238247673863) (lf 4094124075) (lf 139103322218701) (lf 3490145)) (node (lf 1288046537603203086) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 15637881001) (lf 1504245711217672206) (lf 139104664330421) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 123157516910646) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 62128917192721) (lf 2072701)) (node (node (lf 113810124955787) (lf 138555109113976) (lf 113810124955787) (lf 113810124955787)) (lf 12685058227) (lf 123709622509781) (lf 3506485)) (node (lf 48932092846089) (lf 12685107357) (lf 860261) (lf 3375473)) (node (lf 417827) (lf 13490512009) (lf 139104127393965) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 5704933395) (lf 3187075)) (node (lf 10035389090457605750792) (lf 101717107859607) (lf 9150562459341049888920) (lf 3342661)) (node (lf 10404224882845061103626) (lf 385055) (lf 1044962122311188646) (lf 3424633)) (node (lf 1026919682631073954) (lf 15772278987) (lf 1080992568866095278) (lf 102265185058846))) (node (node (node (lf 5033517067) (lf 138552290541646) (lf 5033517067) (lf 5033517067)) (lf 62125695639569) (lf 14832836821) (lf 3490065)) (node (lf 15944596496403) (lf 12416639145) (lf 68725987057693) (lf 3391829)) (node (lf 51131384569883) (lf 1745101) (lf 136904835670185) (lf 86871082516496)) (node (lf 3825541159) (lf 13758980237) (lf 203417436438578) (lf 12482723875))) (node (node (node (lf 112711552835723) (lf 15436914790) (lf 112711552835723) (lf 112711552835723)) (lf 3959840787) (lf 972895731106496662) (lf 3227941)) (node (lf 100615582834823) (lf 103916399648923) (lf 1585320401323098192) (lf 3359079)) (node (lf 87421510402190) (lf 127008023109831) (lf 15772246187) (lf 95667712540696)) (node (lf 90067113590792198824411146) (lf 14027448519) (lf 2039929) (lf 102266258800686)))) (node (node (node (node (lf 4764803079) (lf 128655075131446) (lf 4764803079) (lf 4764803079)) (lf 12684992683) (lf 132506252353741) (lf 1711436585663037500)) (node (lf 6420178585566483398790) (lf 12416622741) (lf 136904298930391) (lf 3522875)) (node (lf 10330573028832560988168) (lf 139100906021021) (lf 1908965) (lf 3482023)) (node (lf 1466531) (lf 15638012041) (lf 9298226494919463764140) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 11879702699) (lf 14430134419) (lf 3326211)) (node (lf 1812127763) (lf 101167352135830) (lf 14832722075) (lf 3457353)) (node (lf 10537361547) (lf 1548465) (lf 62129454243881) (lf 3539321)) (node (lf 96218610196615) (lf 1679437) (lf 1657386792527724592) (lf 123155906297886))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 97318524493969) (lf 14832803989) (lf 3522841)) (node (lf 954862087250813074) (lf 136901614297257) (lf 15101305037) (lf 3473751)) (node (lf 10478164980977407000588) (lf 1630279) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 7046766601) (lf 15906611405) (lf 8121131093) (lf 14362632278))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 1777753) (lf 3162407)) (node (lf 118208171532435) (lf 103366643826858) (lf 1585320401323098192) (lf 3506535)) (node (lf 1302681) (lf 1035945575865442438) (lf 62129722712141) (lf 113259898847256)) (node (lf 129205167038635) (lf 13893165199) (lf 1693419988130267192) (lf 123156980039726)))) (node (node (node (node (lf 79187223900077411688054791) (lf 12482797626) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12684992653) (lf 132506252353681) (lf 139104664527037)) (node (lf 9346855575561) (lf 9002857885867424759956) (lf 136904298930389) (lf 3162431)) (node (lf 14563877013) (lf 16980091053) (lf 57731273482311) (lf 3391859)) (node (lf 1417379) (lf 43435877294091) (lf 1974479) (lf 128653330300956))) (node (node (node (lf 900803498022609030) (lf 16912449603) (lf 900803498022609030) (lf 900803498022609030)) (lf 11745452199) (lf 5704933397) (lf 3482023)) (node (lf 12013707411) (lf 31339772813337) (lf 14765605018) (lf 3391821)) (node (lf 102815008776331) (lf 614467) (lf 66528037642313) (lf 3391869)) (node (lf 127005875364007) (lf 5167996941) (lf 16175145137) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 16174686381) (lf 1540279456911474758) (lf 3522845)) (node (lf 17044108140563) (lf 16711622825) (lf 16980353229) (lf 3375457)) (node (lf 14832345243) (lf 56630687948871) (lf 59930564976683) (lf 15369109520)) (node (lf 15637749927) (lf 44535523139655) (lf 68727597867093) (lf 15436374118))) (node (node (node (lf 25840603766799) (lf 131956831289446) (lf 25840603766799) (lf 25840603766799)) (lf 3825639475) (lf 66526426882073) (lf 3309867)) (node (lf 118209782210711) (lf 1548349) (lf 123709823844560) (lf 3359083)) (node (lf 1286289) (lf 4899528713) (lf 68727060930637) (lf 126454038577176)) (node (lf 8633913991695816810658) (lf 44535523123217) (lf 136905641238713) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 62127843418129) (lf 136905573990584)) (node (node (lf 96216999387271) (lf 138554169589866) (lf 96216999387271) (lf 96216999387271)) (lf 7852236853) (lf 53332287234073) (lf 3211569)) (node (lf 48929945346069) (lf 11658617006051033448476) (lf 128658163130530) (lf 3244397)) (node (lf 1008893188419813520) (lf 14027399367) (lf 139104127639725) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 3288719399) (lf 8855446076609772716176) (lf 139104060407996)) (node (lf 44533509398541) (lf 11437233557518980268054) (lf 136903761928345) (lf 3195205)) (node (lf 17044376608779) (lf 483359) (lf 1612345298024710182) (lf 3252619)) (node (lf 1482925) (lf 15772262603) (lf 1892559) (lf 10940039198))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 14832804051) (lf 3326221)) (node (lf 14161240211) (lf 11511025036863824265240) (lf 53332555767837) (lf 3490127)) (node (lf 6862900449933387776138) (lf 1679561) (lf 136904835915945) (lf 3539325)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 7852417075) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 3691421747) (lf 119311441748119) (lf 3522847)) (node (lf 47830433718279) (lf 3959840795) (lf 139103053652125) (lf 3514795)) (node (lf 10671579287) (lf 98531217821732469624815622) (lf 15906726091) (lf 138548129792016)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 1135043461982748852) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 123709085573325) (lf 68727329235005)) (node (lf 96217938911367) (lf 12148170901) (lf 136903762043093) (lf 3522869)) (node (lf 10330428896601853558792) (lf 16980091067) (lf 893029) (lf 3408241)) (node (lf 811043) (lf 14564335817) (lf 9298240007368016167116) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142049619144025096206) (lf 5839151123) (lf 3195139)) (node (lf 10035389090457605734408) (lf 100617327796375) (lf 9150593986187843141784) (lf 3211591)) (node (lf 10671595675) (lf 1432176570965278750) (lf 1908841) (lf 3449251)) (node (lf 1368103) (lf 13893197963) (lf 1974385) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 11215841098488869093392) (lf 16443449557) (lf 3522833)) (node (lf 29139004497941) (lf 12416639129) (lf 68725718556701) (lf 3359063)) (node (lf 51131384569877) (lf 1876173) (lf 9150666052579048063144) (lf 10939924496)) (node (lf 3825606697) (lf 14832771277) (lf 203416228479026) (lf 12483584058))) (node (node (node (lf 774704907479523466) (lf 15704342629) (lf 774704907479523466) (lf 774704907479523466)) (lf 92484965266054652776169490) (lf 118761685926038) (lf 3260709)) (node (lf 118207768879239) (lf 103916399583387) (lf 193520556802136) (lf 3408231)) (node (lf 10671595673) (lf 127008023044231) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 102816082665643) (lf 13893198023) (lf 66528306077785) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 132505178579089) (lf 1711436585662906428)) (node (lf 7600770206283894702214) (lf 16443187381) (lf 136903762043081) (lf 3244349)) (node (lf 10330573028832560971784) (lf 12685058205) (lf 1941733) (lf 3506545)) (node (lf 1859747) (lf 8560262142083443769480) (lf 9298240007367613317292) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 1876035) (lf 40133852274697) (lf 40133852274697)) (lf 97318524477583) (lf 117661972979858) (lf 3350935)) (node (lf 5570256915) (lf 101167352037526) (lf 14765670602) (lf 3490121)) (node (lf 12550643867) (lf 1515697) (lf 66527500755017) (lf 3187075)) (node (lf 100616656707719) (lf 5436448843) (lf 1657386792259289136) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 11879702673) (lf 16443416725) (lf 3244315)) (node (lf 954862087519248530) (lf 12416622745) (lf 16980386013) (lf 3490135)) (node (lf 10478164998020038606868) (lf 47834058006599) (lf 1925227) (lf 113259361976336)) (node (lf 11879653543) (lf 14832738445) (lf 8121131061) (lf 15033172003))) (node (node (node (lf 17043571204107) (lf 16912449637) (lf 17043571204107) (lf 17043571204107)) (lf 819754100241744018) (lf 66526963769431) (lf 3211559)) (node (lf 118209782145171) (lf 103366643826842) (lf 15101305049) (lf 3211625)) (node (lf 1302673) (lf 1646665) (lf 62129722712109) (lf 117657945423896)) (node (lf 102816082649227) (lf 936862535504150670) (lf 1693419988130136120) (lf 11677769774)))) (node (node (node (node (lf 11208302727) (lf 113262180548666) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 8265082710607389065360) (lf 139104664395965)) (node (lf 26939175854093) (lf 1499191) (lf 123709622493337) (lf 3244351)) (node (lf 119309428007049) (lf 16980091037) (lf 57731273252903) (lf 3424627)) (node (lf 1482915) (lf 58829174300683) (lf 1974447) (lf 131951865233436))) (node (node (node (lf 900812294115631238) (lf 117661569302606) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452175) (lf 6241853525) (lf 3514795)) (node (lf 10403111059) (lf 31339772715033) (lf 120960373571738) (lf 3359055)) (node (lf 10671579275) (lf 680003) (lf 66528037642281) (lf 3416479)) (node (lf 127005338427527) (lf 6241787981) (lf 132507057856721) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 11879653521) (lf 1540279456911474710) (lf 3359007)) (node (lf 47830433718291) (lf 16711622809) (lf 14832738461) (lf 3408225)) (node (lf 121506572230805) (lf 47834057990151) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 12416589993) (lf 1504246261309063238) (lf 68727597867061) (lf 15704342563))) (node (node (node (lf 43432789811215) (lf 136354877866086) (lf 43432789811215) (lf 43432789811215)) (lf 4094074931) (lf 66526963769429) (lf 3326251)) (node (lf 118209782145159) (lf 33539064504349) (lf 1859683) (lf 3391851)) (node (lf 1843357) (lf 5973352521) (lf 68727060930605) (lf 128653061865496)) (node (lf 8633859947400709554314) (lf 62128917192783) (lf 136905641107641) (lf 131953073193006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223e3ad82490fe9 0xf7a2c0c50f0b01 0xd04290489187fe 0x63c29148938676) (w 0xe3c1a948958312 0x22663a486ec912f 0x226e431853110d1 0x222443384890f01)) (q (w 0x227e02c8094913b 0x1c42450c72f0e59 0x16dc451c72d0e5e 0x229e1c784b0914b) (w 0x1b8224cc49906a5 0x13cc454c72d0e5e 0x17ca456c5f71157 0x1d2439448af8a62))) (q (q (w 0x22ce44c87289163 0x12da379c63d0de5 0xf1c44b48b5875a 0x22e63a4870c916f) (w 0x1932333c6410ccd 0x22ee38b864d8dce 0x1a2245ec40d09e5 0x3f40b646898e6e)) (q (w 0x91c29f85b2917f 0x1bb645c86ec848f 0x228c2d948c18b62 0x15cc29888c38bf2) (w 0x14ae2958470918b 0x231e10a82170c45 0x232639e873f0dbd 0x1f5400848cb89e2)))) (q (q (q (w 0x1fac0498808919b 0x2346321873a919f 0x1f0a469c6cf08c1 0x1b9c37248d5863e) (w 0x1b1638a86c491af 0x1eb2363c6e70d8d 0x4d400848d98646 0x4c609b87cf0262)) (q (w 0x4246dc7e90021 0x1f3c00847d98fb2 0xd1431b86ac8f9f 0x138c1a948dd8ce6) (w 0x124424c44e389ca 0x1f6404688408923 0x210404987f48933 0x103e207835289cb))) (q (q (w 0x198c369c72f0da5 0x1d24367466388c2 0x197e45c865e8d9f 0x1a123e5c7cb0021) (w 0x1b4c36146858c82 0xd4a46fc3e308c2 0x11dc40c48e189ba 0x1b72471c80d1016)) (q (w 0x1cfc39e48e58d9e 0x23a6049816c91cf 0x18fe31f86e509e1 0x23ae18482530359) (w 0x1fca476c4d306a5 0x208442987d511d6 0x9440d648eb8432 0x21e43f4880311df))))) (q (q (q (q (w 0x198e331816491e3 0x23c647882531005 0x1f5642987d50359 0x188a429c6a50689) (w 0x6b2479c5170a32 0x19ca3f4c8790fd2 0xbe231bc1990c6e 0x23d60f98673828a)) (q (w 0xbd2477c25311dd 0x23de18583390426 0xbe247cc30f05ed 0x5040b648fb861e) (w 0x1fd40fb87d891fb 0x23404587f091ff 0x6440ca82b89203 0x2416045816c9207))) (q (q (w 0x1b4c2304907827a 0x242e12c83389213 0x42486c8c909e9 0x1d2435f490f8276) (w 0xf8c489c6dd1223 0x245e3788524922b 0x24661f186c50cc9 0x1b5248bc63b122d)) (q (w 0x246e23085250de6 0xaca48ec4950c11 0xaca48fc191032a 0x247c4778239051a) (w 0x1ea419387ec91df 0xcb419287ac923f 0x237c3d8491f923e 0x14c429249218f66)))) (q (q (q (w 0x24963dd87bf1247 0x14c449286ed0b6d 0x42376c7bb0f7e 0x240c00847c78f8e) (w 0x11540af80d69207 0x1f44008415f8176 0x249628087bc8fa3 0x1f0206bc28f01ad)) (q (w 0x6440e246ed8dda 0x24a61488278924f 0xc24495c27105e9 0x145428c8604925b) (w 0x3ac13a82b4925f 0x18f631e871281d7 0x11dc40047138b6e 0x174c2fb49318fe6))) (q (q (w 0x1bf2499c63b0e5a 0x24de39489358e92 0xb8249cc8a30bf1 0x1302170c1a1034e) (w 0x1c7a49dc3990852 0x4dc0c3493d8e5e 0x25063a4871a927f 0x12ec26083c90765)) (q (w 0x185a4a2c0931287 0x18e439e89478ba6 0x1cf64a0870c8c73 0x185c468c8d10e35) (w 0x13d645484f49293 0x1d024a5c7290bf1 0x18ee39686170c76 0xbda2cac5170b29)))))) (q (q (q (q (q (w 0x1caa396c28b0526 0x8540ff494d91ce 0x2344a7c2f705f6 0x1cdc31549518282) (w 0x664001866912a7 0x255e2ea85f692ab 0x1f024acc4890bed 0x1cfc38e495b8ba6)) (q (w 0x257e4a0872892bb 0x5d43bb49618b96 0x190c38d85ca92c7 0x254613a895092cb) (w 0x1c7638e873f0ddd 0x157a4adc95b0f85 0x18ac00149678732 0x84c19c462b8c5a))) (q (q (w 0x80c0ff862d8616 0x190c37e85608407 0x25a6473870e8dfb 0x13a24b5c13b0fb1) (w 0xc8419c496d888e 0x6840d1826112df 0x25ce03084c092e3 0x185a320c6410d29)) (q (w 0x256234ac4cd0602 0x13d624484f50582 0x14124acc0db02d9 0x184a282c1970a26) (w 0x14c42fc4975899a 0x22e645c86be92ef 0x16da4bcc5d10c41 0x136447049399272)))) (q (q (q (w 0x17a24bdc4b711c3 0x9643df497d889e 0x17242b8897892ff 0x1c0e38a870292f3) (w 0x17a24c0c2910bd1 0x260e31386210532 0x1bfa4c2c3190c49 0xb044b146ff8e7e)) (q (w 0x261e280852692c7 0x10da4c4c30f0c49 0xb3419c498b8892 0x263e1878622931b) (w 0x1c022e0c5c10b25 0xbea38fc71f0e5e 0x114c31349918282 0x1ae639b86b89327))) (q (q (w 0x26561a283a10d4a 0x1f1a4cbc41309f9 0x13024ccc0910126 0x4ec3e7499b875a) (w 0x64c4a7499d8282 0x9142da494f85f6 0x26862b98618933f 0x32c14a845101b1)) (q (w 0x3661c483728197 0x16d214ac47308de 0x1cbc37849a38ae6 0x123426984fc8de3) (w 0xa40168472934b 0x26a62268352934f 0x5b24d5c4f7096d 0x22c435f49ad8276))))) (q (q (q (q (w 0x22c61e484ba8d7f 0x124e246849306a5 0xae24d7c4a306a5 0x257c2e649b184ca) (w 0x1c6c2e4495f8bee 0x168428246438c86 0xa5c2f5471b8ade 0x17324d9c6030c12)) (q (w 0x25e42af49499292 0x14bc2e8860292f3 0x181c0f28550936b 0x104420749b78c06) (w 0xad40ec8926881f 0x1dac00844118572 0xfb61f6846a8ed7 0xd1400189530d49))) (q (q (w 0x33401b80330d4b 0x254e089811501a2 0xd4a0cdc19b0021 0x14644d949b98832) (w 0x14bc30249bb8c06 0xb240e282b2937b 0xc2c17c41c58346 0x237646e8198937f)) (q (w 0x18824e0c5df0bba 0xe241b849c3889e 0x271e3738716938b 0x180a4e4c4d70c49) (w 0x181a4e5c54d092e 0x13024e6c60303ca 0x9cc15a48b19162 0xd4162811484e7)))) (q (q (q (w 0x12dc02f83b2939f 0x50417b49d18976 0x27562b9855e93a7 0x239623088e509e5) (w 0x26e24d7c49d135d 0xa6417a49b9882a 0x22ac2fc49d78522 0x11ca455c5310912)) (q (w 0x271c37249d986da 0x14cc20485b08dcb 0x13cc48983de938f 0x27761ff85b093b7) (w 0x249a4efc48909dd 0x1d2446949e183ae 0x6dc16982b68e93 0x1ab6356834485a7))) (q (q (w 0x17e2469c32b0fd5 0x278e29885211166 0x18122dfc5bf0c05 0x1b9c36b49e58a96) (w 0x279e06d84608daf 0x22bc4f4c8a30b61 0x27ae3fd87ff0a62 0x11ba348c6a30d21)) (q (w 0x13b24f6c46b0056 0x27c62d889ef8dca 0x11aa4f9c2610671 0x26da4fac9ed06e6) (w 0x125427e49f7892a 0x27ee0bc891e93f3 0xacc15a8029124d 0xf541e884fc93fb))))))) (q (q (q (q (q (q (w 0x1fb40a087a893ff 0x26bc22489b69403 0x16fc27e4a0386a6 0x2816187891e8b7f) (w 0x117a503c5310a41 0x184a504c6e10da6 0x180a505c5b112d2 0x60c3b64a0d8892)) (q (w 0xc8c1958a00941f 0x28460ee85509403 0xd12509c5d10c25 0x22a42f946ab8d56) (w 0x285e24a89f4942b 0x130248ac91509e5 0x11f45074a19828a 0x286e19187ec941f))) (q (q (w 0xf8a469c8d30f51 0xbf419c4a1d80fe 0x22461ae8890943f 0x1faa510c1af0a45) (w 0x28965008a2385a2 0x1d42513c1850ea1 0xfe420e83e300fe 0x28ae16886069453)) (q (w 0x9e206bc0bd01ad 0x6440e14279832a 0x17a628c85e88387 0x141a2f5c5190bd5) (w 0x65413b4197832e 0x7f60c981fc84ef 0x7fa100c1930401 0x6440e341ff8326)))) (q (q (q (w 0x141e28c85e6838f 0x153a2c9c5170b25 0x14542a8454f8a2a 0x155628a85548aa3) (w 0x163a2cbc5170b2d 0x145c2c8458f8a2e 0x154e28a85528b23 0x26622f3c1951251)) (q (w 0x14644be4929811a 0x260628c898092fb 0xd9a4ccc3291401 0xcf41d143678676) (w 0xcf619e83a08747 0x9ba1d0c50d0a81 0x6240d8418d831a 0x6c619f84308313))) (q (q (w 0xd920f6c18b03d9 0x63c281426f8676 0x10c628b85c086cb 0x216a169c0ed05a5) (w 0x64c101450392c6 0x15063f2890e8407 0x25420cfc19f0389 0x18cc00141c5801e)) (q (w 0x18ce31a80028b83 0xa317c62f0005 0x191400e40038c62 0x18c63348198803b) (w 0x66231ac66b0331 0x19bc0cc46458cda 0x66633881988cd3 0x842335c6810421))))) (q (q (q (q (w 0x1a2c14442118d06 0x19be34682888cdb 0xcba144c68f0511 0x1a7419746718d3e) (w 0x1a063538344865f 0xe121a2c6a90689 0x1adc1c246838d6a 0x1a3635983848d17)) (q (w 0xf121c2c6b10709 0x1b3422143c58d7a 0x19ae39f866a8887 0xf12336c73f0cd9) (w 0x1cfc22143c58e7e 0x1a36397868c8887 0x1a0a325c7150c95 0x1b9c32946838e2a))) (q (q (w 0x196e373865a8ca7 0x193a345c6e70d15 0x1a8c32a464f8d46 0x1976351865c8cab) (w 0x19d2144c6a30511 0x1cdc33d46758e6e 0xcbe39b832e8cf7 0x18d2317c7390c5d)) (q (w 0x1ce434046358e72 0x191639386448d03 0x19a2001c70b0005 0x1c2c1a246698e16) (w 0x170636d85c0868b 0x191a347c6db0d55 0x1a8433f46478d42 0x18ce35086328cff)))) (q (q (q (w 0x420c8c1910021 0x65400841938326 0x6760ce8010832b 0x4234ec7a70021) (w 0x1f8c008469f8fba 0x1a8e3c480108d43 0x42353c7e50021 0x1d3c00846a98fc2)) (q (w 0x2600481ac8023 0x6b2006c00d0359 0xd041b2400f801e 0x144c0cb41ad8a16) (w 0xd962248980832f 0x23ba1e8c3d10861 0x24c0e243318662 0x15cc50789ea838b))) (q (q (w 0x10c61fc87fd0ffe 0x652289c3231445 0x2372355c00d0012 0x2534457437f86fe) (w 0x14dc29c88dc8d63 0x1ace02e81fe8a73 0x1ad600380c30821 0x1ade00580c7129d)) (q (w 0x237235ec30f1391 0xada366c53f0a7a 0x1640ff46db8382 0x1c2e4b486148dcf) (w 0x243e347158b6a 0x189a393c00d001e 0x10a422f472f861e 0x3dc07f87c68e6f)))))) (q (q (q (q (q (w 0x1cfe0eb82b28e73 0x1d3e09184290975 0xf8a3c4c93d0d85 0x1bba3d3c07b06c2) (w 0x4e413b47dd91ce 0x288a3f0c2f905ea 0xb7439347e38656 0x1fb23f2c7f905b2)) (q (w 0x22e41ef45138a26 0x1fe447648ef8b62 0x243e2b8899e91db 0x254607c80f30f8d) (w 0x23724b1c4490c49 0x3a422f499f8a7e 0x28062b885b093d7 0x1be231dc63b0bed))) (q (q (w 0x25742e446f98d1e 0x288e28087fc941f 0x12dc1f7c3ef08d5 0xfa425b4a2d8866) (w 0x168c2d38430945f 0xeb425e44318ba6 0x281410f81410b26 0x10c440189c90c42)) (q (w 0x28b43f98a2f0892 0x27ec0c284fd0842 0x87e47687f906a6 0xd7445786bf07bd) (w 0xeb42d087fa875b 0x12dc1cc87f113a2 0x27521d6c7f10806 0x174c28088af126e)))) (q (q (q (w 0x1afe2d387fa8863 0xeb445a87fd0862 0xe643ff88010ba6 0x1af440143ad896e) (w 0x27ec0c28751075a 0x1234222844f0fe6 0x1fe41a9821f08ea 0x27d210fc80111da)) (q (w 0x38c48443ad8866 0x5041ef87a90d86 0x1af625b84bb0732 0x1ea4484c1410979) (w 0x1b141ef8a290732 0x1af4214845d0daa 0xeb43f9847d06ba 0x27ec0c183f90eda))) (q (q (w 0x1fec4cb84fd0fe2 0x1fc33143ad8b36 0x16743f8466386ba 0x1d443d480e30cc6) (w 0x1db4091818502f2 0x111424f87f30976 0x1fec1d68475091a 0x1fe41a9821f0b36)) (q (w 0x1fea10fc80111da 0x15dc4aa43ad8b36 0x15fc2be88dc891b 0x1af613285ca893f) (w 0x24de09f813b0f8d 0x1082514c5730b61 0x2832516c4fd0b32 0x28b421089d10b76))))) (q (q (q (q (w 0x12da2ddc49d09fa 0x265c2d383e91406 0x23b40c284fd0b76 0x1fe41a9821f093a) (w 0x16ee2e88606843f 0x1ad2476c35d0a41 0xa642f446b58192 0x1c9a4cbc6210c4e)) (q (w 0x641b347278ff2 0x270e22689c28033 0x73c2fa4997932e 0x184a501c53f0b6e) (w 0x641ef4a0d8ae6 0x624293401987c2 0x12400b8632945b 0x6c2517c3e307be))) (q (q (w 0x6c62e585c90172 0xf8c1ef80490745 0x28c61aa84708747 0x13ba519c6370df5) (w 0x28de30b8a359192 0x12f2506c5d31419 0x12fa51cc1450762 0x7fa51dc1450762)) (q (w 0x13ba51ec2fb0626 0x4dc17b4a099412 0x290626684ee947f 0x9da521c36f08e1) (w 0x291617d82f9051a 0x7ec523c13305f1 0x12f406384369493 0x293606282b49497)))) (q (q (q (w 0x10dc35bc0c90d6d 0x29461ae8460949f 0x294e18581f505f1 0x12f252ac3990979) (w 0x2c0638a578766 0x13c252cc9d1086e 0x136c1a94a5b899a 0x1ae442944db89be)) (q (w 0x1be41d044df8746 0x1be616883388d73 0x186252ec1770ea1 0xc042788a5f9192) (w 0xe644bc4a61899a 0x25e625d84bd0852 0xae415b828b04f1 0x299607c81c114c7))) (q (q (w 0xd4a533c59b0ffd 0x290a534c497091e 0x12841a94a6b81fe 0x114c4d944a1894e) (w 0x11341e7889694db 0x29be2f58606912f 0x70a525ca4b096d 0x14b401481d9055a)) (q (w 0xb2c30241c388e2 0x170433c4a718bc6 0x161c189862694e7 0x178c188862494eb) (w 0x29e621a827694ef 0xbd417c80c504ed 0x29f615a87ea94f7 0x29fe1a483911365)))))))) (q (q (q (q (q (q (q (w 0x19ee318867b03d9 0x16c2540c2750571 0x1b8c31e8613136a 0x17aa4dac6df11ce) (w 0xb543044a838532 0x87a543c547150b 0x17aa10fc349069a 0x2a2e2a88a898346)) (q (w 0x2a363b680e90fd5 0x18fe3a283f90c7d 0x1f1a022c0450d49 0x15cc4f84a8f84ea) (w 0x1b9427849f187fe 0xf541e584b69523 0x2a561e783529527 0x188a514c3ff1451))) (q (q (w 0x12d42b74a978b16 0x280631e8a009533 0x1ea254dc30b0671 0x1fc254ec78b02e6) (w 0x7842a84a9f8b46 0x2a8e2e886049543 0x1a1a552c3a51495 0x17844db4aa78c6a)) (q (w 0x150c4934aa98692 0x161c3114aab8a96 0x2abe2d387f0955b 0x22d622984491169) (w 0x13c24f5c47913d5 0x1b942da4ab1881a 0x22a645484ee9567 0x1aba55ac42908e5)))) (q (q (q (w 0xc6439346818d02 0xc3c17a4ab7863a 0x1cde06d87369573 0x13ca509c8e71425) (w 0x2af62d88abb8dca 0x14f450aca1509e5 0xd342c94abf8812 0x2b0e37285b69583)) (q (w 0x2a92562c40d117a 0x13545254ac789aa 0x2b2e4d784951593 0x181a566c2650565) (w 0x178c3024acf8bc6 0x97413087e50e4e 0x1b4650786d095a3 0x10da1d6c35d0759))) (q (q (w 0xb743044a0f8192 0x2b5610d862295a7 0x93a56bc2450671 0x1a1c1f186830142) (w 0x176c24f863506b2 0x1f143f787f70bb2 0x18f42d885b70412 0xc3448f46838c2e)) (q (w 0x13343414ad982e6 0xbf40e48ad90f16 0x168419c87fb0aa2 0x28a42db87fd048a) (w 0x1b7c488863d11ce 0xffc27986dd0dc6 0xe4c29784750ffe 0x297c27746838c02))))) (q (q (q (q (w 0x2b643c58a5f899a 0x7842b9833905fa 0x169c2d185510ffa 0x1a0c3f84adb8ffe) (w 0x11d43fa880315b6 0x1c9a341c6010726 0x1b7a56dca9b0612 0x133431cc4ef0c72)) (q (w 0x2b6456fc78b15bb 0x79419c8ae185fa 0x200c400855503c2 0x1a0c1c984750fea) (w 0x26642338a7c8d07 0x17ac25e84b70522 0x29a424783a70c0a 0x10ac26f448f8ff2))) (q (q (w 0x123c3f9835d08ba 0x1fdc2d087fb0a66 0x1ff42be84750fde 0x123e1ff88030ae6) (w 0x181426fc44f0bd5 0x1b3c488848e94fb 0x18f42da85b70dba 0x91423a84f30dc6)) (q (w 0x1fc43ff83ff0672 0x98c0d38a7c891f 0x184a571c33902fa 0x168c3fe85731546) (w 0x133427786df11ce 0x200c3ff8ae30f16 0x168c3fe4ae588ea 0x18f42da857315cf)))) (q (q (q (w 0x1d4420688bd0dc6 0x200c3ff8ae504be 0x2b9619c824508ea 0x2ace2068ab31179) (w 0x7ec3f587390569 0x12a43d4891f0656 0x98c148818102ee 0x15bc10986050e4e)) (q (w 0x16841a383c90a0a 0x113419c8ae309d2 0x1ff4302844d1512 0x18f42da85710ae6) (w 0x123c1ff84f30dc6 0xce41228ae50fe2 0x11d43fa88030ffe 0x2a8c30b448f8d06))) (q (q (w 0x17ac3024a8991ce 0x13bc54486de95c7 0x200c56c878b099a 0x28da544c47505fa) (w 0x2b643c58a37899a 0x2a242474ae585fa 0x1f82247c6830fea 0xc2c16c868383ea)) (q (w 0xcac3d485130fca 0x17023f0c2d10fd6 0x276c06680e5073e 0xe0c1bd8117022a) (w 0xe6c03483c49513 0x1ab21e2ca890d5a 0x169c1da87fb138e 0x1fbc3fb87f914d2)))))) (q (q (q (q (q (w 0xa9c28f83a09513 0x45447285c706fa 0x2a243f980e913d6 0x1fdc2ec83c50fe2) (w 0x19542f687c50fde 0x1b7436786e90d22 0x1b7c47386130b62 0x15cc2da824d099a)) (q (w 0x22f4371863d0ffa 0x66437d840d08ea 0x186412683030c6e 0x1f843fe85730b6a) (w 0x1b8c36f863d11ce 0x1e2c20688bd099a 0x1fdc0bb81730ea2 0x81415d84750f8a))) (q (q (w 0x1ea416f876d0fca 0x123c16887eb0656 0xa9e3fa88030ffe 0x22842d088af0ff5) (w 0x1d4445e83c58dc2 0xf14277448f82fa 0x174c247878b099a 0xc1446e43c588ea)) (q (w 0x102429f85dd091f 0x16cc3098619080a 0x1b7c31e88e70b6a 0x133413d84ef0dc6) (w 0x5f412d878b0e4e 0x1fdc559875104be 0x101612287c50fde 0x10142b983c50ff9)))) (q (q (q (w 0x200423a87f50672 0x200423a87f515c2 0x13141838616878b 0xb0c334849f0d32) (w 0x239c45085f71406 0x1b8c36f86e10c7a 0x1ea420688bd064e 0x5ec0b987510eda)) (q (w 0x1fbc3fb814902fa 0x174c55f857f0f8a 0x10b4150818c8813 0x1a240d685c90b96) (w 0x127c31b86310dd6 0xc0c180853f031b 0x185c2f988af0bee 0x1b844a088e71142))) (q (q (w 0x133427786dd0dbe 0x174c55f84090f16 0x15cc3e287ef0fee 0x75c13141ad8afe) (w 0x10160d684048813 0x1b821e2c3c50ffd 0x1d4445e842d9266 0x131615d847502fa)) (q (w 0x1334216c42d09dd 0xaec23a84c50f16 0xc1c2648618898b 0x18dc24f86990d5a) (w 0x177c2ee82050cd2 0x17dc393853f0a7a 0x228416482cd0bf2 0x1b7c37087eb11ce))))) (q (q (q (q (w 0x1ea445e83270656 0x5240be81730ea2 0xaec3e287ef0fee 0x200426283c48b8f) (w 0x1fd440187ff054e 0x177c2ee849e854f 0x1ce1e68072878b 0xc0429f853d0319)) (q (w 0x17cc45783050606 0x185c50686130bee 0x239c36e89410ba6 0x63637088a10dbe) (w 0x6b62e981ad0c25 0x131629f82c50bf1 0x1ff22ecc5d31001 0x15cc1ff8669953e))) (q (q (w 0x14bc344c5b30b6e 0x13bc371863d0c12 0x6b44004691848a 0x1b7c4738691035b) (w 0xa9c3ff833909de 0x6b2348c8030fea 0x1a4457285d10c0e 0x1ffc27786df11ce)) (q (w 0x6b640187f5054e 0x1a26371863d0d11 0xacc07f85a7124d 0x11e413887f3056a) (w 0x60412d876d0e4e 0xffc20687f10ea2 0x14bc0f0868909e2 0x247c19587eb0c12)))) (q (q (q (w 0x16da344c2450f52 0x1b8c304863d0a5e 0x5dc3a8840d09e2 0x185a344c2450d12) (w 0x17bc24f86918606 0x239c2db85b50a7e 0x13c437186df0c7a 0x6043c58751081a)) (q (w 0x1214244876d02f6 0x914344880108fe 0x1f143f787f70672 0x16ee2dd861688ff) (w 0x9942d18a230b95 0x17443fd81dd0566 0x1fac4e68a870c12 0x1ea448f832b15b6))) (q (q (w 0x10343f8875102ee 0x250446b84f107fe 0xbf42dd873b0e8a 0x18622ddc47f066a) (w 0x1b7c4738617078a 0x103456d84f10392 0x6040ba8751123e 0x200424284890eda)) (q (w 0x11fc17e83350b76 0x1f143f787f7035a 0x200c3fa82a70ffe 0x20042448404835b) (w 0x84c13181e10c12 0x247c19c813705f2 0x5ec0b98ad90eda 0x6b4266878b02fa))))))) (q (q (q (q (q (q (w 0xa9c3fa88030ffe 0x15cc34187fc835b 0xb643f285130666 0xb443f5832b0f52) (w 0x1d4420684f1136a 0x1fac19587a902ee 0x10b4401440585a2 0xb3c469447f8576)) (q (w 0x11fc400448582ea 0xa9c0d687ff080a 0x200223fc8030fea 0x5cc2e387a90fc6) (w 0x1ffc23f84cd0f16 0x11fe40187f5035a 0x1fac266832b1539 0x122440082d1080a))) (q (q (w 0x6b4242876d08fe 0xa9c3fa88030ffe 0xa40618190835b 0x11742e28520854f) (w 0x7dc17c4405915e 0x16ee0fc82fa88ff 0x1c4a2e3c91107c5 0x1e32341c6e30a62)) (q (w 0x2062344c4cd025e 0x50426046998ba6 0x3c00687ca8dd7 0x4dc17c46fb9022) (w 0x1bee00486fa8e27 0x17ca3f0c4f31019 0x2b241a947e38ba6 0x12f406384b69267)))) (q (q (q (w 0x280e27b84ba93d7 0xf824a5c6cf1295 0xd242574a239226 0x204437d44ab8956) (w 0x17e44598524895f 0x13c4266878c8df7 0xc2425748b382e6 0x31417a4a898616)) (q (w 0xfac1cb4a9d85f2 0x137426083b307e2 0x16c21f5c4bb11c2 0x1b1c1fd83df0776) (w 0xfc644c870d0dea 0x1021fdc5a70f75 0x12ea020c11f03c6 0x25744bc411f91c2))) (q (q (w 0x24344d041e38dfe 0x29b4301490d881a 0x26cc54589b692bb 0x2a2e38e85c894db) (w 0x11c254fc29104ed 0x12ea55fc46b054e 0x1c742e54ac9889a 0x2b6e16e80088e3b)) (q (w 0x1822570c5a310c9 0xf1c20f4ae585a2 0x2b26564835295d3 0x18a4d6c0f51359) (w 0xbea1ebc4bd07ae 0x3040ca4aeb855e 0x12f42238a9495db 0x10d414a4a958982))))) (q (q (q (q (w 0x2bc6125819895df 0x2b22579c1f71489 0x6f415b4ac99162 0x25ae09f896a95eb) (w 0x76457bc2790569 0x2be653189270346 0x16ca4f7c9ef1345 0x181c29785d10e16)) (q (w 0x24bc43a470b8c12 0xcec340826e95f7 0x29fe53f8a6c84df 0x255257ec2910c45) (w 0x2a6a1a0c3410a16 0xe2c238450b84ba 0xccc3034aff8726 0x2c0e30f8a829603))) (q (q (w 0x24ee2b2893b0b9d 0x11cc237802701b1 0x2be40128a6281b3 0x15a41b28622960b) (w 0x2372583c2f905ee 0x2c2e2ea8b098bae 0x2c3609d80c302d9 0x2c3e07c80f31199)) (q (w 0x1400581750205 0x12f422384368207 0xbda589ca191623 0xfcc2604a3d947a) (w 0x2c4658884c087e7 0x2bde00380f915ed 0x164a58ac4c30979 0xce43118b178436)))) (q (q (q (w 0xacc07c8aec9633 0x253430a4b1b856e 0x2c762d181fe929b 0xd2426c8963023d) (w 0x6840eb896e92c7 0xacc07c89270346 0x9dc17a496f856a 0x26c60d789b0963f)) (q (w 0x2552590c28d04f1 0x172a4aac06500ce 0x20c3a64b238a02 0x1f43ab40838102) (w 0xf8a03ec0830f62 0xffc3ab408386ba 0x2c9e20185b6964b 0x1eaa55ec3ff1579))) (q (q (w 0x13ca594c32d0652 0x12f2511c3ff1446 0xf82595c3a709aa 0x245c3614b2d87fe) (w 0x1492448c35d1122 0x244444c83e3045a 0x60c411491786ba 0x170433e4b2f8ee2)) (q (w 0x130c397467d83da 0x22599c5711663 0x1aaa59ac25304a2 0x80259bc25304a2) (w 0x243e74b39842a 0x1f3a59dc827001a 0x1eaa59ec7cb0646 0xca450d48d991b2)))))) (q (q (q (q (q (w 0x90c2d481c69437 0x71c04587b8838f 0x1ee259fc1f7001a 0x2d0e0048b4182ea) (w 0x1a740c981951321 0x12bc1958b43167e 0x2cfc5a0800e967f 0x1c8a59fc4af0656)) (q (w 0x7bc53d4b4191ae 0x2d162d589d09687 0xb3c59f830b1685 0x121216bc2db05ae) (w 0xb5c16781751652 0xcac193880485af 0xb6c0ba88d885b7 0xb5e16782d7090b))) (q (q (w 0xbda59fc00f1675 0x2ca44694b4784ee 0xb5e19b82d691a7 0x1e1a16dc2db11b1) (w 0x3434e4b49826e 0x1ee400787b90012 0x188c22985e89697 0xbea5a7c627169b)) (q (w 0x25842fa4b518286 0x994492895b16a7 0x25342fa4b558f82 0xbd417e895b16af) (w 0x1ef43e1857316aa 0x2d5a5acc7c10a62 0xbe25adc5730a62 0x22a42fb4b5d8282)))) (q (q (q (w 0x9404989269153 0x2d8618188dc96bf 0xbd25b1c0c90981 0x2d3453a4b658526) (w 0x29ea53ac3130b0e 0x264c2f44b4d8626 0x2d9e46382171327 0x7fc1ea859f0b25)) (q (w 0x2da646386250c46 0x65a5b5c08f02d9 0x2d925b6c52d0b42 0x7641214b658516) (w 0x264c2834b6f83be 0x100420688489327 0x267609f899c96e3 0x208c09e81390fb1))) (q (q (w 0x2dd654885b696e7 0x240a5bbc58d0c45 0x13ca5bcc0fd0276 0x2aca592c8bd164a) (w 0x6f404c4b7b8492 0x27645af4b7d81b2 0x2de609f8b7896bf 0x3625bfc4031155)) (q (w 0x2bfc2a94b81886a 0x2456200891495ff 0x2e0604985a91701 0x22c48180fd117e) (w 0x2e0e07e8b79117e 0x208c5c2c4891229 0x1dc440f8755105e 0x2e260648278970f))))) (q (q (q (q (w 0x1d443fa8b851201 0x2e1c19288010eda 0x2e24208836d0132 0x3f4237847106aa) (w 0x10d44ec436d80ea 0x2c225c2c3251252 0x1ff4262839b12ae 0x162c2c3837b0ffe)) (q (w 0x200c1f085f90bee 0x1b8453089111142 0x88427985710dba 0x13c02c8401122a) (w 0x1d415d80990fe2 0x20043e287ef0fee 0x1d4416b876d0f16 0x255e10283250fea))) (q (q (w 0x1ffc584c40d1155 0xfd61fa84729717 0x24a45c284110192 0x3f4192872712ae) (w 0x255e16682c905a2 0x167404c800b1609 0x3f44148b09105a 0x2e1a5c2c82f0eaa)) (q (w 0x2e1e23989d906aa 0x17441e286231061 0x15c445085f7098a 0x20b445e8b7b0dc2) (w 0x111425883770b36 0x20bc4118b85170e 0x1f343b887ed0eaa 0x11d44ab881d104a)))) (q (q (q (w 0xcdc0bb833306da 0x5cc16882c902f2 0x2de445f80751706 0xdb607e82d70576) (w 0x1b724abc00714c9 0x20c427985d30c86 0x20ac2c584010a02 0x16742cc85c3103e)) (q (w 0x2afc2148445114e 0x1224002802d134e 0x298c3b8882f1046 0x208c3aa8b09105a) (w 0x5e419b81771676 0x3f415d8aff0592 0x20bc16b8771000e 0x29961b689571052))) (q (q (w 0x1d443fd8b8b0fe9 0x298a5bcc8010eda 0x2e0e07e836d000e 0x1fc4401840114c1) (w 0x170c2ce86250ae2 0x1fd45bc84b312fa 0x229c192878b0ea2 0x5cc19b81770666)) (q (w 0x5b40bc844514ca 0xb401289a7157e 0x2bfc1648b830376 0x3f416b82bb12ae) (w 0xdb61b682cd000a 0x11c401784970081 0x106168836c805f 0x1d4c18086891219))))))))) (q (q (q (q (q (q (q (q (w 0x205440d880d0f1a 0x1b721b6c323102e 0x22f428085730dfa 0x208c416882b1062) (w 0x2da41b688290eaa 0x5dc199824303d2 0x140b6812f066e 0x16a4020829501b2)) (q (w 0x4be2d585a50b3e 0x1a26047808b1679 0x11d42ff8465025d 0x12cc31385ea825f) (w 0x4bc23789b70866 0x169410082170352 0x5e416c85a90b3e 0xda419b82430666))) (q (q (w 0x1a240b6813f167a 0x1740c9802f0082 0x5b419b81770486 0x12ba017c0410d12) (w 0xba097cb3b0646 0x90c0f88b3d01f6 0xb74344812f04a2 0xa52017c04105b2)) (q (w 0x31c1b4c5a90b56 0x119607a800702da 0x3c2578323104d 0x3d45c084648dfb) (w 0xd5448a402f805e 0x10d4237847308ea 0x3d40bc880d08cb 0x229e19188cf00ea)))) (q (q (q (w 0x1c0e380890ea6 0xdb2044c3230446 0x11d42ff8a6916ee 0x11c40b981770666) (w 0x167c2d2817902da 0x1a240e38029005a 0x944408802f0112 0xb6416e8323095e)) (q (w 0xdb6017823d0082 0x1c07a899d02d9 0x134135867c919f 0x25042b089d50b9e) (w 0x20c436e8573126a 0x17fc31288bd0a02 0x20b423884b308ea 0x2074111816d0b3e))) (q (q (w 0x1d5419988050f9a 0x20a40168013040a 0x71c4d38429037e 0x4bc11e85a51056) (w 0x5dc0bc8823119e 0xcdc01782dd05b2 0x71c014836d0082 0xcdc01782dd047a)) (q (w 0x119440f402f8082 0x1d4049868902d6 0x5e43aa8823005e 0xbe020836d02ee) (w 0x286c28983251009 0x205a017c041005e 0x16a42cf88131612 0x5dc0bc8753101a))))) (q (q (q (q (w 0xc943b788190fd6 0x10416b82bb0646 0x1a3c5784093805e 0x131429e89a3037f) (w 0xdb60bc882284d7 0x20b40bc8b091045 0xaec2d4859f1052 0xbc41782d70ee2)) (q (w 0x10404988051436 0xbc0bb8754805f 0xcdc0e3402f8126 0x32c237409396de) (w 0x119606489428197 0x233e49a89411275 0x10a42b2871f0b9d 0x130c25e84bb0732))) (q (q (w 0x140446786dd09e2 0x1c7e07d8b6a8acb 0x64c21a89451359 0x7e40fb81410e3e) (w 0x23be2b988ee919f 0x13d2216c4890859 0xae227ac401099a 0xb6456d493b8376)) (q (w 0x286e467802e928b 0x4f404588bf0125 0x6ec1214093800a 0x299607e8903011e) (w 0x29941998b65163d 0x286c0178093066e 0x286c1998a9c8127 0x22fa049c093005e)))) (q (q (q (w 0x9c4814a1b8282 0x269c15c4a6580b2 0x22fc09e82f11206 0x299607e847314ca) (w 0x7645af817116f9 0x9d454080cb02da 0x2994003800b0272 0x25042e640cb81fa)) (q (w 0x12bc19487e482e3 0x76616e82d905a2 0x2d1a3f2c02702d9 0xb440178141086a) (w 0xeca532c33305b2 0x294c0308a6907de 0x50426088b116ba 0x2640b643ef8352))) (q (q (w 0x3ec3f24a8195da 0xccc53283ee8fcb 0x76604981d9005e 0x321f7c72d168d) (w 0xfba396c2cd0592 0x2d740c98059117e 0x2032532c02f0282 0x299256dc7f50652)) (q (w 0xb8458e4a658666 0xb5c17c82f704ea 0x13342164af18016 0x1e3440c881b085b) (w 0xb5c15d83290ede 0x5b4578809895ff 0x2994005813901ea 0x5dc0ec8093005e)))))) (q (q (q (q (q (w 0x10b440040f58666 0xaec3b6878b1006 0x5cc0ec809305ae 0x12f452983b294cb) (w 0xd1c1a584e90012 0x10cc3f284710962 0x140bc82d70282 0xb2416680f501f6)) (q (w 0x7640b98a6515fe 0x32c5ae4af1805e 0x299457f82d715e2 0xbc0ec833302e6) (w 0x2c762e9876695e3 0x2bfc57880911435 0x5cc0ec802f14ca 0x11d44af4a1b81ea))) (q (q (w 0x11c4132895f8852 0x2d743f282f70196 0x174c16b82bb0282 0x3d407d809315b6) (w 0x764434802f0666 0x32e0bc8a1b10d6 0x2da250dc93d0b99 0xbdc2398b0706ca)) (q (w 0x32c0a08b5d0fca 0xccc07a800501f6 0x188a065c1d9005e 0xca43ff40f58b72) (w 0xca43f940fb902e 0x20446f41d99016 0xfba3f2c35d0806 0x237e0b382f70182)))) (q (q (q (w 0x2a02532c5011025 0xfbc00380c907e6 0xbe402c82f702ee 0xe121f9c8df02da) (w 0xdc29b83e31222 0xdec2db438587fa 0x1934488871707c6 0x100c01b80ad0c92)) (q (w 0x1d44194875287fb 0x237e1ea85928c93 0x1a72578c35d1229 0x12ba3e5c7cb0656) (w 0x203257fcb4b0656 0x1efa583c7b50656 0x22a258fc8170656 0x2cee3e0848912b6))) (q (q (w 0x237e31188df0c49 0x2aca59ec14305ed 0x21c1214b478912 0x28420dac255036a) (w 0x95630286070726 0x113c1a48a110c11 0xdfa5afc2550bd6 0x81c0e78281077e)) (q (w 0x16cc30a86130b62 0xb0c245849e86ff 0x130c51c4b69858a 0x17344a0873b0c2e) (w 0x32421487bd04f2 0x112c0bd80d696d7 0x2dac34e801f0242 0x3c415a82b70192))))) (q (q (q (q (w 0x7e3b484750f66 0x108e21183470849 0x13c220fc34d083d 0x14c42d9442587fe) (w 0x2dbe18a871296d7 0x61a5bbc30f0671 0x166c2a94b7d89c2 0x152c56945538b86)) (q (w 0x2e0e16e8b769703 0x2dda5c2c9b909f9 0x11ac3d94b8784c2 0x138c2df86289717) (w 0x16fe3dc88e089c7 0x234a4c2c4d71309 0x2e36138828b1216 0x106e0c3841b11c1))) (q (q (w 0x14825c7c1370975 0xe4c2aa4a8b9516 0x189a0f2c60103ca 0x16a44694b918986) (w 0x26bc24e8aa49727 0x45c16287c113f2 0x9342d987190caa 0xc141818637006a)) (q (w 0x11d43d287b9029e 0x1ab40c1876909fa 0x5fc3c384cf0816 0x1ec43db83bf0f5e) (w 0xfe40c2874d0806 0x16ac3d443bf8986 0x1d0c31e85b30492 0x100c3d883bf0c2a)))) (q (q (q (w 0x45a1dfc1850e9a 0x18dc15d86ad006e 0x2a96122824d0672 0xdc5cac03511b9) (w 0x45c0e983be972f 0x183c3278655015e 0xd40a8814f0c22 0x2e660e985b2877f)) (q (w 0x1ec42d9853507f5 0x194432580af0806 0xefc38c8b99022e 0x53c30887bf006a) (w 0x1c5c2da43bf82a2 0x102c01b80af0c9a 0x1da41df86370d5a 0x54418283030306))) (q (q (w 0x1ebc3d284d1099e 0x184423a87bf0f6e 0x11dc30487c0877f 0x232c30b43fb88ea) (w 0xb4454d464d899a 0x232e16882b28ca3 0x2e662ce85a70aa1 0x1dc2498c9310fe9)) (q (w 0x20325cdc82f08fa 0x235c4594b9d82f2 0x178c2db881b0e2e 0x94440b84af081a) (w 0x2034122825304b2 0x22ce0bb875302f2 0x1bcc5cfc1890a45 0x6c4545872106c2))))))) (q (q (q (q (q (q (w 0x1b2c33a84290a02 0x214c40489f5102a 0xed42d585a5068a 0x1534554881306a6) (w 0xc840e4854b0a8e 0x203c4038811095e 0x14bc2e883250fd6 0xbc30382990c12)) (q (w 0xc8c17182db1016 0x140168abe8363 0x22434481c70486 0xce40d881a1042a) (w 0x181c304852f1166 0x121c240880b005e 0x5cc0bc880d08f2 0xb6c19287eb08ea))) (q (q (w 0x2e72017c32305c6 0xb6c01788190912 0xbe19182e30ede 0x22623b847d0ef1) (w 0x2243c1847910d1 0x213c24487768113 0x71e1488b888363 0x13f45c283911421)) (q (w 0xe442cf8550868b 0xd241a684208d97 0x25744d984fd1167 0x4ec09f819092bb) (w 0x216a5d0c16d173b 0xf7a0d8c0890362 0x11e441f4ba38806 0xa441594ba58eea)))) (q (q (q (w 0x11bc0e382b4974f 0x24c168885a9753 0x4fc48181bb056e 0x2c25d5c1670276) (w 0x6cc50886cb072a 0x95c121859f0b52 0x1740288057030e 0x3fc07b869d026a)) (q (w 0x2b9451585191752 0x2eac3e087b305a2 0x4d623a848908f2 0x24c16880890eed) (w 0x4fc3b581bb056e 0x28463b481670276 0x24c1688089109d 0x59c4b581bb056e))) (q (q (w 0x24e50881350f6a 0x4d615a80c50bcd 0x2fc0808005028d 0x1f041688a2b026a) (w 0x1da423a87b308fa 0x11ac1c583529423 0x13f44d284b309aa 0x6cc1298242934b)) (q (w 0x26942d486cb175b 0x3dc34e805d00ae 0x28ac5728ba901fe 0x25925d7c7b905a2) (w 0x24944e4870d12b6 0x14c413282910b6e 0x1efc1598b4b0806 0xcdc19a82510f62))))) (q (q (q (q (w 0x90c2d5859f048a 0x1f040c2874d0b4a 0x2eb40bc85a90f76 0x2ece49285229763) (w 0x15cc2d8870d1132 0x23025dac5310f7a 0x24944c185230ae2 0x1f0c26b84b70866)) (q (w 0x1efc2018531176a 0x16ac2d2859f0f62 0x16a43dd8bb1035e 0x1ee402e805f00ae) (w 0x5e43e081850e9a 0x3dc063846e9183 0x28445d788c1028e 0x11d4049817902fe))) (q (q (w 0x24e017832705c6 0x11bc4f680f70d39 0x6ec07f8a62818f 0x31e06384350d3a) (w 0x2ed427e84d70f85 0xdcc3df8403070e 0x16ac2d2859f0f62 0x51e0d781bd0f76)) (q (w 0x1f0c37784d703c5 0x100c2988bb50a46 0x1ec43de89250f7e 0x1eec2d585a50b3e) (w 0x90a0f1c1af037a 0x164c030805b04a2 0x135c4c184bd0796 0x18521b9c59f0b4a)))) (q (q (q (w 0x15cc2e4838791a2 0xdcc3e1895b0602 0x167c3de89250f7e 0x10a419387b90b4a) (w 0x1bbe2d487ba86e7 0x1f0421981e306e6 0x78e1718327018e 0xdce26a83a90971)) (q (w 0x1304030805b1761 0x140f1846b028e 0x5fc3a68787018e 0x12243d987b5030a) (w 0xb8c23a87c108fa 0xc9c3b48093005e 0xf9c2d48a16828f 0xd4c26984fd0972))) (q (q (w 0x2b9423583730716 0xdce11c833883c7 0xacc0de83451606 0x31c0f18433038e) (w 0x2b9451582d10f72 0x30c0dd8100818f 0x30e0e382b50566 0xd743d885a31249)) (q (w 0x2e8a0f1c5250a46 0x1ec43df839906ba 0x1b1c2d5859f0982 0x6f43dd81e30dea) (w 0x179a0f1c327035e 0x78c15b82b30182 0x1d3406387b30186 0xb4419382e3030a)))))) (q (q (q (q (q (w 0x30e572852f1456 0x78e235838b13e9 0xd1639086f30a45 0x249415985c9035e) (w 0x1eec0f18429038e 0x17442d585a50b52 0x1ed423c87b30a5e 0xb445158ae50186)) (q (w 0xb8c23a8769028e 0x30e049802f064e 0xadc04584350321 0x10445f871f08de) (w 0x1f74291404181fa 0x219423c877e828f 0xd7420188ee87cf 0x218c435884110ce))) (q (q (w 0x22443c0471f8eb6 0x1c7c23c8ba50efa 0x15cc53043e787ce 0x215c42e885916e2) (w 0xf9c42787950eb2 0xc7410e80630732 0x3cc14c8191001a 0x8e411e816d0672)) (q (w 0x16ac2d2859f0482 0x6bc0d981bd0376 0x14bc515817702e6 0x1040d8892f15ca) (w 0x11d4171802f0126 0x179a031c0c302f2 0x18c15b82b301e6 0x24c02081b11456)))) (q (q (q (w 0xbc061817905c6 0x1040d882d108ea 0xb8c23a80c302f2 0xce2020c093005e) (w 0x3c031c251063a 0x2dd2049c29104f2 0x91412b874d081a 0x30e48583390f7e)) (q (w 0xadc15980c104f1 0x8740d98b4a843b 0x1c7e1fc84fc87cf 0x144c51580fd1751) (w 0x122423c88010fe6 0x247c3b681790fea 0xb8c23a802f0082 0x1060ba802f864a))) (q (q (w 0x1f0423b84710f65 0x1ed41ca838d15ca 0x236408c84750306 0xbc193804105c6) (w 0x6cc0dd803e8efb 0xb5c08c877d056e 0x2364017891f0302 0x466193804105c6)) (q (w 0x1f0423b846f0f65 0x35c22584571456 0x35e23a82b50242 0x2d2c031864d0f85) (w 0x115e2e882fd0532 0x13345a585e30f85 0x115c19c80c304a2 0x68c0d083e68187))))) (q (q (q (q (w 0x167c3df840d0186 0xfec3e0852f1456 0x35c07887b308ee 0x5ec3a687870232) (w 0x11d40c187b50302 0xc9c46c802f05ae 0xbe1718041123e 0x1d343c3840d14b5)) (q (w 0x1eca020c18102f6 0xc5c5a540c381e2 0x9745a540d78636 0x107403e411984c2) (w 0xb645a543e78826 0x4e448143fb85ba 0x104e07e88bf027a 0x1076298849f16ad))) (q (q (w 0x115e19581790f79 0x1936235838b0c11 0x239211dc23b05f5 0x12a4301477d86ba) (w 0xd2c28c83510a2a 0x1f7626184ba8f03 0x143419d83570d71 0x98412e84ae8677)) (q (w 0xf4610d83d08d73 0x1ca448c4531605 0x3f4587405580aa 0x1aae00786aa80e7) (w 0x24ea344c68905b5 0x1bf409748c181fe 0x63e0c78340825f 0x19321a0c1a714e9)))) (q (q (q (w 0xd445544497892e 0x19f60c5867c8c9b 0x95237ec35112c5 0x16945a24255925e) (w 0xcee1ae833a91b3 0xf1224fc50f093d 0x143429c43c58a1e 0xe161ac83848a1b)) (q (w 0x2bca287c49d1595 0xa345c645398016 0x24ee12c8ad091df 0x1021c2c48b0709) (w 0x85c2c9404182ea 0x100404083e292c7 0xb8454d49ed86ba 0x285e4138b3e9423))) (q (q (w 0xc8c01781790fc1 0x296e59c82428fc3 0xb8c16d86dd0fc1 0x1ec1af83e294c3) (w 0x239403a895894eb 0x16a44094959922a 0x2b2e19287eb1553 0xc8c19285a90fd5)) (q (w 0x25641ae8aca95a3 0x2bce1ae8aa89597 0x2984367802f08ba 0x2c0e19183250fd6) (w 0xc8c19285a50fd5 0x7340e98524961f 0x27417f8631022e 0x3440aa815700ce)))))))) (q (q (q (q (q (q (q (w 0x20541cd8853098e 0xf7c03c862b161e 0x2b44409835d122a 0x1f24403802f0246) (w 0x5d43b78899101e 0x5cc3c68179101a 0x1f84374865d0caa 0xb6c0bb875314ea)) (q (w 0xc8c1718a611222 0x5e4406802f1596 0xb6c19181770ea6 0x276581842f05c6) (w 0x204c29d85011459 0x1aec33b83a315a2 0x1e406f8a2f0c5e 0xd5c48a88e50d1a))) (q (q (w 0x29d404e8343006e 0x1f244038325005e 0x1dbc53088991222 0x20340bb875302ea) (w 0x1f84370832302f2 0x205a04ec2e305b6 0x1a5440d41cd8b3e 0x229c34443a38bc6)) (q (w 0x5dc3a983250fd6 0x14ee19182e305b6 0x131c265820d11b9 0x4a4066815502a6) (w 0x18142e883a282a7 0x2b4440985311032 0x205c09785b70a5e 0x91412c825104a6)))) (q (q (q (w 0x5e440683250fd6 0x1b8c31e81730f1a 0x32c3f086df11ce 0xb6c191809d1016) (w 0x269c121415585c6 0x4fc214819b0402 0x14044bc85c9135a 0x187c09785a5102a)) (q (w 0xa6451b881b00c6 0x14c440c86050ba2 0xc943f5802f0a5e 0x20345308941126a) (w 0xbf40b9878d02f2 0xb6c06581550672 0x274405853b05c6 0x59c55a43a38646))) (q (q (w 0x14844bc85c906aa 0x187c2d288150a02 0x24d444c83250fd6 0x55419c8a611282) (w 0xb6c04e880b0196 0x1882265c32305c6 0x132c4e5868d91c2 0x20440178a151032)) (q (w 0x4bc4098179101a 0xc6419287eb00c6 0x202c06581550672 0xb8c19182db013a) (w 0x9b44aa81588997 0x254c2b2827d05ce 0x10c02e816d01b6 0x7a410084c30aea))))) (q (q (q (q (w 0x16941218621102a 0x1f24403802f03ba 0x20340ba876f101e 0x19540b9878d02f2) (w 0xbf43f086e90cba 0x24440bb87530f4e 0x18c097857114c2 0xce418c83250fd6)) (q (w 0x27440580cb02aa 0x556171832305b6 0x1404136c5a51029 0x18c433a81890a46) (w 0x181440c8b7f0586 0x1fac26585d102aa 0x226440787c9064a 0x14ec06581750ede))) (q (q (w 0x24443d3809d1016 0x2c9c126824b14c2 0x1d4c3f086e30c7a 0xe8c55e857102ee) (w 0xb6c0bc880d1026 0x276017832305c6 0x206c26689f104d9 0xbc40983a3013a)) (q (w 0x5e440683250fd6 0xb8c16d81730f1a 0x1fac0e68ad10646 0x202204ec323064a) (w 0x140429141558b56 0x1fac04e8154839b 0x1d4a04ec323064a 0x167c40b840302ee)))) (q (q (q (w 0xc943f585ab1012 0x27419182e305b6 0x1d4c206880c813b 0x1faa13ec17702f2) (w 0x10043f842e78b56 0x167c2ce87510fea 0xb2418c83388747 0x213420087668997)) (q (w 0x1d2c20087928a77 0x5dc0bc83a28ceb 0xb2419c4695864a 0x214e4d78a2a8fc3) (w 0x1a54453c59f123d 0x3cc139469585c6 0x10be21786a484e7 0x1d443fa83ad12b1))) (q (q (w 0x167c3f9817702f2 0x22fc34a802f064a 0x167c3f843ad813a 0xa521d6c325075a) (w 0x32c15a89030192 0x1ff41ae898692f3 0x1fc42cd85990ff6 0xbc27986dd1132)) (q (w 0x6bc19287f50d2a 0xb341648726930f 0xa340628278934f 0x28bc21d86ac935b) (w 0x17e429b839b01be 0x276c472845d115a 0xaec168835d1002 0x261c15b87fb0ffa)))))) (q (q (q (q (q (w 0x1b3c450859b0b32 0x1db436e86e11222 0xbc0ba816709e6 0x1fdc3e28695013a) (w 0x1fcc3fa87f10fde 0x26b419c4537864a 0x59c29b80cb056a 0x167c0bc809d05c6)) (q (w 0x1c49343ad875a 0x16741d6453784f2 0x21341ae8880875b 0x2640058278930f) (w 0xadc15a8025051a 0xb8c19c817702d6 0x167c04e859d075a 0x2c49b8942935b))) (q (q (w 0x10a406d8b05000e 0x1b0c369845d08c2 0x32c3f9835d07c6 0x16743fd87f1135a) (w 0x1d42cd859f0b32 0xbc19282e3075a 0xb8c4538695013a 0x1a5647389a0875b)) (q (w 0x6f412a48a78dbe 0x272e1ae8958935b 0x2c8209ac13502d9 0xadc516c2b30182) (w 0x27416882e30482 0x2a042808ae68483 0x174413c800b0b96 0x1b743fd82551282)))) (q (q (q (w 0x22f401282650372 0xadc15a8ab70632 0x5ac0d687f50ea2 0x1ffc4fd817702d2) (w 0xc941718241123e 0x90604e82d1005e 0x59c079898b0975 0xb8c09a889101fa)) (q (w 0x1d8a530c09d05a2 0x2ad62798b2516e2 0x872120c24114c1 0x16a44d685510346) (w 0x12a2530c6050726 0x16c407e85711386 0x1b8c0ee863d056e 0x1fd445e840d156e))) (q (q (w 0x29843ff8751035a 0x28ac302852f0726 0x5d40bb81790482 0xb44017832505c6) (w 0x26b45164241813a 0x8724e1c2d10df2 0x1be414c8a2d85a2 0x2d2c0318b5e9597)) (q (w 0x17b457d8acb0366 0x270c14c83270b52 0xeb41688241123e 0x270e04e86f905c6) (w 0xf7c57283991355 0x1d3429284030a5e 0x1cec0c289111132 0x28dc1ae86150f6a))))) (q (q (q (q (w 0x1e1c3e187b30ae6 0x174406b809306d2 0x26b40d981bb038e 0x270c15b82b5035e) (w 0x16ac3dd87bd0f62 0x247c3df85a90b4a 0x1be457d82fd0482 0xbc19382e305a2)) (q (w 0x24e04e85ed075a 0x101206bc9ad056d 0x1b0c45086d30de2 0x213c201835d07c6) (w 0x226c3ad84e510d2 0x90603a802f064a 0x212c42d8af10ec9 0x2ad437088a112ee))) (q (q (w 0xeb401781790482 0x22021b4c0750126 0x174c202c4bd11c2 0x103451188ad0732) (w 0x21fc3af884510c6 0x24c017836910da 0xda60b4817900ea 0x59c07e89cb10b1)) (q (w 0x1396200809d005e 0x324005813b1285 0x1d8c27282b914c6 0xb8c0bc817710ce) (w 0x21f42d58849013a 0x23861d685a50b52 0xd74298894b08c1 0x1f44353869f1297)))) (q (q (q (w 0xbc06d80f900e6 0x15644f14073813a 0x100c1ae83df0b62 0x2c943ad8865109e) (w 0x1ccc488863d11ae 0x14c42fc87290e62 0x2741718a628ab3 0x5b41cb83688e67)) (q (w 0x1c06283750076 0x108c47082b90e66 0x153c15d81770b56 0x16a41d6809d059a) (w 0x5d40bc80cb0956 0x3cc03943698126 0x24c04e82bb06d2 0x1ce47085ab0b52))) (q (q (w 0xadc19c816b14b5 0x169404e82e300e6 0xda61ff877c80e7 0x12f421484c31411) (w 0xbc42a88630982 0xffc3be885a8e67 0x25dc42549ab8ab2 0x2ad437088a11356)) (q (w 0x21042ac886892ef 0x2c8419c455992ee 0xaec4d5c2b312ef 0x22fc06d87330ab2) (w 0x90c02e806102da 0x5dc039800b0116 0xbc17188e102f2 0x16a404983ad013a))))))) (q (q (q (q (q (w 0x1ed2039c5ab0b4a 0x4040c08183164a 0x30410a8201000a 0x1b3c15983390dba) (w 0xd744a584610576 0x27401782e30f66 0x24c3e083ad0f7e 0x156606d83270f62)) (q (w 0x61c55e857311a9 0xb8c4d548d58f6a 0x1a740f8872d013a 0x90c2ac80f701fe) (w 0x1ee42d585a5013a 0xc9c2d480730f76 0x88450087308ab3 0xb2419985f91696))) (q (q (w 0x27401782bb059a 0xc9c3e083ad0f7e 0x1d3420189ab0126 0x3dc34e804f010a) (w 0x16ac3d8809d05c6 0x1efc04987c10a62 0x16a403987bb075a 0x1564011823f064e)) (q (w 0x1ed40c2874c809f 0x23861ff84030e5b 0x18f4343824f0b6d 0xb0c2bb86e30c6a) (w 0x22ac55e84f3058a 0x6140c087b50ed2 0x1e9401783250e9a 0xc9c47085310f6e)))) (q (q (q (w 0x18d434982c69357 0x93414281051387 0x188c59385f911aa 0x174431e88a10f86) (w 0x1b842b885770ae6 0x2ad455e8a150dc6 0x1e94191802f0f6a 0xc9c3d887bf0f6e)) (q (w 0x8c08048d58136 0xacc2ac804f0182 0x23540c1809d056e 0x14c43d888e11356) (w 0x1ef42d487bb0f7e 0x24c19387c10b4a 0x13e1d685ab00e6 0x1f0c2acc4d70c4d))) (q (q (w 0x18f42d885710ae6 0xaec19985f90e62 0x23844d588d5009e 0x1ec42d287bd005e) (w 0x24c3e085310b56 0x1cc3dd83ad0f7e 0x3a027c3270b52 0x14c4446407384e6)) (q (w 0x20c42c42739102 0x4ec47448d59092 0x16ac42048e981e6 0x26ae0bc875b0806) (w 0x16ac3ab49cb82ee 0x272c1ff840d13c7 0x16ac5b849cb82ee 0xeb44e588670ec6))))) (q (q (q (q (w 0x23524e5c17702f2 0x4ec0b6897900ea 0x6ec00580f311d2 0x27402781bd10fa) (w 0x219c27986dd1222 0x272c01783ad02f2 0x2e74272816c91ab 0x6f443e81bb1092)) (q (w 0x16ac3b18867013a 0xeb446a86a10116 0x5e404e804f0376 0x2c4bc48d582ee) (w 0x10ac35648e981e6 0x1b5c3458a2f08ba 0x1bd41f881090d8e 0xd7437d85251236))) (q (q (w 0x218c3bc8841109e 0x226c3eb883510be 0x426059802f10d2 0x1d7c09d89591089) (w 0x13cc36e88991246 0xbc1808adc87e3 0xf841cc84050a4b 0x211409d816d00ea)) (q (w 0x244404e80f310da 0x4ee01784f30dba 0x15c4292868d1099 0xd742e885b11086) (w 0xfc409d88af0a62 0x1b8445086e30c7a 0x256209dc02f09e6 0x212c3b2835d0a82)))) (q (q (q (w 0xe5c005813b10fe 0xeb42a7842306ea 0x12ac0d981770076 0x16ac0dd88e90212) (w 0x6f40bc817511aa 0x24c02781af013a 0x160209dc9cb005e 0x1c2428083e1073a)) (q (w 0xf140c7863700f2 0x16dc2d882c30412 0x22ac1ac87a70a46 0x131445785311246) (w 0x215441f885b0eb2 0x1f4c41988510eee 0x226431e88a10276 0x1b7437186e11222))) (q (w 0x2cc474810909e6 0x6ec0d78093005e 0x5e404e804f037a 0x23544e5817702ea) (w 0x1098b56 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,827042477460455760500823244872),(14,125730867955240634914242567),(15,157905754193724624667463420554467457087853672249147416),(23,729147),(32,12987196947361572855838),(34,16617053857906804222867419894030376966),(39,96768768655419),(42,111611974123661),(49,139100570378413),(57,68915560944106289157628051),(62,927828394320977935),(65,12322888959833724805134),(68,1117015863091470423),(73,16711548987),(78,1491003),(97,6752219983841594097694),(99,41376785445821411767077998326961094686),(101,14429921439),(107,75264635363083714307678358),(108,8486470663288824971407),(117,842274297670213779),(122,1139544862318100657),(125,131953610571888),(129,963870386486960267),(132,6494042131301591900189),(140,1085466478122352670),(143,1139536064144801946),(151,837769598330044584),(152,86322065752122),(154,74053569468954404325605518),(163,1715928639545819174),(169,212523987676085549755578895149867877585073753781592076),(170,100067302817846),(175,121508115734677),(184,227056936435762),(196,10846928735012546469894),(198,58654720914825514701912814031623962653),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,1917155),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,8486326532155951661190),(214,1135039062526509102),(216,1117015867252736089),(218,788223404620783751),(223,153824246902122092289668271055942659096593),(225,574474002033400409435051335854),(226,70729798241776068778418319),(227,134704335896755),(230,1612347497450889254),(236,117659959410774),(241,8597218685024632193230),(242,131957033476281),(246,10994520702001000833034),(254,1053944579064430763),(255,1053937981860438154),(256,1053944578930204810),(257,1053943479552794762),(264,129359047465727611898249228),(270,837770698043064486),(271,123709353738286),(285,6899884020519520125071),(288,337598327834239409701916548798752318292027),(291,13577348635934796931113),(298,9187577558973266985127),(309,154695908942040670056164735454049429049322831961492369447328096273),(310,100067303047222),(311,247614002861602096447494873094),(313,9298276032309361516649),(315,100067639189650),(316,102266662445202),(318,819742550939803702),(324,130870499888155476302905364),(330,8486470663288824971398),(339,116009685147786),(361,100616656593031),(363,1515673),(365,12483739806),(368,1116994424628682904),(371,113811667730478),(407,1751932144508583966),(408,1026924631171670191),(413,297137346941367964621597106216),(414,1486230763086635018),(416,1139547060938694829),(418,1670892643272114214),(434,136355885244595),(435,12027736550504451858438),(436,34155954870290006558760982),(438,102265252479034),(441,103366442475687),(447,34714767393885933500583382057903757640672481845282),(450,36573806428446221117038606),(451,1670904189016703036),(464,13282196222757367775272),(465,1085490665162940462),(470,16174678075),(479,326708461183156486510954936972328768348177),(482,2535600817311215543840439949131810),(488,130307833077937),(491,7564074890814469292171),(499,8892344068353730928655),(501,42041582025018313941535863790585856136),(502,972895731106586831),(503,6936818046562150334610),(505,56826413437437136883409050),(506,968389382498336911),(509,1121498023584841758),(510,34155069318466083049578510),(516,8855234388183685062800),(519,1026944424327389391),(520,8486326530506415587462),(521,7932942225441410891910),(525,5132046385739845025340468009074840),(526,93547158688907147978818045741793365900804588872990754),(527,8265100726655300206736),(529,1080987069898670224),(530,1585329197751697487),(534,4612231007312372015129),(535,16617114724945980721554756065982234630),(536,37783396483988588098945098),(545,126034796753829742013726740),(555,128657960812599),(562,8634004066435935133834),(575,846779546028163211),(578,12483739801),(582,153825742750172190511994113535416440274950),(583,170157800514327138535910292746713447022621),(584,1026940026482163865),(585,1026944424662982860),(587,1121514518809747640),(588,67705712620638843091812430),(591,2535581007851665260734022372622370),(592,1121521666105114777),(597,1117015867454570648),(599,819754099772031030),(610,13872496541112807530521),(613,139100503318704),(621,125359158263965),(623,138554908549300),(625,5132066197616804090715886595932348),(626,4868172015449975877723613750059025),(634,2535600817008393658009086796701713),(641,9150548918297141125175),(642,1884387),(643,138555110105268),(645,132503702012077),(646,2454431560583041301546289728946210),(647,1121521666642092234),(649,1121498574213201966),(658,563016480384835613),(661,1040450275608158358),(667,69520097627382948394500263),(668,842273197621723275),(669,9298086833846011830353),(679,1117024664621465768),(680,1080992019110232232),(681,74962293209714411527602344),(682,1117024664621220008),(684,139104060448956),(690,46547592122319090372460586),(704,13429788191944845393964),(711,1135039063399416012),(712,1135039063399415980),(713,1080994218401956012),(714,1135037413930401964),(715,1135039063399170220),(733,1058448728716075162),(735,1139532215182671902),(736,14942159955973048975366),(739,1860030631871299598),(748,1116988373489066030),(755,134702658117778),(756,136355885252788),(757,138554908508340),(789,14351864145614343323654),(790,102816686645419),(791,14499438098204019736582),(792,14315123789751604543522),(793,15089733908562725388294),(794,14499591230488700059682),(795,15089887040847405711394),(796,4612231007314788417596),(797,37783396497491139636985912),(798,3481969),(799,209470991638620),(800,3547451),(801,227056936566866),(802,14647165183078376472610),(803,3350797),(804,100067236249616),(805,3481873),(806,9335174029561080512725),(807,3547409),(808,1121499123834814637),(809,3514649),(810,3547417),(813,3514653),(814,3547421),(815,3023135),(817,255042247670909128711262617617),(819,3547423),(820,95664625795118),(821,126034501461787381667807244),(822,126034796609696959604080660),(823,129359342613637189834522644),(824,1783457341900177438),(825,103366643761291),(826,7600761199081552486428),(829,2028384577127457100133599765872650),(830,163425616307353245215308726278),(831,3350827),(832,12064621030353373036610),(833,13023946313723175108656),(834,3547439),(836,837769597994287247),(839,14942313105852063088706),(840,14020088509750529400861),(842,15385147569556775731260),(844,1116992771535577142),(846,711649014735487006),(847,1035908187906162790),(848,1080944184179867760),(849,702641815480746012),(850,2028448957264014187361744988487686),(851,1116972981198831736),(852,1053922586415644778),(853,1026919683100868776),(854,15052993570294320398402),(856,14056963983500848717912),(857,1053937981860438171),(858,1035943925054292115),(859,1053958323832209555),(860,1085467577835462710),(862,203421664575586),(863,113811131252782),(866,3481935),(867,3514703),(869,1049465171041706152),(870,20106865608529699711243525526577840162),(871,3383639),(872,188574029594706),(873,3449175),(875,3514711),(877,1040432681274491015),(882,3023201),(883,1053937981860438159),(885,115462278439071),(886,5030631862443535406965795980623902),(887,96217871466526),(888,3449191),(889,3481959),(892,136901815623856),(893,36573843430029008950460454),(894,139102516641946),(895,3416427),(897,3481963),(901,616559428347343398083389521968),(905,103366643761309),(906,37783212016548399215509552),(909,129758144315562),(910,197370122616882),(911,123709823844433),(915,810743601982406702),(918,86867861291024),(919,139104060407995),(921,569520125813289621029038546966),(923,1540347081171599447),(924,7932924206094562181166),(926,3039601),(927,828762948696940713),(932,1860035030454681622),(935,14764630043),(949,684627416971264024),(958,31133418919791602235465750),(960,1121522216330772632),(964,3039567),(979,12322888955985366491143),(995,783706608773414958),(997,819742003399049350),(999,837749804301860922),(1000,927821796849270862),(1002,963869287847886934),(1004,1008886590141939808),(1006,14094123101),(1008,103366375415984),(1009,1693422187489067096),(1010,279805581965369832402776670225),(1012,1135006073687965820),(1065,9187577552375861838007),(1095,8264925050529462878257),(1096,16443482301),(1097,196819561537603),(1098,196819561537571),(1099,125359158403281),(1100,3383655),(1101,9150621011627119288416),(1102,9150666047626010296409),(1103,6420237140058287759494),(1104,3449209),(1105,3088753),(1106,1697919188905623600),(1107,13023964328121953124412),(1108,4464634536726975152184),(1109,36574175471427284195803161),(1110,4464634536726706651192),(1111,13872496542763753201752),(1112,14094540954),(1113,1080981022584717456),(1114,134705946730703),(1115,1026940026280878283),(1116,3023183),(1117,3023121),(1118,1585329197751664657),(1119,968374535870169230),(1120,968374537145409671),(1121,36574175493949131160223792),(1122,309521583996834513706558095408),(1123,139104596893867),(1124,3121505),(1125,136901480038566),(1126,963850593868234838),(1127,968376735967305887),(1128,3121523),(1129,12215238814),(1130,792729752355864635),(1131,3514721),(1132,120960373588143),(1133,1134987379708313724),(1134,2028448957264014187371642338213922),(1135,9335151511563211866284),(1136,711630868967972894),(1137,9150593984536427307062),(1138,3579064714900986707990),(1139,3416445),(1141,7896057741189812011054),(1142,13208337187768711700559),(1143,1085470326681657502),(1144,1135006074023149614),(1145,16980418748),(1146,103366643785867),(1147,102816686686381),(1148,139100771729562),(1149,139100771664026),(1150,102815008735374),(1151,67706745750898610778406958),(1152,716150965162065966),(1153,824241204979908742),(1154,788217356300238987),(1155,842269348257251467),(1156,120959836577951),(1157,132503769120943),(1158,309519165923789313520106438673),(1159,1657454966879428688),(1160,3383631),(1161,2892111),(1162,3579064710502268674062),(1163,124825428261896389619474479),(1164,1292577078822617102),(1165,31435871735624143372337174),(1166,1121523865665331384),(1167,12483674270),(1168,4340945734233459909459250606424078),(1169,13208413754460270542886),(1170,1053929181136314398),(1171,1035923583082487942),(1172,932332543839166510),(1173,846779546565255338),(1174,102816619602090),(1175,16711983288),(1176,9150593984535890436142),(1177,8412728725189686804680),(1178,3383659),(1179,783713756739846190),(1180,36574175475925936020848688),(1181,9335174030110970224686),(1182,3449203),(1183,8264983605024019120272),(1184,3383667),(1185,1053957775351300234),(1186,1121521663957368967),(1187,1711436585998450748),(1188,4612208486567201177650),(1189,299615645461891783585207615510),(1190,1697925786780926012),(1191,8633918497494601515146),(1192,6752292044734167334958),(1193,3122240455364105195389349438561857214248787978),(1194,16616688715103144019930474951534026758),(1195,1040433780786192519),(1197,1135043456143368222),(1198,5111783786803894559283983398060176),(1199,8006837254039559143474),(1200,207265727266866),(1201,1080994218401956011),(1202,227056936566834),(1203,1630414672786972770),(1204,3121521),(1205,1008893738108371040),(1206,9298167940976341516444),(1207,5111736728760132059917142681968796),(1208,9298244482926741102748),(1209,115460197793931),(1210,14020088509751603503133),(1211,837770697774596242),(1212,569517405434962017293123534982),(1213,1139536064144818376),(1214,136355885293748),(1215,797233351916126238),(1216,136355885252787),(1217,9335169523762295701716),(1218,139104597319861),(1219,9298194954321929101383),(1220,139104597278907),(1221,134704537428114),(1222,103366375375017),(1223,139104597409979),(1224,102816283967647),(1225,1117027413601517748),(1226,247613398177322352499382304778),(1227,1139547061006074073),(1228,11678212151),(1229,129206710821018),(1230,87421577379898),(1231,164715443065075300034506988143020549177378),(1232,14020088508102268911676),(1233,13577366650333239574576),(1234,70428341721278438826442907),(1235,833266548055834670),(1236,1026942225639637192),(1237,6457076577311516262481),(1238,75264635363083714307678375),(1239,1121521666642092236),(1240,100615380688935),(1241,9298280537015480680660),(1242,874060931337305936670510252112),(1243,75264635363109006095352008),(1244,1085492869623087313),(1245,1135044010866049236),(1246,136905573728361),(1247,102815948423322),(1248,20771641895409547508742027653908070434),(1249,247605237042488134778759692312),(1250,977398780709625990),(1251,13577312604388663763017),(1252,139104597319868),(1253,792729752355610683),(1254,136905573990569),(1255,84629271881429188815798289),(1256,1053963273178300620),(1257,103366643826847),(1258,13356005721448725102666),(1259,134702725243050),(1260,1040449725517127830),(1261,3579064711052628934726),(1262,13577312604388730871887),(1263,1585333595798208537),(1264,1035925232752582790),(1265,96216931745808),(1266,1121530463808585897),(1267,1540314091594899526),(1268,1697919189174255696),(1269,14765605011),(1270,100949106403997718168330257),(1271,309519165923789313520106602544),(1272,309519165923820841466545766479),(1273,132503769120937),(1274,8486475169637500305608),(1275,616567892894588977933727752392),(1276,1121520017039089872),(1277,15101018286),(1278,8486331036855090659496),(1279,130307229155533),(1281,123709622468762),(1282,139100905914526),(1283,13208413754460270772294),(1284,3579082729849721864214),(1285,37783212016548400826384464),(1286,14020088512500718198876),(1287,117661972979891),(1288,9150427333757626589336),(1289,1878135743177392220),(1290,4464634540575601393744),(1291,837768498281513018),(1292,115462278439051),(1293,231454982946866),(1294,12322785372643577290769),(1295,12349472829),(1296,1612380482799722594),(1297,4169401058206027431950),(1298,1121498023719034926),(1299,123706735443984),(1300,111225787599529900205940815),(1301,136905573990583),(1302,1121498574079033510),(1304,118761685434439),(1305,13318999609771288756258),(1306,209463475404888),(1307,4612208489316382900253),(1308,129207381745803),(1309,1058466872805515403),(1310,76473192009122789901680778),(1311,103366643826845),(1312,1585335794821431325),(1313,1040450275608019079),(1314,842273197286178962),(1315,846779545692643467),(1316,1058449279075721355),(1317,120960642089162),(1318,828762947153215635),(1319,8634040113378721489070),(1320,12618036865563303206934),(1321,129205167038618),(1322,14765211723),(1323,8634067131677480796298),(1324,8634067136076064604364),(1326,95668182302736),(1327,4612172460519363936285),(1328,616567892894530408046076027055),(1329,837770147146154130),(1330,1035927977034801206),(1331,127005270868014),(1332,1121521666105204940),(1333,1040450275608289415),(1334,623997044287575777868986876104),(1335,9298280528218313654452),(1336,1139547610493149365),(1337,10883876259756947619846),(1338,12322816898391328563207),(1339,1139547609687875765),(1340,968389930576674995),(1341,846779546498138282),(1342,9298280537014742220980),(1343,623997044287575777868986876113),(1344,510085402036187522577743298694),(1345,138554908508349),(1346,1121523865061089449),(1347,1121523315305275561),(1348,851283146125410358),(1349,4280113056093288677446),(1350,6715398552734161813527),(1351,56524034381554891686461486),(1352,202866405638224),(1353,15906521293),(1354,1026935627563204762),(1355,1139544862318100653),(1356,8707921672962986819739),(1357,102816686669997),(1358,103366643761299),(1359,134702389682322),(1360,1080992019110232241),(1361,136904768422005),(1362,1716535694394368915455423267018839577493317355556737024017),(1363,11252964273515818975266),(1364,100067303014454),(1365,9187564044322335940742),(1366,1139544861915447469),(1367,127005270589486),(1368,1585329197751697425),(1369,4169450602750334599185),(1371,1139514621251878958),(1372,139100771729578),(1373,202866405605456),(1374,4169450606599229603919),(1375,972895730300936330),(1376,1080994218402029740),(1377,1589832797848731696),(1378,4169432588351825117201),(1379,1013427578131308749),(1380,1026940026146586778),(1382,101167352037427),(1383,1139547609419415733),(1385,136904768684201),(1386,1139544858761240749),(1387,12617973809),(1388,12685000861),(1389,123157517549664),(1390,4612231007314519752733),(1391,430850286390508313517228523566),(1392,123159194714208),(1393,9298280537014406676660),(1394,136904768684215),(1396,8265082710607321956496),(1397,6899906535768877908119),(1398,98416425255046),(1399,8486470661086043594886),(1401,6715403020599124615222),(1402,1040432681274695830),(1403,6863017558368784212103),(1404,69520097640890996886749318),(1405,15369437304),(1406,1139540460714762419),(1407,819754099772031134),(1408,136905573990589),(1411,123157517418592),(1412,36574175471427282584936465),(1413,2454461270236994620042337027686434),(1414,116009148244110),(1416,117661301424274),(1417,7896116293487090090123),(1418,13557252189),(1419,1080994218401956017),(1420,76473561182725832682471608),(1421,828762947891486858),(1422,1134986279055695888),(1423,131953610440816),(1425,1666395640982986802),(1427,13577312602188029493265),(1428,12215107631),(1429,129207717437594),(1430,12322934001327489499150),(1431,102261024309272),(1432,139104060137565),(1433,139100771164253),(1434,1026919682966675591),(1435,8412526043962652614802),(1437,623996739030255792595356860441),(1438,103366643826835),(1440,3039585),(1441,6936818044912748847277),(1443,36574175493945280184918033),(1444,842260002138996764),(1445,810742502202261534),(1446,9334894774494990540970),(1447,1139547061005811892),(1448,102816283967635),(1449,4464634540575668240434),(1450,5111781309108471588911174671335454),(1451,37783396497499936803749944),(1452,41875712484219017550964629815549165598),(1453,309521584107542001946609549368),(1454,103366643761311),(1455,623997044287575777866839130279),(1456,170157800514327138535910292742315400511517),(1457,111062688153747),(1458,102816753819818),(1459,9335169497370795024555),(1460,170161290326087664951897333753144326504473),(1461,13577348635934797389872),(1462,127558852591782),(1463,139100771664029),(1464,1080977166776803345),(1465,8264857502583775559738),(1466,4169432588352093814832),(1467,139100771778736),(1468,5030631862445970800566977033601070),(1469,4169450602750334590993),(1470,9335061429120203423888),(1472,136905372663977),(1473,1139547607473193129),(1474,8892357587952868196564),(1475,1139543209426747561),(1476,116010960453811),(1477,7969939304626529157150),(1479,120960373448861),(1480,139104060145757),(1481,15503638686),(1482,136126905203972540194394063128540955680777),(1483,16617053857904990317674203731435069449),(1484,128106997809320),(1485,9150422813659485626426),(1486,91819892498566),(1487,7261830578286269596016752739024902),(1488,752188559012774022),(1491,1103483076057931942),(1493,6752296548334062993494),(1494,824254950486122638),(1497,108207494643361729848066078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864028,get4 s1864028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170435683c302a5 0x144446680430baa 0x22c5ce88be8277 0x6ec07e8979031f) (w 0x1e9c09d439d837a 0xb1c1ce883f06b2 0x18d43438693049e 0x73c14281990c6e)) (q (w 0x16dc2d885f90412 0x22844918893112a 0x197448888990c7a 0x1b7437186e10a22) (w 0xc942798a150dd2 0x6ec0d78323005e 0x213a09dc531013a 0x63c42a42c7873a))) (q (q (w 0x13c0de81bb0d3e 0x2eac45f418f813a 0x4ec353885b0116 0x6ec04982c7031e) (w 0x272c0bc809d009e 0x4ee08485ab11aa 0x22c3be80db1741 0x21fc353884b10d2)) (q (w 0x2740de81bb005e 0x170406f845e831f 0x1f440cc85c50086 0x8240e782850eea) (w 0x22541ae83630a22 0x16dc2d885f91126 0x14c449188af0a46 0x18f436e88990d9e)))) (q (q (q (w 0xb1e37088a10dc6 0x2e740b68737023d 0x1a7c04585251102 0x1b7436782c710da) (w 0x6ec0d7802f09e6 0x5b208fc09d037a 0xd7448d80db12d6 0x226c43188410482)) (q (w 0x12ac1cb818f023e 0xbc09d845b06ea 0x24c0de854f035e 0x6cc0ba81bb0076) (w 0x23544e5809d009e 0xeb40bb85ab0846 0x442084c10902f2 0x3340a980df0146))) (q (q (w 0xa1410481990b82 0x28542db85b10bf2 0x18f4374865d0caa 0x1b8445084c50dc6) (w 0x1e5208fc02f09e6 0x2264491835d073a 0x1e4c3cb84f30dba 0x16ac08487a10f36)) (q (w 0x5e40b989cb11aa 0x6f40d78093005e 0x2d2a084c09d009e 0x18c19c813b8632) (w 0x73c15d83c50f86 0x248c2db85f906b2 0x1b8444c863d1142 0x285455e86dd0dc6))))) (q (q (q (q (w 0x6cc0d7802f09e6 0x1f0429887a50f5e 0x13c0de87bb0126 0xeb43df88e1013a) (w 0xad20c7c3270212 0x90600581cf92ee 0x2d2c0f8806d0441 0x28c2036c2c90666)) (q (w 0xaec03686fb0926 0xbc17185710482 0x14c43dc81b3035e 0x6f43dd80930f82) (w 0xeb408487bf009e 0x73a036c09d064e 0x1c4445085f90576 0xbc171806d0b62))) (q (q (w 0x1eec04987c10a62 0x1efc470804f037a 0x63c3da809d075a 0x2c19381090f62) (w 0x148c2d2892480db 0x14c40d7870d1132 0x6f43dd80930f82 0xc9c08483ad0f7e)) (q (w 0x13f20e7c04f013a 0xd241a684470842 0x4ee031813a8483 0xa162b985a50f79) (w 0x73c2d8813b0f86 0x6cc03682ad0672 0x1eec04987c10a62 0x238404e804f037a)))) (q (q (q (w 0x4243d883ad0f7e 0x3dc577406d864e 0x6f40dd806d0d3a 0xc9c084809d009e) (w 0xf8c02485c080db 0xb0c363819907be 0x93437a80df01ce 0x248c48d86fb0496)) (q (w 0x1b43d9835d0dda 0x60c0c287690e9a 0x1ec4470818f0f6a 0x1e943d781af005e) (w 0x24c3e085310f6e 0x27402781bd0f76 0xc9c1d681090f7e 0x16cc20381be8093))) (q (q (w 0x22bc2ee83c50b62 0x13e298870d0e52 0x6b2024c5ab0091 0x124192860d075a) (w 0x124171891f02f2 0x45c051815a80db 0x1704095815881bf 0x33c066819912aa)) (q (w 0x175435640df81be 0xbfc2b186370736 0x1f1453a80df05ca 0x5cc3c587ef0fee) (w 0x197432a840d115a 0x1b7449a89110dd2 0x22842fc853d098a 0x5d43b688bd0dc2)))))) (q (q (q (q (q (w 0x269c10280931002 0xbc55980cb0fe6 0x5dc3a889fb0fea 0x1ffc171891f013a) (w 0x15c419283ad0092 0x188c31287f10986 0x103445685d10b4e 0x1ffc48f81770ea2)) (q (w 0xb8c4fd87f5075a 0x1fec01780931002 0x12403688030666 0x36c08a40df864a) (w 0x6e40f382b70062 0x1fec06f8339156e 0x17e429786e90caa 0x1d4445e86e11142))) (q (q (w 0x247c0ba876d02ee 0x27ec3fa83ad0ffe 0xbc049880105c6 0x274024806d1006) (w 0x16843fe4031864a 0x2de4455803100db 0x1fd43b68751081a 0x247c4fd817502ee)) (q (w 0x20041d687ff05c6 0xc619280930092 0xc6406fc1b90439 0xc415d8339156e) (w 0x12419282e3013a 0xd8c1ad811e81cf 0x36c4a888e50086 0x1fbc3fb87c5005e)))) (q (q (q (w 0x5d43b681730f16 0x247c0bb8751081a 0xb8c04e89fb0fea 0x1ffc04988010a62) (w 0x42619283ad0092 0x156c08f812b05d1 0x248c291836306b6 0xadc15a81af04ca)) (q (w 0x1fbc3fb87c50212 0xce417e81730f16 0x1ba432080310576 0x14c42d886dd1132) (w 0x18f420680931002 0x5dc3a888bd0dc6 0x247c0ba876d005e 0x27ec3fa83ad0ffe))) (q (q (w 0x12419282e3013a 0xadc0d781cc8213 0xaec08487f301fa 0x22f436e88990062) (w 0x247c01781770ea2 0xb8c04e89fb0fea 0x1ffc04988010a62 0x42619283ad0092)) (q (w 0x54c3d380790b81 0xeec1e187f11446 0x1ff42c085a30686 0x19140cc87070212) (w 0x14c42d885b70412 0x1fdc3e280e70ff6 0x5cc3c5860d0fde 0xaec19c8ab70392))))) (q (q (q (q (w 0x24c40080310586 0x2444374865d081a 0x22f4371863d0dba 0x1db401781770ea2) (w 0xeb43ff891f02ea 0xc9417189fb0fea 0x5e40d640318092 0x39e33b81888127)) (q (w 0x12448f80310125 0xc619282e3075a 0x1260b386db126d 0x13041cc842b0031) (w 0x10a42d387f10092 0x15d435680d10886 0x1abc3c5876d00da 0x18d431b817302ea))) (q (q (w 0x247c017820d0502 0x1fbc3fb87c505c6 0xc9415d809d0a36 0xb0c06888dc8033) (w 0x5d43c5876d02ae 0x1fbc3fb87c502e6 0x1fc403d80ac8093 0x18c431585a70066)) (q (w 0x1d44094812b0586 0x5d40bb878b0eda 0x247c018824502e6 0x1fbc3fb87c505c6) (w 0x15d42bb8049064a 0x197432782e3123e 0x17c400c83250dd2 0x18f42da853f0a7a)))) (q (q (q (w 0x244401882450dc6 0xbc27686df0dba 0x188a024c32500da 0x200c2e88571066a) (w 0x1b8445085f7078a 0x13b4371863d0b6a 0x1f140188245005e 0x14f402483250fde)) (q (w 0x33c33740498a7e 0xe82036c26905fe 0x5c352407b9466 0x34406683c300ca) (w 0x45c08a80af015a 0x1b6036807b03aa 0xcc05680170221 0x55c05b812b0c5e))) (q (q (w 0x1bdc13482830b9a 0x74c00c83a100f6 0x1f14122802f00da 0x174428d87ef0fee) (w 0x1d4410281730f16 0x1db4018872704b6 0x181410e81b902ea 0x6b404e852f14e2)) (q (w 0x247c40085130b5e 0x4d200bc32505c6 0x12a405680fd00ea 0x1d4400b83770706) (w 0x6e4393825b02ea 0x6b42278a71043a 0x20042898ae50c0a 0x250431e85b50092))))))) (q (q (q (q (q (q (w 0x193c32a865d1222 0x1b7437186df11ae 0x91401784ed0dd2 0xc94171891f0062) (w 0x13ac2d7852f013a 0x662068a5c802f 0x68c024c1d70439 0x16bc4d3806d84c6)) (q (w 0xc9404e803105c6 0x86c5c881ac815f 0x5c0bb80af0432 0x247c01884eb0032) (w 0x5e2d7832505c6 0x1c3c057c8e71419 0x5e43fa40b79346 0xc94171891f002e))) (q (q (w 0x27ea00bc32514ce 0x642db410985c6 0xb8c48f8031048a 0x6455d8017064a) (w 0xb8c48f802f0ffe 0xc943fa859b064a 0x5e171891f02f2 0x200400cc5bd0c09)) (q (w 0xc0451b85d10a4a 0x4243fa802f1006 0x9744d381730f16 0xb8c48f8031013a) (w 0x3e40cf4109864a 0x16e43118291056a 0x269c1308727002e 0xc419a809d04ba)))) (q (q (q (w 0x42419282e3123e 0xb5c1688b788213 0x5c192809d0576 0x75c57b8926823f) (w 0x14c44008a71043a 0x1b8c31e85b70a5e 0x1d44206811f117a 0xbc3fa81ad02ee)) (q (w 0x247c0188245013a 0x1ffc00b87fb05c6 0x251a00bc3250212 0x5e400b41098d62) (w 0x64200bc2e3123e 0x278a08fcb1b0376 0xc420683ff04ae 0x1cc08f4129802e))) (q (q (w 0xc412b89aa8257 0x2102094c129002e 0x1ec209dc75b0806 0x95c3a684030b56) (w 0x5c01883270252 0x54e2d580168253 0x6bc14882550dd9 0x16bc12282b7056a)) (q (w 0x2d2c1648af50252 0xc9c018825304a2 0xaca0c7c09d002e 0x18140cfc2910472) (w 0x16a43dd85310f82 0x1b8c31e85b70a5e 0x4a4122802f117a 0x2d2c16482570e9a))))) (q (q (q (q (w 0xc400b825304a2 0x1f020dfc09d064e 0x73629785310c0a 0x7320e7c5a9002d) (w 0xb240e787bb033e 0x5c12982511696 0x67e193809d0062 0x256a0c7c9e7031d)) (q (w 0x1f0445785d1130a 0x94c1288b4b005e 0x1c4445081bf0f6a 0xc4122819f0b6e) (w 0x7560948327002e 0x154424b84b3018d 0xb244fc849515ca 0x1ecc1ae818e818f))) (q (q (w 0xb8c28d81d5018e 0x2d2c2d7809d005e 0x1ed400b825304a2 0xc9c0a987b1037e) (w 0x67c2db870d0d9e 0x1bbc0948031048a 0xf8a063c327002e 0x13e431241538f12)) (q (w 0x17cc2e8895b0632 0x14c42db87111142 0x91401781cf0f76 0x94c1288b4b0252) (w 0x1f040638031002e 0xbc279418f864e 0x67e19387b50252 0x95c0c785ab0845)))) (q (q (q (w 0x5c06385af0062 0x13ec0df87b4831f 0xacc0de86cb15ca 0x2d2c164818f018e) (w 0xc400b825304a2 0x67a0dfc09d064e 0x14bc27d85b70dca 0x6fc14886051456)) (q (w 0xb240948245031e 0x5c12982511696 0x31c04e83270062 0x63e1618b08818f) (w 0x2cd4006800f0d3d 0x24e20cfc25304a2 0x4a40188245005e 0x21b4164819e837f))) (q (q (w 0x3400786a6833f 0xb440e7c8750012 0x7560ef82510592 0x83600b8031013a) (w 0x2aca134c0f31499 0x218c440887b0ae6 0xc4122802f0ebe 0x179c5308a2a8503)) (q (w 0x16bc17182390566 0xc400b809d0016 0x16ac4254283841a 0x21a42d4887f0efa) (w 0x36c0bc828310b6 0x22c09f88bf02da 0x4a400b809d005e 0x21d40954283818e)))))) (q (q (q (q (q (w 0xb1c497812a858f 0x834063809d0506 0xc400b825304a2 0x22c09f816c8257) (w 0x67a106c0c7002e 0xaec0df85310b52 0xc400b812b013a 0x8dc134816c837f)) (q (w 0x2740df82b7023e 0x8340188017018e 0x5c11c8030837f 0x8de2e9885c841b) (w 0x21044318a51109d 0x16a42d5817909e6 0x1c3438b86cf11ae 0xc4122802f0b6e))) (q (q (w 0x3f406d8129002e 0xbe063809d037e 0x1ccc14083a91631 0xcc4148817902ce) (w 0x1a7c43682b3001a 0x16bc2d485a5033e 0x3f407c80f301b6 0x95c063809d037e)) (q (w 0xc400b825304a2 0x4ac0178531041a 0x31e06582b4805f 0x21f4272817910cd) (w 0x1d8c2d588490b52 0x167c017803104ae 0xcdc15b4129802e 0xc404e82390252)))) (q (q (q (w 0x5c017897f002e 0x22a200bc3270062 0x13345a4402f8912 0x276224846e8063) (w 0x4a620a83b31529 0x1942095c2a905e9 0x113c54141bf84ba 0x152c37c8ae50c0a)) (q (w 0x23bc35582611706 0x234c0df82d1125e 0x2b92106c59f123e 0xb445bb826994fa) (w 0x1c9a140c6f90612 0xbda08cc119065a 0x166c4934283817e 0x2aac1408261058f))) (q (q (w 0x83415a82b30052 0x167c469891f05a2 0xa06196869c841b 0x69c49686b305ed) (w 0xa043e342e58612 0xacc01482c68503 0x247c47781a3056a 0xb1e2cf88d30592)) (q (w 0x2632174c4d70e5d 0x122452f42ff84c2 0xc8e07882b48603 0x167c12e82610231) (w 0x1ce415b4119858e 0x11dc0618768864b 0x1ed44ad8a370912 0x30e3e187c10f0e))))) (q (q (q (q (w 0x269c198c32d1695 0xd0e163859f11a6 0x1c9a1b1c4fb0b85 0x2b342e543318662) (w 0x234c39d894106eb 0x33c144439792b6 0xe1434781990586 0x167413287b100fa)) (q (w 0x1d341ba87250566 0x1ed40c181850ed2 0x15ec2bc84cd099e 0x24941cb86150c2e) (w 0x1f0c3c387bb12b6 0x1edc3d487bd0f82 0x83446987af0f4a 0x2b6417e891f16ee))) (q (q (w 0xdd62cf81190672 0x12ec5c28467086d 0x130c26687f5043e 0x172c4a0873b0c2e) (w 0xadc132827505da 0x174c28082fd0566 0x1ff4401878b0ff6 0x234c1ba832d1002)) (q (w 0x2b6448f8b77041a 0x6942cf81190672 0x1cea1bac59b0392 0x2a4c30a84290c86) (w 0x12ea1cbc5710b2a 0x1ce42358145112e 0x99421487f3056a 0x172c2e4835506ba)))) (q (q (q (w 0xe7644c89410a4e 0x13343fa821f1371 0x170c1ce873b0c2e 0x1fc42e98501072e) (w 0x1ff4401878b0ff6 0x17da1cec59d1002 0x1a3c23e81990586 0x274421983850f66)) (q (w 0x26e41f387690e9a 0x1ed40c18185082a 0x15e426184cd099e 0x1cec30a86170af6) (w 0x1ebc0e481a50e52 0x1f043de87b70f4a 0xeb619687b1041a 0xad423584fb0185))) (q (q (w 0xd7413284290f66 0x149c2e585c906aa 0x170c1d688991282 0x1ec44ad8925072e) (w 0xcb43e187870f76 0x7740dc859d073a 0x8344698375035e 0xbf448f8a9b16ee)) (q (w 0x167c08c833915b2 0xcb43fd4375834a 0xcb440143978f76 0x60c3da439d8f86) (w 0xeb623e84770ed2 0x2a6c198859906e9 0x464163859f123e 0x1d340be87868663)))))))) (q (q (q (q (q (q (q (w 0x22b44548401099a 0x122415d839d12b6 0xcc416b87690f82 0x2a5a1bac59f041a) (w 0x1ec21ddc58b1326 0xb1c1dd83750b3a 0x234c16683430666 0xb1e198820d0b3e)) (q (w 0xe6c24183030a19 0x1cec2af85f70c2a 0x1c844a087030e52 0x2d54492895b0b96) (w 0x15c410b82f504ca 0x1f043d287af040a 0x10542e143758f7a 0x5145aa80710a5e))) (q (q (w 0x6144df82f50442 0x16743d8839d06ea 0x4642cd8599072e 0xb1c3da817f0f0e) (w 0xb341a182d70ed2 0x83419882bb0666 0xf0e2cf891f11a6 0x14bc2e184190251)) (q (w 0x54a094cb5505e2 0x10a43d985c906ba 0x26e420a89d10866 0x54e3d883f909f2) (w 0x1ca43d9889911d9 0x14bc1c985f5134a 0xbdc0a985c30aa6 0x256c1e181f30252)))) (q (q (q (w 0xaec1ce8375124a 0xb5c3b487c10352 0x8342cc817f0f0e 0x1f43d8859b072e) (w 0xccc16683430b3a 0x247c46981190662 0xb1c3da81850b3e 0x162c2ac4129865a)) (q (w 0xcb416387b50252 0xcc416683430666 0x1fca094c59f11a6 0x17241ae842903c6) (w 0x1ca444c89410a42 0xe7428085d30bea 0x14bc1c984fd09ae 0x1fc42e185530ffa))) (q (q (w 0x16744dc8599072e 0xaec08c821f0b36 0xcc416683430352 0x167c094880111a6) (w 0x5f41d14119841a 0x22b445484cd0f16 0x122415d839d0ba6 0x83440081190fea)) (q (w 0xb5c2cf81290eda 0x174445441538662 0x54c3138a970986 0xaec08c87f50912) (w 0x234c16683430666 0x4a43b6820d1002 0x46619882d70b3e 0x54e24484cd1151))))) (q (q (q (q (w 0x157c06e804d0cf9 0x199c38181650ac2 0x1fc2e587250e42 0x16741cb87f10a02) (w 0x1fd40c287510b36 0x1e2c2e9801302a6 0x4dc0a282650502 0x2a743fe839d0246)) (q (w 0x160c2c589bf05ea 0x1db408c8571042e 0x4a43d487ef1002 0xccc1668343040a) (w 0x83419882bb05ae 0x5c2cf891f11a6 0x27fc4af8a928233 0x100c4f485f48253))) (q (q (w 0x168c1cb87f10a62 0x1ffc094858f0b42 0x46417a82650ae2 0x6143a8891f0616) (w 0x83646989a7042e 0x1c428283a70add 0x294c11081450b42 0x2872163c30b03ea)) (q (w 0x169c1aa87f10806 0x14c43f987fb0386 0x17d423a847d0a5e 0x1d0448888a10bee) (w 0x122c4cf41c38e76 0x2a92198c5f70bea 0x59405480ab0216 0x2e52054c40300fe)))) (q (q (q (w 0x2a9408b85b30706 0x1fc420784fd08ea 0x193c32a863d0152 0xcc439a87310cce) (w 0xc0c0a78151029a 0x185426184cf09a2 0x65c2b981c30c26 0x1ffc10682c70ffa)) (q (w 0x1fe43d4839d0232 0x87c3f787f70f8a 0x234c4d3830b040a 0x5fc3c58337123e) (w 0xad2085c1850ea2 0xc9439c81b7151e 0x1dc0938164822f 0x45c3f980e312a6))) (q (q (w 0x13442b987fd1472 0x18ec30a87270986 0x1fdc3e282fd0612 0x1cd432a86670fde) (w 0x1de2fb872b11ce 0x127c309814f0c29 0x44c215837d019e 0x38c230845f022a)) (q (w 0x101c2be85b48387 0xadc02180db12a6 0x75c0e187f3064a 0xce412282630392) (w 0x1fdc3e287ff00ee 0x1cd432a87510fde 0x1cac47387290d9e 0x1de2fb87310c7a)))))) (q (q (q (q (q (w 0x133c26883030d99 0x70e30986150b66 0x1fc41cb8531164d 0x1ff4106c5a30b42) (w 0x2a6c12281c30ae6 0x239c31e8077040a 0x247c2fb872b0e62 0x1ea408c87ff11a6)) (q (w 0x1d443f787f70f8a 0x14c435f87f080ef 0x15cc4d185b30806 0x1a02106c20d0ffa) (w 0x2ac019836700d2 0x100c03f80ad07c6 0x14c43fd85a70fe2 0x193c48888a10bea))) (q (q (w 0x83438c870d0e22 0x8363f787f70f52 0x79c296838d0079 0x65c2b98b570a5e) (w 0xbf40dc85a10ffa 0xc960a282fa858f 0x1cac0fd866d04ca 0x10742fa87fd019e)) (q (w 0xb1c1cb853116b6 0xc243938117000a 0x93419c8a9b05fa 0x120c3f9820d048a) (w 0x1d4403b847d0916 0x247c0bf81850f16 0x1f141ce81190ffe 0x41446987ef0fee)))) (q (q (q (w 0x1de0c1876d0216 0x2c9c085c65f02c9 0x38c2d387f100fe 0xd1c24a85510fe6) (w 0x18144298a2b0a5e 0x1ffc4df81230bd6 0x60c3b6821f0ff2 0x83616881a1034e)) (q (w 0x914109825b0ea2 0x68c0f08ae2858f 0xd0c0c282628687 0xb1e168821f058e) (w 0x9d417684371161 0x28ac0ee84950566 0x1fe42f5860510a6 0xd9e18482d1043e))) (q (q (w 0x1be432883090e4e 0x5143e342c7858e 0x51c30a4375817e 0x246a0a3c5730a02) (w 0x1fcc1c1c47d06ba 0xdd417d81fb022e 0x15ba1bac2b501b6 0xe8e1d88b2b0b2e)) (q (w 0x9d417682eb0f8e 0x6dc2d187f106ea 0x51c3fe81b90a0a 0x1ffc17e81af0a62) (w 0xe7448f81b9072e 0xe8a1bac80111a6 0x45c15981fb05da 0xd743a4804e822f))))) (q (q (q (q (w 0x45c3f9847d01c6 0x168c3f8807f070a 0x1fbc3fb87c50ffe 0x9ba027c1c91002) (w 0x100c205847d0906 0x16c4457801b076e 0x18f445085210abe 0x1d0c3a08899126a)) (q (w 0x14040a386150e76 0x14c402787fd0ae6 0x234c48f83970a0a 0x1fdc3d4839d0ffe) (w 0x14b2027c2fd1002 0xf8c2d883550a5e 0x1cec3a189110c7a 0x100c03f81178c2a))) (q (q (w 0x1ff40cb87f10ae6 0x13c137c5a10b4e 0x1d443b682c306ea 0xc240c281830e4e) (w 0x1ffc19c8a9b05fa 0xb1c40080770576 0x247c469839d0f52 0x9bc3a8404f8232)) (q (w 0xc2439381d704be 0x1ffc48f82fd0432 0xf8a137c7a90232 0xd541bac9a31172) (w 0x1fc4296840300fe 0x16842d387fd032e 0x9143d481d703c2 0x1fc08589a2874f)))) (q (q (q (w 0x1ff43f8810b8806 0xadc06d85a10b4e 0x48c46987a90ffe 0x7040a28280876f) (w 0x247c4df8a9d076e 0x6143a888d30232 0x1d441d382630426 0x4643ff826f030a)) (q (w 0x102c24f426f848a 0x18521d3c5b30b6e 0x22bc5b4848b091e 0x1c3c38888e71142) (w 0x14c426784d1074e 0x120c5b443a78586 0x239c4508613115e 0x19a21dbc70f0e22))) (q (q (w 0xedc2d98b270ae6 0x1e2c3b682c5074e 0x1fdc3e2817f0306 0xe5c29882450fde) (w 0x1dc15d804f04de 0xe743d482c71002 0x4643ff891f11a6 0xb442ec404f944e)) (q (w 0x98c109820c80ef 0x1d442e988010686 0x87c0c28337048a 0x1c9c1b385d8841b) (w 0x83419c8a9b0612 0x234c1ce87a9009e 0x13c03b8119123e 0x21e2027c8d3073a))))))) (q (q (q (q (q (q (w 0x236a03bc8750ba6 0x3400786a70ba6 0x19f2106c0770012 0xf842b080dd073e) (w 0x199c362870302ca 0x9be00b87250e42 0x38c1ae891902c9 0x173c21480d910b6)) (q (w 0x15cc280840304de 0x2214425812304ca 0x1d401182f510fe 0x16a42d285ab137e) (w 0x81400981bb0486 0x20ec0f7830b04a2 0x163c038822084df 0xb1e0f789be80e3))) (q (q (w 0x15c095c12b0485 0x1d9413787828687 0x256c2e9826f9112 0x25c16882d70232) (w 0xc2c0f7812b0b56 0xb44166820d04a2 0xb1c1a181850592 0x834128830b03de)) (q (w 0x13c16482d1059a 0x2c9c45d80ac86cf 0x1a3c0cc824d006a 0x22040388385076a) (w 0x100c2d485a504e6 0x17542eb85ab109a 0x1f9c41e87850ece 0x1d41b3888b111a)))) (q (q (q (w 0x61416383430256 0x94418581ef02fe 0x464288820d040a 0xb3416882c905ae) (w 0x14044b04035809e 0x9cc44088870bea 0x12da1b3c88b111a 0xf4c1e684fd12be)) (q (w 0x4a626a81290442 0x464094826f0f81 0xbd41328251030a 0x9941b3830b03de) (w 0x16a42d282f500e2 0xb5c15d8119012e 0xd0c095803505a2 0x6140bf81ef058e))) (q (q (w 0x16ac185804f04a2 0xbf45ad4071809e 0x1a840c986a905ea 0x3c46d86a70d3e) (w 0x4a600486ab001a 0x14844ea83dd0b61 0x226449a863d04df 0x14c42fa87290e62)) (q (w 0x21e443685730a02 0x21c4421887310ea 0x16a42d285ab0252 0xb44166803500e2) (w 0x13c08c82bb0592 0x8e450f8146806b 0x1c0c1374071835e 0x172c390863d0de6))))) (q (q (q (q (w 0x140403882b304ca 0x210c2988573041a 0x21d443c886d10e2 0x16942d481ab10e6) (w 0x9c435540718b56 0x9be00781908253 0x8f449682c7801a 0xad415980290687)) (q (w 0x2a6a038c0710252 0x275c163439784a2 0xacc01489ad047a 0x1c44978129056a) (w 0x11242f54071872e 0x257430381e3058f 0x23442e743a7892a 0x21fc44289a10a02))) (q (q (w 0x1cea1dbc889111a 0x494246417182e2 0x199c31e81650b62 0x2a2c392872106c2) (w 0x14042e782c30806 0x1e143b3884d06ce 0x1f9c41e88770f46 0xd9e1db89490f86)) (q (w 0x22021e1c949110d 0xd9e1e1894906ce 0xd9e1b389491115 0x1a921e1c5d31115) (w 0x16c43d381250aea 0x199c31e86c502ca 0x100c2e787250e42 0x220444385d50a02)))) (q (q (q (w 0x1f9c41e87a3109a 0x2c741e185d30f86 0xd9e1db83670a22 0x21ec2e981711419) (w 0x25220b8c53104e6 0xd9c0b8888b0786 0x13541a98377076e 0x119c12084bd0986)) (q (w 0xe9c26080db0852 0x25c080804300b6 0x9d45d680750046 0xbf417682eb04ca) (w 0xadc0bf81850306 0x94c0d983390566 0x1c40d181a50392 0x4642d485a50b56))) (q (q (w 0x1d1a027c035009e 0x19c4d081590cba 0x8c419c4071860a 0x906184892d02e3) (w 0x16ca1b3c4571029 0x140429885cb0e7a 0x191434b8306874f 0x185400b81c3076f)) (q (w 0x16cc29f89410e76 0x1e321e2c7210c7a 0x28fa1e9c7870656 0x94c3038aff0522) (w 0x1f0423a83fb0672 0x1da43a68b471566 0x5f408c8b1f11a6 0xb6c0bf8b0702f6)))))) (q (q (q (q (q (w 0x2ac03f815487bb 0x10342da87190c9e 0x2c1c1ee832b0ea6 0x82c1e9817d02fe) (w 0x814103857f060a 0xbf408c8b1f11a6 0xc1c13d8276840f 0x2e3c34d82f70192)) (q (w 0x130c264868f026e 0x22f427884870902 0x203c40382fd002e 0x176c03d420b881a) (w 0x15942e68a0d06ee 0x12f421484c309b6 0x16c41cc824d0982 0x20542b985631346))) (q (q (w 0xbdc0f481f904ca 0x203c3e4813705f2 0xeda03dc40d1022 0x268c309824d050e) (w 0x234a143c0170ae6 0x250449a82fd00f6 0x239c371863d0dba 0x5ec3b7820b0dbe)) (q (w 0x5fc583817d0ea6 0x46458f820707a6 0x7e4389420b85b6 0x18f447382870f7a) (w 0x234c27886e30dbe 0x1edc3d2820705fa 0x82c195874d081a 0xf4c0bf8b0702fa)))) (q (q (q (w 0x82e08c8b1f05b6 0x3541a6844b11b1 0x1540b0828f017a 0xbdc0f784bd00ab) (w 0x82c261813705f2 0x234c1e9817d02f6 0x1c0205ec2fd05b6 0xe6421485631436)) (q (w 0x12f425d81e904ca 0x82e16d82f905ee 0x1f04143c52f0c15 0x9141e285b3077e) (w 0xa4439083390c7a 0xbc413b85cd16ca 0x50c08c8b1f04ca 0x183c30883670416))) (q (q (w 0xbf410383030986 0x1d343db87a50f5e 0x2f42668b07030a 0x234a183c42905b6) (w 0x122c34743b7846a 0x70c1268aa50332 0x1cc432a88e70c7a 0x1f0419887350e56)) (q (w 0x46458f82bb128a 0x1344181820705fa 0x1844307814f099e 0x1edc3d287af0f72) (w 0x6143a681830ed2 0xf7e05e84cd160e 0x7bc1ef83b70671 0x1f2c469830705ea))))) (q (q (q (q (w 0xd9c10581450286 0x183c30884cd160e 0x2f416d82fd0986 0x16d41df871e860f) (w 0x24d419c870d048a 0x7a40f7856307be 0xbf408c8b1f11a6 0x6143a686110986)) (q (w 0xb6c05e84cd160e 0xf1c20783b2876f 0xa4414784fd08b2 0x130c1228b37077e) (w 0xf3411043e78f72 0xce446c83df0796 0xe641db82f507ce 0x234c3a68307096e))) (q (q (w 0x50c3e581850232 0x2c1c1b3820b028a 0x130c3078611099a 0xc1e05e82db05fa) (w 0x50c19c8b6504ed 0x143c14343b785ea 0xf1431e88190b66 0x12dc21485cd0e42)) (q (w 0x204440787c9100e 0x14042d38812850f 0x1c0c05489d51012 0x1c84333864f0caa) (w 0x203c3e488070e4a 0x140455443c58656 0xa1c1cc83c50b96 0x91419b8b370522)))) (q (q (q (w 0xd9c17a8265076e 0x1dbc0c287530286 0xa1e19588110306 0x193c32a80a902a9) (w 0x206419887350cce 0x8d419c82bb128a 0x1dbc408828703de 0x201c3e4880f0ea6)) (q (w 0x50c3e583070656 0x2c7c469820b028a 0xc0c10382fd0232 0x53c26784d10986) (w 0x1844307814d02a2 0xb6c1b38183030a 0x169405e84cd160e 0xcac4ad40a991a6))) (q (q (w 0x1694469414d8d32 0x536306814c829f 0x82e16e82530671 0xa1e404832b0f61) (w 0x1d4a183c45314d9 0x2c7c47084030656 0x38c0b243b78232 0x1d4c3b7880b00fe)) (q (w 0x16941b343c58656 0x2e4c2a843678ae6 0x46430386050946 0x23b21e6c8d30416) (w 0xf7e3d987bb124a 0x239c30985d10799 0xce412285b50e1e 0x46458f83670152))))))))) (q (q (q (q (q (q (q (w 0x6141db88d305fa 0xfc65a18afe87cf 0xbf410583e705b2 0xf9e14382db11a6) (w 0xfc646983f105b5 0xf9e46985ab07cd 0xfe63dd832b1025 0xbda202c5310be9)) (q (w 0x53220ac14316c6 0xcac3e0441987ce 0x16a41fc85311032 0xa1c1db84191416) (w 0x6141b383e70b56 0x2a408c8b1f11a6 0x9b62b9826c86cf 0x9b41f3cad70b69))) (q (q (w 0xbf4469818705ae 0x18f41ff80bd0292 0x2c7c05484250dc6 0xcac1b38b070232) (w 0x744553824e8833 0x10761ff89dd0b6a 0x203c20c809b04da 0x2ca4469832b0f92)) (q (w 0x18f405e8303040e 0x2c7c05484250dc6 0x9b61b38b070232 0x2ca446982850839) (w 0x18f405e8303040e 0x2c7c05484250dc6 0x1e941b38b070232 0x234a103c26d0f6e)))) (q (q (q (w 0x9b408c8b1f050a 0x26c0c382d707ce 0x1094371863d040e 0xbf408c8b1f07fe) (w 0x2c1c05480bd0292 0x16ac14340a986ce 0x2a646980a9017b 0x81e3de832b1029)) (q (w 0x2c7c46985730b4a 0x614583426d8232 0xf845968285876e 0xa121b3c119163e) (w 0xa1608c8b1f07fe 0x234a1dbc501040d 0x1c2c40c44198b56 0x1dbc559848908ea))) (q (q (w 0xf74583832b0ea6 0x46458f817b02fe 0x95c122826d0152 0xcd44698251066e) (w 0x107649283f887bb 0xb6c210c30d0e25 0x33c00989548887 0x5640ab87cb019a)) (q (w 0x2a7417c8123028a 0x33c4aa444b85b6 0x115e0ac8157019a 0x11e023804b06cd) (w 0xe09680030cb1 0x11c00180b31489 0xfe43d384570246 0x60c3a687690b52))))) (q (q (q (q (w 0x10940e88b07030a 0x18f446b85b50b62 0x1d0c3a2865d1222 0x5c4d087470e76) (w 0x46458f82db11a6 0x53c103826d0152 0x1e9420c8287050a 0x1ebc22183d30f6e)) (q (w 0x12ec0648a44808f 0x11c26182db05f6 0xf7c4fc814c8167 0x133458384c3029e) (w 0x226422183d3008e 0x1c3c47386150e1a 0x106414382850b62 0x9b40548119163e))) (q (q (w 0x28408844598a36 0x18f431985b5019a 0x1b6436a80790caa 0x3a419d84611242) (w 0x1f0435689f90f66 0x116429885330a6a 0xa141368119163e 0x1edc3d28419050e)) (q (w 0x133c26884c30f56 0x60c3b481850e9a 0xf4c02384cd160e 0x11d437787af0886) (w 0x133458388d309fa 0x1f2c00980470986 0xf4c0598143028a 0x2d5a009c2db0886)))) (q (q (q (w 0x5343e085310582 0x9b40548119163e 0xfe453f80798f56 0x464469860d0b52) (w 0x1e41fc40a18f72 0x13ec45980a08167 0x61420c81190026 0x133458381830ed2)) (q (w 0x4e22183d3008e 0x1b4c1e2874f08c5 0xf8c36486c30cce 0x202c071875300fe) (w 0x202c579832b0ede 0x6140c1828511a6 0xcac2618419050e 0x49431940478026))) (q (q (w 0x7b42b040a1824e 0xd9c125851d073e 0x18f436285b50b62 0x5c33086650dfe) (w 0xa1408c8b1f1652 0xe7c21888188223 0x11c43198475092a 0x4440b280db01ba)) (q (w 0xd84356867f0142 0x46458f835506b2 0x1f240a7820704da 0x1fc0c1876f101e) (w 0x106414381850ea6 0x16a41fc84cf09a2 0x201c22183d3008e 0x37646980130656)))))) (q (q (q (q (q (w 0x14c440c849512b9 0x244438685b10a5e 0x2c7c30680dd07c6 0x2044142826d0232) (w 0xa1c0c2875300fe 0x11c2d483f90832 0x11e46980130656 0x14c4405891d1031)) (q (w 0xccc2d483f906ba 0x16c4126852f0896 0x244431e83e30b6a 0x1d1c39d87430cba) (w 0x1dbc03f80471342 0x234c0c281830ea6 0x9b40548119163e 0xa1c142814f040e))) (q (q (w 0xf4c40787c90832 0x4c19588070886 0x133445384248027 0x110c1e98013160e) (w 0x53c1038419050e 0x4e0548119163e 0x235c023c4250179 0x46458f89a10e8a)) (q (w 0x4c0fc82070152 0x158a06ec8d305b6 0x44639d893514aa 0x2734303828b15fd) (w 0x49e23a84891032 0x24d44a0863d00f5 0x2acc36e86e30496 0x18542e8812709e6)))) (q (q (q (w 0x1dbc17b840d0222 0x5f40bd81370ea6 0x130c26683d3061a 0x2a408c8b1f01ba) (w 0x81c0f781e904da 0x234c16d801303f2 0x177c2f7826a80f7 0x91419c89451032)) (q (w 0x1f2440385b50b62 0x2f206ec811101e 0x234c08c8b1f0806 0x1ec58381850ea6) (w 0x56404f81648223 0x16a428083f8824f 0x24d42b0820711a6 0x46458f89a10e76))) (q (q (w 0x81c0f4826d0152 0xb6c469801303f2 0x53424a89b2829f 0x12ec408860d0866) (w 0x14bc054873b0c2a 0x158c49a870d0b62 0x53c26184bd0732 0x81c0f4807b160e)) (q (w 0x234c16d801303f2 0x46458f811104da 0x1ab42ed863683db 0x38c231845f06f2) (w 0x93412581ed1016 0x1c3439d85b50c2a 0x158c38089350da6 0x12f425d83990852))))) (q (q (q (q (w 0x53c26184d1099e 0x9b40548119163e 0x4c0fc820703d2 0x1f2440387ab11a6) (w 0x1d4c0bf83d3101e 0x2c1c0c1876f030a 0x53e08882db00f6 0x197431e81270b69)) (q (w 0x26843a387430cce 0x1cec06e8614824f 0x1c0449a88a10e1a 0x50c3e583b70ac2) (w 0x46458f84d1099e 0x7dc0f4826d0152 0x5fc1e9820703de 0x60c3b781850ea6))) (q (q (w 0x16a41fc82ef0222 0x7e40a7807b160e 0x37646982db0026 0x18f422b824d0b69) (w 0x1d1c3a180e10cba 0x48c06e89a1024e 0x1d4c3b78111029e 0x5fc0c2818307a6)) (q (w 0x1f24407807b160e 0x46458f87ab100e 0x7e4103826d0152 0x1ee46982db0026) (w 0x4c0fc85a90839 0x1ec19588d305b6 0xf4c09b84bc81bb 0x24d406e856081c3)))) (q (q (q (w 0x81c0f4826d0e76 0x234c16d801303f2 0x12f402a82f681bb 0x7bc186817b026e) (w 0x130c16d88d30026 0xfec58083cc80ab 0x16a41fc8079092a 0x60c3b480e90f66)) (q (w 0x1541e984cd160e 0x2c7c4d086150ba2 0x7bc13680a90232 0xb6c00981f9040e) (w 0x15603d832b11a6 0x15203cc8e10179 0x55a05ec09b01ba 0x268408387470cba))) (q (q (w 0xf4c3b484cd14be 0x6140be8181160e 0x46458f80bd0e9a 0x7e4103826d0152) (w 0xcac46982db0026 0xf0402240bd80f6 0x197446b815b09e2 0x120408387470e8a)) (q (w 0x297c07289a1090e 0x2c1c1e98769099a 0x2c7c0c2817d0302 0x81c13680a90232) (w 0x234c16d801303f2 0xcac3db87a50f5e 0x11605e80b500f6 0x2c7c0c18041160d))))))) (q (q (q (q (q (q (w 0x37603d832b0232 0x3743b480e50005 0x24d446b85630096 0x11402a873b0e8a) (w 0x9b400b80bd016a 0x4c0fc820703d2 0x1e943d788d305b6 0x16d2022c07b0656)) (q (w 0x43c0ad80a50146 0x268a02ac65b0ca6 0x1a4126833d050a 0x1aec001815908ae) (w 0x1e943d780170c66 0x1d0c31e865b0f6e 0x268439d89350ac6 0x7a408c8b1f0152))) (q (q (w 0x4c0fc820704da 0xcac3a688d305b6 0x14741f1400380f6 0x16d42d8809f0742) (w 0xd4c19e8377050a 0x134c26a86f70d76 0xafc25e86350c6e 0x19c03482bd0582)) (q (w 0x55c0ad80550246 0x1e943dc8003019a 0x1b1c32d80450f6e 0xe642b087430c7a) (w 0x268439d89350ac6 0x7a408c8b1f0152 0x4c0fc820704da 0x1ec195874d11a6)))) (q (q (q (w 0xb6c0a48105030e 0x12c03281588007 0x7415189528097 0x16c4347837b0702) (w 0x934053809f0332 0xcc3a1863d11ce 0x1e44d1401d80d2 0x344067801d0067)) (q (w 0x1ebc0ac815700e2 0x194c02287b70f4a 0x12c00187430c7a 0x268439d89350ac6) (w 0x9b40f48119163e 0x234c00981f9040e 0x1d3416d80a90cb6 0x4b200ec07b0656))) (q (q (w 0xafc034c6450cae 0x52c0338055057a 0x1e9408c8b1f002e 0x196c025832b0f6e) (w 0x92c03440558002 0x46458f8017049a 0x33c01987b70f4a 0x400e805502b6)) (q (w 0xcac3a6804b0006 0x18f432d804500f6 0x1cec49a85630e86 0x46458f80a91342) (w 0x7e4103826d03d2 0x646982db0026 0x234c0c28047160d 0x2c1a001c119163e))))) (q (q (q (q (w 0x41e9817f1562 0x46458f80030e9a 0xce2000c07b0656 0x22f424487c107f6) (w 0x5fc1ee874d160e 0x46458f830d02fa 0xb6c469801303de 0x1c2a001c07b0656)) (q (w 0xeca00ec339048a 0xbbc25e83c70b56 0x46458f83fb003a 0x7e40fb826d0152) (w 0xcac469801303de 0x7627e82db00f6 0x11d400e85a90165 0xce03d832b11a6))) (q (q (w 0x19ac395814d0bed 0xdc34781990496 0x44c08a8065019e 0x17b416089cf12a6) (w 0x9b40548119163e 0x1e943d7801303d2 0x11403d832b0f6e 0xbbc38683e6806f)) (q (w 0xa1c5648935050a 0xe641d284290ac6 0x128c3d983d908be 0x7427d8495135e) (w 0xcc01b87c107f6 0x2c1c0c2874d00de 0x130c26684d1099e 0x2c7c32986d70002)))) (q (q (q (w 0x81c0fb81e904da 0x4c0fc81ef0b22 0x183408c88d305b6 0x11403d832b0f72) (w 0x72000c00307a6 0x1ec19587b90a1e 0x1334583814d003b 0x268430a83990986)) (q (w 0x438287450ac6 0x46458f800307a6 0x81c0f4826d0152 0x234c16d801303f2) (w 0x7401b87c08003 0x6141e9874d0066 0x195403d832b02fe 0x158c1dc83990dd2))) (q (q (w 0x130c0f486dd126a 0x268413686150882 0x81c00086df11ce 0x234c16d801303f2) (w 0xe08c8b1f0152 0xc58384cd01c1 0x158c4d083990986 0x1b7436f893511ce)) (q (w 0x2a408c8b1f0002 0x7e410381e904da 0x646982db0026 0xf4c36f84cd0d29) (w 0x60c0bd80dd160e 0x1ec19580010ed2 0x2a400981f9040e 0xb6c4698119163e)))))) (q (q (q (q (q (w 0x92432286708003 0x10342d885b503a2 0x4a41724003802e 0x95c12f825b1696) (w 0xc0c0874c8027 0x239c4d08303060a 0xa7c37186df0c7a 0x15cc3db87a50002)) (q (w 0x4e3dc80128007 0x11ba001c0030081 0xce43d982fd003e 0x1f044ad81d708ee) (w 0x16942d08b5f124e 0xb5c3dc860d000a 0x1eb4138826508ea 0x1ef400082af002e))) (q (q (w 0x1a0a00ec7690b5e 0x2a6c3e08041048a 0x70409487bb16be 0x183400e869d05a6) (w 0xb5c07585af0f72 0x1eb400082710ed2 0x114c51d401d802e 0x1eb430385eb1316)) (q (w 0x1ecc23b87c1002e 0xadc07680f10d3a 0x11d43068271003a 0x1eb416b800101d6) (w 0x168c3d883ff002e 0x1ed43b480030f7a 0x1a740fd8324803b 0x3ac00e82b501da)))) (q (q (q (w 0xc3de82d70002 0x5c3d687b50ed2 0x98c0db82b0803b 0xce4140818101da) (w 0x7e40fa805d0286 0x417e82f505ee 0x7e00b87ad05ae 0x1e943d7843b085d)) (q (w 0xd7c0218a090f6e 0x1ec4230869d06ae 0xad42d180db01da 0x28dc52f857d01d6) (w 0x13bc36e86cf003e 0x1eb400187bd0b5e 0xb5c19187b3002e 0x286200fc0010ed2))) (q (q (w 0x7045af40338762 0x2d7a01bc0ed056e 0x9c43dc860d0b42 0x10600080170f5a) (w 0x1ecc50484290065 0x10415b80db01e2 0x6343e080370d3a 0x7c138827509de)) (q (w 0x16bc00187bd003a 0x5c3d680010c1a 0x1edc3d287af0f72 0xe3b482d70f6a) (w 0xc00ec1190f7d 0x7e5af87c08007 0xce4d089691345 0x1da201bc63d1345))))) (w 0xe001878702f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12215107709),(1,8264852982488654659608),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,70729060353995423284863006),(11,59),(12,1121530463808585905),(14,10604118046),(15,41875550215051060029577188933561679902),(23,4464634536726974890009),(24,56523111936237874365308958),(25,37783101309053563100954672),(26,76170628512829654730784814),(27,15680295474736128458800),(36,6863017558368784359593),(39,9298172425882391789614),(49,139100570378413),(54,594267440696820687383584669840),(57,68915560944106289157628051),(59,138555109974133),(62,927828394320977935),(65,12322888959833724805134),(68,1117015863091470423),(73,1135039059170943022),(78,1103500670391722134),(80,123615100178952994481725446),(87,15385147573955225018460),(91,37783396483988587360682032),(97,5111781306086304613855781934563358),(99,968374537145278614),(101,14429921439),(107,75264635363083714307678358),(108,8486470663288824971407),(111,8523233532751855911081),(115,14462490573459618586630),(117,842274297670213779),(122,1139544862318100657),(125,131953610571888),(129,963870386486960267),(132,309521584107541999746848325692),(133,2535581007247017775380336434397201),(139,314458461093017578392584524678025190014990),(140,1974430),(143,6789226074074862731402),(148,8412557571359201657000),(149,465521978879489530049099808910),(151,837769598330044584),(152,86322065752122),(154,74053569468954404325605518),(157,8265069165717538734161),(163,309520072839559995970852192294),(169,37783396497493886268317721),(170,100067302817846),(175,121508115734677),(184,846777896760860839),(196,10846928735012546469894),(198,58654720914825514701912814031623962653),(199,36574175471427282383609873),(200,91819019944070),(201,94018043199622),(202,98416089710726),(203,1917155),(204,14905419600110310195234),(205,92918531571846),(206,95117554827398),(207,8486335540454650929254),(214,1135039062526509102),(216,1117015867252736089),(218,788223404620783751),(223,1121528810917257389),(225,34714767393886764328940357050597903606720961462301),(226,70729798241776068778418319),(227,134704335896755),(230,73751264109942375350853662),(231,1116991675178483832),(234,833266548257185912),(236,117659959410774),(241,8597218685024632193230),(242,131957033476281),(254,1053944579064430763),(255,1053937981860438154),(256,1053944578930204810),(257,1053943479552794762),(261,136901815558313),(262,9298276004824792498293),(264,129359047465727611898249228),(270,837770698043064486),(271,123709353738286),(283,1135024761962668118),(285,6899884020519520125071),(288,6899911046516270555303),(291,13577348635934796931113),(298,9187577558973266985127),(308,9298280537012527620276),(311,68915413320611904489603206),(313,9298276032309361516649),(315,100067639189650),(316,102266662445202),(318,819742550939803702),(321,846779546229465235),(324,130870499888155476302905364),(330,8486470663288824971398),(339,116009685147786),(355,138554908500148),(361,100616656593031),(363,1515673),(365,12483739806),(368,1116994424628682904),(370,8633918500243850543278),(371,113811667730478),(372,139104060448955),(383,132503769112745),(384,37783396461465089517789209),(387,5111783788315346990716298077077704),(401,968375087236792473),(402,102816283967627),(407,1751932144508583966),(408,34346637830270525305691522727291511717613986398233),(416,1139547060938694829),(417,564557181948496944749679534214),(418,1670892643272114214),(433,8892393620598513410224),(434,136355885244595),(436,34155954870290006558760982),(438,102265252479034),(441,103366442475687),(442,309519165923712745178407501838),(447,34714767393885933500583382057903757640672481845282),(449,299612925378793142669138927638),(450,36573806428446221117038606),(451,1670904189016703036),(459,102816686661805),(462,138550143336572),(465,5111761502371808773451925203140747),(467,299616552525281459020553928752),(470,711635267551420446),(477,9335169526508390088877),(479,326708461183156486510954936972328768348177),(481,1135039055613829232),(488,130307833077937),(491,7564074890814469292171),(495,886435798775245863729542848542),(501,42041582025018313941535863790585856136),(502,972895731106586831),(503,6936818046562150334610),(504,846776797584752798),(505,56826413437437136883409050),(506,968389382498336911),(510,34155069318466083049578510),(514,13872496542763753201720),(516,8855234388183685062800),(519,1026944424327389391),(520,8486326530506415587462),(521,7932942225441410891910),(522,111063292403859),(525,5132046385739845025340468009074840),(527,8265100726655300206736),(528,12550750365),(529,1080987069898670224),(530,1585329197751697487),(534,4612231007312372015129),(562,8634004066435935133834),(575,846779546028163211),(578,12483739801),(584,1026940026482163865),(585,1026944424662982860),(588,67705712620638843091812430),(591,2535581007851665260734022372622370),(592,1121521666105114777),(597,1117015867454570648),(599,819754099772031030),(613,139100503318704),(623,138554908549300),(625,5132066197616804090715886595932348),(634,2535600817008393658009086796701713),(641,9150548918297141125175),(642,1884387),(643,138555110105268),(645,132503702012077),(647,1121521666642092234),(661,1040450275608158358),(667,69520097627382948394500263),(668,842273197621723275),(669,9298086833846011830353),(680,1080992019110232232),(682,1117024664621220008),(684,139104060448956),(711,1135039063399416012),(713,1080994218401956012),(714,1135037413930401964),(715,1135039063399170220),(733,1058448728716075162),(735,1139532215182671902),(736,14942159955973048975366),(739,1860030631871299598),(756,136355885252788),(757,138554908508340),(790,102816686645419),(792,14315123789751604543522),(794,14499591230488700059682),(795,15089887040847405711394),(796,4612231007314788417596),(798,3481969),(799,209470991638620),(803,3350797),(804,100067236249616),(805,3481873),(806,9335174029561080512725),(807,3547409),(808,1121499123834814637),(810,3547417),(814,3547421),(817,255042247670909128711262617617),(819,3547423),(822,126034796609696959604080660),(825,103366643761291),(826,7600761199081552486428),(829,2028384577127457100133599765872650),(834,3547439),(836,837769597994287247),(839,14942313105852063088706),(840,14020088509750529400861),(844,1116992771535577142),(846,711649014735487006),(847,1035908187906162790),(848,1080944184179867760),(849,702641815480746012),(851,1116972981198831736),(852,1053922586415644778),(853,1026919683100868776),(854,15052993570294320398402),(857,1053937981860438171),(858,1035943925054292115),(859,1053958323832209555),(860,1085467577835462710),(862,203421664575586),(866,3481935),(871,3383639),(872,188574029594706),(873,3449175),(882,3023201),(883,1053937981860438159),(885,115462278439071),(888,3449191),(889,3481959),(892,136901815623856),(894,139102516641946),(897,3481963),(901,616559428347343398083389521968),(906,37783212016548399215509552),(909,129758144315562),(910,197370122616882),(915,810743601982406702),(918,86867861291024),(919,139104060407995),(926,3039601),(927,828762948696940713),(949,684627416971264024),(958,31133418919791602235465750),(960,1121522216330772632),(964,3039567),(979,12322888955985366491143),(995,783706608773414958),(999,837749804301860922),(1000,927821796849270862),(1002,963869287847886934),(1004,1008886590141939808),(1006,14094123101),(1008,103366375415984),(1009,1693422187489067096),(1010,279805581965369832402776670225),(1012,1135006073687965820),(1065,9187577552375861838007),(1095,8264925050529462878257),(1096,16443482301),(1100,3383655),(1101,9150621011627119288416),(1102,9150666047626010296409),(1103,6420237140058287759494),(1104,3449209),(1105,3088753),(1106,1697919188905623600),(1108,4464634536726975152184),(1109,36574175471427284195803161),(1110,4464634536726706651192),(1111,13872496542763753201752),(1112,14094540954),(1113,1080981022584717456),(1114,134705946730703),(1115,1026940026280878283),(1116,3023183),(1118,1585329197751664657),(1119,968374535870169230),(1120,968374537145409671),(1121,36574175493949131160223792),(1122,309521583996834513706558095408),(1123,139104596893867),(1124,3121505),(1125,136901480038566),(1126,963850593868234838),(1127,968376735967305887),(1128,3121523),(1129,12215238814),(1131,3514721),(1132,120960373588143),(1133,1134987379708313724),(1134,2028448957264014187371642338213922),(1135,9335151511563211866284),(1136,711630868967972894),(1137,9150593984536427307062),(1139,3416445),(1141,7896057741189812011054),(1144,1135006074023149614),(1145,16980418748),(1146,103366643785867),(1147,102816686686381),(1148,139100771729562),(1149,139100771664026),(1150,102815008735374),(1151,67706745750898610778406958),(1152,716150965162065966),(1153,824241204979908742),(1154,788217356300238987),(1155,842269348257251467),(1156,120959836577951),(1157,132503769120943),(1158,309519165923789313520106438673),(1159,1657454966879428688),(1160,3383631),(1161,2892111),(1162,3579064710502268674062),(1163,124825428261896389619474479),(1167,12483674270),(1169,13208413754460270542886),(1170,1053929181136314398),(1171,1035923583082487942),(1172,932332543839166510),(1173,846779546565255338),(1174,102816619602090),(1175,16711983288),(1176,9150593984535890436142),(1177,8412728725189686804680),(1178,3383659),(1181,9335174030110970224686),(1182,3449203),(1183,8264983605024019120272),(1184,3383667),(1185,1053957775351300234),(1187,1711436585998450748),(1189,299615645461891783585207615510),(1190,1697925786780926012),(1191,8633918497494601515146),(1193,3122240455364105195389349438561857214248787978),(1194,16616688715103144019930474951534026758),(1195,1040433780786192519),(1197,1135043456143368222),(1201,1080994218401956011),(1202,227056936566834),(1203,1630414672786972770),(1206,9298167940976341516444),(1207,5111736728760132059917142681968796),(1208,9298244482926741102748),(1209,115460197793931),(1210,14020088509751603503133),(1213,1139536064144818376),(1214,136355885293748),(1216,136355885252787),(1217,9335169523762295701716),(1219,9298194954321929101383),(1220,139104597278907),(1221,134704537428114),(1223,139104597409979),(1224,102816283967647),(1225,1117027413601517748),(1226,247613398177322352499382304778),(1227,1139547061006074073),(1228,11678212151),(1229,129206710821018),(1230,87421577379898),(1232,14020088508102268911676),(1233,13577366650333239574576),(1235,833266548055834670),(1236,1026942225639637192),(1238,75264635363083714307678375),(1239,1121521666642092236),(1240,100615380688935),(1242,874060931337305936670510252112),(1243,75264635363109006095352008),(1245,1135044010866049236),(1246,136905573728361),(1247,102815948423322),(1248,20771641895409547508742027653908070434),(1249,247605237042488134778759692312),(1250,977398780709625990),(1251,13577312604388663763017),(1252,139104597319868),(1254,136905573990569),(1255,84629271881429188815798289),(1256,1053963273178300620),(1257,103366643826847),(1259,134702725243050),(1260,1040449725517127830),(1261,3579064711052628934726),(1262,13577312604388730871887),(1263,1585333595798208537),(1264,1035925232752582790),(1266,1121530463808585897),(1269,14765605011),(1270,100949106403997718168330257),(1271,309519165923789313520106602544),(1272,309519165923820841466545766479),(1273,132503769120937),(1274,8486475169637500305608),(1275,616567892894588977933727752392),(1276,1121520017039089872),(1277,15101018286),(1278,8486331036855090659496),(1279,130307229155533),(1281,123709622468762),(1282,139100905914526),(1283,13208413754460270772294),(1284,3579082729849721864214),(1285,37783212016548400826384464),(1286,14020088512500718198876),(1287,117661972979891),(1288,9150427333757626589336),(1289,1878135743177392220),(1290,4464634540575601393744),(1291,837768498281513018),(1292,115462278439051),(1295,12349472829),(1296,1612380482799722594),(1297,4169401058206027431950),(1298,1121498023719034926),(1300,111225787599529900205940815),(1301,136905573990583),(1302,1121498574079033510),(1306,209463475404888),(1307,4612208489316382900253),(1308,129207381745803),(1310,76473192009122789901680778),(1311,103366643826845),(1312,1585335794821431325),(1313,1040450275608019079),(1314,842273197286178962),(1315,846779545692643467),(1316,1058449279075721355),(1317,120960642089162),(1319,8634040113378721489070),(1321,129205167038618),(1323,8634067131677480796298),(1324,8634067136076064604364),(1327,4612172460519363936285),(1329,837770147146154130),(1330,1035927977034801206),(1332,1121521666105204940),(1333,1040450275608289415),(1334,623997044287575777868986876104),(1335,9298280528218313654452),(1336,1139547610493149365),(1337,10883876259756947619846),(1339,1139547609687875765),(1340,968389930576674995),(1341,846779546498138282),(1342,9298280537014742220980),(1344,510085402036187522577743298694),(1345,138554908508349),(1346,1121523865061089449),(1347,1121523315305275561),(1348,851283146125410358),(1350,6715398552734161813527),(1352,202866405638224),(1353,15906521293),(1354,1026935627563204762),(1356,8707921672962986819739),(1357,102816686669997),(1358,103366643761299),(1359,134702389682322),(1360,1080992019110232241),(1361,136904768422005),(1363,11252964273515818975266),(1364,100067303014454),(1365,9187564044322335940742),(1366,1139544861915447469),(1367,127005270589486),(1368,1585329197751697425),(1369,4169450602750334599185),(1372,139100771729578),(1374,4169450606599229603919),(1375,972895730300936330),(1376,1080994218402029740),(1377,1589832797848731696),(1378,4169432588351825117201),(1379,1013427578131308749),(1380,1026940026146586778),(1382,101167352037427),(1383,1139547609419415733),(1385,136904768684201),(1386,1139544858761240749),(1389,123157517549664),(1390,4612231007314519752733),(1391,430850286390508313517228523566),(1392,123159194714208),(1394,136904768684215),(1396,8265082710607321956496),(1397,6899906535768877908119),(1398,98416425255046),(1402,1040432681274695830),(1404,69520097640890996886749318),(1405,15369437304),(1406,1139540460714762419),(1407,819754099772031134),(1411,123157517418592),(1412,36574175471427282584936465),(1413,2454461270236994620042337027686434),(1414,116009148244110),(1416,117661301424274),(1417,7896116293487090090123),(1418,13557252189),(1419,1080994218401956017),(1421,828762947891486858),(1423,131953610440816),(1425,1666395640982986802),(1427,13577312602188029493265),(1430,12322934001327489499150),(1431,102261024309272),(1432,139104060137565),(1433,139100771164253),(1435,8412526043962652614802),(1437,623996739030255792595356860441),(1438,103366643826835),(1440,3039585),(1443,36574175493945280184918033),(1445,810742502202261534),(1446,9334894774494990540970),(1447,1139547061005811892),(1448,102816283967635),(1449,4464634540575668240434),(1451,37783396497499936803749944),(1452,41875712484219017550964629815549165598),(1453,309521584107542001946609549368),(1454,103366643761311),(1455,623997044287575777866839130279),(1456,170157800514327138535910292742315400511517),(1458,102816753819818),(1459,9335169497370795024555),(1461,13577348635934797389872),(1462,127558852591782),(1463,139100771664029),(1464,1080977166776803345),(1465,8264857502583775559738),(1466,4169432588352093814832),(1467,139100771778736),(1469,4169450602750334590993),(1470,9335061429120203423888),(1472,136905372663977),(1473,1139547607473193129),(1474,8892357587952868196564),(1475,1139543209426747561),(1476,116010960453811),(1477,7969939304626529157150),(1479,120960373448861),(1483,16617053857904990317674203731435069449),(1484,128106997809320),(1485,9150422813659485626426),(1486,91819892498566),(1487,7261830578286269596016752739024902),(1491,1103483076057931942),(1497,108207494643361729848066078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1864028 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10600b84210f59 0x11612d825f0251 0x1182023c18d09dd 0x1b7424f86cf06b6) (w 0x13bc52f842b0bb6 0x1eec23c8a09146e 0x3fc06185470f66 0xe415b81e701b6)) (q (w 0xc2c09481c9036e 0x1834022833905fa 0x1efc3d287af0f72 0x5c3d680010232) (w 0x61c00187b50f0e 0xe600181050082 0xe415d82d11675 0xc3da80010c1a))) (q (q (w 0xb340db82b28073 0xbd4184830b0012 0x1ee400b87ad0002 0xe634e80390d3a) (w 0x15c417c805f0e35 0x18f44d185b50f7a 0x1d34558840d0dc6 0x5c3d68001008a)) (q (w 0x91408c87bf0f72 0x12c0a282f28097 0x1ed401c80170f5a 0x4140c3404b866a) (w 0x122402340558006 0x1edc3d287af008f 0x29a2032c1190f7e 0x1414080856f0756)))) (q (q (q (w 0x18140ee8547056e 0x56a034c0050c0e 0x1974067864700d6 0x12043a3849f0d5a) (w 0x174451b8617090e 0x1ef403287c100d2 0x15c42b9857d0afe 0x1edc3d287af0f72)) (q (w 0x72402181190f7e 0xc2c1848b4b059a 0xbf400080170f5a 0x168c5d94069820a) (w 0x1ec429782270f76 0x1094572870b150e 0x122444c88d70f82 0x297c39d874508ea))) (q (q (w 0x15404d80690c32 0xc241858b4b059a 0x5c3d6800105fa 0xe408c87bf0f52) (w 0xe600187b50f0e 0xe437c80470f81 0x1e943d780010f0e 0x1efc00187b50f6e)) (q (w 0xe6020804b0232 0x10600b8a9d0f59 0x11e15a80bf05f5 0xc241858b4b059a) (w 0x401c82750082 0x7a01cc0170f5a 0xb3415981b900ca 0xc2418587871696))))) (q (q (q (q (w 0x4643dc860d061a 0x5c3d6800104ea 0x413a8b3c803f 0x1ed400f80170f5a) (w 0x28d4506401f8006 0x2bc36f40418912 0x18fc058404b8f82 0xbf418680551342)) (q (w 0x76c02c80530672 0x23dc5a581ff03ae 0x1eb400082b305ca 0xe408c87bf002e) (w 0x2b9202ac7bd0f6a 0x1d340f08b7b08ea 0x84c00987c10252 0x417583390082))) (q (q (w 0x15cc3dc80170f5a 0x15408c87bf0f7a 0x1ed400180390f52 0x6dc09482b48027) (w 0x168c3d840418052 0x168420687bb0efa 0x1ecc12f84790e9a 0x4a406d80ff0672)) (q (w 0x10415982b705d6 0x4c0fd81f50d3a 0x1ee400b87ad0002 0x1efc0018039003e) (w 0x1ef2009c7b50232 0x12240fa84ef0096 0xb4416687c11696 0x1efc01c80130592)))) (q (q (q (w 0x5c3d680010232 0x268a001c0030f6a 0x286434e40138dca 0x157c07f84670732) (w 0x1eb444c893507be 0xaca00fc557002e 0x1ee45a581290596 0x46429482548073)) (q (w 0x259c499404b8c0a 0x12743d9845f0b8a 0x1ed43678935092a 0x15cc2d98ab30e1a) (w 0x15623a80db0f72 0x15602a85a10f79 0x154402a86230f85 0x1efc2e886070726))) (q (q (w 0xefc3c340558a5e 0x184c30a824502fe 0x2acc38787b511ce 0x16843de85730b66) (w 0x11d429785af0aa2 0x1960f082450726 0x1d32034c4690201 0x4643df804500ca)) (q (w 0x86410d86230f86 0x1eb43dc81e10072 0x1d3201cc607002e 0xe410d804500aa) (w 0xce415982b7048a 0x1eb43dc830b05a2 0x1ed201cc1a1002e 0x10e41bf405589ae)))))) (q (q (q (q (q (w 0x1cec2f985f50b92 0x24d4450893d0e1a 0x249429885610e02 0x15cc3db87a50f5e) (w 0xb245b340658f7a 0x5c3d6830b05a2 0xd94259862480d7 0x11cc1c489a880df)) (q (w 0xc2c4e4407188de 0x5c3d682c91696 0xd4c1b5852c80f3 0x1a7429785310f76) (w 0x22840a284d90bf2 0x1e43da84ef0dc2 0x189403887b308fa 0xb5c3b482bb0f72))) (q (q (w 0x2a743e081190f7e 0x163415582a9032e 0x26fc17a806f169e 0xb245a5830b00d6) (w 0x1e616880170f5a 0x1eec3d48249074d 0x1d3445985a70b56 0xbc3da818509fa)) (q (w 0x17442f4861b12fa 0x2d3c132857100f2 0xaec3de806b05ea 0x4643df82d70ed2) (w 0x2d2c18582d10f82 0x1ae00b87ad0592 0x24943dd85a713a1 0x17dc39489410b96)))) (q (q (q (w 0x1bc23787b308fa 0xbd44be82650556 0x163410b85d1137e 0x1ac261872f0c4a) (w 0xb5c3b482bb0682 0x2d2c18582d10f82 0x1ae00b87ad0592 0x23843da84891159)) (q (w 0x1da415d858f13fe 0x1e608c87bf05ae 0x70c1cc82250ac5 0x4dc2148787096e) (w 0x2504473863d0b9a 0x1ca43958731126a 0x1eb43db87a50f5e 0x4643df8573002e))) (q (q (w 0xcdc028822080f7 0x1f0403c8a6b0d3a 0x5c3d6830b12b6 0x11f43d9847505a2) (w 0x1ea43d8807b0bee 0x2d643dd85a90b4e 0xb5c3b482bb0f7a 0x8143e081190f7e)) (q (w 0x99454e89bf0f86 0x1eb4185895b05ea 0x2c9a028c2d1002e 0x614491874d044e) (w 0x1efc298847306aa 0x238448b40798232 0x1efc29880790f66 0x1ed203cc8990232))))) (q (q (q (q (w 0x5c3d680790062 0x18f42e684290f86 0x17d439487311282 0x1ea43dd87b10a62) (w 0x1442d285a10b46 0x4643df82bb0986 0xaac13289bf0f82 0x1eb4185895b05ea)) (q (w 0x1e2018c2d1002e 0x250431e85cd0852 0x14c42fa87290e62 0x1ea400187bb0f62) (w 0x1442d285a10b46 0x1f0408c87bf0576 0xbd415582650f86 0x5c3d6830b12b6))) (q (q (w 0x1ef2028c03105a2 0x283427f85711532 0x250447385cb0c26 0x11f42fb87290e56) (w 0x1e616b87690576 0x11341c484f70961 0x1e43d9846f08e6 0x256c01880510966)) (q (w 0x26fc17a82650556 0x1f0408c87bf05ae 0x5c3d6830b05a2 0x100c4d140318f86) (w 0x1d0c2d3863d0f62 0x1f044928a0d0f76 0x2702028c7bd0f86 0x268c309840b080e)))) (q (q (q (w 0x24d4386873b048e 0x1d3412480510ac2 0x1e943d78003030a 0x1ea416887c10f6e) (w 0x1efc3e187bd0ae6 0x89c2d940518232 0x1ed203cc5310a46 0x5f40c28787099a)) (q (w 0x23842d387b080f7 0x1c3403c89a30f76 0x158438089350de2 0x1e608c87bf0ae6) (w 0x1c4418188a10661 0x1ec447089a30e2a 0x24944ad87bb0b4e 0x1e1c26784d100f2))) (q (q (w 0x9245a387b502fe 0x15cc028807b0e9a 0x7bc0fa87a90f7a 0x1ac3e1803103d2) (w 0x1efc3e08b4b040a 0x1ebc08c82d10592 0x5c3d687b70f4a 0xb3416b87690576)) (q (w 0x1465b28a7a8063 0x2b042f4406b8666 0x22b203cc8df169e 0x1e203dc489081a) (w 0x7e404fc8df052e 0x167c16b82e100d6 0x5c3d6833311a6 0x1ae01880010f86))))))) (q (q (q (q (q (q (w 0x1ac16e82d907e1 0x2dda018c0310666 0xc400087c3046a 0x1ae46980170f5a) (w 0x275c051c5a511bd 0x2bfc187859f00d6 0x1f0c5bb825300c6 0xc400b87ad0002)) (q (w 0x1134303406b91a6 0x24944b240a58bc2 0x12d4277871b0dba 0x1eb417a826505f2) (w 0x186c053c4c3002e 0x11d41c986050ba2 0x482054c5bf0062 0x1ecc23c876901da))) (q (q (w 0x29c0a2869d08d6 0xe2c1ca85d10c36 0x1eec05486090c0e 0x9c40af84b3153a) (w 0x5c3d682f905ea 0x29e2df803100d6 0x574054c045030d 0x151430484a70df2)) (q (w 0x1ee427585bf014e 0xbe417a806b0062 0x15602a80170f5a 0x4a4053c1e116ed) (w 0x5c3d687b90b1a 0x1942057c06b0062 0xd4c2a681290436 0xc43dc8609015e)))) (q (q (q (w 0x18942f082f500d6 0x5c3d680550c4e 0x129c05486f8815f 0x13ac03582f50f72) (w 0x2652054c0170f5a 0x13bc02683ff098e 0x271c2af856109e6 0x1c8c31e870311ae)) (q (w 0x1ef449285cb0e42 0xed42c485850f7e 0x1ebc3dc80a906a6 0x174417a82650f6e) (w 0x189c2b886250bc2 0x5c3d687bb00aa 0x2a605784750f0e 0x1ed44d783cb0a1d))) (q (q (w 0x189c3dc80af0152 0x8c15b40a980aa 0xe3c3044025804a 0x2dbc05440af8722) (w 0x1d32054c0170f5a 0x1be43df804516f6 0x1ed42d487a90232 0x15143048475135e)) (q (w 0x5c3d687b906a6 0xdc2058c06b0062 0xadc296802b08d2 0x65c2a38a870372) (w 0xd1c2c685850252 0x15c405485a70162 0x15431286270bc2 0x1ac01887b905ea))))) (q (q (q (q (w 0x1eb418780170f5a 0x12940804055802e 0xc3452340a9892a 0x1ed400184cd0f0e) (w 0x17aa058c0170f5a 0x15426f40b384e2 0x1eb4018860513ae 0x46412a40b5802e)) (q (w 0x280c25440bd8382 0x133400140d1886e 0x1e1c068849d0f6a 0x78419c82ed061a) (w 0xe4c08c80391696 0x9c415b80ed01fe 0xc42fd80bd0566 0x34600b87ad00d6))) (q (q (w 0x16a412181191541 0xc401280bd01a2 0x17ec02a87c300d6 0x1c3205ec0b50726) (w 0x15cc20185b1003e 0x2143de89250e9a 0x15440f082430b4a 0x1ac1c9852f0f76)) (q (w 0x151c5a5401f8f7e 0x1ec42cf8039003e 0x17ec02a87c30b56 0xadc05e869d016a) (w 0x1ac01882b304e2 0x2c200fc0170f5a 0xc415b801f0152 0x1a7402a87c300d6)))) (q (q (q (w 0xc4025401f817a 0x7e05a801f0bf6 0x12ea01cc71d0a45 0x17ac17688910892) (w 0x7740f082b30df2 0xc400b87ad0346 0x1ac5728a2b00aa 0x51434e404b803e)) (q (w 0x2e642d089d0816b 0xd3422984490aa2 0x2d2c47b80b30692 0x28ac572804b125a) (w 0x5c3d6801f0232 0x7e02a806b0062 0xc245af81b91695 0x1eb43dc81190616))) (q (q (w 0x12e0358031002e 0x1eb400f8275008d 0x7e0358031002e 0x1eb4035827516a1) (w 0x9d417a4047802e 0xad401480b480ab 0x11c018806b0566 0x2f600b87ad05f6)) (q (w 0xbb400b88fb0f59 0x34600b87ad017a 0xc402780c3056d 0x1eb403582fd003e) (w 0x3441868223002e 0xe9a027c0170f5a 0x167c3df40dd8ae6 0x1c8437985230a62)))))) (q (q (q (q (q (w 0x1eec2d289250b96 0x256c02781af037a 0x99400f87c101a2 0x1ef2027c06b017a) (w 0x2c429881470746 0x6e434e87bb0a0a 0x1f0403581af036e 0x7c4ad87c3008e)) (q (w 0x2e2a058c1190f7e 0xf8a068c35506ba 0x248c11680e191c2 0x17cc214847501a2) (w 0x22644a088a10b9a 0x14c439d87411222 0x1732068c1190f7e 0xe6421483e10f12))) (q (q (w 0x238438d84bb00fa 0x18542618571030a 0x7c3e080d1128e 0x1ec408c87bf0f52) (w 0x1eec2d182b70186 0x256c3e1806b0062 0x1c52061c5a1003e 0x614470874d0492)) (q (w 0x4643df85730f52 0x3443ee800281a3 0x10a43dd85a70f62 0x25042e585cd124a) (w 0x1ef42b986150e76 0x1efc09480b10186 0xc3418587c312b6 0xbb40278a050232)))) (q (q (q (w 0x1eb43dc80bd04ca 0xbf400f806b002e 0x13e29881468007 0x1efc5a581b90f76) (w 0x1eb408c830b0612 0x6bc17e806b002e 0x174c02740b18ba6 0x1ac001892a809f)) (q (w 0x72061c0170f5a 0x34600f87c10a62 0x15cc506843f06fd 0x1e410d8b4e81cb) (w 0x3943e18b77020f 0x18f4394873b115e 0x172c5a987211282 0x1e943d787bd124a))) (q (q (w 0x7c3e080310f6e 0x30c00b87ad0006 0x4643df80bd04ca 0xd5407040e581a2) (w 0x168c23587b100fa 0x2cdc3d483ad0f66 0x5c3d687b9008a 0x11c00f87c100d6)) (q (w 0x10a419c84750f7e 0x250445085cd115e 0xc438687111222 0x30c001801f0f82) (w 0x4643df80bd04ca 0xc419c40c381ca 0x100c3d840e18006 0x1142db874d0b46))))) (q (q (q (q (w 0x39406180e1048a 0x5c3d6806b0f72 0x34408c87bf017a 0x30e31a80e6817b) (w 0x17cc12288e11149 0x169c23e83390f62 0x1ecc29687690a5e 0xadc07f802b01da)) (q (w 0x7c3e080310382 0x1ac05e87bb0006 0x65c02382f9016a 0x168400b87ad0006) (w 0x2f43dd81190f7e 0xef41be88dc816b 0x2b41f183e100ce 0x1c3432789110156))) (q (q (w 0x73447085b30e32 0x168c3dd87b100fa 0x4a43c381c90b42 0x1d341a0857102ba) (w 0x41c31186250f52 0x2ddc1228b37008a 0x1edc3d287af0f72 0x175c2e880470062)) (q (w 0x9c417c87c10baa 0x7c05a895b05ea 0x5c3d6806b0006 0x1a72001c01d0b5e) (w 0xacc15a8029017e 0x5c3d6805d05e2 0x76001806b0062 0x1f0c02580b10f81)))) (q (q (q (w 0xa434e81fb0f7a 0xbdc11e8a05056a 0xc00e80170f5a 0x7e018806b0566) (w 0x141c3e081cd0705 0x1ecc2d187b10096 0x3ac07b81ff0ed2 0x6e43dd801f0016)) (q (w 0x46418487bf1696 0x8f406d8215140a 0xacc15a82f7035e 0x1ac01880170f5a) (w 0x102200fc01d0006 0x46419c8213008a 0x1f92023c2eb047a 0x3fc3b487b308fa))) (q (q (w 0x1a743dd87b105a6 0x36c0fd85a10b46 0x98c3df8047056e 0x2cdc3d481190426) (w 0x1143a6827504e2 0xc17580310672 0x5c3d687b9003e 0x23841ba404b80d6)) (q (w 0x14b43d8807d06aa 0x256c03287bb0b4e 0x1efc02381e90f86 0x98c0f087a9048a) (w 0x84c13a8271166e 0xce43dc80450232 0x1ef400182eb0062 0x7c3e0804b032e)))))))) (q (q (q (q (q (q (q (w 0x1e400b87ad00d6 0x1ac13887c10096 0xc419c82130232 0x5c3d6801f05d6) (w 0x139c0b0404b8006 0x40424a8a69030e 0x17608d800500a6 0x1ecc3dd87e50f61)) (q (w 0x7fc07f85a10b46 0x137c06a805d0d3a 0x181423a844f0236 0x1d340f0804b0c12) (w 0x2cdc02282630f52 0x46419c87bf0426 0x9d41758271003a 0x7c02382b701b6))) (q (q (w 0x1ee400b87ad0006 0xad2001c03100d6 0x6e4094401d81ee 0xce200fc2b5056e) (w 0x152c134403185d6 0x181426f8608808f 0x172a025c2dd0a8e 0xc4417b405d870e)) (q (w 0x34007876a80cb 0x19e3bd80090ef6 0x3c00680090d51 0x7bc54e407d90e2) (w 0x3c00481928163 0x3400487d0816b 0x1fb205ec843001e 0xacc35c40d1802e)))) (q (q (q (w 0x3400481910652 0x24ec2f186ab001e 0x9742de8afb0c0a 0x3862f689f30672) (w 0xc3c072c017142d 0x39e0708319063a 0x17842e188b713d5 0x1814304861f0c3a)) (q (w 0x984070854b034a 0x262c4bd40eb81ce 0x2bc57486090936 0x694302861d0b86) (w 0x9842a5818701d6 0x1674070831f01ce 0x43e0d28a9481d7 0x44600b83291009))) (q (q (w 0x43c0b38169026a 0x167c0578ae901a2 0x1674302861d0b86 0x984070830f01d6) (w 0xd4a075c0e70a96 0x17842e180af082e 0x9840d280e10c3a 0x39a087c0e70a96)) (q (w 0x3ae075810f13ca 0x1814304861d06c5 0x39c130854b01d6 0x39e19980e181c2) (w 0x17f42a4860109c5 0x13e42e140eb8a2a 0x39c0758627066e 0x186c5c240e781c2))))) (q (q (q (q (w 0x16244d786030bc2 0x138a075c0e70a2e 0x3ac2fe85490666 0x39c28b8589135e) (w 0x167c39340e781c2 0xb7416c858b01d7 0x162c257832901c2 0x38416e82d105b2)) (q (w 0xb4419484ae821f 0x3ac07082d905ba 0x3ae07082dd05b2 0x3441f88a2507e5) (w 0xb7416882d90b3e 0x49e075831d01c2 0x6a407382df0835 0xc7431185fd0b86))) (q (q (w 0x3ac12e810f01c2 0x11941f740e789c2 0x2d740a081f305ee 0xb442cc859d01ce) (w 0x39e075831d01c2 0x49c07082d10221 0x3ac18e862701ce 0x243ec40e1821e)) (q (w 0x2082073c00d001e 0x3ae3b887ad01c6 0x1a7a073c86101cd 0x21b4006800f0012) (w 0x49e2a38ad2821f 0x180a096c32d0005 0x185209ac5190a2a 0x7e45b741478ba6)))) (q (q (q (w 0x51e2b981468293 0xaca0a5c4290b91 0x2d042e5414d8252 0x26842668794829f) (w 0x181a0abc2fd061a 0xd345634159894a 0x57e00b882082b7 0x22aa0e1c59f10b1)) (q (w 0x92401941cd87fe 0x9541488b5e8067 0x15441c9860683a3 0x8720edca710bc6) (w 0xa4c15941ed8366 0x11244e84207851a 0x17842b38a4a842b 0xd4c2a686088443))) (q (q (w 0x1d5c1ff8762844b 0xcac40d422796e2 0x2222000c00100d6 0x13c4277840d08ee) (w 0x13340c68ab080d7 0x8b64488606831b 0x181422683930951 0x3405a423d8c0e)) (q (w 0x91e28b8622816b 0x109212dc1910565 0x27f2135c3ff1586 0x4a4032426d8252) (w 0xa443554281801a 0x96e0ca825a850b 0x1f8a143c9ed10fd 0x2122149c84b08ee)))))) (q (q (q (q (q (w 0x1a8a151c8470ae6 0xaf60068009001e 0x34004800f0d41 0x8963268224857f) (w 0x784169c2130169 0x1e413086aa85af 0xeea188c30f11e6 0x27b43aa431f863a)) (q (w 0x101441743319052 0x237a19dc829105a 0x98a19ec1a70632 0x234a1a9c1a3034e) (w 0x4640d6435782ea 0xd6e040875886b3 0x9a21afc3b10335 0x97419c436183c2))) (q (q (w 0xafe43982be86c7 0xd9e3ba84891095 0x2ae21b5c489105d 0x23cc0948371816a) (w 0x1e14244888c86eb 0xdae1b5877086ef 0x21321bcc4cd0f41 0x22321bdc793099a)) (q (w 0x68c1b0437986f2 0x7c0e84361859a 0xd9c1ff889c86fb 0xd9e27584ef09e2) (w 0x1d5c4248b091089 0x216a1bfc7751096 0x1862143c765050e 0x185a151c84d0546)))) (q (q (q (w 0xe0642e885b046e 0xc7a1c1cafb0d55 0x1144fe431f834e 0xbdc37e8a0e870f) (w 0xe2e09b84e1171e 0xadc239802d0529 0xe56234852c871f 0x20ba1cfc34d0961)) (q (w 0xb457c43a1802e 0x11c41d1c6b514c6 0x37a1d2c47508de 0x6fc13640df8346) (w 0x2afa1d5c2d1125e 0xd44002802d0962 0x4a43ea89270696 0x27f428582b704e2))) (q (q (w 0x9c4172434b8756 0xb94294826885cb 0x14b21d6c5a105a2 0x240c1b78a4303ca) (w 0xbe413a82a903e6 0xe4c53741e585ee 0x9c413485510692 0xede16889fd06df)) (q (w 0x4a410688af10d9 0xee613882bf039e 0xef616681a3008d 0x10421b1c31d06c5) (w 0x9ba1dfc6ab0012 0x2e1a137c00d0012 0x2b5446f43c1859a 0xf1e18e8aac878b))))) (q (q (q (q (w 0x20a44168b090ea9 0x75c19c43cd905e 0x8521e9c2b313fa 0x189431385e90b1a) (w 0x161c4c983c6842b 0x1c13c43c7863a 0x8740ee892713fa 0xf7657286070bc6)) (q (w 0x2764be809d0bd1 0xf7e04e80710c49 0x4a21c3c25f070d 0x2ddc15a82b703ae) (w 0xefa1f3c30f11e6 0xef41d543f9859a 0xac23489c487f7 0x101e10d8262880b))) (q (q (w 0x1be2204c54315c9 0x872205c3530532 0x249a208c92f16be 0x14dc10e402d805a) (w 0xf0c591441793fa 0x92456244199106 0x10760c087648837 0x1a8c35484cd1419)) (q (w 0xaf2210c8db0d42 0x11dc51b42bd8f32 0x1e6c42a85d30857 0x25b4260442f9102) (w 0x142c1364431897a 0xf9a136c30f11e6 0x10ee1678ae50236 0x19d221fc3af04b5)))) (q (q (q (w 0x62220c53b099a 0x105c14683390522 0x88c0b9896f12e2 0x53c4ef4019825a) (w 0x20bc28084cd0ba6 0x20c441588290f1e 0x99400c80170ee2 0x4b4111817312de)) (q (w 0x1e7a00cc59b0b32 0x207a0a7c74b081a 0x2082146c8210662 0x4b2198c77108f2) (w 0x102c302444382e6 0xdac0c6444984d2 0x207441287cd105e 0x16dc2978449002e))) (q (q (w 0x92455886e30c7a 0x1e3c41684cd081a 0x88c00b88310eaa 0x1d9c20d888a86d7) (w 0x64221836a8837 0x222c139841a8033 0x96c0e08b1a86d7 0x4b40bb80188837)) (q (w 0x1dc200cc12d02ea 0x1c04c43cd879a 0x112e00b87ce8887 0x20c4417842d0f1d) (w 0x5cc216c0170ee2 0xb4416782bb025a 0x166c1fd44578032 0xf8422f835a87f7))))))) (q (q (q (q (q (q (w 0xe6436e89110d9e 0x110425e842909e6 0xd6e26187dd06f6 0xa4c143835d085d) (w 0xabc01e81e70a5e 0xd4417e83350252 0x13a45ae82fb0692 0x130425d88b100c2)) (q (w 0x282423089870852 0x1b74367891101f2 0xd6c27786e11142 0x5cc06d816708ae) (w 0x4b40ba84eb0362 0xe041308a1e807b 0x1b7c473803d0faa 0xb9412d835b09de))) (q (q (w 0x166c0b9859d0b32 0x142c0ba83fb0362 0x59c07980f901b6 0x88c275812d08ae) (w 0x31e07e80c6807b 0xc7a0f3c017065d 0x69c1e3429381c2 0xa0e0608282863f)) (q (w 0xef2025c1a30095 0x4b401a432f81c2 0xd460d383ba806b 0x234a0c5c18b0cf5) (w 0xb44134438187e6 0xe2e18a838a8777 0x2d7a1dec0171339 0x24bc0e843c7925e)))) (q (q (q (w 0x906164824083a3 0xf609681770079 0x1a8c3538add11b5 0xccc15582f687e7) (w 0x4b422b8167007a 0xa1e143884a807b 0x13ba217c40107c1 0x2c4a220c4f30882)) (q (w 0x940ca445980b6 0x1b9c17d827508b2 0x88c0a0816d0b32 0x115c285803d025a) (w 0x107e1a4841e88bf 0x170c20f84371285 0x228414385f90a5e 0x85c36e86e11222))) (q (q (w 0x16642ce86e70882 0xbdc17c827500b2 0x5dc0b9859b02da 0x88c22b83fb0362) (w 0xf4096817509d6 0x117c19983370576 0xf609684570282 0x13a41ea83cf0b85)) (q (w 0xa1e02d8433097a 0x7741de84130336 0xd2c1c781b704c2 0x31c0658275056e) (w 0x5d40b9859b0b3a 0x13ac096845b01fa 0xf622b803d0446 0x66e54d8213137d))))) (q (q (q (q (w 0x53602583ad0299 0xd7c1decb1304b5 0xef621f83bc86bf 0x3e4079835f0b5a) (w 0x5341db81dd056e 0x5dc3c084490336 0x4b422b803d02ea 0x25d220fc22309d6)) (q (w 0x1fa410682bd0ae6 0x1d8222fc07d057e 0x8a43b3876313de 0xbf415183e10102) (w 0x2c4c1cc806105f2 0xf4113835b04b6 0x239c36e891108ae 0x107c0d884410dbe))) (q (q (w 0x5cc0bb84eb02ea 0x4b407980f901b6 0x7c2d085a70453 0x1b7c473845f034a) (w 0x169c0cd82e50882 0xf40bb81730b42 0x107c0d8822308ae 0xd6e275812d02ea)) (q (w 0x5dc19c835f04c5 0x119607980f914a6 0x7ec17d835f0771 0x3cc23282fd07e6) (w 0xf4529822301f2 0x6c422086e11142 0x168c0b984eb02ea 0xd6c096817708ae)))) (q (q (q (w 0x941af43f3883e 0xad40b682750772 0x110437088a107e6 0x6c40bb81730b46) (w 0x13ac0968175083e 0x115c529803d06b6 0x3e4079819286b7 0x222420c887c86bf)) (q (w 0xd6c1de822887e7 0x4b407980f908ae 0x9d404681948453 0xef615a80250b5a) (w 0x10dc223834d14ad 0x65404884199286 0x80e22c820305f6 0x1c00581c50131))) (q (q (w 0xd6c114816d0406 0x4b4111845702ee 0x26609684570282 0x14b421b83490aa9) (w 0x24401385ad1286 0x5b43738059033a 0xbe413a82a90556 0xb4419982cd05ee)) (q (w 0x4b422b803d032e 0x115c0a080990446 0x6343ae4027825a 0xaf428487db106e) (w 0x294c09481cf057e 0x16841b5814105ee 0xb340bb8173004e 0x5d40d883330592)))))) (q (q (q (q (q (w 0x115c01e809905a2 0x106a013c4eb025a 0x6e41de4099801a 0xadc0b989bf08be) (w 0x16413886df11ce 0xad413a80250322 0x63645f80fd056e 0x16c0c68b1506cd)) (q (w 0x22fc0128191011a 0xad413a82b702ea 0xf5425e408d81fa 0x234529871b0b2e) (w 0x940c8805900b6 0xad413a8141117e 0xf1a046c0fd056e 0xadc138808d075a))) (q (q (w 0x16b2046c0fd056a 0x9d40f289030122 0xbe417b86e700b2 0x232048c8bf01fa) (w 0x115c09682230196 0x1a82013c027007a 0x1dac00886a7168e 0xc442b48b4e807b)) (q (w 0x23ec17b821304e2 0x4b40a08027061e 0x2c6a046c02716ee 0x784302898b12e6) (w 0x66c05a827503ae 0xc3c47988fb05ee 0xd4c0c6c14116ee 0x88c5bb808d01c2)))) (q (q (q (w 0x2360968177004e 0x2d740e2c2170169 0xb241688b4f03cb 0x23cc096808d059a) (w 0xdc2046c027061e 0xd4c08342038d56 0x188c14889fc8453 0x98407285b90446)) (q (w 0x88c11483630b36 0x9c19c812d02ee 0x2acc3aa42fb811a 0x1664036435b905a) (w 0x88c19c82fb063e 0x4b40bb808d004e 0xbee2988ac480db 0x20a441787550492))) (q (q (w 0x3921b1c017105a 0xa321b5c36301be 0x207a1b8c9110b3a 0x1b7427984010b3a) (w 0x5c2cd875506e2 0x1b418c831d06d6 0x5dc27581750362 0x1b6013808d025a)) (q (w 0xdae2cc85a106c5 0x15d429e853f1615 0x2dec562807b040a 0x1d543b88a170492) (w 0x20743e68825105e 0xdc600b882b105a 0xccc1b8835101c9 0x1b415d82cd0592))))) (q (q (q (q (w 0x5dc046802706d6 0x13ac09681750362 0x12ec35a843e80db 0x187c2d68b9d097a) (w 0x9540eb81b70df2 0xb440d180df043a 0x1cc04c437181c2 0xf842ae822e80e7)) (q (w 0x24442d3881f0102 0x103437486dd0d0a 0x20b43aa835b117a 0x3840bb80171056) (w 0xce4122821d035e 0xdc420b8073063a 0x4b44978223011a 0x1ce013806d05a2))) (q (q (w 0x5d403980170661 0x1f82039c12d011a 0xa3204cc31906a6 0x13cc36e8911002e) (w 0x168c1ee822708ea 0x5dc04c80730b42 0xb44046812d0446 0x1b6013806d01c2)) (q (w 0x1c2039c21303fd 0xce41ea80910966 0x8a45a781970c4a 0x23cc04c80fd013a) (w 0xd8a038c177061e 0x9c036807102ee 0x2a02046c223025a 0x2c06280c913b2)))) (q (q (q (w 0x255c063809184f2 0x5dc04c80fd011a 0x4b4013806d00e2 0x14ac15c408d8446) (w 0x11bc1d189570122 0x3f4046847508e2 0x1b403881770132 0x1c6111812d004e)) (q (w 0xd04046c3f907cd 0xdac048c30f11e6 0x4b407e81770132 0x1b403885a10446) (w 0x168404883a5004e 0x3f40bb809900e2 0x88c013806d025a 0xc3c479808c80e3))) (q (q (w 0xc3c172859b06a2 0x2e241c7408d8b32 0x91c1df4091856a 0x27404882cd0666) (w 0xad42dc8afc8123 0x24416483190fc2 0x1c4046859d0526 0x9c036812d01fa)) (q (w 0x1c6038859b0446 0x3f41f381410335 0x22fc1fa8a80811b 0x1c00580c50192) (w 0xb4415a808d04f2 0x5dc070809901fa 0x1b4013822300e2 0x2b844204027825a))))))))) (q (q (q (q (q (q (q (q (w 0x18f45b58b270ae6 0x226c43185f30e62 0x544506406d90d2 0x1c3c32788e70156) (w 0x2042da87150e32 0x223c3ad88410276 0x169c2b985d30446 0x1b42d0886500e3)) (q (w 0x88c447875b0f2e 0x5dc434886b0ba6 0x5cc0ba884f0112 0x9c4338179004e) (w 0xe64589406d82f2 0x118436a86c507ca 0x1674420808106ba 0x3e407987d9109e))) (q (q (w 0x5dc3ad80db02ce 0x1b4422e409182f2 0x250c0058458813b 0x5040b6809d0852) (w 0x213c2ce884106ba 0x166404888650a02 0x246013817910c6 0x24404ec0171045)) (q (w 0x9c0bc886b0ba6 0x5d404488690b36 0x1b40138179109e 0xf9c0b382f880db) (w 0x2ddc114821b0ad2 0x5dc04c830f169e 0x24416681e48123 0x264430830f169e)))) (q (q (q (w 0x88c04e817902ee 0x2dda0a8c02702f2 0xf0407341e5859a 0x274187835105ca) (w 0x1b411181510b32 0x20a036c02702f2 0x54604085b71172 0x792036c06d0259)) (q (w 0xbdc0e282170622 0xc3c5a788f311f6 0x12dc1f489d083cb 0x25f44c589ff09fa) (w 0x2d3c26b81431392 0x8a617281e5061e 0x22ca123c38b030d 0x25f42f484fd116a))) (q (q (w 0x148a13cc4d71392 0x8ae28085610456 0x53458d813d0335 0x218c168892f0a52) (w 0x1c3444c89350456 0x15cc447852f0b66 0xb441fd88670892 0x9c432822310d6)) (q (w 0x9c0368177013a 0x14bc0a8414d825a 0x210409d8863111e 0x168c2d088670892) (w 0x1d6c16882230b32 0xcb43da4151804e 0x5340a88177051b 0x536013884f00da))))) (q (q (q (q (w 0x4b404e82d10319 0x1b40a680e10132 0x4b2036c0270446 0x4b2036c06d02ee) (w 0x1b6036814d82f2 0x135c0ad8b170e5d 0x226449a822a82a3 0x56e2b98b6b0e1a)) (q (w 0x2daa0c6cb9b1041 0x16c25c422b8c7a 0xc5c18d81ce8573 0xc2c18481ce8623) (w 0x3c0c888ca8683 0xd841c18009001a 0xb4449785ed0612 0x100c04141918432))) (q (q (w 0x34007844a8107 0x14b43fd40098012 0x99408083a70056 0xadc0c1827502f2) (w 0x1ff42e985730566 0x1ffc06881ad1002 0x94c47881d703c2 0x65c16681a3048a)) (q (w 0x60422c80968057 0x90c012816b0202 0x9d417582ed0b56 0x6cc10e82b3056e) (w 0xac19c81a3035a 0x17210ec2cd00da 0x14040d7805d959a 0xd8e02785d30ae6)))) (q (q (q (w 0x20043fe88030ff6 0x94080436b8ffe 0xadc17580c10486 0xc841b581b30566) (w 0x8740c1817f02f2 0xce417e81a10346 0x876166806d0056 0x40421b80051285)) (q (w 0x6b4049821f0306 0x169c17680c10b52 0x6e406f82b3056e 0x1b40158339043a) (w 0x228c457402b859a 0x2534457421d96d6 0xe8e2d281ac86e3 0xd7403f84030b8d))) (q (q (w 0x168c2f987f10e52 0x1ea42e9853108fa 0x1fcc3a887fb0eda 0x16943ff88011006) (w 0xe8c0c18179030a 0xac2d0802b00da 0xe8e13a81948057 0x22c0b4808f05e6)) (q (w 0x4a1d2c1ef0256 0x22143b2806b081a 0x21a442d888d1112 0x21cc06e886c8027) (w 0x994094807710f2 0x15cc2e9821c80d7 0x219c432886300ef 0x15cc41640dd90d6)))))) (q (q (q (q (q (w 0xd6e1ad882b1062 0x83415f807b00cd 0x8cc1af88fc875b 0x5c1ad8b5d03ee) (w 0x8ce12280dd030e 0x1ae094806b10e1 0x5c1ad813705ee 0x9140d880dd0466)) (q (w 0x108206ec25704a2 0xac40fb814301da 0xee4120892d05ee 0x1b8447388a108be) (w 0x5ec19c82510dbe 0x222c45e87668467 0x13bc279814f099a 0x95c122835b0466))) (q (q (w 0x282a0a7c17b0672 0x15cc29884cd081a 0x215c42a87950eb2 0x11dc11b885d10b2) (w 0x5ec19c8257029e 0x23fc07682b0829f 0xbdc17a82410286 0x218407388230252)) (q (w 0x6b419c8251029e 0xce401580dd002e 0x22206ec06d035a 0x15cc1bc8ab302f6) (w 0x222444287650026 0x374434885b111a 0x6b419c824504ae 0x1d7405a401380da)))) (q (q (q (w 0xe945ae80dd875a 0x53e15d8187085a 0x4dc17c81ef01b9 0x53c06ec017079a) (w 0x54c15e414f8576 0x8ce10687e900ce 0x4ac04280870339 0x10b411981ef0162)) (q (w 0x5f416782c90576 0xb3c19b82c9029e 0x9940f782f4829f 0x140400b8b531046) (w 0x219443185d31136 0x53c073886b10ce 0x61a0a7c2c90576 0x51409b819d010e))) (q (q (w 0x2c45ae812b05f2 0x73c1d0808783de 0xb2419b82cf029e 0x1b40d6802b0026) (w 0x4e03681ad0b52 0x20a43aa82fb1045 0x208a058c017105a 0x2c409bc82108ee)) (q (w 0x1694009414f802e 0x8aa009c06d035a 0x22bc19c8731048a 0x174c01a857308fa) (w 0x200c3f987fb0eda 0x6763ff88010ffa 0x1ac11bc23505e9 0xd419c8397048a))))) (q (q (q (q (w 0x5e4015806d033a 0x8da1adc0130306 0x21d419c83970252 0x1b40ce835b006a) (w 0x4c0bc81830056 0x20a423e8076833b 0x1dc44108831105a 0x207a03bc0171056)) (q (w 0x2e6c4a582378b56 0x2084416882901d6 0x91419c82bb002e 0x67406883a100ee) (w 0x4c0bc818300da 0x168c33187f080ef 0x98c0718a530246 0x1fcc3a887fb0eda))) (q (q (w 0x16943f9876d08fa 0x200401a80030672 0x168c40f419d8b4a 0x1ca4367846106ba) (w 0x3ac23e85d3115e 0x2084418882d1052 0x3421adc82f0ee2 0x674036835f8b4a)) (q (w 0x60c015806d00ee 0x1de009818502f2 0x26fc3f881230215 0x1d4413182130b4e) (w 0x38c12287fd1006 0x1ea43ff80350672 0x16a43f9876d01a2 0x5e40c280770b42)))) (q (q (q (w 0xac03680130306 0x1de2b98a5e8027 0x1f54106842b0fd1 0xc2418580e7057a) (w 0x1da085c2fd061a 0x20b4411878f08ee 0x5c41588211062 0xc5c18d80e480ef)) (q (w 0x1de17e810b00ee 0x297c558841d0111 0x1e8430c874511ae 0xc44446886906f2) (w 0x223444488850ae6 0x169417e807710b6 0x4c015806d035a 0x2284457810e80ef))) (q (q (w 0x15cc23e86150e82 0x8343f482bf00ce 0xc24185807d0faa 0x174c1b8408985fa) (w 0x20b441485731736 0x5c41588211062 0xe82044c2fd0112 0x1c9a044c0890682)) (q (w 0x396184830b0b4a 0x224072801706b5 0xc2418587268113 0x2242d480e581a2) (w 0x4c03b818302f2 0x54a009c06d0056 0x1fd42e98631058a 0xc0c18287f70f8a))))))) (q (q (q (q (q (q (w 0x174c51b81e70057 0x200c3fa876d0f16 0x1de14f81630b3e 0xb3c0ba890b06b1) (w 0x167c03b88008113 0xd6203bc08902e6 0x6c403b810b8b3e 0x1de03680130112)) (q (w 0x1fd2044c59f01a1 0x167c400880315be 0xbf4009806d0362 0x42a03bc077061a) (w 0x4c036807702ea 0x1de009806d0112 0x1dc085c1790231 0x8cc07340138026))) (q (q (w 0x219444d815a80ef 0x219c431886910d6 0xaca091c027029a 0x1c3413288991442) (w 0x14042b985b3074e 0x1ff40a9c5310ba6 0x1ffc40088030ff6 0x56e12283370246)) (q (w 0x5dc0bc888f10cd 0x21ac0a38864833b 0x67409642c590ce 0x4b2091c0270246) (w 0x287c1b543038196 0xc5e06580348623 0x56c09181ad0622 0x1cf42e641238026)))) (q (q (q (w 0x226c1328429164e 0x210415a838f0ba6 0x1d6c433886910d6 0x5dc0bc80fd033a) (w 0x4c09185a3025a 0x32c009415b804e 0x56e0ad812d033b 0x2b42fa810d0be5)) (q (w 0x1c64388864f1142 0x422056c403164e 0x4262e984cf0906 0x127c34784d11415) (w 0x36c0b2410d8332 0x9943d382b50142 0x1ab433382891222 0x17d42be87350e52))) (q (q (w 0x43416180cf16ae 0x93419c82fd0212 0xe1405682450496 0x1e2c3a8840300fe) (w 0x1f143fb817f030a 0x1ea42e985310fde 0x200c3ff81ad0126 0x24c0ce80348127)) (q (w 0x20043b687fb0fe2 0x48c2d1815b035a 0x6ec04584128127 0x32c13a82b7023e) (w 0x24c00980fd018e 0xbd403581ce8143 0x94c1228235125a 0xc02063c397066a))))) (q (q (q (q (w 0x1dac350811f8ae6 0x21435186a911b6 0xbac0d98243036a 0x56e17e827500d6) (w 0x666033811f0579 0x6cc03e87e9057e 0x56e17e815b0566 0xb142b9822b0e85)) (q (w 0x219c431886b10ca 0x1daa0adc2fd02b6 0x21435186a9023e 0x47e0d981b50486) (w 0x47a0ccc19900f9 0x6cc159827505d6 0x2a9a08fc2fd0332 0x82450a824f0bae))) (q (q (w 0x1fa455e83ff0392 0x21dc1bb8273109a 0xc24111811f0fce 0x28da08fc09b061a) (w 0x222c1e1879f113a 0x47e18682fd023e 0x14042b981b300b9 0x21ac43280e70ba6)) (q (w 0x56c08f886710c6 0x176186830905fa 0xde44d088c906cd 0x21a44468889110a) (w 0xbf4186818700ba 0x2842d580c70672 0x24a02ec093072e 0x100c3af40c7818e)))) (q (q (q (w 0x18f42da8b6b108a 0x47e2b981470e86 0x1d842e985310159 0x47c43d877f108e) (w 0xbac0d9824300ea 0x32035c2fd00d6 0x1f412d804f10da 0x7415981af0366)) (q (w 0x10a450c400d9182 0x1cec4a085d30b9a 0x19b4395401d828e 0x43416180cf0bea) (w 0x424201824b049a 0x1d842e98531070a 0x21ec3bf88470f3a 0x743ef883910de))) (q (q (w 0x3fc03a809700b6 0x21b200ec2b70486 0x6cc03e8129009e 0xbac035801d035e) (w 0xbf42d5800d04ca 0x1e9c0928954801b 0x193c48881650156 0x1c6438685d70cce)) (q (w 0x1fc20185b7015a 0x170433c8b9e803b 0x1bcc0b287a7024a 0x1c9439086670d8a) (w 0x16c50c84290b9e 0x90c021840300fe 0x36c07f8aed109a 0xadc2d5826505d6)))))) (q (q (q (q (q (w 0x14040e481b30566 0x9cc3d187670fd2 0x1f9c41e88871102 0xc111829f001a) (w 0x1cec58a8616801b 0x90c350894100b6 0xbb417580ff07e6 0xacc15b826504ea)) (q (w 0x222c1e182bf0366 0x2682006c2fd001a 0x10a426185cf11a2 0x90c02d8a19097a) (w 0xbb417580ff15da 0x6cc15982b704ca 0x21fc1a088850a02 0xc24006888d1112))) (q (q (w 0x5fc063833905fa 0x284009805d030a 0x2312006c093072e 0xafc03380e70912) (w 0x67c0ea88f100fa 0xaec111824504a2 0x37202ec2cd0592 0x21c073823302fa)) (q (w 0x17416682c90576 0xc3403b4067806a 0xb2415d80670616 0x73a033c035059a) (w 0x1740338341010e 0x3416482cd006a 0x24c2d280a10126 0x14c42808038801b)))) (q (q (q (w 0xafc106812910da 0xe5c0d981cf00fa 0x6bc13882650246 0xb3c19180f1056e) (w 0x6b201ac013001a 0x5d40c18039825a 0x3600680350b4a 0x20b441581531051)) (q (w 0x3412280171062 0x20a201ac00d0742 0x5c416882b06c6 0x5c418405d85fa) (w 0x19c02e83a080cf 0xd601a800d0672 0x4c02ec0cb123d 0x62a033c035001a))) (q (q (w 0x2dac026c1cb009a 0x18f4291855f0ac2 0x1cc413f8899126a 0x81419d8b530e52) (w 0x14c42b9850116b6 0x20ac4148a170ba6 0x5c418882d104a 0xaec00680670446)) (q (w 0xe8401a82cd0592 0x9c1b64035801a 0x19e00b80d1123e 0x247a00cc01906bd) (w 0x6441181790b4a 0x6600b800d006a 0xd400985a500b9 0x20b2006c019001a))))) (q (q (q (q (w 0x68c0f64019802e 0x21940388796806b 0x9c096817902ee 0x2d8202ec00d0b42) (w 0x1c5426784d1060a 0x174c2b983fd016e 0xbf408b406b8806 0x6e403582450672)) (q (w 0x100c2e985730392 0x2b429f806a80e3 0x1c40728339048a 0x1db43d4875100fe) (w 0x60c0bc81850ba6 0x1fdc3e287ef0fe2 0x1743fe81ad0f16 0x342d081970b4e))) (q (q (w 0x9c0a6886a80bb 0x6b202ec05d1006 0x4c02e8303062e 0x9c0a6886680bb) (w 0x342d4805d0ffe 0xb3406f405d80ce 0x342d4805c80d7 0x5fc0b9803880bb)) (q (w 0x16a4006405d80ba 0x534400405d80ba 0x174400802710d2 0x1674006c00d0b52) (w 0x104c5b9828680bb 0x9840ee86b7032a 0xd2c1c782b50082 0x3f4171850b056e)))) (q (q (q (w 0xc0c2cc886108b6 0x4c006802700ba 0xac51b401382ea 0x1db40f385d30912) (w 0x5d4009878b0fea 0x9c4354013853e 0x58c009402b9006 0x42c00681190056)) (q (w 0x5cc08c4013801a 0x4e00680130057 0x34401381790139 0x4e009800d0232) (w 0x9c434810b0019 0x342cd80131002 0xd2006c00d0b3e 0x1342b04013859a))) (q (q (w 0x226449a85230abe 0x17e446185d70e52 0x1db4132847d16a6 0x71415d82cf1572) (w 0x6841028a9b0ae2 0x1e45a781070a02 0x23cc17182e50ffa 0x1ffc29887f7061e)) (q (w 0xda43fa404d9002 0x7202ec7f31262 0x1db43a882630392 0x5fc0c181850f16) (w 0x24406d800300ba 0x1fdc2d187f107ce 0x1ffc29887ef0f8a 0x269c19c82451002)))))))) (q (q (q (q (w 0x1b43f9804d063e 0x1b43fd800d061e 0xaac03783de809b 0x2a6c2c681c51572) (w 0x1e45a781070342 0xc3c47982e503ca 0x292401e87d880bb 0x14c400e403d830e)) (q (w 0x1fc43d4878b0ea2 0x1f143f787fb0eda 0x4b43ff88010fee 0xf4131817f0392) (w 0xe1c04c8b4f0ae2 0x36c07880ff01ee 0x91419b808d07ce 0x168c18f830f11e6))) (q (q (w 0x76006804d00ba 0x2ddc3f082cd06e9 0x13402e831f003a 0x9b200ec00d061e) (w 0xbfc1a883750592 0x76006801d061e 0xc3c08382351259 0x7140b4812a807b)) (q (w 0x1f841668b4f03ca 0x13618788f316ee 0x19412081670561 0x94412981070252) (w 0xc3c479804d066e 0x1c612b8246809b 0x1a9c008847705f5 0x233447f86a10d3e)))) (q (q (w 0x134111807101da 0x24b40fb8257048a 0xcdc12082b1017e 0x944094810700ca) (w 0xc3c479801d04a6 0x2a4c3134011801a 0x440a884d714b2 0x179415880bf1316)) (q (w 0xf1409480650482 0xcdc1288253020e 0x3400e830f11e6 0x21c26b82148023) (w 0xb3c16683750b56 0xc3c0088b770fc2 0x8c01d001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16912924830),(1,1294366),(4,1026922981702860968),(6,16913465527),(7,1026919682631073939),(8,74962256307231160421277879),(9,102266863739049),(11,59),(12,16107651184),(14,1117019163975934126),(15,69823878640316744065187990),(18,101167351849095),(19,12281716783),(21,1974429),(22,1035937327380496551),(23,4464634536726974890009),(24,842274297401966763),(25,309519165923766788923020664849),(26,837770698043023529),(27,15680295474736128458800),(28,1135039062526509214),(30,626472622134709626617797681327),(32,68915671629080378624761991),(34,8412557571359201697937),(35,76171514199739022911635625),(36,6863017558368784359593),(37,138555177099433),(39,37783396483988588098715686),(40,846779546699481258),(42,846779546565165203),(46,626472622134709642011228954798),(49,139100570378413),(51,12483748014),(52,65591568229887283272237190),(53,127006076756137),(54,14362796079),(55,9335169510015715664027),(57,1053939631262097546),(60,76473708756678421285077164),(61,36574286196927721115951121),(62,1053941280395296874),(65,100949475365900790123339790),(68,16174759982),(78,15033909344),(79,76473708756678421285118124),(81,9335151511560124752044),(82,1139547609755197624),(83,1139538811380236457),(84,75263934283211826116313222),(87,136903225057464),(88,594280740356589466854653362224),(89,9298262511619103187123),(90,1026919682631098536),(94,927840490828922958),(97,2028374673607142817089751238328326),(101,14429921439),(104,12483674158),(107,75264635363083714307678358),(108,8486470663288824971407),(112,16980582641),(114,103915527143470),(115,1008905284121591904),(117,7896044219949998620695),(122,1139544862318100657),(125,131953610571888),(129,963870386486960267),(131,76473708756678421285077169),(133,1974497),(135,1035926881885814886),(136,12483739695),(140,1974430),(147,136904701575337),(148,8412557571359201657000),(149,465521978879489530049099808910),(150,1294383),(151,837769598330044584),(152,86322065752122),(154,16711983320),(155,8265105217604838694970),(157,8265069165717538734161),(164,1139539910891790493),(165,203423812059234),(167,594280740356715590735507693616),(170,100067302817846),(171,7707845544853093525944491200749654),(172,1121530462734844057),(175,14362820694),(184,846777896760860839),(196,10846928735012546469894),(198,9150548933144977547322),(199,36574175471427282383609873),(200,9298280513373228949681),(201,94018043199622),(203,1917155),(205,102816686645402),(214,1135039062526509102),(216,1117015867252736089),(223,1121528810917257389),(225,117659489140822),(226,1067478468093370536),(227,134704335896755),(230,36574175471427284128694297),(232,76171514195260712118804647),(236,117659959410774),(237,626472924366146514227314466984),(241,8597218685024632193230),(242,76473708729630984662057114),(243,213858635857950),(246,6863017558368784343209),(254,1053944579064430763),(255,1053937981860438154),(256,1053944578930204810),(257,9335079424828491792552),(259,103916131229862),(261,136901815558313),(264,129359047465727611898249228),(266,626472621913285657784195907757),(270,36574286196933771584536624),(271,123709353738286),(272,76473745672686219262918870),(274,5132066196407472442726687203328169),(275,1080977169931051089),(276,626472621913308180180312187054),(278,1121517817747185848),(283,102266326073402),(285,6899884020519520125071),(286,75264635291046463315312792),(288,842273747780362407),(298,9187577558973266985127),(308,9298280537012527620276),(309,4169432588352093806640),(311,1026919682631073959),(315,100067639189650),(316,626472622134714151108481548432),(318,819742550939803702),(320,626466575550026989830371754123),(321,103366643605651),(322,1103507265045233832),(326,123155906297903),(329,16980517037),(330,8486470663288824971398),(337,940910601039015841510602686524),(339,116009685147786),(348,990907377078362251),(351,1080962878159519856),(355,138554908500148),(361,1026919682966642856),(363,1049464069583937707),(365,12483739806),(368,1116994424628682904),(370,1053945129424298158),(371,113811667730478),(372,139104060448955),(387,5111783788315346990716298077077704),(401,968375087236792473),(402,102816283967627),(407,136905372393641),(408,7896044216647773003834),(414,1139544862251368629),(416,1116996623987441784),(417,564557181948496944749679534214),(418,1670892643272114214),(425,1080963428250927248),(427,12215238809),(428,1135030263077912622),(432,1135044007577395369),(434,136355885244595),(436,34155954870290006558760982),(438,102265252479034),(439,5111783786803820587637561634480296),(441,103366442475687),(445,9298086840441269624910),(446,343046002946017638736012063498856568250518),(447,5030631862445306618696730487144504),(448,6936818046562150498458),(449,6789212565475876470904),(453,139102583742621),(458,70126220951343373172916375),(459,102816686661805),(462,138550143336572),(463,9150593986187239162008),(464,16644522104),(465,842273747645841542),(469,75264524637584925044097192),(475,623997044287575755326783602856),(477,1135044010865778868),(482,9335151511563211866289),(483,76171514195260712118812839),(488,130307833077937),(489,8486349051803691532462),(491,7564074890814469292171),(499,9334894775594703487126),(501,42041582025018313941535863790585856136),(502,972895731106586831),(503,6936818046562150334610),(504,846776797584752798),(514,119310837670039),(515,8855504605810728960144),(516,1121528813870317751),(517,75264672256571311836741776),(519,1026944424327389391),(520,623997044287575754777094971572),(522,111063292403859),(523,69520097645399546329940136),(524,8634040110076361064586),(529,1080987069898670224),(530,1585329197751697487),(535,12322861933837510909966),(536,9298167931629888307354),(541,76473745614111932826353817),(543,7637866378407462453382),(545,7600842265527267221642),(548,623997044287584760876770902160),(575,846779546028163211),(578,12483739801),(584,1026940026482163865),(585,1026944424662982860),(588,67705712620638843091812430),(591,2535581007851665260734022372622370),(592,1121521666105114777),(597,1117015867454570648),(613,139100503318704),(623,138554908549300),(634,2535600817008393658009086796701713),(641,9150548918297141125175),(645,132503702012077),(647,1121521666642092234),(668,842273197621723275),(680,1080992019110232232),(684,139104060448956),(711,1135039063399416012),(713,1080994218401956012),(714,1135037413930401964),(733,1058448728716075162),(790,102816686645419),(792,14315123789751604543522),(795,15089887040847405711394),(796,4612231007314788417596),(798,3481969),(804,100067236249616),(805,3481873),(808,1121499123834814637),(810,3547417),(825,103366643761291),(834,3547439),(836,837769597994287247),(840,14020088509750529400861),(844,1116992771535577142),(848,1080944184179867760),(853,1026919683100868776),(854,15052993570294320398402),(857,1053937981860438171),(858,1035943925054292115),(862,203421664575586),(871,3383639),(873,3449175),(882,3023201),(883,1053937981860438159),(885,115462278439071),(892,136901815623856),(894,139102516641946),(909,129758144315562),(915,810743601982406702),(918,86867861291024),(919,139104060407995),(927,828762948696940713),(958,31133418919791602235465750),(979,12322888955985366491143),(995,783706608773414958),(999,837749804301860922),(1000,927821796849270862),(1002,963869287847886934),(1004,1008886590141939808),(1006,14094123101),(1008,103366375415984),(1012,1135006073687965820),(1065,9187577552375861838007),(1096,16443482301),(1100,3383655),(1103,6420237140058287759494),(1108,4464634536726975152184),(1109,36574175471427284195803161),(1110,4464634536726706651192),(1112,14094540954),(1113,1080981022584717456),(1116,3023183),(1118,1585329197751664657),(1119,968374535870169230),(1123,139104596893867),(1125,136901480038566),(1127,968376735967305887),(1129,12215238814),(1131,3514721),(1132,120960373588143),(1135,9335151511563211866284),(1137,9150593984536427307062),(1139,3416445),(1141,7896057741189812011054),(1145,16980418748),(1146,103366643785867),(1148,139100771729562),(1149,139100771664026),(1150,102815008735374),(1152,716150965162065966),(1154,788217356300238987),(1155,842269348257251467),(1156,120959836577951),(1158,309519165923789313520106438673),(1159,1657454966879428688),(1160,3383631),(1161,2892111),(1162,3579064710502268674062),(1167,12483674270),(1171,1035923583082487942),(1172,932332543839166510),(1174,102816619602090),(1175,16711983288),(1176,9150593984535890436142),(1183,8264983605024019120272),(1184,3383667),(1185,1053957775351300234),(1191,8633918497494601515146),(1193,3122240455364105195389349438561857214248787978),(1194,16616688715103144019930474951534026758),(1201,1080994218401956011),(1214,136355885293748),(1216,136355885252787),(1217,9335169523762295701716),(1220,139104597278907),(1221,134704537428114),(1223,139104597409979),(1224,102816283967647),(1227,1139547061006074073),(1228,11678212151),(1229,129206710821018),(1233,13577366650333239574576),(1238,75264635363083714307678375),(1240,100615380688935),(1242,874060931337305936670510252112),(1243,75264635363109006095352008),(1245,1135044010866049236),(1246,136905573728361),(1247,102815948423322),(1249,247605237042488134778759692312),(1250,977398780709625990),(1252,139104597319868),(1254,136905573990569),(1255,84629271881429188815798289),(1256,1053963273178300620),(1257,103366643826847),(1259,134702725243050),(1261,3579064711052628934726),(1262,13577312604388730871887),(1264,1035925232752582790),(1270,100949106403997718168330257),(1272,309519165923820841466545766479),(1274,8486475169637500305608),(1275,616567892894588977933727752392),(1276,1121520017039089872),(1277,15101018286),(1278,8486331036855090659496),(1279,130307229155533),(1283,13208413754460270772294),(1284,3579082729849721864214),(1285,37783212016548400826384464),(1286,14020088512500718198876),(1288,9150427333757626589336),(1289,1878135743177392220),(1291,837768498281513018),(1292,115462278439051),(1297,4169401058206027431950),(1300,111225787599529900205940815),(1301,136905573990583),(1302,1121498574079033510),(1308,129207381745803),(1310,76473192009122789901680778),(1311,103366643826845),(1312,1585335794821431325),(1314,842273197286178962),(1316,1058449279075721355),(1317,120960642089162),(1319,8634040113378721489070),(1330,1035927977034801206),(1332,1121521666105204940),(1334,623997044287575777868986876104),(1337,10883876259756947619846),(1339,1139547609687875765),(1340,968389930576674995),(1341,846779546498138282),(1342,9298280537014742220980),(1344,510085402036187522577743298694),(1345,138554908508349),(1346,1121523865061089449),(1347,1121523315305275561),(1348,851283146125410358),(1350,6715398552734161813527),(1352,202866405638224),(1357,102816686669997),(1358,103366643761299),(1359,134702389682322),(1361,136904768422005),(1364,100067303014454),(1365,9187564044322335940742),(1367,127005270589486),(1368,1585329197751697425),(1369,4169450602750334599185),(1372,139100771729578),(1374,4169450606599229603919),(1380,1026940026146586778),(1383,1139547609419415733),(1389,123157517549664),(1390,4612231007314519752733),(1394,136904768684215),(1397,6899906535768877908119),(1398,98416425255046),(1402,1040432681274695830),(1404,69520097640890996886749318),(1405,15369437304),(1407,819754099772031134),(1411,123157517418592),(1414,116009148244110),(1416,117661301424274),(1417,7896116293487090090123),(1421,828762947891486858),(1423,131953610440816),(1427,13577312602188029493265),(1430,12322934001327489499150),(1431,102261024309272),(1432,139104060137565),(1433,139100771164253),(1435,8412526043962652614802),(1446,9334894774494990540970),(1447,1139547061005811892),(1454,103366643761311),(1462,127558852591782),(1466,4169432588352093814832),(1467,139100771778736),(1469,4169450602750334590993),(1470,9335061429120203423888),(1472,136905372663977),(1473,1139547607473193129),(1483,16617053857904990317674203731435069449),(1491,1103483076057931942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1864028 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac155806f01b1 0x2d3c0f281c51572 0xf45bb87e1059a 0x169418788f30b56) (w 0x3400e85a50022 0x19c008c01d0b3e 0xf639f89fc803b 0x13600b814f105d)) (q (w 0x13450b82450995 0x5e40bb8065802e 0x44009800d00c6 0x63c3184067803a) (w 0x208c3aa824b049a 0x20943e688290ee2 0x79c026882f105a 0x19c1678177002e))) (q (q (w 0x74111816302f2 0x8da026c29f0022 0x20b441080eb06d2 0x20bc09b88231052) (w 0xd40324067802e 0x19c167818100c6 0x8e45d388de80cb 0x8742b8855880cf)) (q (w 0xce412288df0ba2 0x18c01a8a170632 0x54061406f905a 0x4542308523019e) (w 0x1b3c44c89cf0226 0x1cd439482050caa 0xb2416685f90012 0x6343aa806f0576)))) (q (q (q (w 0x6143c7877101d6 0x14c4032817f0306 0x1f34414882b0a02 0x209c410882d104a) (w 0x3414f8017105e 0x13400e82230022 0x5603383388013 0x1694004404d8632)) (q (w 0x95c0584009803a 0xffc11b4065848a 0x285c03182bb1156 0x1dc441788291046) (w 0x19c167806280cf 0x20bc03284cb142e 0x44009800d002e 0xb2400a4065803a))) (q (q (w 0x6200ac1a70632 0x173a032c01100ca 0x99421481af068a 0xb3c191846f056e) (w 0x1dc4280853101e2 0x122400b88291056 0x242d2806508ea 0x4404e8011003a)) (q (w 0x173c4d8852680cb 0x11bc238842906aa 0x4403283a080cf 0x29ca032c0110032) (w 0x1f3c0c480cd0086 0x3fc07b89cf0226 0x148c033801b01b6 0x195444c8941140e))))) (q (q (q (q (w 0xa7c2fc87350e52 0x6e3e6881d0a62 0xaec031804d142d 0x140400982230036) (w 0x18a200dc5a51056 0x285c4be831d0b1a 0x6c27b8493002a 0x209c3b8878f0eaa)) (q (w 0x4c0c2818302fe 0x5600b800d0b4a 0x19400a80171051 0xe84008801d0012) (w 0xc7410a40098022 0xf444ff84cb0b26 0x135c27e88b31306 0x11d42d588270b4a))) (q (q (w 0x614006801d0012 0x6400b801100ca 0x3f414640098022 0x242cf801c8023) (w 0xd541cd89da8013 0x175429686370d5a 0x14bc29f853d0bae 0xffc55e88ad0552)) (q (w 0x1fd43f882bb1572 0x1fbc3ff87fd1262 0x85c40087f70f8a 0x1b42b88b77040a) (w 0x1745a7810700f2 0x1684172830f032e 0x56004800d0b4e 0x34400dc0270139)))) (q (q (q (w 0x8a200ac015003b 0x3400485a100ba 0x27ec00a400d802a 0x166c00485a9001a) (w 0x7bc05a400d8012 0xbe41898280802b 0x10c0f982808087 0xbdc13a81928087)) (q (w 0x50c350404d85f2 0x2c589405d828a 0x1965ae804d00c2 0x2c4a026c47f0099) (w 0x2be2033c00b0762 0xe34090406d8d6a 0x16445f406f8712 0x2c4a02cc06516ba))) (q (q (w 0x12da032c00b028a 0x51425e40718752 0x1c44e840778752 0x21e1d7806480e3) (w 0x26da046c25d0169 0x12d41fb4091860e 0x4540678b968127 0x4f435040978226)) (q (w 0x152c1d540998272 0x2c4a740a195ca 0x111c22689f4815b 0x2d61bf88408163) (w 0xc3c46f83c51421 0x236130808c816f 0x152c16e8a7d1701 0x13f2061c0e10346)))))) (q (q (q (q (q (w 0xc2414140c7845a 0x232c0208101001e 0xcbc4978129056a 0x29ea007c2d1037e) (w 0x3365bb830f05b2 0x33416c81ef0fa9 0x33e42e8b771706 0x33416c88f30029)) (q (w 0x565bb830f1706 0x3361658ba70c0d 0x14b206cc30f0321 0x3762a38a87138a) (w 0x7dc0a28aeb0485 0x14005810081bf 0x3c648984f081d7 0x35207bcae50019))) (q (q (w 0x584228828f023a 0x2c17c82f700a6 0xbc420c40d58266 0x7dc192410984ea) (w 0x45625689fe821b 0x10ba08bc8b907c1 0x47620084f11226 0x24a06ec1b901b9)) (q (w 0x14bc4f8411f89f2 0x48e303860508ea 0x2422092cb0d086d 0x184032412b8732) (w 0x1841ec413383fe 0x4cc0fe405380a6 0x4ce23a89b480c3 0x13ca09bc0c904ed)))) (q (q (q (w 0x1784207414787fe 0x53626b84fd0c4a 0x21740a7c30f13a5 0x2ccc2da4151899a) (w 0xba0a9c40d1562 0x178c0a8885b0a06 0x1e5446f85d10522 0x213c0ba877702e6)) (q (w 0xbe19587b302f2 0x13344d186e51561 0x9443ea802f10ba 0xb8c122825311d6) (w 0x1e5442b82230b5e 0x5dc3ac840d02e6 0xcac3d98179109e 0x1f540f78050805f))) (q (q (w 0x283442d820b05b2 0x133455886df11ce 0x5460af81d90672 0x216c05b85d100f5) (w 0xaec0a8885d019e 0x1e5442b85af0672 0x1d640ba877702e6 0x1ecc0bc884f02ee)) (q (w 0x202c0ec802f0656 0x235c558402f82be 0x21740ab84cd0e8a 0x16940ec407b861e) (w 0x213a017c02f016f 0x5dc0bc875900f6 0xc3c18687950002 0x2dc42b815f005e))))) (q (q (q (q (w 0x69c2f188de805f 0x76401781c280f7 0xbdc35982f4805f 0x13cc32586e2816f) (w 0xd9417b40ab8156 0x135c18789890976 0x5461a98338819f 0xc2c0d98309057d)) (q (w 0x55c0dd804c82af 0x15202ec1bb00ba 0x17415b405582e2 0x55e168800c80bb) (w 0x232c006405d80ba 0xb2416682be82b7 0x7bc18582f482bf 0x57e02e82ab02be))) (q (q (w 0x90a004c5a90011 0xbd44398057166e 0xa6415f416185f2 0xacc0d989ad00aa) (w 0xe5c02e8aed0d42 0x90a02ac15f0012 0x4a459b820b05d6 0xa401182b304e2)) (q (w 0x21cc1cb8055000e 0x156004815f00ba 0x10c1e382991359 0x21cc15781b305e6) (w 0x264004815f00ba 0x1540fb85a9000a 0x262c448807082cb 0x86415f81e10c0a)))) (q (q (q (w 0x90c13885ab05f2 0x22c0b282b30b4a 0x57c02e80fd0132 0x7dc00580050012) (w 0xb1c038409980aa 0x1540fb85a511f6 0x224415982ed04e2 0x27dc0c3407182be)) (q (w 0x214186811b01d6 0x18141c981e10486 0x16ac2d480710c0e 0x1540fb805d10e6) (w 0x1760af80090132 0x21cc02e83970251 0x58202ec15f0566 0x15402e81f70016))) (q (q (w 0x1760af82b304e2 0xe5c4d689d7057d 0x1540fb805d0366 0x1542004c15f0012) (w 0xcac00140558726 0x1c608b85b480bb 0x1cc0ff865104ed 0x37204cc2f905ee)) (q (w 0x49c0f081b9072a 0x84c1698005003e 0x9da00fc2d100e6 0x7b4355411786a6) (w 0x119c0484127925e 0x153458984bd0982 0x8c576805b0776 0x78412182ed0182))))))) (q (q (q (q (q (q (w 0xadc2cf812704d2 0x16e49786ab0366 0x30624a81590201 0x2bb2093c32d0359) (w 0x24416382ed0572 0x7842a68b770672 0x8c138832f150e 0x28ac57282ab125e)) (q (w 0x25402b82f88123 0xe5c1858213008a 0x2440acc6ab1536 0xaac497802304e2) (w 0x8c13881588123 0x2db20acc2ab125e 0x12c2a3843b00d2 0x15c47d404b8342))) (q (q (w 0x2e0c022889f012a 0x137c060803880af 0xaac497827100ae 0x8c0488159065e) (w 0xbac02d403984ea 0xe4129820b16ee 0x2440ac81a10096 0xabc155827104ea)) (q (w 0xe604580238046 0x2ddc04c8045127d 0x12e1388275061e 0x188202bc1e1080d) (w 0x12ec25e898b0ace 0xbe42b684c080b7 0x29411e861f086e 0x12d438d405b80b6)))) (q (q (q (w 0x22e11e861b00d3 0x22c31382210c49 0x12c02d82ed05e2 0x3e4096404b84ea) (w 0x424121405b8746 0x9d42d28b370b56 0x12c0d6408b84e2 0xabc007892f0116)) (q (w 0x3b4155802501f2 0x12e02d83a301fe 0xc659b80310485 0x100c03f857300e1) (w 0x143c3f887fd0732 0xdbc30385a70b42 0xc1ce83610166 0x1d4412287ff043e))) (q (q (w 0x16e096892f008a 0xf2c10d85670b25 0x16c26b8627096e 0x10dc076800f01b2) (w 0xc407c812d043e 0xabc012804b125e 0xe8c07f82710556 0x22c4429400f84ea)) (q (w 0x2ddc19c80b305da 0x4b410f8437001e 0x24bc01880ff01f2 0xabc1d180250096) (w 0x3e13a82710556 0x9a42a5850b0d55 0x384155892f04e2 0x29a425081008097))))) (q (q (q (q (w 0x9c40cd86aa80b7 0x1c6007813d0556 0x9d40b580310b59 0x12c15782ab04e2) (w 0x3c002807101ba 0xaac49780fd032e 0x3f4043813d00ce 0xe40074067801e)) (q (w 0x16c44880768073 0x1aac0f086090c0a 0x13401c80df0432 0x141388275028a) (w 0xaac4978067001e 0x2cc10f81ac8073 0x1c424a860680e3 0x1c602582ab035a))) (q (q (w 0x7c043c14511f5 0x2ddc4978271032e 0x3c002810100e2 0xaac01c806704ea) (w 0x15c304401f8b42 0x61c02f84950e36 0xc3c0fd8a4911f6 0x11400f85ad16ee)) (q (w 0x40401c807116ee 0x12c007800504ea 0x7e155892f00ce 0x78413584071661) (w 0x11408d86090a5e 0x1ffc3f88b77048a 0x60c01887f5035a 0xabc13882750046)))) (q (q (q (w 0xaac49780670096 0x514021401f803e 0xe627380d48063 0x17ec2c28b6d0b59) (w 0x101426e86250c4e 0x3a02bc00500b6 0x29c021405f8ce6 0x15c304805f05e2)) (q (w 0x24bc00782af04ea 0x7c03382230556 0x119c50c40578096 0x88c2a385ac80bf) (w 0xaac134804b003e 0x1aaa02bc05704e2 0x3c138805711ea 0x19ca02bc2ab125e))) (q (q (w 0x15e007805703f6 0x16c1e4805f00c9 0x24bc00288910c0e 0x181c02182c680bf) (w 0x12ec2d6805b150e 0x24bc00280771472 0x15c176805f04e2 0x12c033801f0446)) (q (w 0x7e13a82ab001e 0x219a021c0c10c0d 0x40202bc2270276 0x60c06382c707da) (w 0x10c2021c0430152 0xc34021843f07ae 0x7c00282eb05da 0x9d400780670046)))))) (q (q (q (q (q (w 0xdba011c2710556 0x8c19c81e10b4e 0xaac00f804b04d2 0x24bc018402384e2) (w 0x16c01c81868063 0x6840f08ae50876 0x2ddc49780050062 0x2a40a64031861e)) (q (w 0xc3c5bb80450062 0x3c00282750046 0xaac497801f00ce 0x7e16a8046801f) (w 0xb5400f837d056d 0x7e00782710d56 0x2082011c1dd04d1 0x5c416881f06d2))) (q (q (w 0xdec54889a28063 0xcd405e807b109a 0x2124122825304a2 0xa7c00a4039908e) (w 0x2f40f78b5c8087 0xbf419c820b05b2 0x13c436f88e70546 0x207c01c804306f6)) (q (w 0x5dc1138173002e 0xe62d281791082 0x212c16085a90169 0x1dd40bc81770072) (w 0xc2d5859f02ea 0x5e42ce81ac8073 0xca43f883290087 0x182416b8a7a808f)))) (q (q (q (w 0x20040658339159e 0x11d423c848903b2 0x1fd41ab876d0ff2 0x5c3f6830f02f2) (w 0x250435e80b68097 0x1fec36e82130a02 0x169c45e85d114f6 0x3843ff83c500f6)) (q (w 0x5c3f6830f0ffa 0x29ec046810680b7 0x16741a9405f861e 0x1d443fc805b00be) (w 0x12c0bc87f502ee 0x1fb418780cb0672 0xe04316404b802e 0x12c4cc8b5d00c2))) (q (q (w 0x1fc42d18047061e 0xa7c19480390fda 0x23f201cc003002e 0xf413a800f1252) (w 0xc3c2d382d10df2 0x1fc400b87ed001a 0xc3f587f10086 0x50441140438072)) (q (w 0x39a023c01702f2 0xc3c18583090046 0xbdc006817905a2 0x5c1b6800f0566) (w 0x8e023800d05a2 0x9441182750931 0x8c0b68179056a 0x5c00682d1008e))))) (q (q (q (q (w 0x1cc5ae4023804e 0x9f409940478672 0x205c48685731562 0xc3c061881b0fba) (w 0x32402382fd1512 0x5e44068017100a 0x205400581770ea6 0xce13e80328097)) (q (w 0xbf454480c3102e 0x1e3426681770ea6 0x16e0bc880d02e6 0x16c17980730671) (w 0x20140258a3d1036 0x12e40a800b002e 0x12a02dc3330701 0x5c402805b0b46))) (q (q (w 0x5c02388048097 0x2b7440d40478016 0x168c02382fd061e 0x1dbc02588190912) (w 0x1e340bc880d02ea 0x2014404805b02e6 0xc0118039002e 0xcc3a940478086)) (q (w 0x5cc3c684cd02ee 0x3ea019c179101a 0xc3c40d80330b3a 0x20142d1881505fa) (w 0x45c17b4033802e 0xcc19c81770b3a 0x11c00b880500b6 0xe402180231012)))) (q (q (q (w 0x8c40281410006 0xe400180170086 0x8c01c81548047 0xe62d580228067) (w 0xc00b8141103d 0x10e001816d0072 0x5c40f823b0045 0x4e413a815b0072)) (q (w 0x207c021808f0fa2 0x8c00180170072 0x8c00189070066 0x10e00b8039103e) (w 0x4f412183350099 0x240400b881f03ee 0x10c07c80f30fa2 0xc01182230066))) (q (q (w 0x4f40fb8aeb0072 0x10c07c80f30fa2 0x8c0198039103e 0x2f2011c0170006) (w 0x1fc40d983970482 0x3da019c023065a 0x3ac0ee800d092a 0x6b43e387270306)) (q (w 0x8c0b18119065a 0xc2c2d580398052 0x2ae405f892d05ea 0xce15782ad0066) (w 0xf1c0ee81bd01c9 0xbcc184800d0776 0x4641968ab90066 0xab4157802302c6)))))))) (q (q (q (q (q (q (q (w 0xe42d180ac8067 0xc3c157832d0fe2 0xc24019830b05de 0x13c1a040398046) (w 0xf1c3f4810f00fa 0x240de81b30b76 0xbbc18583090072 0x58c08c82fd061e)) (q (w 0xab415781af0046 0x2abc4f040098066 0xcc00483390462 0x8c1968029055a) (w 0xa6007800c8013 0x26014800902b5 0x2448f8017046d 0x1042004c02302c6))) (q (q (w 0x1faa014ca1700c6 0xcb4195800902aa 0xcb417340098046 0x8c19588090656) (w 0xe5c0d981288067 0x55c01cc2b7056a 0xcc00485ab1086 0x11e00680328087)) (q (w 0x24c1e780af084d 0x2784016872f004a 0x66c0eb80450436 0xd645bb83e70b4e) (w 0xb4415a82b70ff2 0x1cbc012811e808b 0x26fc1db89e1005a 0xb4454d81a10b4e)))) (q (q (q (w 0x68454d840705a6 0xf9c00f402585a2 0x9c40228185004a 0x11c16882b7056a) (w 0xcb402187f10ff2 0x58c01980090232 0x6cc01440258046 0x2bd415b82b50522)) (q (w 0x247c00682d101ae 0x4640048033004a 0x2600b802302c6 0x2a2011c2990821) (w 0x178c19e402582f2 0xb942d0803c8053 0xb626582710592 0x1be41e9836106dd))) (q (q (w 0x6ec1a1403385a2 0xe400782b30366 0xe6168892f072e 0x3c15b4043801a) (w 0x116168800f9196 0x164c023c1a71699 0xa0c0b6404b92c6 0x13e28b81c4809b)) (q (w 0x2c7a02fc315147d 0x245400440618232 0x1c608e800880cf 0x22039c77d0011) (w 0x1024050407786d2 0x1f61a480b080f7 0x162025c04b0b1d 0x4d45364059827a))))) (q (q (q (q (w 0x23616581da8117 0x23e26684890c71 0x24618788f30405 0x68c00682d10091) (w 0xe0c13782b28093 0x3416885ed15f6 0x25610d85588127 0x26600684cb1459)) (q (w 0x340d185a90119 0x22cc1c8808a8143 0xb44304800907b6 0x1a4424f408b801a) (w 0x2c9c2d884c3049a 0x22c2e8852f09fa 0x11ec21c8a2b0c12 0x1c34231846108ea))) (q (q (w 0x1b0c48888e70da6 0x38c1ae80830d82 0x5fc3c7883105a2 0x1f3400684eb165e) (w 0x1fc2018829103a 0x240c280170eaa 0x20aa041c1790006 0x130c50585730b4a)) (q (w 0x22c2e8852f13f2 0x208424a8a2b0c12 0x20c43aa84030106 0x341688017123e) (w 0x64004818502f2 0xde01b882a8033 0x64041c5a9123d 0x6f4224401982f2)))) (q (q (q (w 0x22e00682d1001e 0x194437c83090125 0x14a404540a5801a 0xb4400c800f030a) (w 0xe4019408b801a 0xce0458019001a 0x22c0198309078d 0x341688019001e)) (q (w 0xa9c05f8ac88033 0x17b457d80eb004a 0x5e40c184a3036e 0x24c0ee8a85092a) (w 0x26426586f9063a 0x34168801916ee 0x1b40628ac8804b 0x128c01282b515f2))) (q (q (w 0x7740d98a85036e 0x2ddc18e80990126 0x17b457d86f90996 0x96006801905a2) (w 0x2340498063082d 0xce00682d10092 0x75c2f180950125 0xcc007830f04aa)) (q (w 0x3400c82d1004a 0x13dc2948608804b 0x6f40c284070c4e 0xb44007830f03ae) (w 0xce0128019001a 0xcc01281790105 0x18c05080928067 0xc7403580928073)))))) (q (q (q (q (q (w 0xcc37c84cb16ee 0x341688019004a 0xb445bb801d0033 0xc740498035001a) (w 0xb4437c84cb16ee 0xb4401c4025801a 0x740128049001a 0xb4c043401d8032)) (q (w 0x17b457d8239005a 0x94168800f03ae 0x1f1a019c01d001a 0x70401987d9004e) (w 0x8e401682d3153a 0x75c2f68afb0032 0x9400682d1001e 0x16b2019c01d061e))) (q (q (w 0x86c397803300d2 0xb4169809311f6 0x7400781d70472 0x2bec00483db004a) (w 0x7600682d10bda 0x3416881d113f9 0x68c1e34025803a 0x341688025005b)) (q (w 0x2c6c1464025803a 0x9c00682d1004a 0x9600e8019035a 0x9c00680450139) (w 0xce00e8019035a 0x6b401382750139 0xa3201ac01d0032 0x1f6401a82b501e6)))) (q (q (q (w 0x9c01280330382 0x6400682d1035a 0x1543024025803a 0x10440098291019a) (w 0x942d4801d05a2 0x4e00680451196 0xf1c12a829906e5 0x7400980250b52)) (q (w 0x952009c00d05a2 0xad415b8295038e 0xb4400483db01fa 0x960098005001a) (w 0x5c41483310061 0x6b4482817501b6 0xf6c00e8019004e 0x94009813f0012))) (q (q (w 0x272012c019013a 0x14bc51440318032 0x11d448886090e1a 0xb440048a23165a) (w 0x4c43c74035801a 0xe626184cd097a 0x13c40918a130dbd 0x15cc01a83990072)) (q (w 0x1eb403f85a51056 0x5c41688310eaa 0xc40138227035a 0x34168800907b6) (w 0x4c002801d0032 0x102c1e34025804a 0x940078255003a 0x24a018c00d05a2))))) (q (q (q (q (w 0xc41cb81b30482 0x341688025001e 0x740168926804b 0xb440078013000a) (w 0x95c052402d801a 0xb44007802d0366 0x952016c025001a 0x1be4016801d0046)) (q (w 0x9400682d104ae 0x90c0f883208047 0x1be40be8023040e 0x740068257010a) (w 0x8e01680250026 0x26c0bb83270e59 0x8c0d680271046 0x7400c8025005a))) (q (q (w 0x8c2d480328047 0x6f400d81ac804b 0x7400c8023004a 0x740de81268037) (w 0xb601180250032 0x29406c800500b1 0x3401180250372 0x1ed2002c01b0026)) (q (w 0x6b40138005005a 0x740118025037a 0xf42e140058032 0xd1c057859b0b2a) (w 0x3400280e105a2 0x4c00884a88027 0x2aac08d8605089e 0x1664020822300f6)))) (q (q (q (w 0x6fc00f82b5001e 0x17b457d800501c2 0xd64013800d05a2 0x4c22784a901fa) (w 0x1ec555811b0c0a 0x166400f82b50086 0x2bec00781bf0082 0x3407082d10bda)) (q (w 0x9c04e800d800a 0x42c002800d0112 0x26240004005800a 0xce2006c00505b6) (w 0x2007c627121e 0x1416d4011800a 0x6616081cc8027 0x17200dc9ff0b25))) (q (q (w 0x1404414401d82f2 0x299440a401f9056 0x9608880d08047 0x9e23c80e91411) (w 0xb604b843d0225 0xf82018c0e900e5 0x12ec1cc84c301e2 0x7e44eb40338982)) (q (w 0x1c3436e8152806b 0x164c1a381148073 0x1d4c03f8808807b 0x10e55987528083) (w 0x11612c830f0145 0x2ac559820f1385 0x1d4c02088a903a6 0x9ac3e4880f1032))))))) (q (q (q (q (q (q (w 0x24030805d160e 0x238a001c0050006 0x414001804180ba 0x5740a08005030e) (w 0x10c58340038986 0x504020806100ba 0x15c001872f0ae2 0x9ec12b8245000a)) (q (w 0xa4417b85e30ba2 0x2440228259061e 0xf4174400384a6 0xd412c80030306) (w 0x24402285e30bca 0x27a001c5ab04a6 0x5402881f90b3e 0xc3c0018339000a))) (q (q (w 0xc0f780468007 0x144698003800a 0xec1f5816c802b 0x1c141801502ee) (w 0x23cc0f981a107de 0x2d3c16f85ff0bfa 0xc3c1098339034e 0x85c3978453149e)) (q (w 0x1402381f5118e 0xc46981410006 0x135c5be4015800a 0x540488b8304be) (w 0x15ac20a40358bc6 0x263c0028a7b04ee 0xc3c00a803511be 0x61411e403b81c2)))) (q (q (q (w 0x68c1458b77080e 0xd44c780030076 0x2ec069403b81c2 0xb6414e403d88aa) (w 0x182c27b81868083 0x2e0c0ef81e104be 0x57401e80410122 0xc3c01a803b05ee)) (q (w 0x15ac3754035802a 0x263c0028a7b026e 0xee070830f11be 0xa2c5bb8177080d) (w 0x263c0a7803b0346 0x266c540403b81c2 0xbc4003800b03fe 0x5dc4e98a9f026e))) (q (q (w 0xd401d85e314f6 0x54001830f000a 0xd62b58a4a800f 0x17843978003016e) (w 0xc3c0028a7b1312 0xee00a800714ee 0x2c0ff856b097d 0xec54f813705e2)) (q (w 0x26243978a7714f6 0xc1878005000e 0xd4c5bb4007802a 0xc3c0028a7b00a2) (w 0xc0bc88d28017 0xca4409403b800a 0x27b4546403d8ff6 0x1924488803d00e6))))) (q (q (q (q (w 0x51c1ff81770dba 0x2456d80fb11a6 0x6c40018005005e 0x1ca020c0070076) (w 0x19c2008081151a 0xf40bb835d0c92 0x14004811915b6 0x1c0d88041007b)) (q (w 0x14001802f0076 0x1e414888de8077 0x10545884041816e 0x5dc46940438282) (w 0xea022c0050006 0xbc4067403b8b36 0xec02280070016 0x179401a40478006))) (q (q (w 0x135c4e482e904f2 0x11c05b82f5061e 0x1c00a8003061e 0x188a01ac03b008a) (w 0x10c37e856b1302 0xe2c0c3814113a6 0xc18780410016 0xec0228007002a)) (q (w 0x140018357006a 0x1bc010803e8007 0xa12003c46d0242 0xa4c05b400b8a32) (w 0x24bc5348224802b 0x250c06489908043 0x233c5228539006b 0x5042d585a5000a)))) (q (q (q (w 0xfe06580128077 0xec1a383570961 0x13dc226801109d2 0xd9407a83528083) (w 0x1004040803314f2 0x2ddc0bb88f90ea6 0x32c0a087eb061e 0x27a021c0090076)) (q (w 0xc3c5bb85a505c2 0x464469818704ae 0x10427b880d0086 0x10c26e84908087) (w 0x29a2020c8110082 0x2014001881109ba 0xc4024043802e 0x82c1f84045802e))) (q (q (w 0x1d4a023c03b061e 0x5dc2b8881716f6 0x1fac469872f01c2 0x11424a880d008e) (w 0x201423a804314ee 0x147c1174043802e 0x205c4098249164e 0x10041f185990b42)) (q (w 0x1b9c34289110c7a 0x1b8c3a981e900ea 0x29140b686e90dba 0x10d42338a4102ee) (w 0x22c440687eb0336 0x29a424a803b0196 0x50400484751022 0x110a022c017100a)))))) (q (q (q (q (q (w 0x111421b812500ca 0x133403880330732 0x1d4c40684010102 0xf6c3f5817702f2) (w 0x5c40281410012 0x49411f80348093 0x14e44a18419088a 0x11402480558b4a)) (q (w 0x10c40d80110282 0xf6c00b88050f1a 0x50402a40438012 0x241ed8017100a) (w 0x1260018000808b 0x1141ab81790955 0x11600b88050092 0x1b74488812b07c1))) (q (q (w 0x2034200808109e6 0x234c0bb81790ea6 0x5c40284750fd6 0x87455440558012) (w 0x15c414b8b77048a 0x3439785d112fa 0x15401d800100c2 0x10c40c80450082)) (q (w 0x623a8017100a 0x29dc105804f14f5 0xe7a006c30f0e5e 0x5fc0004041868e) (w 0x4e02480128087 0x20a4022c03b0005 0x14409801700ba 0x265c0a4804a8093)))) (q (q (q (w 0x5cc00888d309c2 0x4015881114d2 0x4a015c017100a 0xae000802b02e6) (w 0x12e000817311a5 0x13e0b7803b0951 0x139c006817b0081 0x5c402804f0022)) (q (w 0xd341a380430002 0x1852000c04b0056 0x28a42b9852f1546 0x1b7c47386e30c7a) (w 0xae2e984f4801b 0x13ca020c103120d 0x1d5400488230802 0x744084043802e))) (q (q (w 0x14048812e8097 0x13e0d281ab0352 0x50402083b30861 0x1fe40b985a50076) (w 0x2457f832907b6 0x13ac0028811069e 0x6ac0d481a5009e 0x6ac0d4812e809f)) (q (w 0x13e002804f034a 0x13c43080050095 0x4e00280128097 0x9a025c04b14d1) (w 0x20f43b98791099a 0x5d40b988351066 0x17400e803b008a 0xca43f7401d867e))))) (q (q (q (q (w 0x11600b881c804f 0x76022801d004d 0x7600e8005100d 0x9e219807d0975) (w 0x20bc41480191059 0x2441188050ee2 0x140304019802e 0x4640a0805a808b)) (q (w 0x13e002859f004a 0xd5c3b683290edd 0x11e42cd803c80ab 0x5e456d8357005e) (w 0x464002859f00aa 0x200c0158800807b 0xca015c7eb0f16 0x206c34c80230296))) (q (q (w 0x100401583290102 0x940a080550012 0x1662cd85990232 0x2a244dd85bd0671) (w 0x1812030c0050002 0xce44e985bd0016 0x164030832901ca 0x1b744a0859b004e)) (q (w 0x10040b983db09e6 0x5e456d81770c92 0x504027850b0012 0x464002859f004a) (w 0x3944e94059807a 0x18430383290016 0x16423a804f0a16 0xf40128141004e)))) (q (q (q (w 0x166c00483db0232 0x2062013c0050b3e 0x24013802b0652 0x12240bb864902e6) (w 0x5e456d805500b2 0x9e2cf80050232 0x166407a800b0029 0x142c013830f16ee)) (q (w 0x142cf8025009e 0x200c0478800802b 0x23c3c640278f16 0x9c19488191036) (w 0x5e456d81730186 0xbf45bb80550232 0x13c00a82610672 0x56002859f004a))) (q (q (w 0xbf4305808f1031 0x4dc5ba89d30a5e 0x1e3401984cd058e 0x20412480011036) (w 0x6b40a080090652 0x5cc02a802501f6 0x5400483db00ae 0x5e456d81770c92)) (q (w 0x132013c00511a6 0x29e413b803300ea 0x32c013830f11f2 0x5dc02b80250282) (w 0x2b6c00a800907b6 0xae00288d302f2 0xac019c30902a1 0x234c01280cb02ee))))))))) (q (q (q (q (q (w 0x1a015c015000a 0x250407785c90852 0xa6c0a18193030e 0x2ae4086805f0072) (w 0x2c3a98aff11f2 0x91412b82530ba2 0x1140318b7711be 0xc3c2d280230002)) (q (w 0x16a4002805d002a 0x13ac015803b0022 0x27c14b8046800f 0x1402881ef11be) (w 0xec008830f002a 0x203400d82e88017 0x16940058063000e 0xec008805d0002))) (q (q (w 0x60158015000a 0x15c430e89bd13b9 0x15dc0f58210800f 0x255401689530496) (w 0x2e415082a504ce 0x18842e885c90b96 0x1e9c00782fd000e 0x250431e83b509ba)) (q (w 0x235c02586551222 0x51c37486dd0dc6 0x20943e6880508ea 0xffc02481730f1e) (w 0x1d54004882d1046 0x7c415877102ee 0x1694014812f0392 0x5e400a81750032)))) (q (q (q (w 0x1416d85a9002e 0x401f802b00c6 0x14c1004007803a 0x78c21a86890486) (w 0x82c30e861f03ba 0x2734304802104a6 0x1694014812f000e 0x5dc0ba84230032)) (q (w 0xf6c03185a902f2 0xb6c01580150012 0x1e000803f000a 0x2a0c1a6843311b1) (w 0x340bb80428017 0x11d424a882b1046 0x20b400486070b4a 0xb6c01f8015002e))) (q (q (w 0x14242400d800a 0x540bc8018801f 0x2a008c00505b6 0x16a4008800d1122) (w 0x3c00b80071062 0x2e17e802b0002 0x10942d280370dc5 0x15c411878f099a)) (q (w 0x5dc0bc8173048a 0x241ed800b0672 0x1416d8015105a 0x5c0038831007e) (w 0xc2000c02b0002 0x1dc402b882308f2 0x1240ba817702f2 0x5400483db0b52))))) (q (q (w 0x2014012802f0026 0x400280170006 0x1dc2d488288007 0x940bc88230662) (w 0x3a40098015105a 0x2014000802f0ee2 0x4c0ba8005002e 0x8fc58640078002)) (q (w 0xf6c4a18419006a 0x1c02081410012 0x16940008013000a 0x16c01980268013) (w 0xc00a81410012 0x4c002800702ee 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h95 h96 h97 h109 h111 h119 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864028 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1074,Z2020,Z3117⟩,⟨⟨Z310,Z4157,Z310,Z310⟩,(R u18 Z1299 18),Z2236,Z3528⟩,⟨Z560,Z1510,(R u57 Z2499 57),Z3805⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1813 34),Z2778,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z2060,(R (R Z3224 u125 125) u128 128)⟩,⟨Z359,(R u31 Z1342 31),Z2265,Z3613⟩,⟨Z615,Z1551,(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨(R u82 Z906 82),(R Z1874 u45 45),(R u127 (R u119 Z2843 119) 127),Z3959⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4105,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u119 Z1174 119),(R u34 Z2134 34),Z3339⟩,⟨(R u65 Z446 65),Z1404,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3682⟩,⟨(R u109 Z660 109),(R u34 (R u1 Z1669 1) 34),Z2671,Z3876⟩,⟨Z963,(R u34 Z1918 34),Z2901,Z3979⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1226 96),(R (R Z2195 u47 47) u59 59),Z3462⟩,⟨Z517,Z1444,(R u109 Z2365 109),Z3760⟩,⟨Z722,Z1765,(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u82 Z1009 82),(R (R Z1982 u47 47) u55 55),Z3003,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2028,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z334,Z4163,Z334,Z334⟩,Z1311,Z2242,Z3553⟩,⟨Z573,(R u96 Z1527 96),Z2541,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2793,Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u31 Z1137 31),Z2064,(R Z3229 u128 128)⟩,⟨(R Z375 u16 16),Z1369,Z2271,Z3637⟩,⟨Z624,(R u63 (R u31 Z1571 31) 63),(R u119 Z2627 119),Z3858⟩,⟨(R u82 Z912 82),(R u109 Z1887 109),(R u127 (R u119 Z2850 119) 127),Z3963⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4110,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u98 Z2151 98),Z3392⟩,⟨(R u65 Z452 65),(R u96 Z1421 96),Z2343,Z3688⟩,⟨Z671,(R u98 Z1736 98),Z2690,Z3881⟩,⟨Z970,(R u98 Z1936 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z262,Z4139,Z262,Z262⟩,(R u57 Z1242 57),Z2205,Z3488⟩,⟨Z522,(R Z1472 u61 61),Z2381,Z3764⟩,⟨(R u80 Z752 80),Z1781,(R u119 Z2730 119),Z3919⟩,⟨Z1023,(R u119 Z1987 119),(R Z3015 u121 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4043,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1100,Z2042,Z3197⟩,⟨Z344,(R u82 Z1323 82),Z2253,Z3579⟩,⟨(R Z587 u16 16),Z1533,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z2801,Z3947⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,Z1156,(R Z2086 u45 45),Z3323⟩,⟨Z402,(R Z1388 u95 95),Z2275,Z3652⟩,⟨(R u109 Z651 109),(R u96 Z1643 96),Z2652,Z3862⟩,⟨Z938,(R u109 Z1898 109),(R (R Z2880 u55 55) u64 64),Z3969⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1210 96),(R u98 Z2158 98),Z3436⟩,⟨Z472,(R u96 Z1427 96),Z2349,Z3718⟩,⟨Z691,(R u98 Z1742 98),Z2696,Z3900⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2965,Z3994⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4144,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3495⟩,⟨Z548,Z1490,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3787⟩,⟨(R u80 Z805 80),(R Z1794 u97 97),Z2753,Z3924⟩,⟨Z1052,Z1997,Z3086,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1113 82),Z2054,(R (R Z3201 u61 61) u64 64)⟩,⟨Z349,(R u82 Z1332 82),Z2258,Z3602⟩,⟨(R u80 Z596 80),(R u96 Z1539 96),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R u127 (R u119 Z2834 119) 127),Z3954⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,(R u119 Z1162 119),(R u34 Z2119 34),Z3331⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R (R u109 Z2324 109) u111 111),Z3661⟩,⟨Z656,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2656,Z3868⟩,⟨Z952,(R u34 Z1910 34),(R u119 Z2889 119),Z3974⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1217 96),Z2166,Z3446⟩,⟨(R Z511 u66 66),(R u96 Z1433 96),(R u109 Z2361 109),Z3724⟩,⟨(R Z695 u16 16),Z1752,Z2706,Z3907⟩,⟨(R u82 Z998 82),Z1955,(R u57 Z2971 57),Z4000⟩⟩,⟨⟨⟨Z304,Z4152,Z304,Z304⟩,(R Z1286 u121 121),Z2230,Z3505⟩,⟨Z555,(R (R Z1497 u95 95) u125 125),(R u80 Z2476 80),Z3799⟩,⟨(R u96 (R u80 Z813 80) 96),(R u34 Z1801 34),Z2761,Z3931⟩,⟨Z1064,Z2011,(R (R Z3096 u59 59) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4033,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1075,Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z320,Z4158,Z320,Z320⟩,(R u18 Z1302 18),Z2239,Z3533⟩,⟨Z562,Z1519,Z2511,Z3806⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1815 34),Z2783,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2061,(R (R Z3225 u125 125) u128 128)⟩,⟨Z365,(R u31 Z1346 31),Z2266,Z3620⟩,⟨Z618,(R u63 (R u31 Z1566 31) 63),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),(R u127 (R u119 Z2846 119) 127),Z3960⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,(R Z1176 u95 95),Z2140,Z3341⟩,⟨(R u65 Z447 65),Z1410,Z2329,Z3683⟩,⟨(R u109 Z663 109),(R u34 Z1719 34),Z2678,Z3877⟩,⟨Z964,(R u34 Z1924 34),(R Z2911 u128 128),Z3980⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1231,(R (R Z2196 u47 47) u59 59),Z3463⟩,⟨Z519,Z1447,Z2367,Z3761⟩,⟨Z724,Z1766,(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u82 Z1010 82),(R (R Z1983 u47 47) u55 55),Z3004,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1093 18),Z2030,(R Z3123 u128 128)⟩,⟨⟨Z340,Z4164,Z340,Z340⟩,(R u82 Z1316 82),Z2243,Z3564⟩,⟨Z574,(R u96 Z1528 96),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2794,Z3943⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u31 Z1140 31),(R u57 Z2067 57),Z3317⟩,⟨(R Z377 u16 16),Z1370,Z2272,Z3639⟩,⟨Z626,(R u63 (R u31 Z1572 31) 63),(R u119 Z2639 119),Z3859⟩,⟨(R u82 Z914 82),Z1888,(R u127 (R u119 Z2852 119) 127),Z3964⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1198,(R u98 Z2152 98),Z3395⟩,⟨Z455,Z1424,Z2344,Z3703⟩,⟨Z676,(R u98 Z1737 98),Z2691,Z3896⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4140,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u57 Z1251 57),(R (R Z2217 u111 111) u123 123),Z3489⟩,⟨Z541,Z1478,Z2435,Z3774⟩,⟨(R u80 Z755 80),Z1782,Z2736,Z3921⟩,⟨Z1033,Z1988,(R Z3016 u121 121),Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u82 Z1103 82),Z2045,(R (R Z3198 u61 61) u64 64)⟩,⟨Z346,(R u82 Z1325 82),Z2254,Z3582⟩,⟨(R Z588 u16 16),Z1535,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z2802,Z3949⟩⟩,⟨⟨⟨Z146,Z4081,Z146,Z146⟩,Z1158,(R u109 Z2091 109),Z3325⟩,⟨Z406,(R (R Z1389 u95 95) u123 123),(R u109 Z2309 109),Z3654⟩,⟨Z652,(R u96 (R u80 Z1644 80) 96),Z2653,Z3863⟩,⟨Z948,(R Z1901 u97 97),(R (R Z2881 u55 55) u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1213 96),(R u98 Z2160 98),Z3437⟩,⟨(R Z507 u66 66),Z1428,(R u109 Z2356 109),Z3719⟩,⟨(R Z692 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3901⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R u57 Z2966 57),Z3995⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4146,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1264,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z550,(R Z1494 u95 95),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3789⟩,⟨(R u96 (R u80 Z806 80) 96),(R Z1795 u97 97),Z2755,Z3926⟩,⟨Z1057,(R u119 Z2000 119),(R (R Z3092 u59 59) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),Z2056,Z3220⟩,⟨Z353,(R u82 Z1334 82),Z2259,Z3603⟩,⟨(R u80 Z598 80),(R u96 Z1540 96),Z2594,Z3833⟩,⟨(R u82 Z901 82),Z1855,(R u127 (R u119 Z2837 119) 127),Z3955⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4099,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1167,(R u34 Z2125 34),Z3333⟩,⟨(R u65 Z437 65),Z1394,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3670⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1663 1) 34),Z2657,Z3873⟩,⟨Z960,(R u34 Z1911 34),(R u119 Z2891 119),Z3975⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1222 96),Z2170,Z3456⟩,⟨Z512,(R u96 Z1437 96),(R u109 Z2362 109),Z3756⟩,⟨(R Z697 u16 16),Z1754,Z2707,Z3909⟩,⟨(R u82 Z999 82),Z1958,(R u57 Z2972 57),Z4002⟩⟩,⟨⟨⟨Z307,Z4153,Z307,Z307⟩,Z1288,Z2232,Z3517⟩,⟨Z556,(R (R Z1499 u95 95) u125 125),(R u80 Z2479 80),Z3800⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1802 34),Z2762,Z3933⟩,⟨Z1069,Z2014,Z3111,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z329,Z4160,Z329,Z329⟩,(R u18 Z1303 18),Z2240,Z3543⟩,⟨Z565,Z1520,(R (R Z2538 u97 97) u121 121),Z3808⟩,⟨(R u96 (R u80 Z823 80) 96),Z1824,Z2787,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u31 Z1131 31),Z2062,(R (R Z3226 u125 125) u128 128)⟩,⟨Z366,(R u31 Z1353 31),Z2268,Z3632⟩,⟨Z619,(R u63 (R u31 Z1568 31) 63),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),(R u127 (R u119 Z2847 119) 127),Z3961⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4108,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1182,(R u98 Z2145 98),Z3342⟩,⟨(R u65 Z449 65),Z1414,Z2341,Z3684⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),Z2681,Z3878⟩,⟨Z966,Z1929,(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨Z249,Z4136,Z249,Z249⟩,Z1235,Z2198,Z3464⟩,⟨Z520,(R u31 Z1449 31),Z2369,Z3762⟩,⟨(R (R Z746 u16 16) u47 47),Z1768,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u82 Z1011 82),(R (R Z1984 u47 47) u55 55),Z3010,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4041,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),Z2031,Z3177⟩,⟨⟨Z341,Z4167,Z341,Z341⟩,(R u82 Z1319 82),Z2250,Z3569⟩,⟨Z585,(R u96 Z1529 96),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2799,Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u31 Z1146 31),(R u57 Z2074 57),Z3318⟩,⟨(R Z378 u16 16),Z1375,Z2273,Z3641⟩,⟨(R Z644 u45 45),(R u63 (R u31 Z1573 31) 63),(R Z2644 u123 123),Z3860⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1892 109),(R u119 Z2855 119),Z3965⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4113,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1201,(R u98 Z2154 98),Z3397⟩,⟨Z460,(R u96 Z1425 96),Z2345,Z3708⟩,⟨Z681,(R u98 Z1739 98),Z2693,Z3897⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z283,Z4142,Z283,Z283⟩,(R u57 Z1254 57),(R Z2218 u111 111),Z3491⟩,⟨Z546,Z1479,(R (R Z2456 u47 47) u64 64),Z3784⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R u119 Z2742 119),Z3922⟩,⟨Z1044,(R u119 Z1990 119),Z3071,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1107 82),Z2051,(R (R Z3199 u61 61) u64 64)⟩,⟨Z347,(R u82 Z1328 82),Z2255,Z3596⟩,⟨(R Z590 u16 16),Z1536,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2804,Z3950⟩⟩,⟨⟨⟨Z158,Z4085,Z158,Z158⟩,(R u119 Z1159 119),(R u109 Z2103 109),Z3327⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u109 Z2311 109),Z3656⟩,⟨(R u109 Z653 109),(R u96 (R u80 Z1646 80) 96),Z2654,Z3864⟩,⟨Z949,Z1905,(R (R Z2883 u55 55) u64 64),Z3972⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1214,(R u98 Z2161 98),Z3439⟩,⟨(R Z509 u66 66),Z1429,(R u109 Z2357 109),Z3721⟩,⟨(R Z693 u16 16),Z1746,Z2699,Z3902⟩,⟨(R u18 Z986 18),(R u98 Z1948 98),(R u57 Z2968 57),Z3996⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,Z1273,Z2223,Z3498⟩,⟨Z551,(R (R Z1495 u95 95) u125 125),(R (R Z2461 u16 16) u64 64),Z3791⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1798 u97 97),Z2756,Z3928⟩,⟨Z1058,(R u119 Z2003 119),(R (R Z3093 u59 59) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨Z113,Z4051,Z113,Z113⟩,(R u82 Z1119 82),Z2057,Z3221⟩,⟨Z354,Z1337,Z2261,Z3606⟩,⟨(R u80 Z604 80),(R u96 Z1541 96),Z2597,Z3835⟩,⟨(R u82 Z902 82),Z1856,(R u127 (R u119 Z2840 119) 127),Z3956⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4101,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u119 Z1168 119),(R u34 Z2126 34),Z3335⟩,⟨(R u65 Z440 65),Z1397,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3672⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),Z2664,Z3874⟩,⟨Z961,(R u34 Z1912 34),(R u119 Z2892 119),Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1223 96),(R (R Z2191 u47 47) u59 59),Z3458⟩,⟨Z513,(R u96 Z1438 96),(R u109 Z2363 109),Z3758⟩,⟨(R u80 Z701 80),Z1763,Z2710,Z3911⟩,⟨(R u82 Z1000 82),Z1959,Z2977,Z4006⟩⟩,⟨⟨⟨Z308,Z4154,Z308,Z308⟩,(R u18 Z1290 18),Z2233,Z3524⟩,⟨Z557,Z1500,(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1803 34),Z2767,Z3934⟩,⟨Z1071,Z2018,Z3112,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1087 18),Z2027,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z332,Z4161,Z332,Z332⟩,(R u18 Z1306 18),Z2241,Z3546⟩,⟨Z569,(R Z1521 u32 32),(R (R Z2539 u97 97) u121 121),Z3813⟩,⟨(R u80 Z825 80),(R u98 Z1826 98),Z2788,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u31 Z1134 31),Z2063,(R (R Z3227 u125 125) u128 128)⟩,⟨Z369,(R Z1365 u59 59),Z2269,Z3633⟩,⟨Z620,(R u63 (R u31 Z1569 31) 63),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 Z910 82),(R u109 Z1886 109),(R u127 (R u119 Z2849 119) 127),Z3962⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,(R u98 Z2148 98),Z3380⟩,⟨(R u65 Z450 65),(R Z1415 u32 32),Z2342,Z3686⟩,⟨Z665,(R u98 Z1735 98),Z2682,Z3879⟩,⟨Z967,(R u98 Z1932 98),(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨Z261,Z4137,Z261,Z261⟩,(R u57 Z1239 57),Z2200,Z3467⟩,⟨Z521,(R u31 Z1459 31),Z2375,Z3763⟩,⟨(R u80 Z751 80),Z1770,(R u119 Z2729 119),Z3917⟩,⟨Z1021,Z1985,(R Z3013 u121 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1095 18),Z2039,Z3196⟩,⟨Z343,(R u82 Z1322 82),Z2252,Z3570⟩,⟨(R Z586 u16 16),(R u96 Z1530 96),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2800,Z3945⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R Z1152 u55 55),(R u57 Z2080 57),Z3319⟩,⟨(R Z379 u16 16),Z1381,Z2274,Z3644⟩,⟨(R u109 Z648 109),(R (R u31 Z1574 31) u32 32),Z2647,Z3861⟩,⟨Z917,(R u109 Z1893 109),Z2859,Z3967⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1203 u32 32),(R u98 Z2157 98),Z3399⟩,⟨Z471,(R u96 Z1426 96),Z2348,Z3716⟩,⟨Z690,(R u98 Z1740 98),Z2695,Z3899⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4143,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1256,(R (R Z2219 u111 111) u123 123),Z3493⟩,⟨Z547,Z1481,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3786⟩,⟨(R u80 Z804 80),Z1792,(R Z2751 u125 125),Z3923⟩,⟨Z1051,(R u119 Z1996 119),Z3085,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2053,(R (R Z3200 u61 61) u64 64)⟩,⟨Z348,(R u82 Z1329 82),Z2257,Z3601⟩,⟨(R Z591 u16 16),(R u96 Z1538 96),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,Z2805,Z3952⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1161,(R (R Z2114 u97 97) u121 121),Z3328⟩,⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3658⟩,⟨(R u109 Z654 109),(R u96 (R u80 Z1649 80) 96),Z2655,Z3866⟩,⟨Z951,(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64),Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1216 96),(R u98 Z2163 98),Z3445⟩,⟨(R Z510 u66 66),(R u96 Z1432 96),(R u109 Z2358 109),Z3722⟩,⟨(R Z694 u16 16),Z1751,Z2700,Z3906⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),(R u57 Z2969 57),Z3999⟩⟩,⟨⟨⟨Z302,Z4151,Z302,Z302⟩,(R Z1285 u121 121),Z2229,Z3500⟩,⟨Z554,(R (R Z1496 u95 95) u125 125),(R u80 Z2474 80),Z3794⟩,⟨(R u96 (R u80 Z811 80) 96),Z1799,Z2757,Z3929⟩,⟨Z1063,(R Z2006 u111 111),(R (R Z3094 u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4053,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1120 82),Z2059,Z3222⟩,⟨Z356,Z1341,Z2262,Z3609⟩,⟨Z611,(R u96 Z1542 96),Z2604,Z3837⟩,⟨(R u82 Z903 82),Z1868,(R u127 (R u119 Z2841 119) 127),Z3957⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4103,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1171 119),(R u34 Z2128 34),Z3337⟩,⟨(R u65 Z443 65),Z1402,(R (R u109 Z2327 109) u125 125),Z3680⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1668 1) 34),Z2665,Z3875⟩,⟨Z962,(R u34 Z1916 34),Z2897,Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1225 96),(R (R Z2193 u47 47) u59 59),Z3460⟩,⟨Z516,(R u96 Z1439 96),(R u109 Z2364 109),Z3759⟩,⟨Z704,Z1764,(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨(R u82 Z1007 82),(R (R Z1979 u47 47) u55 55),Z2978,Z4007⟩⟩,⟨⟨⟨Z309,Z4156,Z309,Z309⟩,(R u18 Z1293 18),Z2235,Z3525⟩,⟨Z558,Z1506,Z2488,Z3803⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1810 34),Z2768,Z3935⟩,⟨Z1072,Z2019,Z3113,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
