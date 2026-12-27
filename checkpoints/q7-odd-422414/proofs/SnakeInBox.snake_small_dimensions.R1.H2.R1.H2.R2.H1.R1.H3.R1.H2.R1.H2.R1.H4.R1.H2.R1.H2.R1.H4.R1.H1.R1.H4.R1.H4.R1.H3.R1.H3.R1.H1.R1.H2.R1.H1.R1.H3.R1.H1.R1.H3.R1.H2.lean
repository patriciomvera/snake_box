import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2566906 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879702701) (lf 119311441764505) (lf 113259361976336)) (node (lf 7600842263877932630150) (lf 4501284810151336230954) (lf 827491) (lf 14362001462)) (node (lf 102814874558611) (lf 14228750536) (lf 549502933931933778) (lf 102814874558611)) (node (lf 127005338443943) (lf 123709085573325) (lf 139104664395965) (lf 127005338443943))) (node (node (lf 13355835527) (lf 32439284441139) (lf 14832787611) (lf 123155503644696)) (node (lf 14161191059) (lf 68723570860061) (lf 15503777959) (lf 113262583201856)) (node (lf 121506572230805) (lf 14027399367) (lf 66528306159669) (lf 121506572230805)) (node (lf 15637749897) (lf 1728595) (lf 909375) (lf 15637749897))) (node (node (lf 10403029131) (lf 16443220149) (lf 16980353237) (lf 138548935098396)) (node (lf 954862087519248530) (lf 139101174472861) (lf 15235375275) (lf 126457662455886)) (node (lf 18143888220177) (lf 1695947) (lf 2040039) (lf 18143888220177)) (node (lf 11879686315) (lf 16443416787) (lf 3178789) (lf 11879686315))) (node (node (lf 43433863536651) (lf 136902151184565) (lf 1843297) (lf 11677384750)) (node (lf 84122774184073) (lf 4722659250934311747616) (lf 7449927759) (lf 16912449637)) (node (lf 1466531) (lf 4058707078566841499662) (lf 16711884985) (lf 1466531)) (node (lf 4058562945234340462606) (lf 14564384967) (lf 3342691) (lf 4058562945234340462606)))) (node (node (node (lf 1204363) (lf 106114751783057) (lf 119311441666201) (lf 133050571571216)) (node (lf 114910844559501) (lf 103916399583387) (lf 1892455) (lf 16241279030)) (node (lf 12550643867) (lf 118211393167559) (lf 16443662563) (lf 12550643867)) (node (lf 1035920284480454790) (lf 14027448521) (lf 139104597278908) (lf 1035920284480454790))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 120960373571738) (lf 138548666662936)) (node (lf 12013756563) (lf 106115557187757) (lf 13282128667113555558440) (lf 133053792796736)) (node (lf 846763051944411276) (lf 15638077641) (lf 139104664576213) (lf 846763051944411276)) (node (lf 10994466657705893576714) (lf 118211795902611) (lf 8658067553) (lf 10994466657705893576714))) (node (node (lf 11476885643) (lf 279253966913847318) (lf 16980353181) (lf 12886237248)) (node (lf 47832446984211) (lf 9298010295745849426076) (lf 129757540335786) (lf 123159664394326)) (node (lf 53328528777233) (lf 6241755211) (lf 1892567) (lf 53328528777233)) (node (lf 12685025453) (lf 14564368533) (lf 3244331) (lf 12685025453))) (node (node (lf 113809185431691) (lf 136902151184537) (lf 4722803383716721328160) (lf 113261375242286)) (node (lf 828746454143238280) (lf 106115490054320) (lf 15906709713) (lf 136355683172466)) (node (lf 1417379) (lf 113813078204559) (lf 8389615731) (lf 1417379)) (node (lf 96768768688270) (lf 14430036119) (lf 3285391) (lf 96768768688270)))) (node (node (node (lf 1105927) (lf 12953460909) (lf 136903762026649) (lf 10939990040)) (node (lf 936845489248256136) (lf 103366643826842) (lf 15638257891) (lf 12482797626)) (node (lf 1269899) (lf 127007083520135) (lf 134706483585203) (lf 1269899)) (node (lf 12416524455) (lf 15101206733) (lf 1056891) (lf 12416524455))) (node (node (lf 110512261177481) (lf 1089970077883973778) (lf 1810525) (lf 102265050841116)) (node (lf 15944596496403) (lf 139100906021045) (lf 16712016073) (lf 14362001475)) (node (lf 990895282651824268) (lf 15638012041) (lf 139104933028021) (lf 990895282651824268)) (node (lf 102816082649227) (lf 14430134419) (lf 8657838145) (lf 102816082649227))) (node (node (lf 24740957921293) (lf 66524279136309) (lf 123709890863261) (lf 14362001443)) (node (lf 118207768879251) (lf 4362592303) (lf 2072813) (lf 136353804124246)) (node (lf 53330676293657) (lf 14832771277) (lf 576527280542384184) (lf 53330676293657)) (node (lf 15906349229) (lf 1761367) (lf 3178821) (lf 15906349229))) (node (node (lf 11745239183) (lf 1116994424494424216) (lf 15101296856) (lf 126455514972206)) (node (lf 972878684850667656) (lf 581699) (lf 15839592656) (lf 972878684850667656)) (node (lf 1482925) (lf 114363102445710) (lf 68727732084829) (lf 1482925)) (node (lf 35737416622125) (lf 53332287348809) (lf 3219847) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 11879653521) (lf 136903761928345) (lf 105563317338136)) (node (lf 5570224147) (lf 35738222026805) (lf 15638257831) (lf 126456320278586)) (node (lf 1286173) (lf 963883583378350214) (lf 133605898215603) (lf 1286173)) (node (lf 11879653513) (lf 123709085524113) (lf 1007727) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 15101305045) (lf 123155772080156)) (node (lf 117108525670547) (lf 106115557138589) (lf 1117020816129196200) (lf 16912449603)) (node (lf 1261718) (lf 13893214411) (lf 1117027414004367540) (lf 1261718)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 3326211) (lf 6862972516324592599178))) (node (node (lf 918828892453707914) (lf 66524279136297) (lf 9298167940976408625308) (lf 16241680498)) (node (lf 14429642899) (lf 1581121) (lf 16980484269) (lf 133055940280416)) (node (lf 417827) (lf 14832738445) (lf 16712114393) (lf 417827)) (node (lf 61026049810471) (lf 423386749323591702) (lf 3318163) (lf 61026049810471))) (node (node (lf 11745222791) (lf 67624059232299) (lf 13060754226330580041762) (lf 12482723894)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 129757943038128) (lf 10537361555)) (node (lf 56628540153895) (lf 53331750412361) (lf 4722929499901061201980) (lf 56628540153895)) (node (lf 35737416622097) (lf 66526963769429) (lf 95667175669776) (lf 35737416622097))))) (node (node (node (node (lf 1138823) (lf 106114751783081) (lf 123709622509769) (lf 117657408552976)) (node (lf 1187857) (lf 4501284810151336230938) (lf 860261) (lf 15033172022)) (node (lf 10537361555) (lf 1630279) (lf 549502933931933746) (lf 10537361555)) (node (lf 127004935774343) (lf 14027448525) (lf 139104127525053) (lf 127004935774343))) (node (node (lf 11208417415) (lf 32439284424723) (lf 14832722075) (lf 126454038577176)) (node (lf 10403111059) (lf 68723839311925) (lf 1044962122311188646) (lf 117660629778496)) (node (lf 103914386186381) (lf 14564270279) (lf 112434676543674628493180980) (lf 103914386186381)) (node (lf 1400875) (lf 63227757764691) (lf 778303) (lf 1400875))) (node (node (lf 10403045515) (lf 31339772796967) (lf 14832803997) (lf 11678277678)) (node (lf 1237015) (lf 139100905971869) (lf 15839543498) (lf 133054732320846)) (node (lf 35736342732825) (lf 13893197963) (lf 2040023) (lf 35736342732825)) (node (lf 12684992683) (lf 14295916693) (lf 3227941) (lf 12684992683))) (node (node (lf 43433863536647) (lf 136901614280857) (lf 4722803383716721393744) (lf 102266258800686)) (node (lf 101715094462613) (lf 4722659250934311682080) (lf 7449927727) (lf 133056342933606)) (node (lf 1859747) (lf 4058707078566841466894) (lf 136905641238745) (lf 1859747)) (node (lf 97318524510351) (lf 14430134471) (lf 3211625) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 12953460911) (lf 136903762043033) (lf 136349106503696)) (node (lf 792713258540826760) (lf 102816351084699) (lf 495453140528414758) (lf 16643981366)) (node (lf 12550627475) (lf 127007486189767) (lf 16443662547) (lf 12550627475)) (node (lf 3825606697) (lf 15101206735) (lf 139104060407996) (lf 3825606697))) (node (node (lf 92918464454791) (lf 133603213615283) (lf 14765670554) (lf 10940022812)) (node (lf 14161240211) (lf 106115557187741) (lf 16712016103) (lf 136352327729216)) (node (lf 990878240020267148) (lf 14027399305) (lf 139104664576181) (lf 990878240020267148)) (node (lf 102816082665643) (lf 16309199059) (lf 8658067521) (lf 102816082665643))) (node (node (lf 13624369291) (lf 279253416822489110) (lf 139103322218709) (lf 1335363)) (node (lf 47832446984199) (lf 9298023808193998979228) (lf 15168258218) (lf 14362124374)) (node (lf 53330676293661) (lf 14027432139) (lf 136355684073686) (lf 53330676293661)) (node (lf 11879686285) (lf 16443482325) (lf 3309867) (lf 11879686285))) (node (node (lf 9731956871) (lf 136901614182553) (lf 4722803383716452892704) (lf 117659421818926)) (node (lf 972861642219094152) (lf 12953551032) (lf 15906709681) (lf 138554706460786)) (node (lf 1482915) (lf 114363102478534) (lf 8389615675) (lf 1482915)) (node (lf 96768768655502) (lf 972895731106496662) (lf 3342709) (lf 96768768655502)))) (node (node (node (lf 1543626759) (lf 11879686289) (lf 136904298930377) (lf 95667712540696)) (node (lf 936845489248239752) (lf 103366643761306) (lf 128108608643271) (lf 113262180548666)) (node (lf 1532059) (lf 127008023109831) (lf 16309313747) (lf 1532059)) (node (lf 11342766217) (lf 123709085556881) (lf 1056879) (lf 11342766217))) (node (node (lf 110512261243017) (lf 12416622771) (lf 68725987057749) (lf 105563585773596)) (node (lf 29139004497941) (lf 103916399599773) (lf 16712016041) (lf 15033172035)) (node (lf 10403111055) (lf 8560262142083443769480) (lf 139104664330421) (lf 10403111055)) (node (lf 12550791339) (lf 16309182611) (lf 3162371) (lf 12550791339))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 139103322218653) (lf 14362632278)) (node (lf 10268893319) (lf 4228341815) (lf 1941709) (lf 138552827412566)) (node (lf 53330676293649) (lf 15906513101) (lf 576527280542253112) (lf 53330676293649)) (node (lf 1433647) (lf 48934106587207) (lf 3195205) (lf 1433647))) (node (node (lf 13892722831) (lf 1531963) (lf 15101296848) (lf 133052584837166)) (node (lf 972878684850651272) (lf 614467) (lf 15839592624) (lf 972878684850651272)) (node (lf 98967590600866) (lf 113813011087502) (lf 68727732084797) (lf 98967590600866)) (node (lf 26941189365777) (lf 66526963769431) (lf 83572547584016) (lf 26941189365777)))) (node (node (node (lf 11208302727) (lf 12953460881) (lf 9150593986187843240136) (lf 10201096216)) (node (lf 5570256915) (lf 35738222026797) (lf 128108608413863) (lf 133053390143546)) (node (lf 3394471143134332141588) (lf 1035941177416278150) (lf 1099011914909499570) (lf 3394471143134332141588)) (node (lf 15637815465) (lf 14027399313) (lf 1007711) (lf 15637815465))) (node (node (lf 5033287691) (lf 12416622741) (lf 15101305037) (lf 126454307012636)) (node (lf 99516339658901) (lf 139101174472885) (lf 15906660555) (lf 117661569302606)) (node (lf 1261710) (lf 13893214411) (lf 1135041812513849524) (lf 1261710)) (node (lf 3288703019) (lf 7852499029) (lf 3350935) (lf 3288703019))) (node (node (lf 1171471) (lf 66524279136281) (lf 6510338135) (lf 16644333688)) (node (lf 14429642887) (lf 35738222010417) (lf 16980484301) (lf 136354475212896)) (node (lf 811043) (lf 1695823) (lf 16712114361) (lf 811043)) (node (lf 4058562945784431853606) (lf 423386749323493398) (lf 3162467) (lf 4058562945784431853606))) (node (node (lf 13892706439) (lf 67624059232283) (lf 13060808269526108487714) (lf 12885426230)) (node (lf 10537361547) (lf 1679561) (lf 1990771) (lf 10537361547)) (node (lf 30239724199943) (lf 53331750412305) (lf 4722929499900524331068) (lf 30239724199943)) (node (lf 35737416605713) (lf 66526963769417) (lf 9664118800) (lf 35737416605713))))) (node (node (node (node (lf 1204359) (lf 97318524493969) (lf 136904298930391) (lf 123154966773776)) (node (lf 97316511015053) (lf 4501284810151336165402) (lf 893029) (lf 827446)) (node (lf 102814874558603) (lf 47834058006599) (lf 549502933931802674) (lf 102814874558603)) (node (lf 127005338427527) (lf 114912858316945) (lf 139104597410012) (lf 127005338427527))) (node (node (lf 13355901063) (lf 63225878470707) (lf 14161633435) (lf 133051108442136)) (node (lf 12013723795) (lf 68723839311901) (lf 1908841) (lf 123158187999296)) (node (lf 121508719730837) (lf 15638012103) (lf 112434676557187076642734132) (lf 121508719730837)) (node (lf 32438747504683) (lf 63227757748243) (lf 576527829895462974) (lf 32438747504683))) (node (node (lf 11476787339) (lf 279253966913945638) (lf 16980353229) (lf 1335350)) (node (lf 30238247673875) (lf 139100905906333) (lf 15839543466) (lf 136353267253326)) (node (lf 53328528777241) (lf 13893197963) (lf 1990887) (lf 53328528777241)) (node (lf 11611234445) (lf 14832836821) (lf 3309861) (lf 11611234445))) (node (node (lf 9731956875) (lf 106115288604825) (lf 3579091739248066953248) (lf 105564793733166)) (node (lf 119307280507029) (lf 4722659250934043246624) (lf 7449731119) (lf 136354877866086)) (node (lf 10773348927599370633250) (lf 4058707078016750108686) (lf 136905641107641) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 118211661586583) (lf 3244397) (lf 97318524477583)))) (node (node (node (lf 1335443) (lf 11879702673) (lf 136904298930389) (lf 138548129792016)) (node (lf 936828446616682632) (lf 846779546229620890) (lf 495453140528185382) (lf 16912449590)) (node (lf 1269907) (lf 113812943986823) (lf 16443662515) (lf 1269907)) (node (lf 7046897705) (lf 123709085573265) (lf 1139544861982818492) (lf 7046897705))) (node (node (lf 92919001325703) (lf 133603213598867) (lf 14765605018) (lf 95667980976156)) (node (lf 14161436819) (lf 139101174472891) (lf 15638257865) (lf 138551351017536)) (node (lf 990895282651873428) (lf 15638143177) (lf 134706483601589) (lf 990895282651873428)) (node (lf 11745468587) (lf 14295916691) (lf 8658034785) (lf 11745468587))) (node (node (lf 13624500363) (lf 1515577) (lf 123709890928797) (lf 13825064995)) (node (lf 10256777027746147745798) (lf 4362592315) (lf 1941613) (lf 126458199326806)) (node (lf 35736342700049) (lf 14832738507) (lf 2039929) (lf 35736342700049)) (node (lf 15906250925) (lf 14832803989) (lf 3277107) (lf 15906250925))) (node (node (lf 96216999387271) (lf 1116998273120764072) (lf 123709890961617) (lf 123156980039726)) (node (lf 972878684850667668) (lf 12953551024) (lf 15906513073) (lf 138555109113976)) (node (lf 1417385) (lf 936862535504150670) (lf 8255332411) (lf 1417385)) (node (lf 96218677297294) (lf 1777753) (lf 3252619) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 106114751733905) (lf 123709622395033) (lf 10200989720)) (node (lf 1812127763) (lf 102816283967642) (lf 128108608643239) (lf 117660227125306)) (node (lf 12550627475) (lf 118211393151111) (lf 16309313715) (lf 12550627475)) (node (lf 15637749927) (lf 14027432081) (lf 1056863) (lf 15637749927))) (node (node (lf 756688309946753158) (lf 12685058227) (lf 68725987057741) (lf 113260167282716)) (node (lf 86321931657363) (lf 139100906021037) (lf 15638012073) (lf 15435874371)) (node (lf 10335993998) (lf 1663051) (lf 1135043461982863572) (lf 10335993998)) (node (lf 11745452171) (lf 1089988771796639890) (lf 3227907) (lf 11745452171))) (node (node (lf 95118293082253) (lf 35737953558553) (lf 139103053717661) (lf 15033720928)) (node (lf 14429659287) (lf 4228341807) (lf 1941677) (lf 15033213024)) (node (lf 319523) (lf 14027432077) (lf 576527279736946744) (lf 319523)) (node (lf 26941189349415) (lf 52232641470487) (lf 3227973) (lf 26941189349415))) (node (node (lf 11745222795) (lf 33539064487979) (lf 15101264080) (lf 136351119769646)) (node (lf 1269787) (lf 680003) (lf 15839396016) (lf 1269787)) (node (lf 1368103) (lf 1712209) (lf 4722929499901061333084) (lf 1368103)) (node (lf 35737416622121) (lf 53332287348761) (lf 85771570872336) (lf 35737416622121)))) (node (node (node (lf 10134610055) (lf 7084346957107568115856) (lf 9150562459341049888920) (lf 113259898847256)) (node (lf 10134659219) (lf 35738222026781) (lf 15504007367) (lf 136351925076026)) (node (lf 3394471143134332141580) (lf 1035945575462789254) (lf 2007157) (lf 3394471143134332141580)) (node (lf 12416524425) (lf 15101206673) (lf 1007679) (lf 12416524425))) (node (node (lf 2885902347) (lf 16443187381) (lf 16980386013) (lf 133051376877596)) (node (lf 117108525703317) (lf 106115557073053) (lf 15906660523) (lf 123159127523406)) (node (lf 1228942) (lf 1679563) (lf 1135043461982617780) (lf 1228942)) (node (lf 4094042157) (lf 14564368595) (lf 3162391) (lf 4094042157))) (node (node (lf 25839664226311) (lf 66524816023577) (lf 6510338127) (lf 16912449571)) (node (lf 963853893275631750) (lf 2398355985748246003744) (lf 16980484269) (lf 138553498501216)) (node (lf 1368227) (lf 61028331806791) (lf 16712016089) (lf 1368227)) (node (lf 4058562945784431853582) (lf 423386199232135190) (lf 3260771) (lf 4058562945784431853582))) (node (node (lf 113811198697607) (lf 32439015923739) (lf 16309346531) (lf 548918)) (node (lf 12550643867) (lf 1745097) (lf 64329148424243) (lf 12550643867)) (node (lf 56628540203047) (lf 53331750395921) (lf 139104664527069) (lf 56628540203047)) (node (lf 106114751783085) (lf 66526963769369) (lf 102264245534736) (lf 106114751783085))))) (node (node (node (node (lf 1335431) (lf 11879702697) (lf 123709622509721) (lf 126453501706256)) (node (lf 114908697059469) (lf 4501284809600976371738) (lf 958565) (lf 15435874358)) (node (lf 10537361547) (lf 56630687948871) (lf 549502383035138098) (lf 10537361547)) (node (lf 783718705347707014) (lf 123709085573321) (lf 139104597409980) (lf 783718705347707014))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 14765670602) (lf 136349643374616)) (node (lf 14161207443) (lf 106115557187765) (lf 66527500754985) (lf 126456722931776)) (node (lf 121508719730829) (lf 14564335817) (lf 139104933028083) (lf 121508719730829)) (node (lf 32438747488267) (lf 14430150867) (lf 8658067577) (lf 32438747488267))) (node (node (lf 13624270987) (lf 279253966913945622) (lf 14832738461) (lf 12483584058)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 15839346858) (lf 138552290541646)) (node (lf 35736342732817) (lf 1663115) (lf 1990871) (lf 35736342732817)) (node (lf 15906218155) (lf 16443449557) (lf 3326245) (lf 15906218155))) (node (node (lf 96216999387275) (lf 136902151184553) (lf 4722803383716721393696) (lf 11677491246)) (node (lf 119309428007061) (lf 106115557171377) (lf 1648378493358686254) (lf 138553901154406)) (node (lf 1384611) (lf 114912858300559) (lf 1121530463204868280) (lf 1384611)) (node (lf 96768768688294) (lf 14430134423) (lf 3211631) (lf 96768768688294)))) (node (node (node (lf 89070240874630) (lf 106114751766673) (lf 123709622493337) (lf 85772107743256)) (node (lf 936845489248256140) (lf 103366643826858) (lf 495452590436827174) (lf 105565599039546)) (node (lf 12550627467) (lf 118210990497927) (lf 134706483716307) (lf 12550627467)) (node (lf 11879653543) (lf 14027448465) (lf 1139544861982818492) (lf 11879653543))) (node (node (lf 92919001391241) (lf 837768498751226002) (lf 14094516378) (lf 10469425180)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 15638257833) (lf 13825065027)) (node (lf 990895282651873420) (lf 14564270217) (lf 139104933028053) (lf 990895282651873420)) (node (lf 12550774955) (lf 16309215443) (lf 8658034753) (lf 12550774955))) (node (node (lf 15944059559947) (lf 35737953558581) (lf 139103322218701) (lf 13825761358)) (node (lf 10268893331) (lf 4362592311) (lf 1639370194458083372) (lf 133055269191766)) (node (lf 53328528744465) (lf 15906480331) (lf 576527280542384216) (lf 53328528744465)) (node (lf 12684992653) (lf 16443416725) (lf 3350935) (lf 12684992653))) (node (node (lf 113809185431687) (lf 1116998273120764056) (lf 123709823844560) (lf 11677769774)) (node (lf 7969822186296669536392) (lf 12953518256) (lf 15638077617) (lf 7969822186296669536392)) (node (lf 1482921) (lf 114363102478478) (lf 2072701) (lf 1482921)) (node (lf 1450033) (lf 53332287348821) (lf 3187075) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 12953460905) (lf 136904298930329) (lf 102264782405656)) (node (lf 3422740499) (lf 1548349) (lf 15638257863) (lf 123157785346106)) (node (lf 12550627467) (lf 127007486173319) (lf 16309182643) (lf 12550627467)) (node (lf 12416589993) (lf 15101206729) (lf 1056831) (lf 12416589993))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 68725987057693) (lf 117658213859356)) (node (lf 99516339626131) (lf 139100906021021) (lf 136904835670185) (lf 16643981379)) (node (lf 10335993998) (lf 1486229663507824650) (lf 1135043461982863540) (lf 10335993998)) (node (lf 12550758539) (lf 1744981) (lf 3293443) (lf 12550758539))) (node (node (lf 918828891648401546) (lf 66524816023607) (lf 139103053652125) (lf 15436374118)) (node (lf 118207768879239) (lf 4228309039) (lf 16980484301) (lf 126458870415456)) (node (lf 352291) (lf 15906611405) (lf 16712114409) (lf 352291)) (node (lf 61026184060967) (lf 423386749323591750) (lf 3162443) (lf 61026184060967))) (node (node (lf 13892706443) (lf 67624059232307) (lf 1859683) (lf 138550143057966)) (node (lf 1270030489893355530) (lf 811075) (lf 15570960560) (lf 1270030489893355530)) (node (lf 30239724216359) (lf 53331750412365) (lf 4722929499901061333052) (lf 30239724216359)) (node (lf 26941189333009) (lf 66526426882073) (lf 10939924496) (lf 26941189333009)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 14832787659) (lf 117657945423896)) (node (lf 10403094675) (lf 68723839311931) (lf 15504007335) (lf 138550948364346)) (node (lf 86322065875085) (lf 1646665) (lf 68727597867123) (lf 86322065875085)) (node (lf 15637881001) (lf 8265082710607389065360) (lf 909407) (lf 15637881001))) (node (node (lf 9597722763) (lf 12685058197) (lf 15101304989) (lf 136349911810076)) (node (lf 954862087250813074) (lf 139101174472877) (lf 15906463915) (lf 13825253454)) (node (lf 10335993998) (lf 13758980235) (lf 2040051) (lf 10335993998)) (node (lf 7315365933) (lf 14832804051) (lf 3244315) (lf 7315365933))) (node (node (lf 43433863553039) (lf 106115288703129) (lf 6376054863) (lf 16912769148)) (node (lf 1253401) (lf 4722659250934311747632) (lf 15906480301) (lf 16643981413)) (node (lf 1400995) (lf 4058707078566841499718) (lf 16712016057) (lf 1400995)) (node (lf 4058562945784431820814) (lf 14564384979) (lf 3309923) (lf 4058562945784431820814))) (node (node (lf 13892968591) (lf 67623924949035) (lf 133056343859362) (lf 13825065014)) (node (lf 1286299) (lf 1745101) (lf 63228563054643) (lf 1286299)) (node (lf 96218610196615) (lf 53331750363153) (lf 139104664527037) (lf 96218610196615)) (node (lf 97318524526737) (lf 123709622509781) (lf 105562780467216) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb92377c3270601 0x5f424746f183f2 0xe161c2836e8de7 0x1982204c4090601) (w 0x91237ac2d1059e 0x109a37bc2cf04ae 0x11c00746f98682 0xd2c37746fb803a)) (q (w 0x1bfe18183d68dfb 0x76a380c1b303d9 0xdd4235470382fa 0x1c1e0d181da8e0b) (w 0x4ea384c0f90275 0x4f2385c13d0146 0xb3c33c470d81a6 0xfcc235470f859a))) (q (q (w 0x584116800e8e23 0x1c5614f82de8e27 0x1ab238bc01b0071 0x13c238cc6a5087a) (w 0xb04097471b89a2 0x11cc1de86fc8e3b 0x1c7e216842b08e2 0x1a7a390c4d10985)) (q (w 0x5ca391c6ad0556 0x105423a472584be 0xb0415b868e8e4f 0xe2c23a47238e46) (w 0x1cae06a813c8e53 0x19ac396c0d50271 0x1cc603f813a8e5f 0x1d4399c653001d)))) (q (q (q (w 0x198403f867e8e6b 0x191403a800e8e6f 0xb3417147398cc2 0x1cf61cb84748e77) (w 0x1cfe0818107001d 0x1d0634785b10d2d 0x1cfa3a1c5ab0db9 0x1d16084873f8c8e)) (q (w 0x3a3a3c65f001d 0x195400747498c92 0x1d36323800e8e97 0x112c3a7c3870601) (w 0x1d462388475089e 0x3a3a7c43b0e9d 0xe0423947538762 0x10542078301089e))) (q (q (w 0x112c18047558ea2 0x7341764757889e 0x1c923acc2bf0b16 0x1004204472584ca) (w 0x1d2c03b86bc8803 0x1aec03b800e8813 0x1026204845b0ca6 0x1d6e22e845f0d91)) (q (w 0x1d4c21744098812 0x1d7612682488ea7 0x1d7e352845b0d45 0x1a843b0c3810601) (w 0x1d96088800e8ec7 0x117c3298767821a 0x1dae322800e8ed3 0xafc3b6c1fd05d9))))) (q (q (q (q (w 0x1a0412b86d08edf 0x111418047718d46 0x1a041f9868a8ee7 0x1fc09f47758d06) (w 0x1de621c83008eef 0x43c3bdc0770275 0x19fc3aa868c8efb 0xab432f87248eab)) (q (w 0xaa4392477f8552 0x7a2322c6790c8a 0x7f4331478180fe 0x191c33c872505ae) (w 0x1e0e2b485788c8f 0xbe23c2c65302e5 0x58414745d18ba2 0x5ca392c72502be))) (q (q (w 0x16ec2e3465f8cbe 0x29c21545bb82ca 0x1e1e03a813a8b8f 0x1d2416b810f0cca) (w 0x4e23c4c68f0cf6 0x1e36085878b819e 0xa4a3c4c68f0f12 0x116c34a478f822e)) (q (w 0x1dc3a447918d2e 0x1e5635083b10f27 0x4fa3cbc1b303cd 0x1a823ccc10f00ea) (w 0xb5c33247938f26 0x1e7610582e88f37 0x4e23cfc47d0989 0x43400747a1821a)))) (q (q (q (w 0x1e9622d84688f47 0x1e9e2d585a70d55 0x1b6a3d4c38b0d8d 0x1aaa3d5c5a90b4e) (w 0x1b6a3d6c6a50b5a 0x1eb63d685b10b5e 0x1ebe34185ad0d15 0xafc3d8c21105d9)) (q (w 0xf3409280c08f67 0xd341804125847e 0x4923dac47306d6 0xa743204125813a) (w 0x15a42d247b7853e 0x18f414e869a8f73 0x1ef627286a08f77 0x190c00747bf8cca))) (q (q (w 0x1da408687928f83 0xf3409080c08ed3 0x13843664121813e 0x193c00743cd8d76) (w 0x1b5c2d686e48f87 0x13cc19484b88f8b 0xcb427b47c789ea 0xfcc33a47c9864e)) (q (w 0x65c17647cb8cd6 0x8f42ad826f04e2 0x1f3628f855284df 0xdc23e7c0c70491) (w 0xa9417047d1862e 0x5b40b882708fa7 0x1f5e11282828fab 0x4ea3ecc1130521)))))) (q (q (q (q (q (w 0x36409c47db808a 0x1f7e1fe85528fbb 0xdca3f0c2250a05 0x3e409c47e3862a) (w 0x1f9e11c82c88fcb 0x1fa606d80d9001d 0x1fae2a485470dc5 0x1fac36685450d9d)) (q (w 0x1fb615082848fd7 0x4ec05180db0ec9 0x8e41484765827a 0x44c09d47ef8466) (w 0x1fce06c87a08fe3 0x92a3fac2a10af5 0x17bc2d947f7844a 0x16ce0b280010b82))) (q (q (w 0xa523fcc4a50aa1 0xd9c27b47fb8226 0x14141ea82468ffb 0x1b421eac5a30b36) (w 0x1b3428f87ff8a82 0x152a400c7eb0da6 0xf24060480389f6 0x201619780368183)) (q (w 0x1b42403c01d0271 0x1b32404c6e50a92 0x202640485410a86 0x202e29f85430d9d) (w 0x202c37485470da1 0x203e190831c901b 0x2046001800901b9 0x1f7a409c0ff0275)))) (q (q (q (w 0x204409f47df84b6 0x205e0128370902b 0x206608685c7027d 0x1d2a40ac1111029) (w 0x96c124481b821a 0xdcc407836e903b 0x207e12a87ce901f 0xb82410c0230279)) (q (w 0xefc22c48238ee2 0x209e14b82e0904b 0x7b2414c1ef05c9 0x189a415c15d02be) (w 0x1992416c25504ae 0x1b0a417c66104ae 0x19fa418c6d908ba 0x1b12419c68308ba))) (q (q (w 0x1b7241ac6db08ba 0x10aa41bc6c708ba 0x13421748398226 0x20f612d85529077) (w 0xdac41fc3890601 0x10b41f183a706ae 0x8941434841885e 0x782421c5a30b36)) (q (w 0x10c42ba484582fa 0x10dc1508578908f 0x1d4a424c59b0b2a 0x1f0a3a9c34100f6) (w 0x1d4c09c801d01b2 0x212e0af845d008a 0x20ee1f3883b001d 0x212c09f80db01b2))))) (q (q (q (q (w 0x29c1da484b82be 0x10b41df884d8272 0x1aec1a0884f885e 0x117442180f51096) (w 0x210e27d81a308b6 0x213a425c0a70271 0x1aec34a83410226 0x1f74427c45b08ba)) (q (w 0x19a2428c4fb1086 0x3c3608079108a 0x4fc02d80450ea6 0x68c22e85a30b3e) (w 0x13ec421884f0a92 0x20ea3a9c85102be 0x213c428875301b6 0x1d4e0af84fb1086))) (q (q (w 0x3c1a0807b0fc5 0x44c024810d0d26 0x210c427845d0ea6 0x1f8a3a9c15f09f6) (w 0x6e400787e380fe 0x21040898049021a 0x11fc1a084c3038e 0x57c2a4867f1077)) (q (w 0x117427d87530d02 0x1ec204475388b6 0xd5c180838906de 0xecc1d585130986) (w 0x210e1a0842f085a 0x3fc3c887ed0c6d 0x1b3c42180f50226 0x168c2cd86d30d76)))) (q (q (q (w 0x116c3a981a308ba 0x151c41d86c28fdb 0x12240af845d0fda 0x1d4e22d87530fd6) (w 0x19641a0847f0995 0x1fd431b47ed8d86 0x44c07f84310f22 0x144c266842f084e)) (q (w 0x1aec1a084cb098e 0x12243f685470da6 0x11742cd85950fd6 0x1a023c8c75308b6) (w 0x11fc24488010fc2 0x213c1a084cb08ee 0x11742cd86530d76 0x1e4427d875308b6))) (q (q (w 0x1fb60b1847e8ca7 0x16541d888470855 0x147c26284cd0b36 0x20dc22e85430d8a) (w 0x15243f684cb0682 0x1e443a984fb0ca6 0x1fd437d81388feb 0x132c1a0845d0c9e)) (q (w 0x13ec32985490fda 0x1fa409f87910ea6 0xd1c22e83410c9e 0x13ec2a487ed0996) (w 0x1bee32987530f22 0x3fc34988490c69 0x1b1428f86fb0226 0x1fb42658341106e))))))) (q (q (q (q (q (q (w 0x117432985430a92 0x194e3c884fb0ea6 0x1f5a37dc07b0279 0x1af23a9c5a30b36) (w 0x1b642a3875b0df6 0xdca3a9c6530ea6 0x1d6c35e87918682 0x1d2c09980db004a)) (q (w 0x1fd6329810d0222 0x1d4a400c4cd0af5 0x1d2c15086830fea 0x3fc08886970c72) (w 0x194c36e8113021a 0x2104261475381ea 0x15242a387ed0682 0x13d4194839e8feb))) (q (q (w 0x1fa409c483789e6 0x1d4c420c6551077 0x11c26548478ca6 0x1fb44238849808a) (w 0xf52423c5490a8e 0x212c21743d58a3e 0x1ec1a08409109f 0x194c423875b0d7a)) (q (w 0x210c35e48478ea6 0xf9c053875b076a 0xefc4238653027e 0x210e3a9842f085a) (w 0xd043f4875b0d79 0x211c09f8843068e 0x194e32986550ea6 0x1d4e35e845b0d75)))) (q (q (q (w 0x77a421c75b0682 0x95c172484782fa 0x1174327883a90a3 0x20ee4218341068e) (w 0x912429c4d10989 0x168c336885582fa 0xd1c41d884090af 0x1004310483b9086)) (q (w 0x8442b83eb04b6 0x1b5c2a186db00f2 0xcf432a87e90a92 0x12c086874b084a) (w 0x20ec0898697044a 0x210c2a386d90d06 0x215e01381ea9083 0x210c32a88410ec9))) (q (q (w 0x21060d981e88cab 0x187400c840101e1 0xcf4086825b001e 0x4f41a08833106a) (w 0x12c42185430fd2 0x93432a845d1076 0x193e1a0864e906b 0x19a242cc2250489)) (q (w 0x3c112807910aa 0x1b04089810d0d26 0x4f41a088331062 0x15242a385a3106a) (w 0x195422e864f0fd2 0x193e421883b0096 0x159a32ac4d10b09 0x150c34048318662))))) (q (q (q (q (w 0x3a41ac68b1067 0x44c08681b900f2 0x1d9402287e90272 0x132c261815f09b2) (w 0x1d962a385490fda 0x1f6a41dc2250a0d 0x14fc23f48438092 0x11043b948558a82)) (q (w 0x10ba42dc4270ee7 0xf8c187885d8ece 0x10841f3813e861f 0x1d4e3ad875290bf) (w 0x1d6e08a83b1085d 0x21862d1859f1089 0x94399845b0e95 0x1d943a9486387d2))) (q (q (w 0x43443183730ea7 0x194c09d813d0222 0x1d4c32948638c9e 0x43442747538c9e) (w 0x1d4c03d87650812 0x1026431864f0ca6 0x34620080d107d5 0x922200c225048d)) (q (w 0x454215464f8186 0x109c18487728ca7 0x9042c2475386e6 0x7240f447658b16) (w 0x63c0f4484f8386 0x63c011818890c7 0x1d4a432c1e903da 0xeac21343e387c6)))) (q (q (q (w 0xe241b847538882 0x21a625684f090cf 0xb8a435c0a50271 0x44c09c486d852e) (w 0x21c61e5858a90df 0x1b1a2ebc5ef0bad 0x10e43a748738a3e 0x21d61c5846e8e9f)) (q (w 0x21de03d807f0f81 0x21dc33480790f85 0x4f409c8043021a 0x21ee1a0842e90f3) (w 0x24a386c07b0e19 0xab42c4432f865e 0x21fe25284f690fb 0x10b405581110e91))) (q (q (w 0x96c3554881884e 0x22163b381389107 0x10ba443c3af085d 0x1e563b3813f0f2a) (w 0x1d8e35083870ec5 0x109a444c43b0601 0xa84319488b8876 0x223e1e28300911b)) (q (w 0xdaa448c07f06dd 0x1ec3c943098612 0x66c25c47938d42 0xc02449c4f109ea) (w 0x100c1804895878e 0x724163489787fe 0x226e20983009133 0xfaa280c51f0a01)))))) (q (q (q (q (q (w 0x108c09c489d912e 0x102409e836708e6 0x22861a6842a913f 0x13c4451c4cd0ae9) (w 0x19240108884914b 0x107c44e4885827a 0xd2c23948a7869a 0x11c2454c8a7113a)) (q (w 0x229c45488ab87be 0x117c35286a3110a 0x221644f86a108ba 0x227e44288ab084d) (w 0x117c35086fb1101 0x227e442889f0d46 0xefc44e48a78812 0x229c20483510ec6))) (q (q (w 0x22a644286a106d6 0x68c0d988610cc9 0x1414112868f0996 0x1aac353805b0a3e) (w 0x217c35487ed0cf6 0xe841d785430a92 0x1a9438c843b113a 0x22142cd88a908ba)) (q (w 0x1d8c1b5485f914e 0x1d7c22f86a10872 0x2214453885f0d46 0x218621c888890bf) (w 0x77c24681ef10fd 0x218243fc5a30b3e 0x192422f86a3061e 0x21fa187c85f110a)))) (q (q (q (w 0xc4c353867b02fa 0x1da409c487f8606 0x16c448866510fe 0xc3c350836f0042) (w 0x2202187c85f110a 0x117c350836f0042 0xc3c23783e10d46 0x1de2187c85f110a)) (q (w 0xc3c190889f06a2 0xc543ca430f90be 0x117435088850c92 0xc3c3af885f0d4a) (w 0xc56088877a861f 0x1fa21f0c347085d 0xd1c216445d8c92 0xf823cac1110ed3))) (q (q (w 0x19243f480db0ece 0xdaa1f3c30f07ce 0xd04350485f8682 0x21fe1f386a308be) (w 0xdb423883bd0ec5 0x22042138025003a 0x1a8c22f887f0d42 0x220618783e70ebe)) (q (w 0x1e4c1b6832308e9 0x10ec180830f014e 0x1d7c44084390ec6 0xf9c351845f0d42) (w 0x941b6479390fe 0x10ba1b6c7670266 0x10e43b1836d0f26 0x1d7c18786491102))))) (q (q (q (q (w 0xf9c351845f0d42 0xe1c3b0430f90fe 0xe1e03f837286db 0xbb21f3c611001d) (w 0x16ca308c2ef0472 0x14f2324c2210446 0x1d862c0875f8482 0x9c20b3c167001d)) (q (w 0x1d8e17682eb032e 0x4ea3c9c3970601 0xd44238487f80ca 0xbfc20e888188ea) (w 0x28c09e488585f6 0x227e1cc8300913b 0x229e17781c905d5 0x22a6360817d0cfd))) (q (q (w 0x22ae239832708e1 0xf1c2c248ad887a 0x22c61de8426915f 0x22ce334845f0cd5) (w 0x92a45ac5270b09 0xc418048b782fa 0x22e605380dc8063 0x1ab245dc42f110e)) (q (w 0x10b245ec5a90b62 0x1cea45fc445067a 0xfd423348c1853a 0x1622461c59b0b22) (w 0x228421748c5887a 0x231e1c984729143 0x11fe2a3854908fd 0x14e23e9c5ab0fa5)))) (q (q (q (w 0xb82288c2370a22 0x130414a48c98b5e 0x13ca465c113085e 0x103c18048cd842e) (w 0x103444d48cf882a 0x23461c887929137 0x234e11b8241051d 0x24c04780190071)) (q (w 0x218e43181ec91ab 0x235e025804306dd 0xdc246cc4d70985 0x1cc09e48db80e6) (w 0x237e1a384ca91bb 0x184c470c0c707b5 0x2396032813491c7 0x19da473c0c307b5))) (q (q (w 0x18b2474c5a709a2 0xbba475c14501f6 0xdec23548ed842a 0x23c6218846691df) (w 0x119a479c2c105d5 0x13842d248f5886e 0x23e62b585a491ef 0x217247dc15105c1)) (q (w 0xc1c1af485d8c86 0xe2c33484e111fb 0x1d9e321876691ff 0x240633182d311f1) (w 0x240e1e5851b0e26 0xfb43e584710cd9 0x240c3b3842a920b 0x2a428d49039166)))))))) (q (q (q (q (q (q (q (w 0x19dc22085290856 0x19a400784e11206 0x151c3308341068e 0x19c4321885d0976) (w 0xdbc010836a90bb 0x241e1ba84629207 0x20f247cc8f90cc5 0x44c480490987ee)) (q (w 0x19c427086771217 0x10ac1a086691166 0x198429483cb084e 0x34c09c490d8a8e) (w 0x244612682ee921f 0x13dc489c19f05dd 0xe2c4814915842e 0x132c14581b8922f))) (q (q (w 0xa3c331428b8a2a 0x198a48cc2970542 0x24642bd856b1196 0x1354145851b097a) (w 0x10c422186770c5a 0x190c21784270ea6 0x21744868003099a 0x44c48788e28517)) (q (w 0x19843e589010cc2 0x242c215457b8cd6 0x15ec33688e38872 0x138418384d10cee) (w 0xa2c1a086691166 0x151c29f86610cd6 0xa2e2a2867110ba 0xa2c474853f0ce9)))) (q (q (q (w 0x217603985f88517 0x23a61b589030639 0xc041ab834f084d 0xa7c140428b8516) (w 0x242e18383d69203 0xc02486c1130cc5 0x1f2c233490f8756 0x17562ea82f89233)) (q (w 0x19a445989051215 0xd3c1ab835311d2 0xe84487866b0ce2 0x14fc2a385450516) (w 0x241621884628517 0x119a48dc6430fd1 0xb4c486491d828a 0x247e19d88e8921b))) (q (q (w 0x222a490c30106da 0x54c42e488b867a 0x3e4035800e90bb 0x17e407d87e9027a) (w 0x52c0a9872f0c5a 0x10ba3f4c3d10c86 0xb4c3314923822e 0x249e2208584924b)) (q (w 0x116c37c84390cd9 0x112c2c249298cd6 0x19b4495c5290897 0x24b62d385ad0cee) (w 0x2334279821102e5 0x24c619a84c2925f 0x112c33b88e30cc1 0x19c433484e10516))))) (q (q (q (q (w 0x11cc1e284748897 0x112c21c86f891c7 0x3f415582908897 0x2434482842a9267) (w 0x145446588f8926b 0x151c29f87cb126a 0x21aa47cc4e10cc2 0x1342bd800f0152)) (q (w 0x23e426284c30a36 0xc1c270853f0c86 0x15ee33885470cd6 0x15ec33489050df1) (w 0x224c1ba89270cee 0xa2c225866d0f96 0x224a225c5470a7e 0xd44213457b91a2))) (q (q (w 0x112c18088930696 0x2482225c53f0516 0x23e620488b31252 0x19c4449837511fd) (w 0x130c19a853f0cd6 0x151c47c844b0a12 0x24bc41748ff8516 0x14b42a78553094a)) (q (w 0x1f2c449834b0602 0x142426188ff0cda 0xa2c321844b0a3a 0x151c47c853f0cea) (w 0x24b42bd866c8897 0x14fc33a844b0b5a 0xb92225c5450516 0x64c38b452d84aa)))) (q (q (q (w 0x61e0ae81868c87 0x6e2118c1610461 0x5740c441b982be 0x8be0b0822e8313) (w 0x215238bc07710ed 0xf2c3b0485582c6 0x11fe0b1847e8ec3 0x6a243bc2d71219)) (q (w 0x120c25441a982ae 0x12a624385228907 0x149219bc2f3066d 0x5641134523890e) (w 0x121624284ce844f 0x11ea23cc15b08f1 0x16b43ef447b82b6 0x14961668714899f))) (q (q (w 0x219238ac77f0e49 0x196c3d147259056 0x1e8e03b88148eff 0x119a3efc45b07b5) (w 0xfd447048158b62 0x16de2db80009057 0x22dcc5b90001 0x17040b240018b6a)) (q (w 0x17062e181648b6b 0xbe20b2c5c502c9 0x179c27342f98ba6 0x170e2f785da89cf) (w 0xbe22dec5ef0b79 0x17b400042f98be2 0x17062f685c08003 0x17722e2c5ed0ba9)))))) (q (q (q (q (q (w 0x17642db45d38bd2 0x16e62e785b88b6f 0x3a0aec15d001d 0x58c007416b82d6) (w 0x57e0af800e82c7 0x3a0b0c161001d 0x192c007416982d2 0x175632b800e8b9f)) (q (w 0x3a2ecc659001d 0x196c00745db8c56 0x3e2fb800e8bbb 0x5ca003c00702e5) (w 0x340b9400b8016 0x5ce17b8478801b 0x5ca23cc2f708f5 0x120423c41738902))) (q (q (w 0x11ee1e0851088f3 0x242a288c5ab0a49 0x243c225452588be 0x17a619e84c28bcf) (w 0x112c14585e70a26 0x17b616986608517 0x17be005800702c1 0x1cea2f8c01d01b9)) (q (w 0x136c44945f7853e 0x192e12e82e08c57 0x4f232bc0fd0521 0x4aa32cc021004a) (w 0x196e07d813b007e 0x2fa39dc2bd05d9 0x4ac097809d047e 0x114446348658272)))) (q (q (q (w 0x23e641484f4918f 0x2c00680070f81 0x99412f821111ff 0x154a485c2eb05da) (w 0xab42c5490d84ba 0x248621d8472921f 0xbb2494c38b08e5 0x23fa496c1ef052e)) (q (w 0x2442497c26104ce 0x17b4331493583de 0x24de1e085888bdb 0x11c249cc01f02b9) (w 0x1ac09e493b8ef2 0x24fe1d083d6927b 0x109446b89030f81 0x250e2b685a49283))) (q (q (w 0x19dc28f883d0cc1 0xf1c4a2c6130caa 0xc0449d83ed081e 0xa2c33986750ef2) (w 0x34406b87c0928f 0x84415482ec81a3 0x251c206893a81af 0x1034238493b8602)) (q (w 0x25262978584928f 0x14e24a5c4d509e5 0x394095494d8482 0x25342c5494f8272) (w 0x52c40a494d8b0a 0x11961bd846492a3 0xc020c6c18d0905 0x23fa22bc45508ae))))) (q (q (q (q (w 0x120e15d82ef04ca 0x22ba4a9c1c90b15 0x84c47f48af878a 0x22bc4a649558432) (w 0x25663f4861292af 0x1fa63f4890b0cc9 0x15d43c181bf0909 0xbb20dfc5c50bca)) (q (w 0x18b416084858436 0x53c0a286650bf2 0x5444ac45c582a2 0x99412f88fe8bcb) (w 0xc9419084f092b3 0x13d419484f292b7 0x257e10d84f692bb 0x13c42798955073d))) (q (q (w 0x12944a682fd05fe 0x161428e82410a9e 0x242a4aac6750b16 0x19942fc821b0906) (w 0x1714309814b0292 0x258607f842a8907 0x255633b84d112a9 0x1f2c218846106b6)) (q (w 0x153c0c6855292c7 0x19bc0c6c2f90bc6 0x178e28f84350cce 0x19ac1eb83a112c1) (w 0x10c42f183050f96 0x19d433987cb0cd6 0x15144b184370c5a 0x2532182c8f70ce2)))) (q (q (q (w 0x10cc33b84d10a8a 0x23dc3388305076e 0x85447f43058862 0x1d6417582ef0576) (w 0x52c0a486650bf2 0x258628f818c8bc7 0x19c22f4c4d30bd1 0xc144b1c4e10a92)) (q (w 0xd7c01d8336860b 0xc142d2403b86c6 0x19944ac8612860b 0xcde0a581450bc6) (w 0xf5a2f1c9630b49 0xde41bb89610746 0xd7623184e106ba 0xd6c333866f12aa))) (q (q (w 0x169427d84610cea 0x1c6a1bcc3050cd6 0x19dc3b984ad120e 0x19bc270835d0ce2) (w 0xc1433586750cce 0x19c21aec5a506f2 0xd7433984e10a8a 0x12b43b9435d8b4a)) (q (w 0xd721bcc6550e36 0x1fa4234435d8bc6 0x199c33781bf06ee 0xff430983f907f6) (w 0x19cc28f8579052e 0xd743e583050a8e 0x63c0c341bf8cea 0xa240e181b8831f))))))) (q (q (q (q (q (q (w 0xfaa182c42b0b16 0xc143b9895b01a2 0xe9c20f894c81a3 0x131419e834701a2) (w 0x13442a487ed0986 0x184c3e583ed01a3 0x19dc33a835d07fa 0xd743e58547037e)) (q (w 0xd760838886837f 0x1da21bbc11707c1 0x14cc4a643a3822e 0x12bc109877311fe) (w 0xde438d84f5095a 0xdd41bd85f909a2 0x4e400e87c086f3 0xf86089878d0276))) (q (q (w 0x20f4332851d10f9 0x11ac1f0861302a2 0x19841bc89050746 0x15a433b87cb0cea) (w 0x6fc339856d0cc6 0xac4211829086f3 0x25341e0830487c3 0xfe62688655098a)) (q (w 0x15141bcc3790a95 0x178e089842c87f7 0x195418285090989 0x19dc213834709a2) (w 0x14f2182c6630ad6 0x20e4182453d85fa 0x4e2182c1bf06f2 0xfec338830711ce)))) (q (q (q (w 0x1164084866b0f96 0xde422582fb05fa 0x15ac3318461060a 0x161a337c1bf0cee) (w 0x85c47f852b0576 0x25744a886650422 0x1dcc224862d09a2 0xde418284310cde)) (q (w 0x19c4183893f0f96 0xc163e5866b07f6 0x8c21bcc47f07f1 0xa5414983f9846a) (w 0x198c1d1837887f7 0x19cc2b4856d0cee 0xc142a38305037e 0x20bc24188f886f3))) (q (q (w 0x17e410d82130cca 0x13444ae837506f6 0xc9c196871a8907 0x19dc24184628cdf) (w 0x19d421886730ad2 0xde43b984490c5a 0x6fc33985690cee 0x19bc068861307fa)) (q (w 0x19dc3b983050cea 0xde40df86730ad2 0x2ba0dfc3050a8e 0x2ac1da40af816a) (w 0xcf44458305885a 0x25121bcc2ff0876 0x234423783ed082a 0x2344239448385fa))))) (q (q (q (q (w 0x19b41bc893a8ed3 0x120c33a482f837e 0x120e33981bf0cda 0x152c1cb84ad1149) (w 0x6fc33684830862 0x14d433a86730a3e 0x120e33b882f05fa 0x19c4330830711c1)) (q (w 0xfb420a86130a8a 0xe5c33584750516 0x6fc336882f8516 0x20bc33944838906) (w 0x19b433b84830ad2 0x4940794483837e 0xa4a092c2eb01e2 0x11c2417c2a9035e))) (q (q (w 0x120c43ec76907fe 0x24ec21d81bf0cda 0x1cf2452c1bf0cda 0x19b424188a50806) (w 0xbfc4a64483837e 0x22ac239893b06a6 0x6fc3368483087a 0xa2c4568482914b)) (q (w 0x6fe0df866d114a 0x19c2241c43708d1 0x22960df88f70a82 0x111e22384430601) (w 0x6a2470c21b05dd 0x17e22e0c5c10b92 0x246c3098065029e 0x19ac09c872f0276)))) (q (q (q (w 0xec2eb85d08b93 0x1746258871a8077 0x16c09d45d786ea 0x52c3ac86648e5f) (w 0xf0432a4337866e 0x23de2eb830111cf 0x19aa482c0ad0461 0xcd447b854311fa)) (q (w 0x44c45f842b085a 0x23de0df85410ce2 0xc1c1af84d11261 0x19c42cc85430cd6) (w 0x1dcc2eb85410fda 0x23dc33985690cee 0x15a42b686770cc6 0x19cc0df88a50b32))) (q (q (w 0x198e26984c28baf 0xc02338c4b10601 0xbba208c4190822 0xd4437748a584d2) (w 0x134c27846ef878a 0x23f60cb88fe91ef 0xc02182c305084d 0x10aa498c58b09ae)) (q (w 0xcf446c41038206 0xa4c054823091b3 0x10f4238493f851e 0x14ea4aac677128b) (w 0xb142c549598482 0x54c234496189b2 0x14c447f49638cca 0xbf417f893a92cb)))))) (q (q (q (q (q (w 0x25a6468871a92cf 0x205247bc8d111ed 0xd44180481582a2 0x25b6084813a92d7) (w 0x13c427b84d511f9 0x25be0a5846891fb 0x22d24b8c4dd0b0d 0x1dcc45ac30109b6)) (q (w 0x14fc2eb49738756 0x104c23a41bf837e 0x25d6039813a8baf 0x4f24bbc4d30601) (w 0x17e447580731236 0x25d22e4c14f0b92 0x18b42fc88eb81fe 0x23a248dc145029e))) (q (q (w 0x1be24bcc36b0646 0x1bbc180897b877a 0x17a41a08979064e 0x19a42a0854310aa) (w 0xf442e4497d837e 0x25fe19c83048b93 0x6e24c0c33b0601 0x14bc1804983838e)) (q (w 0xf2c1e086f8930b 0x1dcc4a48300930f 0x23f429d85669293 0xa442c18459055e) (w 0x6e408a842f015a 0xc9402287c1060a 0xdbc48182fb05fa 0x130c0e388e906d6)))) (q (q (q (w 0x10b229dc3410996 0x24bc4b148fd888e 0x17e418089870ace 0xd4c1c7838909d2) (w 0x132c0e3853b06ea 0x6fc33483410986 0x25f442a85430a82 0x33c38b453b8cda)) (q (w 0x135e26b894c92c7 0xd14265804506dd 0x19bc457841a92fb 0xf144bd441b89a2) (w 0x11ee23d858c92f7 0x1c5a2c6c33b0cc5 0x2502331c6f90762 0xd0437c842d0156))) (q (q (w 0x262628f87829283 0x262e15f82bb11fd 0xa5c4c589890ced 0x184c33287e9122a) (w 0x19b423385c90bca 0x19cc29d89070cea 0x17260df86690cda 0x13342f2c3410985)) (q (w 0x19dc33a851f0aea 0x34423f81bf0cd2 0x17241fe861307da 0x19b4339853b0cea) (w 0x15a406886768aeb 0xfb41fe86130aea 0x19d4339866d0b92 0x5e424540d18a76))))) (q (q (q (q (w 0xab41474179894e 0xf6c0618878894f 0x19a41a0836b0606 0x19ac0df846306ea) (w 0x19b429d80d10f96 0x14ee4c5858881a3 0x1c521a6c34d111d 0xab417582ed041e)) (q (w 0xecc08a842e8aeb 0xe1619d83848b93 0x184a38ac34f09e1 0x1fa60a78717019e) (w 0x20fa447c33b06d5 0xe24184483f8706 0x19bc45783008613 0x12c09d490789a2))) (q (q (w 0x8d4117404b86e6 0x263612082ea845f 0x23324c7c0f90c59 0x8b414a4991895e) (w 0x144c2c685e69327 0x112e0df86690896 0x3442a3853f1231 0x1fa409c49198cda)) (q (w 0x19944ae821b0bf2 0x5244c747e990ba 0x1fa410d85f90e2e 0x1fa642e866512ba) (w 0x184c31682b91215 0x1cc2fc814f0292 0x24543f484d511fe 0x1fa61c4885d0cca)))) (q (q (q (w 0xc341a2870b0f81 0x24643f4837106de 0x6fc334844b0712 0x2502068c66d01a2) (w 0x19b406884310e0a 0x153a225c1bf0cd2 0x30c09c454f8a3e 0x10b242ec3d90fd3)) (q (w 0x18b421880ff0682 0x19b40688677086e 0x40a485c1bf0cd2 0xbfc26b41038766) (w 0xd04331837289af 0x19a418980d10862 0x43438b4313837e 0xc5c38283708cc7))) (q (q (w 0x10ac33686630ece 0x19a406884310742 0x198c42e4717837e 0x6fc33483710cd2) (w 0x1bfc38b83130cd6 0x1c1438b83130cd6 0x15043e546638cda 0xc4e33683130cc6)) (q (w 0x6fc33483410e41 0xc4e18987ed1216 0x34421883af0df1 0x198e0df86690626) (w 0x198c225853f0f95 0x4e2189c66d0626 0x184c07f881312c6 0x3e409b444b9236))))))))) (q (q (q (q (q (q (q (q (w 0xcdc225862c8cc7 0x10c433681bf0cd2 0x346485831301a2 0x24ec189c32310bd) (w 0x3444b3836d0876 0xdb423981bf0cd2 0x6fc33480d112ce 0x3444b3836d08ea)) (q (w 0x11ca068c1bf0cd2 0x262c2c341bf887a 0x1c6c26884b30ac6 0x12cc2b1853a866f) (w 0x262c29885888897 0x13dc26e821711fe 0x161a225c44b09e2 0x158c180898b06ae))) (q (q (w 0x14ee1e2832d0966 0x162c2c484db1309 0x18b625884b31316 0x24bc47f85310acd) (w 0x13c427b84dd042e 0x161c10889648df3 0xba237fc98b09ea 0x1bfc26e84eb125e)) (q (w 0x1be637c84b31316 0x1bfe2c588cd1315 0xd442c383cb0601 0x13a4259862d1316) (w 0x14c42c343298652 0x2334108898b11fe 0x104c3ab462d89e6 0x1612382c47508e6)))) (q (q (q (w 0x24bc2b347178ab2 0x14ac2c3457d8afa 0xc041ab84f08ecf 0x217606182468f97) (w 0xfb44af84650bf1 0x184c2e285b10cca 0x19dc2d686750832 0x10c43b9853b0b52)) (q (w 0x19d42d886650896 0x10662d486770b5a 0x106419484d10c59 0x16a433286750cee) (w 0x19a406885b10b5a 0x103421d87688833 0x169c33a844b9136 0xa2c268895688cb))) (q (q (w 0x6fc33b453b887a 0x34420c866d08ca 0x10341a583048b8b 0xa2c29d889b080a) (w 0x19dc21e85c5064e 0x34420c866d08ca 0x19b4490889a8833 0xcdc33244658b52)) (q (w 0x25fa19bc6770b62 0x1014206843d0516 0xcdc33684131136 0x106406884650cee) (w 0xcde1c0889a8517 0x16a433b8383120d 0x34414583370cda 0x10f4494428b8832))))) (q (q (q (q (w 0x169c3368677066f 0x106414586750b5a 0x1be433b428b81a2 0x16b42d486650cea) (w 0x11d433644198b62 0x106614580d10832 0x2344232c43908e1 0x34433b85a90cda)) (q (w 0x1bfa29dc4190516 0x15f22e2c32909a2 0xca42e2862d09ba 0x34433685b10cca) (w 0xca629d84190516 0xca414589450a75 0xa2c2d389548653 0xca433a85ad0cda))) (q (q (w 0x158c27840d181a2 0x161a145c4db0b0a 0x44409d4329847a 0x122a29dc0650833) (w 0x165c4c4456388ee 0x17b4154892e8afb 0x17e6478842c8b8b 0x19e2316c0f90ed5)) (q (w 0x1be62b5866d8226 0x19e237fc1a303b9 0x1a2a478c62f1182 0x35430a490b84ba) (w 0x246e0d982949233 0x2462490c04902bd 0x1184345877507fa 0x24a610481ea9233)))) (q (q (q (w 0x1a02316c0fb0c59 0x33c06c861507ea 0x25062b586789277 0x25560f881f50b69) (w 0x258e228844d0601 0xa524b2c113085d 0x1daa4b3c293046a 0x228a4bfc00d0016)) (q (w 0x1a2c27888a38a3e 0xbec2cc85931136 0x138434385450d12 0xcb4193871b0d1a) (w 0x118c1bd85fa930b 0x164c1f687c9041a 0x1a0c27286610b3e 0x4241494985930a))) (q (q (w 0x17ec0a888ee9317 0x1f24105820d0cf6 0x104420986150d06 0xbec2cf859307da) (w 0x6322cfc4e50cc2 0x13842c984350866 0x10544868614831b 0x82c33d818d0d06)) (q (w 0x164c1f686850cfa 0x26142728661063e 0x1a342cf868b0a3e 0x151434483270e36) (w 0x13dc19684e10d0e 0x63a0c6c327065a 0x19fa0c7c01f03ca 0xc9c0c681e590be)))))) (q (q (q (q (q (w 0x82c0f3418d8646 0x10ce003897e863f 0x10d62c983ed0a9d 0x10d22a7c4e10cfd) (w 0x1dcc26b4435894a 0x20643b5459f920e 0x12ec251818f030a 0xf141de8427068e)) (q (w 0x13dc27884d30602 0x13943438661086a 0x167c346868909c2 0x1504345818d0a9a) (w 0x217c33f84e10d0e 0x1a1c27081e4886b 0xc020f2c4350a8a 0x1b40f5443592f6))) (q (q (w 0x109c1ef830480db 0xbfc27086870a8a 0x167e0f2834b0dde 0xef40f286ef084d) (w 0x1a160c6859f0602 0x7ac26084ef0945 0x1dac0c2807903da 0x1bbc1a3842b021a)) (q (w 0x1984270868703ca 0x167c18083bd09ca 0x7a22cfc685031a 0x6cc1494685841a) (w 0x25ec1c183009033 0x167c33f81e5031a 0x167e10081e883cb 0x218e431818903d9)))) (q (q (q (w 0xe0c26988551125 0x124c27848ef8b1a 0x23bc2c6838309a6 0x7b21c1c1e5031a) (w 0xe0c21a48ef804e 0xf144444383831a 0x10b40558426886b 0x103447b889a9113)) (q (w 0x25fe10681ea921b 0x6342a486590631 0xe0c33f84e10d0e 0xef4215418d83ca) (w 0x1fc1b841e5878a 0x196613282ee8707 0xae44c2c25f05d5 0x1cee107873a931f))) (q (q (w 0x20d24cac2b905d5 0x10ca41ac3fd07ea 0x4c24cbc2bd0572 0x23524ccc12f013e) (w 0x68604981a10662 0xcc601283e901b9 0x79a1f4c1950311 0xa9c219499b8302)) (q (w 0x2a4147499d8552 0x72427a40a98526 0x4b40e78056933f 0x99421949a18256) (w 0x1dcc21549a384be 0x269e1c4836a934b 0x5824d4c4a50915 0x1f1a4d5c0a5003a))))) (q (q (q (q (w 0x10ba4d6c16d0402 0xd2c1cf49af821a 0x26ce12a82e09363 0x1d2a4dac2350595) (w 0x2940b049b781b6 0x10b41df896a9373 0x26ee190896b885e 0x26f60af815d03d9)) (q (w 0x2302025c0770095 0x44440d49bf828e 0xa5415382309037 0x260c26149c18526) (w 0x3641f349838996 0x1dc417249c38c3e 0xdcc4dd836e938b 0x271e1a084ca9377))) (q (q (w 0x272617b84810b65 0x25624e5c1ef0bed 0x66407749598b02 0x434053813e939b) (w 0x3fc224842c939f 0xed41df842c93a3 0x230431b49d39246 0xf5611283d49183)) (q (w 0x1b5a1dfc3bf0769 0xc3443349d582fa 0xc041d589a4861b 0x110449b89a490cf) (w 0xe2418e493785fa 0x276602d81de93af 0x1f4240ec0c71039 0x7e417149db80f6)))) (q (q (q (w 0x13d43e4897693bb 0xc76192831c92ef 0x16ca4efc0fb0275 0x13c2027c04f00a2) (w 0xd3c26540518962 0xc1c1b1434f898a 0x1bd43cd867a93c3 0x1e6e4ea86828deb)) (q (w 0x275619e843b0859 0x13124f1c0fd0271 0x44c14949e589aa 0x24062b5890093cf) (w 0x27a600580070bb1 0x27ae10181fd000d 0x27b600580070e99 0x1ce44f7c2d30e99))) (q (q (w 0x4e409d80d300ea 0x1e409e49f183a6 0x1daa4fac0d313e7 0x27de08889ef93de) (w 0x1e2a4fcc9f113ea 0xb5c49249fb821a 0x191416a8660924b 0x5740f34645924a)) (q (w 0x27f6005800702be 0x27fe0d8807503d1 0x27fc0af81610ff5 0x24e24ffc78d13ea) (w 0x24e60f481e70086 0x267415482d711fd 0x99412f89ff05da 0x27fc32282ec93ff))))))) (q (q (q (q (q (q (w 0x27c63c589f08c8b 0x4344ff89f90c89 0x19164ff864513e2 0x19824f8c00d13d9) (w 0xb4c16a89a303fa 0x4d40f180a893f3 0xa324ffc0cf0216 0x4ec0f1807502c2)) (q (w 0xb9c08989ff13ea 0xa3632289f90c8e 0x23fc4ffc1c113cd 0xb5c4ff89a29403) (w 0x27e4323828d1402 0x99412f864505ce 0x2a60548938851b 0xa4a322c00d13f9))) (q (q (w 0x191e0d580a98152 0x162c2c383cb0a71 0x2c006874893f3 0x45449c49fd800e) (w 0x280603c874893ff 0x19ec16989f50f11 0x2802146c28d0dea 0x43c3a4478980ea)) (q (w 0xdec2344a018216 0x2816169867a9407 0x281e35383070d45 0xa3a502ca050d1d) (w 0x6440f34a098472 0xad449f4a0b832e 0x14e64388538941b 0x26b2438c1ad03d9)))) (q (q (q (w 0x13642624a0f89ba 0x1e409f44d9835a 0x33c39c813a9423 0xb3c168813901a6) (w 0x8cc5044a13851a 0xb3c166866c9413 0x14da146ca13051a 0x42c3a545378a72)) (q (w 0x1d3229cc697021e 0x234427b466d8222 0x1c3e3878a049427 0x281603c807513dd) (w 0x27b64f682d30865 0x4ec06c80db13ed 0x1fcc39c49f7827a 0xb5433089f700f2))) (q (q (w 0x134427949f785a6 0x1e40c88188942b 0x1c9250bc1e903ce 0x36406d89ef0092) (w 0x2812392c13d0276 0x1c9639289ef8fe6 0x19b250cc0f90fb9 0x4f409d80d901b6)) (q (w 0x27dc33c892513de 0x11cc1aa8130924b 0x42c3ee49ef88a2 0x1c403a800e8fbb) (w 0x36c50849f780f2 0x1e2416787389437 0x249250ec1d300f2 0x1fc44924a1f8366))))) (q (q (q (q (w 0x288e08989249443 0x288c09c89b90529 0x287c510807900ea 0x44c50d4a1f924a) (w 0x10cc16b892e9437 0x4fa497c26704c2 0x1daa510c9b90102 0x1b0a3e0c7c105ae)) (q (w 0x147c304487390e6 0x36c4374a238c1a 0x4ec0228292944b 0x28944924a27821e) (w 0xa5445d8230944b 0x114023828d0fde 0x1f0408781390276 0x24943ee8a1f144a))) (q (q (w 0x1a0416b866a9177 0x4ec4d58290924b 0xa3440881131357 0x149c2c34a259176) (w 0x28ae02f83629453 0x22c048835500b1 0x15f428d8688945b 0xa5421887610982)) (q (w 0x29c3458653085e 0x3744dc868d125e 0x7414b82ad0552 0x4e409d8811144a) (w 0xa3445d86f50226 0x19ca43bc877125f 0x10c43b0857d0a36 0x19dc05386531196)))) (q (q (q (w 0xab406e89b90cea 0x289400e82970b8a 0x21dc09c813b1022 0xa3445d892f05ae) (w 0x1144e0457d8dea 0x2022e2c6f50f82 0x29c217834111da 0x742be85c50012)) (q (w 0xaa447f81390276 0x14f233ac6f5054e 0x13042f3851b0a7e 0x8b42e489931142) (w 0x248a29ec139014e 0x11402382950a2e 0xa9c33a853d0f82 0x4e409d801d0dea))) (q (q (w 0x14f651389aa8a2f 0xa5449185191091 0x2402280470b8a 0x146609c813b003a) (w 0x1dac04080a710f5 0x267417782150a32 0x14f4156851705ae 0x1bd409c813b003a)) (q (w 0x17c2fd45178afa 0x145e08985168a33 0xb407880c101d1 0x1e43f8402d81a6) (w 0x15f615382ea8183 0x3a2060c0c10a2d 0x43c09d45c58332 0x78c0b082948bcf)))))) (q (q (q (q (q (w 0x287408982ef00ea 0x1fc43c68517051a 0x19d6085891a82c3 0x42c33a89b90271) (w 0x58428b807507ce 0x42c09d46778182 0x5842f383e68f83 0x19dc3e086770182)) (q (w 0x4b41ac80568183 0x287c06e41618252 0x37c28b80790272 0x306089813b0182) (w 0x1c022f3c1b30995 0x1f0609e86778046 0xbaa3f8c0c70fbd 0x1912137c58904de))) (q (q (w 0x21de15482a71416 0x21ac28b86750181 0xbba060c0c10216 0x6140f5451784ce) (w 0x228620b847090d7 0x7aa44fc393113d 0x162a476c01d0046 0x6b44f248ff8ee6)) (q (w 0xd1c083842c9247 0x267617f839e925f 0x262a4d5c19709e5 0x13443b24a1d856e) (w 0x289625584f2943f 0x289e29882b10b0d 0x23ea517c8d108dd 0x13442c348fb8b62)))) (q (q (q (w 0x14b62d8852c9463 0xc02519c5310b09 0x4242154a358736 0x28e61a0836e946f) (w 0x1eac36e85ad0dd9 0x22f43a186a48f57 0x14b60a8852c8e87 0x1c9245ec28d01d9)) (q (w 0x1852392c6810a92 0x1c9451dc68b07ee 0xb54169866104e6 0x28f610581ea8e4b) (w 0x204405189bd0046 0x28fe2a1813d0276 0x28fc02d89e10e6d 0x20d4341847506ea))) (q (q (w 0x20cc343867b0c2a 0xfb433087250a82 0xb5416685a30b42 0xfdc310472585a6) (w 0xfd436d483387e6 0x187a4f0c8330c4e 0x1e0a51fc6c907fa 0x4440ae47838862)) (q (w 0x28fc3684a41821a 0xfd435d4a4393c2 0xcfc2144a458c3a 0xfd436c433f8876) (w 0x7443224a478c4a 0x292e02281e69493 0x3cc48c8831006d 0x10cc11f8241117a))))) (q (q (q (q (w 0x27d414683ed0d06 0xbbc10181fd0412 0x9cc330870f05d6 0x1c9414682d305aa) (w 0x82419580369063 0x11c417781250406 0xa344fa870f08ea 0x9cc1f688310cc2)) (q (w 0xde39282d305aa 0x1cf2392ca4b03d5 0x7aa418c2fb119e 0xbaa45ec19b032a) (w 0xc1c3ef491984d2 0x1a0416786a29497 0x293e218842a949b 0x10ca528c1b311a5))) (q (q (w 0x10ca529c2170422 0x1c7a52ac20f042a 0x30c0784a57887e 0x296e44b847494b3) (w 0x297614e814b05c5 0x1a0421ac4030869 0x1daa52fc40908be 0x2562530c0cf01a6)) (q (w 0x20cc51f49598796 0x249e29489269067 0x17ba2fbc5ab0bed 0xe2402845ef801a) (w 0x26262d38988947f 0x167a531c0d31279 0x344f6459f835a 0x27260ad89c893db)))) (q (q (q (w 0x1f32415c45b1055 0x5bc01647cd8b4e 0x29962d385a4805b 0x15e248fc2fb123d) (w 0x16b432545798b56 0x299e16881dc8c97 0x11aa166c2cd1201 0xb3c29649018b5a)) (q (w 0x29a62d788f88a5b 0x2992016c0050059 0x16a42414a658ad2 0x192e0a8864a8907) (w 0x116c183837b1455 0x29ae15285789457 0x168c1ec83a1135d 0xa3401180dc935f))) (q (q (w 0xbbc45d82ef03d6 0x1c3c09e813b0146 0x1984105870e94db 0x29be169827305aa) (w 0xae405b80f902c1 0xdc4d740b78012 0x16842d18361066a 0xb4c06c86810186)) (q (w 0x58619482ea806f 0x1cdc02d80371409 0x19841398a6f14da 0x28143d082d305aa) (w 0xb543308a6f14da 0x26ea01bc2d304e6 0x126c1f443298682 0x67c524449b804e)))))))) (q (q (q (q (q (q (q (w 0xbb430884f509ee 0xdc1ba820b05de 0xb54139870f0cc2 0xdec306403785a6) (w 0xdec31a42d38d8e 0xa844c442d58bea 0x1c3e2f084788b43 0x1cde44889d7070d)) (q (w 0x1e8636383070dcd 0x18ca4d7c0c30fbd 0x12449c49d7828a 0x292603a89de940b) (w 0x1314261804d0371 0x29b61738586809b 0x2622537c07b0619 0x1c409e4a718862))) (q (q (w 0x29d600689bc94e7 0x1c005800d0bb9 0xc1a2880e94ef 0x29e603a8418901f) (w 0x1b4a53dc3030fbd 0x4fa53ec6cf0a3e 0x11242c44a7f8186 0x2a0e11e88c49503)) (q (w 0x1e72542c1ad03cd 0xa9c3224a87852e 0x28c1484a898552 0x134421e890e9517) (w 0x2a3e268890e951b 0x14de26e853712e1 0x58a548c43d0b15 0x2a4e003800b001a)))) (q (q (q (w 0xdca54ac00d02b9 0xba242bc07d10ae 0x1a0254bc2670406 0x6cc0544a3b9476) (w 0x2a6e155898a9533 0x46c05880b3009d 0x424216404f823a 0x2ce1fb87cc8163)) (q (w 0x49208dc3a1149d 0x47617784710332 0x185a527c2b10521 0x187254ec0370182) (w 0x2a7e30f845f10be 0x2a7a550c4750811 0x10e41808aa10646 0x296a54fc4090876))) (q (q (w 0x1d3c54f84090876 0x10e43c9474f8812 0x2a8420487938876 0x187c204843b112e) (w 0x1d3e3a7861d08be 0x270e1e880db1385 0x1c005800d07cd 0x34003815e953f)) (q (w 0x2c00387c29547 0xdc1424aa5801a 0x17b62f680d0954f 0x1c549815f10a5) (w 0xaec15f800d0016 0x1bf41824aa985d6 0xdc16b86789557 0x1f5e2b687d6955b))))) (q (q (q (q (w 0x145a557c3950601 0x2aa65548ab1842e 0x156c2688a6d09e5 0x161a2adcaa90abe) (w 0x17c3614a6d855a 0x34003874a9553 0x5240074ab38016 0x5142f94ab58bb6)) (q (w 0x10402b4ab78292 0x2162020c131025a 0x2c0074859806e 0x2aee02f83609573) (w 0x27a255ec5ad0b49 0xe3c27b49e9801a 0x2b0601b8282957f 0x2072561c21f0ded))) (q (q (w 0x11e42454ac582fa 0x92a564c5e1158f 0xdc04a8acb8446 0xa0c01e81a8959b) (w 0x1eb20d4c0370502 0x1692141c7430a62 0x20fc38d4acf806e 0x124c4474ad18a6a)) (q (w 0x134443483010b1a 0x14d629a883f15a2 0x16363698a810c6d 0x101c31b8451119d) (w 0x2a0610482ec911f 0xbb2342c0710d09 0x13841b1420f841e 0x29f42a84ad3860e)))) (q (q (q (w 0x2b5e07d873295ab 0x2b5c09d4ad993ea 0x14f629e813895af 0x1ee43674adb81fa) (w 0x2b760d281da8f73 0xa4256fc07112d9 0x9442dd4ae18452 0x3f44ba4ae384b2)) (q (w 0x2b9e080873295cb 0x1f82574c0f90f15 0x1b4c2b586cf14fa 0x1be03787d095d7) (w 0x7a23e8c0710275 0xd044444aed836a 0x1b3427187b895df 0x2bc607d887e8f73))) (q (q (w 0x2b6a579c3411205 0x1e43994af58556 0x2be653e850295ef 0xecc28d84c1085d) (w 0x2bf629f882295f7 0x2bfe36887711191 0x16ac580c03705c1 0xe7427a4b03853e)) (q (w 0x81c1008784960b 0x2c262b58ace960f 0xcec2634b0b8b56 0xcf4263433b89a6) (w 0xe3423a4b0d89a6 0x11c4226889e961f 0x233c589c4751623 0x16ac1704b15918e)))))) (q (q (q (q (q (w 0x1a5458186a2962f 0x187c57486369633 0x180c399814d028e 0x2c6e038807900ea) (w 0x1ccc0a189f50c3d 0x28c40981110c6e 0x2c6458d813d0276 0x14fc3b84b198d46)) (q (w 0x198a58ccb19163b 0x27ec3994663819e 0x7a258fc07900ea 0xb342fb81a303de) (w 0x187c3678225163e 0x1a0434a8b0304aa 0x3d45604b218d46 0x1a041128b1b0276))) (q (q (w 0x1a5414f856b0d2a 0x2c8636786a31642 0x2c82591c2571605 0x2b6431b4b199632) (w 0x28c0a681470c3e 0x2b6658d813d0276 0x1e1258dc2bd0f09 0xbb417782bd04ca)) (q (w 0xe0448f4b21931e 0x2c9e0ba81e6964b 0x2c9a58dc2b91635 0x9343f382450386) (w 0x4ea594c2ed05de 0x240258fc0f5163e 0x1b2420486d11486 0x2cb61058b189657)))) (q (q (q (w 0x265258fcb1f1581 0x2c845944b2f84c2 0x894598c56f006e 0xc62599c6950d9e) (w 0x151450b4b358642 0xbbc59bc2c90386 0x15bc590cb2105da 0x2ce658c8b2d0c22)) (q (w 0x2cae364837b1655 0x15c04e843f0255 0x2cac59dc8850272 0x180c35d873301f2) (w 0x7ac038807f00f2 0xaf40c882670e4a 0x2cae17682ef1636 0xbb4308856f166e))) (q (q (w 0x2c645968b3905de 0xdc5958b28966f 0x1a5436782250ade 0x2c645968b371666) (w 0x18445904b298d02 0x3e459d86c89643 0x1e43018733029e 0x99c39281eb00e2)) (q (w 0xbbc58d82bd0322 0x180a58dc61f05da 0xb240a0884f00e2 0x2c6e30f8b1b0c6e) (w 0x1844176856f1642 0x2c8658c8b29165a 0x15bc58d8b310d29 0x2ca4596861105da))))) (q (q (q (q (w 0x2c8436782251632 0x13da58cc6950d02 0xe044674b1b8642 0x26ce4d9861e8703) (w 0x2c8630180711025 0x11c2594c4af1429 0x25743b94b2b919e 0x2cc600f83e8965b)) (q (w 0x233a593c1a3164d 0x16c452e4b3386a6 0xee61dc8522966f 0x204c4fa80470e65) (w 0x1cd2291c9d113f6 0x1cd609c813b019e 0x26cc58c85230da5 0x1a8c3408695006e))) (q (q (w 0x26ce4a387688a47 0x16c42d786c90da2 0x198c4fa8ad69673 0x148c56c8b209677) (w 0x1cca291c6a31672 0x2cec39a807501f2 0xdc414473593ea 0x4f407c8af69643)) (q (w 0x2740964af78272 0x1d43998af701f2 0x148c14b881300f2 0x2241e481308a47) (w 0x2262388473113e 0x23023ebc0370fad 0x7bc35186950a46 0x1b2445086d09183)))) (q (q (q (w 0x1a8c46085b10b5e 0x11cc207889e9143 0x2bde36488c188e2 0x228456c814b0c06) (w 0x228629186370d46 0x4ec215801d1171 0xb7245cc0f50272 0x228430f82550286)) (q (w 0xa74340803703de 0x1a8c34a85230c6e 0xa7401b8afc9143 0x1a8c34a85230c6e) (w 0x2c7c45c8ac09673 0x2ce4367856d044a 0x148c31b829d0d02 0x13ca58fc6a30d2a))) (q (q (w 0x15fe32a857f0aae 0x28ba59cc5270b11 0x15fc2c4852f0ab2 0x16c42d786c90da2) (w 0x22843518b190da6 0x180c57b861e8aff 0x2c7c56c81430296 0x148c31b86a30afe)) (q (w 0x2c6421e86d28a47 0x25bc364457f8a46 0x25741ba87570812 0x228631b843109ea) (w 0x2c824b7c8230d45 0x187c22986c902a2 0x13444ae4ad98e6a 0x95456c845715ef))))))) (q (q (q (q (q (q (w 0x148c34087350c3e 0x1a5458c86d30d46 0xdc52e86c88e6b 0x1a8c34a87350c6e) (w 0x22822bfc57f03de 0x148c58c86d309a2 0x15fe39a86a30afe 0x1d5c39ac4130e79)) (q (w 0x16c42d786c90da2 0x1a8c58c86d30afe 0x93417545238a46 0x228610585228aff) (w 0x285252ec23d0b11 0x29741744ad9833e 0x2b641774b1f8576 0x2c7c15f87851643))) (q (q (w 0x228458c86d30a46 0x2c7e450852305da 0x196430f8a431239 0xafc16087850c6e) (w 0x16b420484310576 0x1b3a48ec6d10d92 0x24741764b3b8ada 0x22842918b190da6)) (q (w 0x1b4c58f843d163e 0x145c3c248a19632 0x1b3248ec2bb057e 0xafc3c24b1f8a82) (w 0x99c25b8566967b 0xaec15f85810f0a 0x1e1225bc7570826 0xaec15f891d0406)))) (q (q (q (w 0x1e1413082ea8b03 0x16041768a9703fa 0x2c6436985231142 0xdc27185a48a47) (w 0x19ac27188088b03 0xa7c58b48a18a9a 0x247634a80370da6 0xdbc1a286630e65)) (q (w 0x180c1c7806f00e6 0x5440a986370c3e 0x1b3435d891d0296 0x1b2433584e309ca) (w 0x5c23c848e923b 0x25542e185bd019a 0x92442c82210446 0x33601b817d048a))) (q (q (w 0x1024110cb0b0da5 0x148c3518771123a 0x2b3456045bd8d2a 0x18c2d9491d8446) (w 0x94c12781a7034a 0xdc28881db03be 0x15ac14f817d123a 0x144412181da80c7)) (q (w 0x882121c2cd006e 0x1a5420485bd1142 0x11ca110c6a30a46 0x16ac3688a7d0f06) (w 0x1b3c1c586d30d46 0x1b3435d85450a82 0xb3633584e309ca 0x16f6471897708e9))))) (q (q (q (q (w 0x7e43018783873a 0x69c2dc48a183de 0xa040bd80950bc2 0x216420087d702e6) (w 0x1ac43678aeb044a 0x1b4c2b580370ca2 0x19ac450851092ab 0x148c36986a30442)) (q (w 0xc024bbc7710d2a 0x1f2627a87c906ae 0x2c3c2db805d0c05 0x69435d81df02ca) (w 0x24741218063034e 0xdc32886cb0d62 0x105c0be829f0ad6 0x94c12782550c3e))) (q (q (w 0x202445086d30a22 0x13e202ec54d0d02 0xd5c1ac80638342 0x11d4239889b082e) (w 0x7bc0fc8603073a 0xb3402e89768343 0x19ac351829f0442 0x17634a86d30a46)) (q (w 0x1b3a110c0370489 0x5dc122424390b2 0x75e0eb8858859b 0x8941acc0370501) (w 0x25de10d8abe9143 0x2a9a12cc2590599 0x7dc30142cd8ad6 0x2b3621d889a83ef)))) (q (q (q (w 0x1b32585c2a10fad 0x2c5e2718b0f8a8a 0x16a4204856b0b4a 0x22da58cc0370d92) (w 0x151409c86cd0186 0x1ac0fb8648916f 0x10c08687330022 0x1b2c3588139027a)) (q (w 0x34c30f41f78ca2 0x444124873304b6 0x4f409d80c30146 0x148c58c866a967f) (w 0x187a58cc6d30d2a 0x1dc39980cf099e 0x2d0609c813b003a 0x764175824d10b1))) (q (q (w 0x3d43eb8287052e 0xdc27286bb1682 0x1b3c11286c90ad6 0x169436986d114fa) (w 0x19ac34080371632 0x17434a856b0a46 0x1b4c36485a90812 0xdc2a087b883b3)) (q (w 0x2c6436485a90812 0x148c335869503b2 0x9f442241d98da6 0xdc2a288b70d9a) (w 0x4ec02d80f5162e 0x24d4124428781ea 0x4e402d80c303be 0xdc32747b98276)))))) (q (q (q (q (q (w 0x1a04366817d0d2a 0xbbc12685230cd6 0x2b040fb805d03de 0x1a0434a86d30ad6) (w 0x5e20fbc5230cd6 0x88c32485b90e1e 0x276401b8b3e82f3 0x2a9c0d381a503ee)) (q (w 0xdc2a286cd02fa 0xa1c3688b170ad6 0x1a04291866b0da6 0x30c3ae41f78d2a) (w 0x16c0f7813d05de 0x912111c1e103b6 0x1b340be81db04ea 0x19ac58b80370a8a))) (q (q (w 0xbb40f786810afe 0x17434a81f7052e 0x226c23a41f78a46 0x11d4228889a850f) (w 0x14fc0fb445188e6 0x2b0407a87b883ef 0x5f427180370c9f 0x1a0436782250e1f)) (q (w 0xe2c53884728ebb 0x1b4c36784e50d76 0x8942b580370c9e 0x2722327c6d30d9e) (w 0x69c0d282510136 0xa044aa8aeb0a0a 0x8942b580371582 0x5ec53e86d30d9e)))) (q (q (q (w 0x15ac3ae864f02ee 0x26e36886d30d02 0x2174327c0ff0271 0xa5c150857f0c6e) (w 0x89436980370136 0x1c3a04dc6810d9e 0x1b3c11286d30ad6 0x1a5433581f70d02)) (q (w 0x26c58f852300ba 0x1a5402e81d903ee 0x2c7a387c5230cd6 0xbac126885902fa) (w 0x1b3c04d870f052e 0x1a5402e81d903ee 0x176291866b0d02 0xdc32580cd05bd))) (q (q (w 0x219a04dc4e30b62 0x134407f895d117e 0xb840f7814b0c6e 0x26a0ecc5b105be) (w 0x194436586d10ee2 0x26e34086a30d92 0x1b242d884090b01 0x15b429f86ce83ef)) (q (w 0x1a5404d81f70b03 0x26e35185230cd6 0x1a0434a85450485 0x1a5401b81d883ef) (w 0xb7a121c6c900ba 0x894140870f83aa 0xdc0fb82430d9e 0x148c33586810d2a))))) (q (q (q (q (w 0x7de36686c90b62 0x7dc2b681d90d9d 0x1b2435187710136 0x76634a803700ba) (w 0x141a0fbc52f107d 0x17ac0b985030772 0x93c2da85bb0b86 0x1c3c122424384a6)) (q (w 0x89414081a50486 0x1944365853f0d9e 0x19ac3408695006e 0x16c402e856f0a46) (w 0x7642c0854d0d92 0x26e35186950136 0x133c40a83bb0951 0x16ec2f580cd07fa))) (q (q (w 0x216413a81db03ea 0xdc271817d0dee 0x2c3c066c2990536 0x1a8c04d86d10ee2) (w 0x1742b784090d92 0x1a5434085230cd6 0x2b420ecc6cb0ca2 0x161c22a8457095a)) (q (w 0x139435d84d10b16 0x33436681d90b4a 0x1a0401b86510d96 0x1742b785230cd6) (w 0xa5c36485b10812 0x1a5404d829d0c6e 0x3363b886d10d46 0x9dc3f5817d0ded)))) (q (q (w 0x1a0436880cd0ada 0x1a5404d85230cd6 0x14b430f40cd8d46 0x112459c41d98822) (w 0x141428e858c8487 0x69c00985b70132 0xb6c0b281db03be 0x89442c824b04a6)) (w 0x138c0be82430d9e 0xdc32886cb0d62 0xa6414d82970ade 0x26658f829d0c6e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(22,828755250638954631),(24,954875282531164297),(27,516155),(29,18278913415761076199168018648052318274),(32,66498447197157976588845200),(37,13893157003),(38,1062973769357050028),(39,1115162494804906071278595680189183790239850502),(40,136905037054153),(46,138552827920470),(49,8707800048280626405516),(54,792729752825897095),(55,1040445877024596103),(68,8302025728453292302481),(76,42041886216564485971292213186476302383),(77,8265105220907735629884),(84,846779546095444138),(87,63475173277808086433841299),(88,120959836577949),(89,4612231017210057261081),(91,7121258458552978268304),(96,1531967),(102,9150593984537099190358),(104,95663820357678),(107,12953542829),(129,133605428011155),(141,10335526995),(142,8302007716804031750297),(144,121508115734677),(146,8154433764214355206280),(174,91819019944070),(175,94018043199622),(176,1139540461050364085),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(185,23757373539),(188,11053877424532626848497475083144818541305677299718),(195,95668787273862),(196,126455112851590),(198,14563532854),(199,11879637135),(208,75263934269661439043444783),(212,90069474837092275237273644),(220,837765199746654346),(223,16980386000),(235,34760712756848120325087279),(236,5050857321971373848463353351430192),(242,14564368538),(251,1139547611365777615),(263,106115489964177),(272,265743168031834150),(273,58334729359355490402123814),(275,11289920815357093109778),(279,103916332540050),(280,133052988022930),(300,4464391319254534053929),(311,1139531664957341848),(321,1103505066894467201),(323,136904298856652),(325,9335174018565091754189),(326,12416393279),(358,562982942729912346),(361,9298086833846011830353),(362,7600761199081552486428),(380,14499591248083033849922),(386,1089992070465749194),(388,118211393175753),(390,113812943519879),(391,12885680192),(393,119310971953353),(394,1695883),(398,1049465171377447046),(399,106114617524390),(404,13892796558),(407,8006823787225169404044),(408,109411608748178),(411,16980385999),(413,13893214378),(415,1013425378637856907),(422,121510599155912),(423,15168282794),(428,549472143847866410),(430,1094492920508293259),(438,123709286916303),(443,14094393483),(444,133056008208589),(448,1013429227197423769),(449,114363102445743),(450,113813211979918),(451,113813011087535),(465,14765482123),(479,1089992620221554834),(486,1035945575864721494),(490,309521584070567438007828676663),(496,9335047908427663057074),(497,9335020889029928870030),(499,684627416971264024),(500,128108541042822),(508,133053592002706),(509,1089973925570625682),(512,4243030392569445408790),(516,1835103),(520,136903761952921),(524,1163403),(525,1139547060200743126),(537,98967590600758),(538,123709890961623),(547,14832697501),(549,16711950553),(552,136904298856605),(555,139103053611165),(558,968379483135492160),(562,15101264085),(572,23757471843),(573,76473708738656327737770163),(575,1859799),(577,4612122919273658318877),(578,12953550993),(589,15637995687),(595,1139516821147631786),(603,626472923812703676112727154774),(615,544999333096251417),(619,1139547061408727245),(620,139103388950701),(627,1765472083670319150),(640,4612235524110098907218),(648,562985691509096496),(651,136902151110825),(652,648561780674912271),(657,117660227854422),(658,463919145969926223),(666,9150688575525054218447),(667,9335169527058145902765),(668,1008891537675518010),(669,1187979),(670,12617998490),(679,113257147588662),(685,16980582593),(689,1022377595532795942),(698,9334921798839721664636),(700,4612235521359776063548),(701,9150648036530935464136),(702,106115422945461),(703,12953550905),(710,9002974981652933689372),(719,11745468558),(720,4612231017210392829981),(729,2028404384168011861222355525255174),(730,14315123789751604543522),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,15101198512),(736,247603725590029681966163705866),(737,3187043),(738,6789199049178161004692),(739,120956615057555),(740,133604220297363),(743,80273610948675),(744,139104932724937),(745,3285347),(746,1035908187906162790),(747,136904298856649),(748,1089951383434608754),(749,702641815480746012),(750,1116972981198831736),(753,14765605051),(754,15839543503),(755,124258371461295),(756,1851597),(758,102266259095598),(759,98968060395688),(760,963853893275631759),(763,562985691509030944),(764,61056436064227560790884384),(776,12953493680),(789,9335169520462418518216),(790,86322065752118),(801,109962371203209),(802,810744701695393960),(803,846779546095444141),(804,16616688732438838669006218255830958086),(805,4464548950739855573017),(807,1286294),(809,120960373448851),(810,16980541660),(811,103366643826845),(812,106114684625049),(813,120956816359563),(815,1135006073687965820),(817,86321931640974),(822,837754752641056826),(823,16980320457),(824,136904835760332),(826,102816284008595),(827,842269347720315015),(834,11745443985),(887,14832836817),(888,38688024583651682209234961),(889,4058747620858488348719),(890,12886327359),(891,544971292731129894),(892,85220540768310),(893,13892763783),(894,119311240405195),(895,6309281903255759478798),(896,102816082608270),(897,33249260347934903160397866),(898,139104932864208),(899,6309281903255759478822),(900,10537296014),(901,1204366),(902,13892788359),(904,38690090776634818042658848),(905,1094477525801844870),(906,127557309145291),(907,1139547610761887961),(908,995401079087431744),(909,16980443344),(910,9335043399328464060556),(911,15101296794),(912,16980394186),(913,851266649557827642),(914,96768768655499),(915,123709018415257),(916,15101264079),(917,14429659278),(918,14429667481),(919,1261583),(920,13892968602),(921,963850593868234838),(922,16711950537),(923,8486466158039661928582),(924,657604169670508590),(925,106114483200145),(926,15101264073),(927,837755852756664378),(928,1008911882130563130),(929,138553499058305),(930,86322065752122),(931,1134987379708313724),(932,864771402066083904),(933,1008886590141939808),(934,837749804301860922),(935,121506236194840),(936,139103322177743),(937,139104530112714),(938,1013394037120024630),(939,139103322218696),(940,139102986444973),(941,118211057508499),(943,1135043461982617789),(944,136355885326525),(945,1116998823077904536),(946,139104060407989),(947,1139544312226742453),(948,15101296852),(949,80273610948662),(950,106115489980589),(951,139101174358189),(952,1117010368217661497),(953,16980353224),(954,1117015867252219958),(955,113811198787734),(956,123709890855112),(957,13892796555),(958,13893066891),(959,1116977929001156728),(960,113811266068650),(961,15100936337),(962,963869287847886934),(963,11745312907),(964,864787345521631296),(965,10336018579),(966,12550611091),(967,103366643761291),(968,13893157006),(969,15101305041),(970,1802379),(971,102816149790886),(972,102816082477195),(973,1035951066040360999),(974,106115490054319),(975,133606502359210),(976,9298194954321929101383),(977,117661636952203),(978,4722803382616874156064),(979,136352327803005),(980,1135030815182258254),(981,138555109933185),(982,136354475802753),(983,136354475286582),(984,12953551021),(985,16980123821),(986,8301989710653403234502),(987,1134992872366907451),(989,8929061886975671803965),(990,927847083804196911),(991,927847088032440384),(992,102816082411655),(993,927821796849270862),(994,1117019166458519654),(995,1117022465396441256),(996,995414828889276592),(997,1044956623813607624),(998,563016481593032760),(999,3210012722792375828505),(1000,11745312913),(1001,4611978786491785805853),(1002,136351858401432),(1003,517946946456313882),(1004,12617998514),(1005,11476877451),(1006,14429937811),(1007,436897548205604886),(1008,4501528034770401321015),(1009,968387732895555719),(1010,10537320595),(1011,9298010295746184970396),(1012,1261591),(1013,7651246166),(1014,16242229475),(1015,102816753819802),(1016,3579064714900315496473),(1017,1761427),(1018,14430101658),(1019,4243030392569378160662),(1020,1049409090042626104),(1021,12550815914),(1022,1044948926627971215),(1023,127007955288150),(1024,8744333220418295660604),(1025,136354878636147),(1026,977373487780929670),(1027,10335936647),(1028,8053899350),(1029,16711041110),(1030,8053997654),(1031,1035945575932084363),(1032,117657945956491),(1033,1286286),(1035,936862532081139847),(1036,103366643802266),(1037,123155705282656),(1038,4464503913093844484121),(1039,3210026236889792823321),(1040,11208343687),(1041,5030567478075590503226951418216480),(1042,9298167940976341516444),(1043,6973445756352803045408),(1044,6530723898583773806624),(1045,436896997308817433),(1046,1116976274834137143),(1047,106115422855322),(1048,15101141145),(1049,1008923974476701785),(1050,53332287078425),(1051,8707872122370828664976),(1052,14765670587),(1053,4501523521823851372599),(1054,4722911482202137485337),(1055,14228791503),(1056,102816149790862),(1057,1400971),(1058,33249260347934903093248014),(1059,33249260347934903160397838),(1060,15167774859),(1061,14161232019),(1062,1089988771796639898),(1063,103915594293390),(1064,38690090632502035633012768),(1065,16980394154),(1066,2040035),(1067,932356185352691847),(1068,517946396499173414),(1069,139102315430088),(1071,13960339654),(1072,15101305032),(1073,1035924132972314758),(1074,8117522241875204046988),(1075,1139544310079357082),(1076,129757875929289),(1077,1040428282691043463),(1078,6973445756352802979872),(1079,1532054),(1080,96218878623886),(1081,9298248997517256466510),(1082,123709823844559),(1083,58337644507940566846529706),(1084,10066968622),(1085,14094557338),(1086,15101296855),(1087,10335953035),(1088,15101264077),(1089,9150449786876590481433),(1090,1117016417008984216),(1091,133605092835482),(1092,14765605011),(1093,15101214925),(1094,7084252354570109820987),(1095,8302030247994227081244),(1096,114363102478511),(1097,1117022465396703432),(1098,134704738697416),(1099,123709622509772),(1100,7084401006900703273116),(1101,136904298930380),(1102,10403078286),(1103,123709286916241),(1104,4501523500931586908202),(1105,71633577741666679998275676),(1106,136902151110809),(1107,12953518253),(1108,1035941169227751463),(1109,15101296841),(1110,16980385993),(1111,139104060383445),(1112,120960843423946),(1113,963883581632667694),(1114,9335174031209676832968),(1116,120960641597467),(1117,14429921343),(1118,128104850071694),(1119,16980222106),(1120,123709823328401),(1121,4538335941879778246681),(1122,139104597319868),(1123,123708816728209),(1124,4464404833902378024992),(1125,124808664146098),(1126,129757942915241),(1127,123709622419609),(1128,15101231313),(1129,134702725243050),(1130,62871522110316104501043340),(1131,114363102093451),(1132,16980394189),(1133,114363102445713),(1134,13892763793),(1135,15167996043),(1136,12953518225),(1137,15101239504),(1138,84672462856331),(1139,139102986608851),(1140,8486466158589753508040),(1141,13892821137),(1142,96768768532615),(1143,896312544523829383),(1144,56220806572727744059539488),(1145,139101174431901),(1146,38690238350587407785787421),(1147,127558450053325),(1148,71334297779294275073671200),(1149,3578961118364319547417),(1150,111064097464474),(1151,139104060244156),(1152,4464548966684519170080),(1153,114363102478471),(1154,133055068405939),(1155,16980320460),(1156,4722911482202070376473),(1157,1116928445541433369),(1158,136904768757977),(1159,1139540462862344379),(1160,12953452601),(1161,128106058088617),(1162,13960224937),(1163,123708951314567),(1164,136902151209113),(1165,102816284008602),(1166,4501275802402057142291),(1167,1035945575999725773),(1168,94018647244934),(1169,15168037037),(1170,117659421818943),(1171,139104530301141),(1172,869290946491195534),(1173,1139544312227045589),(1174,12952510513),(1175,14765236363),(1176,1139531666232508604),(1177,106115422896285),(1179,139102516641946),(1180,792729753094414482),(1181,680124364347875382),(1182,10067517575),(1183,1089974476467503274),(1184,102262970998838),(1185,4722884457306241089595),(1186,16980386008),(1187,136904298954965),(1188,1139547610761756872),(1189,15570698413),(1190,9335169527061367455956),(1191,8117544759873340907660),(1192,3579091739248066830365),(1193,1139540462862213293),(1195,9335169527061367455961),(1196,134706416558269),(1197,15839338695),(1198,15839338672),(1199,127557309046929),(1200,139102986281117),(1201,123709890822301),(1202,14094516411),(1203,102816485294234),(1204,139103792013524),(1205,114912522731674),(1206,12550643854),(1207,614082944101024231350744875040),(1208,139104597016749),(1209,1139547611231576264),(1210,13892796561),(1211,127557241938065),(1212,8486479672687237652682),(1213,14564368591),(1214,124258774278283),(1215,96218408689806),(1216,116562125742280),(1217,1017924578943811722),(1218,106115490029721),(1219,16443416783),(1220,563016481593065532),(1221,103366643761309),(1222,134703127920821),(1223,106115020071065),(1224,129757875806377),(1225,1094477525197996179),(1226,106115221594269),(1227,869298643206905910),(1228,990895282651816076),(1229,1040428282691272873),(1230,8265100726655300206736),(1231,129756332269741),(1232,66498447057536491931697290),(1233,869296444452053046),(1234,139102315413658),(1235,113813011112134),(1236,1049399193229869094),(1237,129757942849705),(1238,1117022465396433069),(1239,680096875953184838),(1240,8265082710607321956496),(1241,16711950556),(1242,9298023808193931870364),(1243,8265109701964690702432),(1244,98416425255046),(1245,113813010727054),(1246,788210208669253766),(1247,4722659249284238778385),(1248,8929093429219252453522),(1249,968357492902936600),(1250,5030567478075590503226951418118176),(1251,15168299178),(1253,6530723931569323991072),(1254,65288783458239153595138196),(1255,14161174670),(1256,16980197533),(1257,73147908202978552159813771),(1258,15101173914),(1259,7084252339176946802713),(1261,127007553347719),(1262,38688024583653881232490513),(1263,10537255051),(1264,1117015863091470423),(1265,12550643862),(1266,15168020650),(1267,12617998506),(1268,1089970077414260850),(1269,869293696008708231),(1270,837768498281513023),(1271,1013422628717961364),(1272,837768498281513018),(1273,11745280135),(1274,11745304711),(1275,96217066496016),(1276,9335169527061367193780),(1277,1253523),(1278,864790096045736000),(1279,842269899086971035),(1280,864793943195304000),(1281,38689205319407381053177873),(1282,792729752087707787),(1283,8486466149785069477952),(1284,102816753819818),(1285,101716571013289),(1286,9335142475223274987690),(1287,1139547060603052205),(1288,96217603424391),(1289,127558450053296),(1290,16980443312),(1291,1035929630933377194),(1292,14429692051),(1293,118210050777223),(1294,139100771664029),(1295,16980345013),(1296,62266284428242797739458694),(1297,9298248963432396005392),(1298,136905037242544),(1299,1139547610761617589),(1300,1139547611231781052),(1301,33249260505578484384784401),(1302,53199082445646305766228104),(1303,123709823844564),(1304,16980541628),(1305,1139547610761887925),(1306,116562259968145),(1307,120960373448861),(1308,13960339598),(1309,1117010365533331510),(1310,106114617491598),(1311,136905037045961),(1312,11208450182),(1313,1117015867252736089),(1314,7896134288640320413774),(1315,8929233021562488823895),(1316,11745337483),(1317,3800466176732373311510),(1318,117660629778495),(1319,1139513522210095258),(1320,134702725243055),(1321,106114953125942),(1322,869293696008462390),(1323,15100780698),(1324,972878684850552855),(1325,123709488234700),(1326,1139531664621772981),(1327,995414821036482614),(1328,84122774093878),(1329,10268844167),(1330,4612231017211601076286),(1331,4058576456583313965070),(1332,71334297747769077682077728),(1333,4612235521359776063517),(1334,1139544861982597307),(1335,13893181575),(1336,995364245246730300),(1337,11745280145),(1338,54408119017795615619891334),(1339,1116991675178483832),(1340,1433739),(1341,896269658066968598),(1342,9298249001915302977622),(1343,10335928343),(1344,106115489980561),(1345,1139534413400842421),(1346,96768768712870),(1347,106115221545021),(1348,7121294495597609738408),(1349,846779546229465235),(1350,139103321989307),(1351,139102986444987),(1352,139104060448956),(1353,124806650757288),(1354,6641602578041531351174),(1355,1121502422705234089),(1356,103366643810479),(1357,106115422830749),(1358,10201063448),(1359,810742502202212376),(1360,14497218655),(1361,810742502403670154),(1362,927840490828922958),(1363,549472143847800858),(1364,8929151935873978343439),(1365,8929215042904819138769),(1366,12482764847),(1367,116562259935377),(1368,16711688361),(1369,1008905284121591904),(1370,47153494062834282639663137),(1371,684626314707345437),(1372,54408008319304680359378960),(1373,33248928387619565565501457),(1374,4501550550019692281918),(1375,127557241798801),(1376,549472143847866394),(1377,806210858115325990),(1378,36573806464468972835561497),(1379,13060808275024002474022),(1380,15053056634984634048550),(1381,2287662007757119340563),(1382,136904298963161),(1383,576527829895462971),(1384,9150688575525121327311),(1385,3800452665383265624078),(1386,623994927707701334441653354552),(1387,7895913608963064643670),(1388,139100637495465),(1389,12617998493),(1390,33247747701406211737231398),(1391,102816082534545),(1392,846779546430816403),(1393,123617129618052973334986786),(1394,113812004118673),(1395,64684431138816591129526358),(1396,10537345171),(1398,96768768458891),(1399,14765645971),(1400,10537279627),(1401,13960339591),(1402,12953542813),(1403,16980189360),(1404,5111766447781267970823187885375538),(1405,9003105580547723968659),(1406,4929155430057332151107215161786400),(1407,614082944100835068621523222560),(1408,4722659249834733010976),(1409,562985691509096480),(1410,129757473013905),(1411,963869288183488598),(1412,576529479162904635),(1413,4612203964823819755546),(1414,1679530),(1415,133605024907350),(1416,1013428677441200273),(1417,123709554925713),(1418,123705595469969),(1419,1094492364644991023),(1421,127556839334064),(1422,1094492370080809017),(1424,139101174366377),(1425,4612230989720387510304),(1426,1035951623716331725),(1427,96768767647783),(1428,139103724503209),(1429,123709823746201),(1430,139104060416176),(1431,136902151151773),(1432,128108541042831),(1433,1067476821309268121),(1434,963885233048445062),(1435,3578961118364252373021),(1437,1089988765822926907),(1438,76472454166387487000559702),(1439,64682770769682432432463910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566906,get4 s2566906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b42c685270d9d 0xa5c14e80cd0132 0x1a0434a86a30136 0x1742b785230cd6) (w 0x16c07a8a7e8133 0xafc32c87848137 0x96c30f82e90576 0x7bc04d8249049a)) (q (w 0xdc14281db03c2 0x285204dc17d09c6 0x77c24681ef094a 0x4e2718013002e) (w 0x540ef81ef1429 0x11e4245848f094a 0x4c1248ae30bc2 0x26c0d381a502f2))) (q (q (w 0xdc32886cb0d62 0x16ca00ac17d09c6 0x69c0d282510026 0xa0412c82450496) (w 0xdc32886cb0d62 0x89400a401382fa 0x4e0be891d0026 0x14d200ac2bb1679)) (q (w 0x542c585870796 0x151435d84d11322 0x174291866b09ca 0x148428140178132) (w 0x26e2ef816502e6 0x4c36680170b49 0x19ac3408695006e 0x264204805d0a46)))) (q (q (q (w 0x33636486d10b5a 0x13d44ae8927155d 0x7bc0f9860309a2 0x129410b8a1482cb) (w 0x1e14268876682f3 0x28520bcc179002a 0x5e625281790422 0xdc0f0805b167d)) (q (w 0x166413f817d0da2 0x1a0434a85230cd6 0x1a040be822083e7 0x7cc34a85230cd6) (w 0x2b8c56441f3819a 0x1b2c0ed81650487 0x5f436780370ca2 0x5940d2824282cb))) (q (q (w 0x1b2c0be817903e6 0x148c33586810ca2 0x1664368809900ba 0x1a54066856d0d9e) (w 0x33434a856d0fd6 0x33604c805d0ab6 0x59601b81bd15b9 0x5e627d8179158d)) (q (w 0x6f601b8abd0da1 0x19ac34a84e30ab6 0x1b24204805d0a46 0x5c0de41f38132) (w 0x102436481f30d9a 0x26402e855b0d2a 0x2b8c2f08178802f 0x1b2c0be8165048a))))) (q (q (q (q (w 0x1b3c34080370ca2 0x174291866b0fd6 0x33413b85990132 0x26634a80170ada) (w 0x1b3c04c853f0da1 0x5e34a80170ada 0xe7404cc4d109e9 0x3360f781f90c06)) (q (w 0x5962d7803705be 0x9d427180cd03b5 0x5e60b2817d006e 0x1bda0dec39d08e5) (w 0x5920bcc17d02f2 0x5c36886a30ee2 0x1a54291866b00ba 0x7ce01b82de82cb))) (q (q (w 0x1b443b881790fd5 0x5c35185230cd6 0x17434a8681044a 0x151428186ce8487) (w 0x5dc2da85c302e6 0x1b3432886cb0dee 0x114c0bc85890a3a 0xa7414c86370486)) (q (w 0x1dc40b282970536 0x19ac34086950d46 0x1b4400b805d0a46 0x148c58b866a82cb) (w 0x26449588d082e7 0x5f4587417989a2 0x1a0400987ea8487 0x543b3878484a3)))) (q (q (q (w 0x13440bc8211042e 0x1a041128250802b 0x9461e287c882f3 0x1faa111c2230d01) (w 0xdc111825382fa 0x1a04112817904ea 0x89436781730da2 0x148c33586810d2a)) (q (w 0x1b320b9c16500ba 0x4e34085450026 0x1a0401b82530489 0x4c14b857f09f6) (w 0x174291866b0d2a 0x4e0b981650da2 0x1a020bcc43d1171 0x2ccc4ab42218442))) (q (q (w 0x88e21e847308e2 0x16da129c38b09ed 0x694123809b018a 0x1b2c3588359034e) (w 0x1b4434080370ca2 0x1e12062c61f0d9e 0xbb43ea81971506 0x88c062829705d6)) (q (w 0x8840be817b02ee 0x187a062c66b0d02 0x4c062825b0446 0x1a54368816502e6) (w 0x5c02e85230d02 0x1c141ce86028027 0x2fa062c2dd029a 0xd4c4cc858f0a62)))))) (q (q (q (q (q (w 0x105c20689ef06aa 0x114c22884711136 0x2fe14b829d0c6e 0x105c418875708e1) (w 0x594062861e82cb 0x2fc33581a1006e 0x9540b2861e817f 0x1a0434a86a3017e)) (q (w 0x4c00b805d0a46 0x31629f8012817f 0x105c48c84b708e1 0x21640be880882cb) (w 0x5ce36786810a9a 0x5e40d0c2970fad 0x5940b9824d05d6 0x4c05f80c50d9e))) (q (q (w 0x148c33586810d2a 0x7ca009c01700ba 0x1a0205fc0cd0b22 0x1b3c291866b0486) (w 0x31634a80130ada 0x2fc066c2770ded 0x1a043688771018a 0x5c34a80130d46)) (q (w 0x202c291866b00ba 0x5434a80130ada 0x1a54009856d0d9e 0x26ea009c05d002e) (w 0x5626588490092 0x5e0e081cd098d 0x13d427b84df0ce1 0x1761ca8a348093)))) (q (q (q (w 0x84c3c240498092 0xdc4a140bf8432 0x59611c8586818b 0x5920b9c20715b1) (w 0x17a44a44165847a 0x7ce1cd886882f3 0x886256839b09ed 0xc02121c3951291)) (q (w 0x226c2384275896a 0x11cc566847484ef 0x227c44d846484ff 0x299a140c27f0726) (w 0x3fc38f428580be 0xb760a386368537 0xfcc362837b0f49 0x7e4428439388ce))) (q (q (w 0xeee2578abe8773 0xb2a228c9890d11 0xb2e14882950386 0x115617882f507b9) (w 0xa52232c3070de5 0x12360d98293136a 0x12a60e881c91449 0x182a25bc4e50d79)) (q (w 0xe4e1c9846707e6 0x137e31f82d50e21 0x10dc37682d30e21 0x1b021c9c39309be) (w 0x13da26fc4e509c6 0x14161c784b30432 0x1486416890b0c29 0x148e41688830c31))))) (q (q (q (q (w 0x2a8a296c1af13c9 0x115c49845358016 0x160627188468aff 0x163610982190bdd) (w 0x17fa142c1f90509 0x1b3a2d9c6a100be 0x16c435145b58ad2 0x25744d845c38d92)) (q (w 0x4160828ae68bbf 0x2ae202ac055025d 0x1b0a2f5c007001a 0xb1402a46518ada) (w 0x110c05e812a80ab 0x19c602d808a8887 0x2ee05d82c30259 0x17d2096c2190775))) (q (q (w 0x4d21ddc14b02a6 0x1c1606986cb80d6 0x1e12387c6ef0255 0x95c3624711855e) (w 0x2f4079475d8cfe 0x1c00685da8f4b 0xb0c4f847b98016 0x3ec47242c5858a)) (q (w 0x20560a586348f93 0x13ca3f0c4770fc1 0x15b4347484783a2 0x220e0e0853490bb) (w 0x2a4a45bc2bf0a6d 0x85c45cc2bf0576 0x242e15d898491cb 0x17b60608aad0bd9)))) (q (q (q (w 0x24664f8856b0cbd 0x24762b6856b0dd5 0x247434f85690d35 0x24c6154820e923b) (w 0x1a7249ac4d11321 0x14d4253494387fa 0x187c0a7860292ab 0x183c0a785f49333)) (q (w 0x5143dc49b5956e 0xafc10749bb953e 0x250e4a18616841f 0x1b4a4e4c4370c7d) (w 0x1bb24ecc62907ea 0x85428b49c99392 0x29fe1fa8622946b 0x2a0e30e81450c69))) (q (q (w 0x13245bc171116d 0x41c214404d89a2 0x1b0c1bd8608820f 0x2c0038a948853) (w 0x2a8e59d8694952b 0xdde1d183bf06ed 0xba2556c15f0995 0x20942174aaf854e)) (q (w 0x10dc16a4825885a 0x3ec3bd42d585a6 0x185c1fa86948ef7 0x210e42181b8956f) (w 0x211e108884705d9 0x22c047832b0071 0xcae15e87b08073 0x1ec6305805f0d89))))))) (q (q (q (q (q (q (w 0x270a554caa90c11 0xadc16249c381aa 0x2ae622f8ad2858b 0x2a2a55ec55b116d) (w 0x13945154a8b814a 0x2de0b880b69457 0x1bc208ec2650239 0x138423246f185a2)) (q (w 0xdde004837688cb 0xee229bc1710a6d 0xb5c2c043b985a2 0xa1627282848b03) (w 0x77255fc5ad0aa5 0xb4416f4ac789ca 0x2b362d385509593 0x1922569c2cf10a1))) (q (q (w 0x116c1c9415982b2 0x13e0a0804e8727 0x100222dc5a30bd9 0xb5c12c4401806e) (w 0xdde1bb891c84b3 0x2cda1dcc5af0771 0x16bc56945ed806e 0x12610980488c93)) (q (w 0x13e24cec2fd1339 0x14d2569c35706a2 0x17bc4aa41c7838e 0x2b6607a8aa692ab) (w 0x2b762fe814f0c2d 0x1a4a571c05f1571 0x17f2573c699060e 0x185a575c6090ada)))) (q (q (q (w 0x2c663128b178ada 0x107258fcaf10e95 0x2a9a599c47511c6 0xa9c4f44b378542) (w 0x2aac2394b398552 0x11c420787689557 0x115622a86b09677 0xcbe23a832f11a9)) (q (w 0x1a5634a83f30d2d 0x2cf636b84e10d79 0x176259fc4e10d8d 0xfcc3694b419112) (w 0xaf43b64b438dba 0x2d16089853c8edb 0x1b9a538c2a114e1 0x15b44f44b3f967e))) (q (q (w 0x15b434c4b4793e2 0x15b436c4b498dc6 0x15b434e4b4b8d2e 0x1a5434e4b4d8dd2) (w 0x80e10182ee969f 0x2bb20d5c1ab0a69 0x71401c406780ce 0x53c2ff41c583d2)) (q (w 0x2d4612e8abe95db 0x1e263c4815313ed 0x2d4e34781510c2d 0x176a5aac10b0271) (w 0xdba5abc10b01fa 0x1a4a034c069068a 0x2bb430c46518ca2 0x2d661a0898295db))))) (q (q (q (q (w 0x237a5adc10d0e91 0x112421548df836a 0x3b440280e896bb 0x2d7e190831a900b) (w 0xc025b0c1ef0bd9 0x70c29b462b8c56 0x26b25b1c04d10a6 0x70c02649ad89aa)) (q (w 0x160c5964b6590a6 0x1a6427086928b07 0x281e50386a0965b 0x2b9a2dac5b50da5) (w 0x15e23d0c7a10ad6 0x15ac3634579886e 0x54c0a885f295cf 0x43c0a58b5696cf))) (q (q (w 0xe3c0344a019402 0x2d5e0a585da80d3 0xeec31981490bfd 0x2dae1c78a3896d3) (w 0x2db61a0896b10bd 0x2a9a5b7c4ed0c21 0xc5c3f64b71853e 0xc1a087911306)) (q (w 0x7b40cb81aa96e7 0x1fc4de41ab83d6 0x2408b89d296eb 0x1b4422f86c493a7) (w 0xffc201862a96ef 0x299a5bcc38b080a 0x11cc2044a6783de 0x2df6192831a96f7)))) (q (q (q (w 0x235e1a188d70859 0x255a5bfc3b10ca5 0x2e06202889706a6 0xf7c4454b8388e2) (w 0x20f43a743df912e 0x10242ca83ed119e 0x20f60a385f28e9f 0x1f4a445c0db1279)) (q (w 0x24f612d85a30286 0x102252fca5f0cfd 0x2dee5508b7b086a 0x11ca5c2c4210271) (w 0x2e262048b8790c2 0x18725c5c45f0d8d 0x5342fa4b8d87ee 0x20f430745f58286))) (q (q (w 0x293c15a8534907b 0x2d8c42984b50522 0x20a427b4b8f8e36 0xccc0cc80349053) (w 0x2e2c369403589ee 0x18dc22f86349717 0x1b3c22f86c29723 0xbec3a78a5e9727)) (q (w 0x264e57d89928e9f 0x7452fc0dd1372 0x4ec09c87611022 0x13c229ec1130a7a) (w 0x10c42cd85951002 0x4c22f86930542 0x2a84393832d0a7a 0x2e24455843f1722)))))) (q (q (q (q (q (w 0x1d3a196cb7b0812 0x22ac1968b930a3e 0x2ddc5c484091542 0x10244568b7b1716) (w 0x1484172432d9712 0x16560a6800e8a7b 0xcb45c483131541 0x1a0422f867e865b)) (q (w 0x187422f861e8b37 0x102413f832c8e4f 0x1d3e2388408865b 0x2006204840708e1) (w 0x2a861cb886110f9 0xbbc17687d50fcd 0xf561ea869295f7 0x96c5bdc0c70801))) (q (q (w 0x10e4468832c9713 0x96c1ea4b958812 0x4c5bb8b9308be 0x19121eac59b1716) (w 0x166a5cbc6110a2e 0x102249ecb77127a 0x22a440e429b8536 0x166c2d1820b1166)) (q (w 0xc3c57d854508be 0xa6c5c88b77127a 0x2e542a380131716 0x1d3a14dc5470e4e) (w 0x10241ea830f87be 0x1c9a14dc29b172a 0x2e54204829b061e 0x102420284708537)))) (q (q (q (w 0xf5629f829a861f 0xc3c13bc37904ed 0x2e5414d83d50812 0xc3e087887e8537) (w 0x742a3881114bd 0x2d1409c813b0ec2 0x1bf43a743d58226 0xf54215842d0756)) (q (w 0xf5614d832d0226 0x57a2d1c8490275 0x1d3e1fc8295036e 0xa5444f81b30101) (w 0x743a78009014a 0x10e45a281390276 0x1c7c089832d0812 0x10241ea874f8226))) (q (q (w 0xa6c3a7853f0536 0x1ec09f429b8812 0x10241c5829a87ab 0x2184595429b865a) (w 0xcb43a7c3970722 0xcb214dc29b0812 0x22ce14d84091706 0xcb432a852911a1)) (q (w 0x24f6204829b087a 0x12ec462822f0a35 0x24ac29483ab0ea6 0x44c086853f083a) (w 0x151c45584710e3e 0x8be204829b087a 0x102414d843d1165 0x10043494753845e))))) (q (q (q (q (w 0x4c12d845f018e 0x1c7c44d811316ee 0x1c9c5c9837908e2 0xa6c21e87530b36) (w 0x88a117c22f0812 0x24f4117880104ee 0x88e14d8409087a 0x10f41b6897b08e1)) (q (w 0x1024196829b0446 0x8be2fa883c8447 0x9de30b81430c61 0x19ea14dc2230b49) (w 0x54c300432d8a46 0x17fa1b6c6bd0d42 0x88c2334409841a 0x119e39e896288bf))) (q (q (w 0x1812291c2231405 0x166e5b38621029a 0x1b1c1698abb0c19 0x138435342d38446) (w 0xd5c44945a58d42 0xe6423a435186a2 0x1d4e1118ace8e4f 0x11a2400c1c31085)) (q (w 0x99410144698446 0x88610682208407 0x1a9241ec29d1601 0x1b12459c59b15da) (w 0x29da462c6bd0b5a 0x84449ecab30b5a 0x100c3ab4a03842e 0x297e12b8a688807)))) (q (q (q (w 0x1ab240ac8150d41 0x1e9e3d386ed0b5e 0x51c1f3830f0be5 0x21fc2fa4a698286) (w 0x29a430785db021e 0x4f4035822e8beb 0x17d63ee85f501b6 0x29a6303817d0bf5)) (q (w 0x27c2036c18500d9 0x1cb20c2c2130432 0x16a43634abb81fa 0x68c5634acf8d7a) (w 0x7bc14b80a895db 0x1af2580c2e505c2 0x134447f4815902a 0x21ce43986c496cf))) (q (q (w 0x11aa1ebc22307ad 0x88c231446b8446 0xf6e11183da88c7 0xf621eec22307b9) (w 0x88c1b043d98446 0xd8e111836286c3 0xd921afc22306bd 0x88c53243658446)) (q (w 0x120e111848294cb 0x31201dc2230075 0x88c06840c58446 0x2406111890081a3) (w 0x2c224a8c22312a1 0x88c47a4b098446 0x1156111845491eb 0x1baa111c2230bf1)))))))) (q (q (q (q (q (q (q (w 0x175a2fcc5a90ab6 0x157438a45d78716 0x21d238ac38b1136 0x23a438a8b7790c2) (w 0xe2c2a185410bae 0xcac59789e88baf 0x251c46847159562 0x3424a3c39712c6)) (q (w 0x2ae402d805f0356 0x8e44f482c70322 0x162427484dd0ace 0x15342cb880d0b0a) (w 0x1b8c2ad83750d86 0x175c3ab852f0a82 0x10341ce8609072e 0x6ae13f894711a2))) (q (q (w 0x20342a08ab90dc5 0xdd42eb86c30a9a 0x213c4f4440d84fe 0x82c3088ab105da) (w 0x103402d805f01a2 0x6ac37585ab0d52 0x165c13f839d0c12 0xf6a0d5c5d70d86)) (q (w 0x5f440f427f818e 0x207e1838364881b 0xcca0d5c53f0355 0x2182199c0210032) (w 0xcd41b047358e6a 0x159a5c1c427128f 0x26cc23a895909de 0x6ac27d82eb05de)))) (q (q (q (w 0x7c0c4444b8896 0x26cc39e886092b3 0x9fa225c44b0ac2 0xc1c1ed4561860e) (w 0x243648685669717 0x2e4613382610c89 0x2cc60f38b3103d1 0x17625c9c43108d1)) (q (w 0x11c25cac53b00d6 0x10fc31e4b99887e 0x2e762fb86ea9737 0x18f25cfc6f10ce5) (w 0x17b431e49bf937e 0x267e26e899e9743 0x1762535c43714d5 0x1f24531813901f2))) (q (q (w 0x52c31e81530c12 0xed25d1c1510c4a 0x139414d44438886 0x34c57885d8974b) (w 0x18f43048ba3019e 0x5440a581530c4a 0x16b41f984629747 0x16042a086e288c7)) (q (w 0x118c37488a503de 0x2f41da810688c7 0x1b3c23184310cb6 0x10a431280d50d12) (w 0x1dc023814f0ce6 0x277c304805b00ea 0x2e8c354800915e2 0x34c06785d8817b))))) (q (q (q (q (w 0x18245ca881288c7 0x2f42318625029e 0x4a404282ec914b 0x24742d4829a974f) (w 0x2e9c15582c10dd6 0x1c433984e505ae 0x1a2409d89750d86 0x1824452809d0146)) (q (w 0x2f42318625029e 0x118a05ecba30d52 0x52431286090a76 0x2f605e863d028a) (w 0x27a2452c21513d1 0x4e25d1c26504be 0x4345ca4ba7817a 0x3fc31e81490c12))) (q (q (w 0x2f605e8ba7027a 0x4f409c80f91729 0x265445282ee974f 0xb9c09448a58e76) (w 0x49c04942e7810a 0x27a40ce839d037a 0x27417382ed0c22 0x229439d8133172a)) (q (w 0x2f436c8ba71026 0x49e51b891c813b 0xf2432d80ff1341 0x1c5443e8769110a) (w 0x27604e80bd0db2 0x2720cec21704a1 0x27605e86d9087e 0x11c405e843f0db1)))) (q (q (q (w 0x27605e86d9013a 0xb9e01b80c10d35 0x73c19747158536 0x184423a819d13d2) (w 0x86c1ce81bd090a 0x27431e81410c12 0x27605e86d90c4a 0x2f436c8831170d)) (q (w 0x2f436c874f013a 0x484075409d813a 0xe64430412188e2 0x51c3938608865f) (w 0x114c3ab863d082a 0x27435480bd0db2 0x1b640a38b9a8e9f 0x182404e86a9017a))) (q (q (w 0x2e1e12b8688914b 0xe7423a84170dd2 0x27435480bd0db2 0x2b243394417914a) (w 0x105c27a81ef041a 0x18f446782a506ae 0x22941ce8b1508ea 0x1b643a786eb0b56)) (q (w 0xd5e04e86a9017a 0x1b6220bc0091409 0x1d3e1ab80bd1182 0x51c31e8355129d) (w 0x11c4467874f0c12 0x1aa405e86d906ae 0x2f436c8473013a 0x51c31e80ff06ae)))))) (q (q (q (q (q (w 0x274354874f0c12 0x1d3e0538b9486af 0xb4434d8adf0ce5 0x94423348a5806e) (w 0x1b640f7839d037a 0x18f40a68609017a 0x1aa41ab86250286 0x229414d4a05813a)) (q (w 0x53430481430c7a 0x1aa42d583570c4a 0x236c36145ab813a 0x1c9c19185ab09ca) (w 0x1b642268963113e 0x18f40a68609017a 0x1aa41ab86250286 0x2f436c81bd013a))) (q (q (w 0xd5c312814d0c12 0x6f2226c09d0d52 0x1b6422686eb08a6 0x18f40a68609017a) (w 0x1aa41ab86250286 0xb0c044444d813a 0x1444375408988a6 0x21c410289e90112)) (q (w 0x1a2401188ed04aa 0x1f44051869b0bb2 0x3440388a7315be 0x18f44528a05089a) (w 0x18940a686090286 0x1b6404e86a906ae 0x50c5cd4089817a 0x27435483570c4a)))) (q (q (q (w 0x4aa226c0bd0db2 0x2d722d5c05301f6 0x16ac044812701fe 0x11cc44f83c9077a) (w 0x182431e8b13089a 0xd5c312814d0286 0x2f436c809d0d52 0x278c3a7813a8113)) (q (w 0x152418d409d81fa 0xc9c18940bd87d6 0x16b42fc86e8824f 0xd5e02d83648627) (w 0x1a3a1b2c37506bd 0x20e2226c0370182 0x11c4e945ab8756 0x90e1cd82428bf3))) (q (q (w 0xe4447b84af0c55 0x25a2315c2fb05fe 0x1024332474f84ea 0x199611c85888813) (w 0x21c60e481cf0125 0x6ac1bcc4fb06f1 0x1d0c3d3889b080a 0x22964e783b48f4f)) (q (w 0x1e4c3d384750e85 0x1d0c3d384710e86 0x2c0038a748e87 0x16c4559400b8b3e) (w 0x2de43a8459f93fa 0x1d0c2a485430f5a 0x1d0c3a887ac8f4f 0x1b5c2d886a6939f))))) (q (q (q (q (w 0x12cc0cb84f693a7 0x1a0c2d8867a940b 0x1d944cf859e94eb 0x195256fc7430b16) (w 0x2c4e3a189cf0a5e 0x98e14182630acd 0x98c2cf8a051399 0xda4452426389ee)) (q (w 0x140538263006a 0x20fc21583b50142 0xc0451f84dd0962 0x1e9c29f83050672) (w 0x1d0c4e787511626 0x1b642d886a8806b 0xc36199830c84c7 0xc340b581670b3d))) (q (q (w 0x12c426e8035021a 0xce41a18301147e 0x14fc5898305107e 0x1e9c3a18751139e) (w 0x1dcc2688a3e806b 0xd63a189cf006a 0xc3653b85af13f9 0xed2199c1270069)) (q (w 0x216c44483bd12e6 0xccc01a87a70ee6 0xc3201ac3410e86 0x22240b4816702d6) (w 0xe2c21e891711ae 0x1d0c1a080350f5a 0x1d0c2688ade806b 0x11cc3d680350a0a)))) (q (q (q (w 0xd61c78034861b 0xd43a185d10ee5 0x10f401a830d0f5a 0xd601a8743061a) (w 0xd435085b10d79 0x1d0c2ae871a861b 0x16c430243338f5a 0xc3401a805f0b66)) (q (w 0x1bbc27687168673 0xd0e19987ad0e86 0xccc3a18395120d 0xd42f4839e86d3) (w 0x22d41a98a250fda 0xd0c1b4899d073e 0x1bbc3d680350e86 0x167a193c333064e))) (q (q (w 0x1d0c10082071466 0x16c1b043338f5a 0xe4448387428687 0x31c33d4353864e) (w 0x148419643698c32 0xe5614e87d6865b 0x11ca227c44f09ad 0x1d0c21e832706a6)) (q (w 0x227c2394327864e 0x114e229847086a7 0x141619389450e85 0x267c0e480490bbd) (w 0x1d942c5852f058e 0x134401a87430b0a 0x109c215883901fe 0xce455c40358e86))))))) (q (q (q (q (q (q (w 0xa0c0b285668093 0x274a141c3270e86 0x150c2a085c30092 0x165c103804981a2) (w 0x14860d789e68673 0x14743f045af856a 0x7042c3874110a6 0xce42cf81c90b5e)) (q (w 0xa0c1ba839b14ea 0x1644268871b15ee 0x1dcc258853f04c6 0xd63a187ad006a) (w 0x17a2131c4d10e85 0x12ac4a489730fda 0xa0e3a187ad0962 0x12219cc8550985))) (q (q (w 0x13cc1ba805d0666 0x1614297859709e2 0xd414187ad0e86 0x107c19c404984c6) (w 0x1eb401a82630092 0x13440bc40358a0a 0xd44a2830c8093 0xa6c01ac743064e)) (q (w 0x134451f894882f3 0x98e2a08543123e 0xa0e25989ab0acd 0x1dca186c03508d1) (w 0x1bd406843278712 0xc9c0fb86548667 0x248c33441f784c6 0x804323426389be)))) (q (q (q (w 0x1a84167829a864f 0xce601a81f70cfe 0x1240b284b10acd 0xa0e2688283154a) (w 0x2a9425982071429 0x215413182830a62 0x7dc19c84df0cd2 0x22a40ed42638a82)) (q (w 0x7bc34981b30cd2 0x1b0c0d18af70ada 0xb3c29f88530092 0x21542cc86a10cfe) (w 0x7de131854103ee 0xbba131c38f09e9 0x6cc10580a910ee 0x18dc0a584688507))) (q (q (w 0x16c417e8431088e 0x13bc24a81e68673 0x12544a587848a0b 0x6cc58381e71336) (w 0xabc16e86a28b3f 0x261430f42dd854e 0x16be0a381410d46 0xe740de819d08e9)) (q (w 0x99430f81450d92 0xbbc15587850c6e 0x86c49884850c22 0x1e0c364419d8026) (w 0x16ce0ce86a302a2 0x298c578878d0e65 0x298c18787328b87 0xc3e30f80130f1a))))) (q (q (q (q (w 0xabc56d45b38b66 0x2fe00985b3017e 0x2fc31b8143061d 0x2b5a05fc19d0d46) (w 0x180c0a486370cc6 0x67605f86c91332 0x4c149c2ab0525 0x6743998043008a)) (q (w 0x1a8c0a4863715d2 0x1b244cc860302a6 0x3f4009419d817e 0x6740698139061f) (w 0x1b240a489990c6e 0x1aea0cec0bf0c06 0x44c00945b3974a 0x25b22e8c0d30272))) (q (q (w 0x18dc00980fd100e 0x180c2e8861f0282 0x262c31b45d1817e 0x98430f88830282) (w 0x4c05f860304d2 0x177e17682eb032e 0x17443c6878f0e65 0x65c3b188830026)) (q (w 0x177e2ef82ed05d6 0x41409c80b701b9 0x177c12f85af0c6e 0x174405f860305d6) (w 0x43c4ea45af8026 0x1e3408e8733119e 0x18dc3c281410c3e 0x16bc15582dd0552)))) (q (q (q (w 0x67405f86030026 0x258c59d411d8ba2 0x39432d42dd9062 0x4e43998b99111e) (w 0x187c31b81050f1a 0x4c351814d028e 0x180c0ce85d1023a 0x3f44a740bf817e)) (q (w 0x223c23983550026 0x41608c8b99119e 0xc3208ec4310bc5 0xdec08e8293017e) (w 0x1dc02280470d76 0x4ec30180d30e66 0x4c3c685c30272 0x41618781050d92))) (q (q (w 0x4762b2823d04d9 0x1c3a0cec2b30e21 0x12bc27b42b3810e 0x2d605a812a861b) (w 0x187a187c0bf08d1 0x2fc43645af820a 0x174601083188b87 0xaa615382a90f09)) (q (w 0x79a2efc0bf1389 0x246a323c1e912b2 0x15a414d466993fe 0x18dc12a85ae8deb) (w 0x105620a87268b5f 0x2d12387c8c10eae 0x6cc5804711855a 0xac446985868e2f)))))) (q (q (q (q (q (w 0x1d060d988528e4f 0x8a6114810b0521 0x7ac25183210ba1 0x17462578181061a) (w 0x20223a1c7410025 0x271435147518912 0x7bc1058a4d0eaf 0xaa43b88acc8f1b)) (q (w 0x4c25284eb0152 0x108c329478f8a9a 0x8d4399891b0156 0x1e5c054801f1092) (w 0x131426584ed1082 0x2fc3c640ab8366 0x13da329c5a70a9a 0x266c3c2878f0156))) (q (q (w 0x248c0d984c50ca6 0x192435140ab8026 0x1a0405f81ef0416 0x1a8c3b887d28ca7) (w 0x2aa3c6c54d017e 0x1d0c369875114fa 0x1d0e0d980128157 0x1d46055854d0a95)) (q (w 0x24342b381d90d91 0x131450488d309d6 0x6cc58381ef069e 0xf341b041d98da2) (w 0xdd41b383350d76 0x7a427b805b0996 0x7641b0c1b31662 0x2ac00986810d46)))) (q (q (q (w 0x82c1b041d98ea2 0x2ae055801303b2 0x19a20ecc6530da1 0x15040ec80a9046a) (w 0x2ac0d987ed0b3e 0xb8c35140ab8026 0x264414b81ef006a 0x28343c2893f1652)) (q (w 0x2ac49280bf0e4e 0x76626880130fda 0x23fc02e821d15ed 0x1e14298877111f2) (w 0x1a8c01a8925017e 0x13442c3858b0796 0x13442a089f886c3 0x2fc43687ed02de))) (q (q (w 0xd9e0f786a3006a 0x4c3c282b106c1 0xd841b38b2886c3 0x6bc3f680ab124a) (w 0x232a0ecc01303b2 0x27e411b8a4f0842 0x156c156890f14da 0x76600984d103b2)) (q (w 0xd9e3f6849109e1 0x150410f8af90da1 0x11dc36784bd051e 0x4c0ec85b50fda) (w 0x108612d8abe879b 0x18dc4c7861f1486 0x167e2a686c9086e 0x11a2329c38b0b65))))) (q (q (q (q (w 0x169c32986c90b3e 0x16d436980bf14fa 0xf341b387ff06ea 0x2ac33589250d02) (w 0x1e121b3c1d90fda 0x24fc0d784bd1322 0xd9e00987ed06ce 0x1b4453e85a70aed)) (q (w 0xaa44c88541099a 0x1fb40098367052e 0xd9e0ec85b50da6 0x180a1e6c2571191) (w 0x414419459f8772 0x1a0412b86c9157e 0x76453e83670d46 0x1bc430141058c6e))) (q (q (w 0x412329c0bf073a 0x19ac32986c914d6 0xd42da86d30156 0xd9c351868104ae) (w 0x1fe2082c1d914fa 0x29f40828829006a 0x249405f86d10ee2 0x1a8c01a81d90156)) (q (w 0xa942d7410586ce 0x76605f82e305ca 0x4163f685410209 0x2ac33589250b65) (w 0x10dc058863686cf 0xdd418745af8862 0xc3e1b3838b0d92 0x1b4a2d9c34106cd)))) (q (q (q (w 0x130c268830f0b5e 0xd9c1c586c90b66 0x2bfa187c1050026 0xa5c14286030486) (w 0x4c547858b0d46 0x13443358925017e 0x148c30142438346 0x110421e805d0d92)) (q (w 0xd0435d82430862 0x16d442984d10986 0x41405580bf061e 0x108c11b8b8e8487) (w 0x1d945138a6d0ee6 0x130c0cd878506c2 0x134404c871b035e 0x41405585b510a6))) (q (q (w 0x2494142c29b0026 0x1aec2728243061f 0xdc21b3c0ab0cd6 0x1cca0c7c4a3031e) (w 0x63e0c783170452 0x8a612180ab061d 0x1e14154897d031d 0x13c40e68105042e)) (q (w 0x177a0c7c01309ee 0x150435180ab124a 0x8a427186cd031e 0x2ac33584f703de) (w 0x23e20c7c3670486 0x134456a41cd817e 0x24943518771039a 0x1b4425282430156))))))))) (q (q (q (q (q (q (q (q (w 0x2b520e6c18f0956 0x93425586d1094a 0x63c25782a905d2 0x90c27a84d10026) (w 0x8a427585e48453 0x4141b3818f039a 0x1b342718284820b 0x19ac4928243020a)) (q (w 0x112c36440ab8156 0xd42d385a90da2 0xbac2688164820b 0x41436982ad02cb) (w 0x63e05580350026 0xab40c784d113f1 0xd408286d30ab6 0xbb2055c0130156))) (q (q (w 0x4c3c282ad042e 0x73606b8012831f 0x63c29584d114d9 0x63e00980ab039a) (w 0x28c42958b071531 0x2bf20e6c0130156 0x293401a80ab017e 0x73414b818f0d46)) (q (w 0x8a605f8826839b 0x2fc47c805d0b3d 0x7bc02e84f68487 0x12d41dc82e50c06) (w 0x1dc412184db0602 0x2fc29385290da2 0x293401a80ab0d02 0x734335818f0d46)))) (q (q (q (w 0x1a8c1148a30850b 0x2c740c78035149a 0x63c0558785050a 0x8a40b783608453) (w 0x90a0e6c1cd031e 0x14a433586d10ee2 0x13744b883271452 0x2ac34081cd056a)) (q (w 0x1a8c52680350026 0x12cc411418f831e 0x63c3698105017e 0x174c2e641cd8d46) (w 0x122c04b822708f2 0x25e0be82450492 0x1a8c36980bf0fa5 0x73458e819d0c6e))) (q (q (w 0xa5c009818f0156 0x73610b8912833b 0x304009819d0552 0x1e3431b419d8026) (w 0x41405f896e844f 0x2a62114c18f0da6 0x4c52689250416 0x6741764243833a)) (q (w 0xa4407e8226850b 0x6740c786d30026 0x14843c242278486 0x4c05582270456) (w 0xa14113c6d1033a 0x4c3a180a8850b 0x138c14d40a9833a 0x90c0c786d3020a))))) (q (q (q (q (w 0x12bc36680a90cd6 0xa8c04b40a9850a 0x166454c866b0452 0xba435187710152) (w 0xa14257819f0d9a 0x2ac27d82730d02 0x1294009818f0da6 0x2aa04bc243033a)) (q (w 0x25e04b80a98a7e 0x2c1c11581b3051d 0xa1627187028453 0x8ac14781a3161e) (w 0x1a0411382110f0a 0x90c0ce80130156 0x2a404b819b03de 0x3441058756833b))) (q (q (w 0x25c0f780a9033a 0x1b4c08280bf0486 0x4142e14097831e 0x29340f7818f0da6) (w 0x2ac114820b0d46 0xa143f540a98026 0x1e14115828f0346 0x1a0410b82110552)) (q (w 0x7bc00980ab09f6 0x676054866b124a 0x24940ce81d90d45 0x41434081ef0152) (w 0x762054c18f0da6 0x63c36982d7020a 0xce42d541058d02 0xdd402e839d0d92)))) (q (q (q (w 0x4140fc860309ee 0x2a404b80ab0026 0x2a44888244812f 0x87c340817d05ae) (w 0x78204bc0970d46 0x44c14a81a30e5e 0x138c16b8013012e 0x1faa04bc68102fa)) (q (w 0x25e055809709f6 0x246c38985151091 0x79c0f4801f13fe 0x19ac05480ab0366) (w 0x2a4204bc013012e 0x1a2c2d3868d09a2 0x2c8434640a98f5e 0xaec15f8a530866))) (q (q (w 0xd42d3868d0152 0x30433c40a98d16 0x65c44140ab806e 0x63e17682eb020b) (w 0x1a320cec5a911e9 0x2a62d480a90ab6 0x9603f80250f21 0x7b20ecc07f027a)) (q (w 0x1e4403f88630942 0x1daa0f0c1d900fe 0x7840da8227821a 0x76603f832903b2) (w 0x1daa0f0c4970639 0x8ae38582298832 0x19ec0a1811311e1 0x34c30a813b006a)))))) (q (q (q (q (q (w 0x18bc11588ed03de 0x3d437c8b368487 0xaec21e826e848b 0x1c0433c82450d1a) (w 0x7b40d1824313d6 0x8ac069802311da 0x8ae09e862f0276 0x8ac03c8075044d)) (q (w 0x90e270829a844f 0x2e2c343854508a1 0x10c421e868d0542 0x4e4061867f0e3e) (w 0x246c33c42458d16 0x18bc0ec8a3b048a 0x36404b8a611372 0x1d43b582270272))) (q (q (w 0xd8a122c22b00f2 0xf6c1f6847506ea 0x150434384e1060e 0x30c06c8097048a) (w 0x16c0ec867f0272 0x8ac03c80750ed6 0x8ae52b8227844e 0x268423983550255)) (q (w 0x89c07f822a848b 0x11ac0548034844f 0x8ae268894c8153 0x1dac137c20d11d9) (w 0x1f4429d813d0146 0xdec05442a380e2 0x89c34182a30bf6 0x204a054c1d90cfe)))) (q (q (q (w 0x18bc4fd89f50e72 0x74c0a781490c2a 0x8a20ecc2270d06 0x18544fd89f50e72) (w 0x17ec0ec80a9106a 0x89c34181d30546 0x76631681388153 0x11cc23a83230699)) (q (w 0xd2113c36f06e2 0xa5c5534229914e 0x1a7412b868e8547 0xa443b0842a8553) (w 0xa4629f850d0a16 0xc3e0b684dd0f8d 0x266a188c3110945 0xfdc13f4317840e))) (q (q (w 0xc9e48381f684ff 0x117a19cc4490455 0x10f448e436187e6 0x11245d086d886c7) (w 0xb8c13c828486cf 0x108e2a086e88833 0x1fb45b1445184ae 0x128622882e0892f)) (q (w 0x1ba2228c45105c9 0x19520d5c5a70356 0x20fc3b984db930e 0xfc02c450b8712) (w 0x59a049c0910126 0xd0446b80211112 0x52286c85f1472 0x1eec17140158682))))) (q (q (q (q (w 0x14863f688528a2b 0x149e108821713d1 0x2682294c8bf0601 0xc041e18377013a) (w 0x247451b88fd067a 0x10aa04ec529088e 0x239c04e437788ae 0x2c204ec45706ee)) (q (w 0x150c19c40b18892 0xce607f8b5d074e 0x2d7404e82fd1099 0x26204ec0ff0672) (w 0xdd42248a1f030a 0x2d2c483846e8673 0x112419c8aeb06f6 0x11fc182433986ea))) (q (q (w 0xdde17f833d11b2 0x261c28682c50b11 0xc041ba83390d26 0xc0219cc44906ee) (w 0x136e224837709b6 0x2e0a286c4490ca9 0xe7c0c2802b0ce2 0xce42cc812308e2)) (q (w 0x1d141e384db0d26 0xc0428683c10856 0x2d1c0b7844906ee 0x2584286853316ce) (w 0x61622483770602 0x143604c819b0e35 0x3cc58c894316a1 0x147429783cf169a)))) (q (q (q (w 0x6640cb856f0e46 0x1e9458c40f3858a 0x3cc2b38b4d0c96 0x11242ce846f1696) (w 0x65c2b78723052e 0x3ce162819b0332 0x3ce07980ff03c9 0x1d3401583430121)) (q (w 0xf0c1d683351342 0x166407f8b5d085a 0x2742b682c50892 0xce407984db0d26) (w 0x15b40c283770602 0x24da015c449013a 0xddc180802b01fe 0x284077402b8892))) (q (q (w 0x9ac2a183b5014e 0xbf417d80330822 0xed2019c2fd129a 0x20aa050c2fd0a86) (w 0x1a6433c8b4b060e 0x2a8c2ac854108a6 0x16144a680a10762 0x10b41a0869305fa)) (q (w 0x3fc5ae80331632 0x2742b6802b058a 0x1344224858b0892 0xce56186888057) (w 0x195a04ec8550989 0x1bbc12840a1856e 0x3ce10085ee81df 0x46e22f811b07b1))))))) (q (q (q (q (q (q (w 0x61631485690c49 0x120a0cdc1b30989 0x15ac37341e586f6 0x156c56742518d32) (w 0x12f4251426b918a 0x26440c084af1336 0x1fc44e8730858b 0x82420b87308673)) (q (w 0x29dc2d3865e8687 0x6ae0d586ea879f 0x105e30285ad0c15 0xbba26dc5a70d89) (w 0x9d450945298416 0x45408b85d884eb 0x14be15a89e8822f 0x156617e83a71349))) (q (q (w 0x2aaa20fc41f07d5 0x11c40df83c71702 0x16161f98abe878f 0x23da189c3130069) (w 0x156c0fb459d85fe 0x112e225803483ef 0x135a135c26b0069 0xb5c142459f888a)) (q (w 0x16ae2b68ac0850b 0xd422d7c4e31089 0x55c2e0435185f6 0xc9e2ad83268b67) (w 0x174205ec0d50179 0x5b40e245b5840e 0xb461688418838b 0x71220cc2d70b5d)))) (q (q (q (w 0x11b45c041c583fe 0x5e6226817883ff 0x1a168c59105a1 0x146a2d7c26504be) (w 0x34c508451b8522 0x170e4c7818e8b83 0x1c7a25ac4b509f1 0xe4448345cd8226)) (q (w 0x169c30545d1837e 0x213c17645d38c1a 0x74403145df83fa 0x169c34f4063839e) (w 0x15ac34b41cf8d3a 0xb5422f45e58dba 0x2d4c34b42d588d6 0x180e0d686468bdf))) (q (q (w 0xe7a154c2a90cf1 0xa9434f43218642 0x3ca31bc7b70c62 0x138437240f3840e) (w 0x8b44c946538d8a 0xefc2174115822a 0x16c20c43bf885a 0x195e0888b5a885b)) (q (w 0x1fc09d813d004a 0x19a625f84f2804b 0x10441ed80c71631 0x15b434443db87da) (w 0x17a41ed466b8cf2 0xf6e183866b10aa 0x150c04b83410ca2 0x25a338c5411692))))) (q (q (q (q (w 0x15045a4854307b6 0x25e4377830487b7 0x19c42a1854112f6 0x19c41ed86508ce3) (w 0x1124497802a87b7 0x11141bb402b923a 0x14c45184377923a 0x122338c91d0ca3)) (q (w 0x19c411c85670962 0x21541ed891d0a62 0x1a3c2b686a88093 0x22645c9858a8473) (w 0xdd402e8b4b0776 0x12c4028895d12d2 0x134411c894905fa 0xddc01580490ab6))) (q (q (w 0x1a32024c591123a 0x15ac35642399282 0xf1437787ca87b7 0x1a940a386048ce3) (w 0x185a340cb690c72 0xd72364c6290ad6 0x2b9c349435d868e 0x17f42b5860c8da3)) (q (w 0x1461b280508df3 0x1c06318856b0c81 0x3aa381c16b1231 0xbcc01d470b8052) (w 0x1c0a01dc35f0692 0x14fc024434982d2 0xf40dd85b28093 0x21820ddcac106b2)))) (q (q (q (w 0x2c421afc8c1082a 0x10564638a5b112e 0x3c6078823b01d5 0xc610a80310125) (w 0x1d8a049c2170619 0x24ac3a742158582 0x81c594430d89a2 0x199611e86648b67)) (q (w 0x189c305870f0db5 0x1c0e0a181470296 0x1c7e36d81530c15 0x10622bec2610af9) (w 0x2b2a030c1a700c2 0x233c4a240c98192 0x18840a586188833 0x50c31c47238c1e))) (q (q (w 0x25ec09383008e4f 0x132e23f84ca824f 0x2482397c96308e5 0x1f4434289f5019e) (w 0x143410e473194e6 0xf6c34747338132 0x1ce6389891a87b7 0x123e0be84e3091d)) (q (w 0x1d0e09c80f90e91 0x1d1635384e302f1 0x256c20f474f8a92 0x156422e83010456) (w 0x134408984c3036e 0x150c5b1890710a6 0x11fc2f481d30a8e 0x1aa43a785690d5a)))))) (q (q (q (q (q (w 0x1e4435422b8a8e 0x3fc4038812883f 0x15661f9890088bb 0x3aa3a7c0f50651) (w 0x7440b40eb877a 0x3ae1e180ea8ea3 0x1d5e21780a702bd 0x1dc605380a310f5)) (q (w 0x6223c2c53b0bb5 0x11c20c4c01b0326 0x17720c9c4730702 0x3a1c0c0fb01f2) (w 0x36406d89c3029e 0xae415e800c8f1b 0x1e9653f86d68f1f 0x1e9e0e184a91661))) (q (q (w 0xc4c375857108bd 0x164429145718112 0x1e4c52d47ad8c12 0x42409747b790fa) (w 0xe8c31e80570556 0x2243d68431086e 0x133c1fe8570825f 0x2ce41778265030a)) (q (w 0x1b6409784850436 0x247434486eb0f6e 0x27e411b83e0825f 0x13441568a6d151e) (w 0xbbc0b987c6846f 0xd1c11b81b90416 0x22dc26888530986 0x240c27682ec846f)))) (q (q (q (w 0x271c26181170512 0x4bc36183410fea 0x150c11b891d0a5a 0x17a41e8880d0a92) (w 0x12ec251411788fe 0x12b4185886906d6 0x8de19d8301025f 0xa2603c80750bb1)) (q (w 0x18f219dc0a516a9 0x8cc17543a38906 0x8ce19d83f90462 0xa4e15585c30525) (w 0x17e219dc3f30339 0x4e409d846301aa 0x2ce43ec43e18226 0x291c1fe880c87f3))) (q (q (w 0x15c636c84cf8c4a 0x1baa2e1c4bf1321 0x117c2188437151e 0xf8404486d90ae2) (w 0xfe410b827487c3 0x173421c843b0466 0x24cc1f0863c84eb 0x6aa119c2750466)) (q (w 0x8cc18986d9151a 0xbbc15d85268467 0x9d63ac8ba305d6 0x11c01f8443020d) (w 0x11745ca80810e5a 0x10dc31e881301fe 0x10c44fd82750dd6 0xd6c234846b099e))))) (q (q (q (q (w 0xfe189808908c2 0x86c177819f12bd 0x9d64fd85d8820f 0x27a443880630052) (w 0x86c2428611020e 0xfc1ba84290a76 0x218459d403f86b6 0xf1c32a41079062)) (q (w 0x11c21b1c91d06c6 0xa6a1e3c43d0ba2 0xd8c27283c70356 0x8cc01f86d905ce) (w 0x1cd44d9403f8ce6 0x5600a8b5886c7 0x4341f0c7710271 0x1e4403d85d907f3))) (q (q (w 0x1fb423f849d0f46 0xfc3618233002a 0xc542ec423381be 0x1894221c70d13f6) (w 0xfe01f86c30466 0x10c41a08af31681 0xd41c7806908be 0xff401f86a902a2)) (q (w 0x133e01a87148467 0xa5c2b98a310dd5 0x133c55f864b0a3a 0xff411986c309ca) (w 0x189433982e704ba 0x1b8a119c03f0d52 0x15044068689081a 0xfc354867305ce)))) (q (q (q (w 0x8ce31282330dd2 0x1aa41fec2550d11 0x54401a86f1007e 0x19cc01f86a90c4a) (w 0x2182119c2330c12 0x2e7a184c3410612 0x1894304814d006a 0x18941fe803f0d52)) (q (w 0xb92206c03f0d52 0x1aa4044803505ce 0x16f436c44cf807e 0xe7426781ef0466) (w 0xff420682330db2 0x8ce01f86a90c4a 0x251c21743fd820e 0x2644a98732881b))) (q (q (w 0x267c29b44cf89a2 0x14ec13a45278e66 0xed213ac23314c6 0x27ec09c840d01aa) (w 0x3fc4df869a8ae3 0x267427285710226 0xd422186c31552 0x7e41ba823307fa)) (q (w 0xfc35482750c12 0x2b6c31e42338ce6 0xa5c14f82a50d36 0x18221fec03f0d52) (w 0x19cc173827513ba 0xfc3548089006a 0x12c429343fd87fa 0x8cc267871b0ee6)))))))) (q (q (q (q (q (q (q (w 0xfc13a83fd0dd6 0x8ce1898714807f 0x42c14487c10bb1 0x1a6a085c03f1032) (w 0x26e433a42759032 0x19da1fec03f0bb2 0xff601f83fd00f2 0x6c4087800907f5)) (q (w 0x1aa20d8c03f07fa 0x6ac36c42e385c6 0x17dc35441ab8626 0x1b8a1fec1ef0416) (w 0x6ac14d44438a92 0x1b0c270891d05ce 0x133e36784430fea 0xb8a24fc49f1245))) (q (q (w 0x14ba171c1ef0416 0x160c32a42b18562 0x15c610582ec8a5f 0xb3601f82cd052e) (w 0x1aa22c1c38b044d 0xb362b582cd16e2 0x27a22e8c20b007d 0xb9c17146098c22)) (q (w 0x2bdc5b342e3807e 0x163a33ac2970ce7 0xe2441f84570a66 0x1b8c22886888cef) (w 0x13b433b86c309c2 0x82c35481ef05ce 0xfc103820113d2 0x21a4299857e88a3)))) (q (q (q (w 0x13842688a310dc6 0x297c34445338d86 0xb9c2c785310dd2 0x14840f183708a63) (w 0x14c422b886912b6 0x27a4299820b0d52 0x115e01f82070402 0x1aa43dd845109a2)) (q (w 0x2a9c14b86750416 0xb343758273007e 0xfa298c7530a43 0x14c415180350ae2) (w 0x2af459089e88547 0x14c657b8773143e 0x16c3f689470985 0x166401f88bd095e))) (q (q (w 0x13640e185048a67 0x287c29987c713d2 0x19cc28587730d86 0x285404c8af706ea) (w 0x141602484d1007e 0x27a450f843d06cd 0x82c10082070d52 0xfc151850503de)) (q (w 0xa8e16686eb04e6 0x3d401f827b04e9 0xb3434d4275852e 0x9ee01f81a30366) (w 0xb9c38b8b030d35 0x95c166c089007e 0x7ac24d837086cf 0x217c0f084f68937))))) (q (q (q (q (w 0x25ac0d989fe83c3 0x7842858389123a 0xd0401f811710ae 0x786298891c822f) (w 0x241427b83750819 0xa9c02d8295032a 0x6cc544879713fe 0xfc0f08a991082)) (q (w 0x45e11981170d86 0xc4c0448b871079 0xac024863d0dd2 0x45c35482330d36) (w 0x786482887a832b 0x79c48d81750065 0xce01f81b313fe 0x1ba401985051239))) (q (q (w 0x1aa411983d11016 0x1c42144033822e 0x176436180ad081a 0xa5400f823503c2) (w 0x17e44ff805b03ce 0x65454c88410366 0xb8a019c03f0066 0xa5c08bc3130112)) (q (w 0xd043f141958066 0x6cc0ca89e683c3 0x45c0194195807e 0x45e11982750067) (w 0x45c01982790545 0x65434d82330112 0x82c2f686a88067 0x115a08bc1ef007e)))) (q (q (q (w 0x22426882c308a2 0x8044f480330626 0x1aa45ce803f040e 0xfc08b863d0416) (w 0x206208bc1ef0112 0x42a0cac2af01fa 0x42e01f81b10f32 0x42c15881130919)) (q (w 0x81c10089e9032a 0x1a6a085c03f0416 0x1482085c10b022e 0x2240d9869b0e9e) (w 0x1e040d185990626 0x42c01f803300fe 0x65624d84f6822f 0x133a119c4991429))) (q (q (w 0xb9c25586e9103a 0x1fa4124423582ea 0x96c211427585ce 0x1b8c312817504ea) (w 0xcc08b86c309c2 0x9e625e85b484eb 0xbbc3c7819f119a 0x1baa206c2ed1432)) (q (w 0x95416682e10cea 0x1c942ec840d0d52 0xfc173827503ce 0x189408583130112) (w 0x45c36184e10dc6 0x95441e42758066 0x18f431283130112 0x20da13ac68904ea)))))) (q (q (q (q (q (w 0x290c111833d097e 0x7ac03885410a92 0x1184044803f03ce 0x1384371810b0626) (w 0xb3601981170d86 0x8cc11a88470c11 0x9d435482cd0302 0x1b8c312810b007e)) (q (w 0x9cc01986c309c2 0x284211ac1170d12 0x42c01f823511da 0x3e41d186ea846b) (w 0x1a1449c82330852 0x3d429081a303ce 0xc4c044803f046a 0x1384371810b0b32))) (q (q (w 0x45e01981170d86 0x6c40d989ff0271 0x42c01f81170d36 0x79e24f81e6822f) (w 0x6c608981b10271 0x14840d1810d1271 0xc4c044803f01ea 0x1a6c08580330b32)) (q (w 0x1e2c14440338362 0x4e20d8c03f03d2 0xfc0d881b508c6 0xce01981170216) (w 0x42e36784890885 0x179c00f83e90ff9 0x269a00fc7971082 0xd9c37441178616)))) (q (q (q (w 0xd442886a88363 0xb9c54c81ef0416 0x1aa2119c03f0112 0x2ce437581ab06ce) (w 0x1ba434482330562 0xfc0d98541062e 0x8d610081e68467 0x251213ac43d143d)) (q (w 0xac62278289920e 0xa5c04482e70941 0xb3634486a9006a 0x12bc4c8825304f1) (w 0xae44f482ef1416 0x1b6408583d10656 0xfc166820b0066 0xb2459489e88217))) (q (q (w 0xfc166820b0466 0x6b411a410b8216 0x82c308810b046b 0x1312085c03f059a) (w 0x1a22166c4f3092a 0x6ac04482e70942 0x18f434d86eb0542 0x8cc33982ed0d52)) (q (w 0x3d409d41ab8216 0xfc0d181e30546 0xac2150c69b0112 0x145435442a38a82) (w 0x6ac0f7820b006a 0x8cc044803f05ce 0xac607784668357 0xe7402081ad03cd))))) (q (q (q (q (w 0x11cc23882ff0792 0x1b6401f82b10ed2 0xff40d5810b0066 0x22401f82a30dd6) (w 0xcc36c82330d36 0xcc1cb86d88083 0x296c209854a8217 0x10401986d90e7a)) (q (w 0x152a085c10b05f6 0x1b64430804110fa 0x6ae085854d0066 0x1b0c237830706c9) (w 0xd3c4e383351136 0x21840d985e7101a 0x1043f686e30092 0x6ac374810b007e))) (q (q (w 0xd414d80330db2 0x79e2e8810b85ce 0xbbc32381ad1721 0x79c28b803f0082) (w 0x42e08581ab0dd2 0x12fc1b58a5b0639 0x13d403e8b3109a6 0xfc105819504a6)) (q (w 0x1b6427086c30716 0x104371810b0066 0x94c3fa831c80fb 0xdac1b7890303c6) (w 0x1b0c1c5803f097e 0x9ec07a86e309c2 0x1bac02080330db2 0x6ac15084f48357)))) (q (q (q (w 0x1b6427086c30716 0x6ae02086e30066 0x164c04482e309e9 0x1b6427086c30716) (w 0x104371810b0066 0x79e2758b3083c7 0xfc0f389cb09ed 0x1b6427086c30716)) (q (w 0x164c02086e30066 0x1bac14f81ab03c6 0x1a6c085807d0d52 0x24340d840898112) (w 0x81c4f48a511412 0x66c29681e7003e 0xfc37580890366 0x138436185930fda))) (q (q (w 0x1b6402086e30216 0x7e03e86a90066 0x136450f850d13d1 0x1b0c1c5801f087a) (w 0x1b6401f810b09c2 0x1043f686e30066 0x61414d401f8d12 0x18a42d385470067)) (q (w 0x66a01fca9d0c4e 0x11fc218801f1146 0x34430e88750a8e 0xfc2cc84e309c2) (w 0x169c31183df153a 0x21d201fc6290c4e 0x1872020c3df0612 0x189c2d380410486))))))) (q (q (q (q (q (w 0x1b2431480370c46 0x15242a1803f0c2e 0xfea01fc3df128a 0x270c09c4041910e) (w 0x19bc457841c80fb 0x2c9c1ac408989a2 0x25d2085c22510b2 0x1a403783e701f2)) (q (w 0x1394311861d071e 0xf9a037c61309c6 0x1c409e80a304de 0x1be0378a490fa2) (w 0x57a051c545003d 0xf9a0c2c0fb01f2 0x28641f3419b81f2 0x1f220d5caf11116))) (q (q (w 0x23ac39141b19022 0xd620f1c59b05b2 0x756112885903aa 0x188a019c53f0065) (w 0x2a7401942339716 0x7c2a282328067 0xcc31389e114ca 0x187c54e806f0b62)) (q (w 0x18a406181e30c3a 0x11741f380a716ba 0x3fc09c859b0362 0x6ac16c87230c42) (w 0xce16c859b0e46 0x7a037c4490e39 0x156c31341ab8a8e 0x152431141b18b5a)))) (q (q (q (w 0x894125817d03c7 0x221c00f89c10c2e 0x1e1c02380c30c26 0x3fc1f380450272) (w 0x185422e87f31026 0x8ce0198619153a 0x14ec44587f307cd 0x8ce3108233136a)) (q (w 0x18842d481b10c51 0x204400e80808363 0x1b1a121c1390276 0x16a432f425389b6) (w 0x16a4373426f9566 0x169c313427b8dae 0x6c401a42a18c52 0x1a0c2d4868c8363))) (q (q (w 0xb8e175803485b3 0xb9e34685a70d15 0x1a72184c2ed0069 0x1a7a189c6970b5a) (w 0x228218bc6970b52 0x1f3c04b431d8b22 0xa160f78284869f 0xd9637385a70dc9)) (q (w 0xd415f82bb1279 0xc2410d841686cf 0x7a1b5c03500be 0xf4627f83a38a7e) (w 0xfa624384810a05 0xff61e782710451 0x16c02f858304a5 0x7bc10d85d303be))))) (q (q (q (w 0xd42cb85930c22 0x2abc01a41df8896 0x77e13a81de881b 0x238c43485490839) (w 0xd943c9844b08ea 0x104e22582e702fa 0x31c2e68401039d 0xb9c12d887d012e)) (q (w 0x104c00f844b0542 0xb9c0be83650a8a 0x86c58244138896 0x86c3c14417806a) (w 0x13a427585bc883b 0x11d41918b328847 0x128c2a4861109da 0xa9c1474323806a))) (q (q (w 0xd410f8225039e 0x25c063824705ce 0x73e173859714b6 0xa3e00f844b0542) (w 0xa3c214cb6f0069 0x15142118323097a 0x5d412d841309a6 0xb9c0be83650542)) (w 0xa3e13a844b03be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967791927438),(6,98967590600851),(7,657604719695413264),(9,14362820694),(10,124258706997422),(11,13557440685),(15,1982578),(18,113812339810368),(21,133053390495867),(22,828755250638954631),(24,524949448326762068645235622033),(25,1008889883777048600),(26,1572993),(27,516155),(28,53198934853679317580349574),(29,272377035219746770271618007110),(31,123709487775768),(32,7933009781635583000722),(36,16711630971),(37,13893157003),(38,1139534963022348460),(39,136128234229114510654125435729395507666950),(40,75264340039497460577026118),(42,9335043388333347782801),(46,14228791441),(48,3800385095994014294027),(49,7674696811761380819089),(51,96768768483467),(52,13892722827),(54,1040428282691068039),(55,1139516819134169228),(62,118207835881496),(68,1139547059730956440),(73,127007553233065),(75,1753174),(76,16980246704),(77,67128488540726146973396103713404551202),(78,16712040618),(80,139100771729565),(81,1892466),(84,1433654),(85,516150),(87,63475173277808086433841299),(88,139101778436253),(89,4612231017210057261081),(90,8117274542246364078220),(91,869294244422115472),(93,9335043392731394293913),(94,65289927305010855409819782),(95,14362001441),(96,1531967),(98,70376462598203),(100,3210012724441643270163),(102,37178933357983199677308966),(104,11677450286),(107,12953542829),(117,959382729375531144),(119,14832836784),(120,972877035583225992),(121,98968060436655),(129,133605428011155),(130,101716906614955),(131,1843353),(133,435807788834585497722472038455),(138,134156727574675),(139,127007486197961),(141,46548366858543641076695062),(142,1103501218603802792),(144,68010047157495888950247560),(146,8154433764214355206280),(147,14564319436),(150,127007485927569),(151,1040445877025054886),(172,2028404386284037923462673126735878),(174,91819019944070),(175,94018043199622),(176,1139540461050364085),(177,124804368777350),(178,139101174464693),(179,92918531571846),(180,95117554827398),(181,99515601338502),(185,139100637487273),(188,105561304449088),(194,94018781536390),(195,95668787273862),(196,15436406921),(198,14563532854),(199,106115490021547),(201,123709823770777),(202,936862533759131790),(205,5792975780659187466264),(206,563003285641101341),(208,851243555451494426),(212,90069474837092275237273644),(213,1761394),(216,123155503915032),(220,837765199746654346),(221,2474701577789425112011351532093480),(222,15101296785),(223,16980386000),(226,6457139632106493821062),(227,130304208887976),(230,15637946537),(231,343045836488232509103005473276214261514265),(234,302092128416821739677337133103),(235,34760712756848120325087279),(236,86321730207798),(239,1013409430618103846),(240,118211392954503),(241,118207701368856),(242,4612122911024099860497),(243,1067481220227915946),(249,129757875871889),(251,139104932790350),(255,9335142496116479287505),(257,106114617516185),(263,139101174341777),(266,9335169500119573962904),(272,127007083323537),(273,7453178230496528367648),(275,123709018464398),(276,12349448321),(277,118210385412143),(279,702645114417717281),(280,133052988022930),(281,1008924524231794712),(282,15503581357),(283,8523350639537917608102),(284,138550948356150),(289,7896134300738774040720),(290,68010194627865137105731722),(296,1135033562417815654),(297,1135043459364692046),(300,544965794837422121),(305,129756265054353),(309,123159127793742),(311,9298167918433735606401),(314,16980385973),(315,6862891440529069260833),(316,71637378171812414114586793),(317,1135033564968001638),(319,544983388365709337),(320,16711950481),(321,12953542831),(322,797193762584780842),(323,136904298856652),(324,16980385996),(325,9335174018565091754189),(326,12416393279),(327,8301850068273394032687),(328,134706483388570),(329,869297542957056153),(333,70376932360254),(336,1135043455740813336),(337,139104463151329),(340,1116998273186873401),(344,123709890625693),(345,65591937160266257146192015),(354,8523287580894716879017),(357,76169411027718040785748122),(358,1062976517464998055),(360,304564381902401096526481186848),(361,623984044792762612013450477615),(362,623984045235574551670631890976),(364,138553498542134),(366,15100780697),(369,12617973889),(371,138555109154870),(380,14499591248083033849922),(386,1089992070465749194),(388,12617908353),(390,1139544311488676009),(391,1139547060603060397),(392,8560329705973458714759),(393,1117015865373499450),(394,1695883),(395,1135030263882981434),(398,4759777917963520630826),(399,106114617524390),(400,8265082710607389057168),(401,41210875374882459539349417505097711745),(403,139104932692046),(404,13892796558),(405,12953428125),(406,136352327991353),(407,123709890896017),(408,109411608748178),(409,12886327342),(411,16980385999),(412,13892968595),(413,4612231007314452414493),(415,1013425378637856907),(417,932351237483012235),(420,76169189581202068968882299),(422,121510599155912),(423,7895485717514601938969),(424,136354878693581),(425,123709823811729),(427,644075225155715142),(428,549472143847866410),(430,133605092466827),(431,15100747921),(432,4722911471757045719072),(433,2040033),(434,1135043460975304806),(435,9335169517162608263297),(436,864774697177841687),(437,74961665804199684458536975),(438,8265069192107898028065),(443,133054665801851),(444,123709421101171),(448,1116979029653635192),(449,114363102445743),(450,113813211979918),(451,113813011087535),(457,5111781300645142238344178762965024),(458,4243043903368260198426),(465,2039922),(476,4464404830053214715921),(477,702640713217089569),(479,1089988771125084306),(483,2072801),(486,4464404833902378016800),(487,9298276004824792498305),(488,136895842115635),(490,113809789468807),(491,48384350765126),(492,48384350765078),(493,1135012671696887872),(494,47834259308566),(495,15101272279),(496,13892796563),(497,9335020889029928870030),(499,684627416971264024),(500,67077927641138),(508,1695891),(509,1089973925570625682),(510,9298276004824523931777),(512,517946396499173398),(513,1139534415615697111),(516,864788439529537552),(518,842274297536184449),(520,136903761952921),(522,123709487816849),(523,129757472759937),(524,139103322079385),(525,1139547060200743126),(526,15101075601),(527,127005405601927),(528,4464634536726706446361),(529,15906709729),(532,130306155126913),(534,644071375254183978),(537,98967590600758),(538,123709890961623),(547,14832697501),(549,16711950465),(550,12885426239),(551,1139547061408768205),(553,139103322177693),(554,14361845782),(557,1425471),(558,1286279),(559,576514084792107040),(562,3800470679781707800623),(564,576514084792041504),(565,576514084523606048),(572,23757471843),(573,76473708738656327737770163),(577,563003285104230429),(578,12953550993),(583,463924642386993199),(587,9335169527060964524206),(595,1139516821147631786),(596,136904701354157),(602,1062963874759049385),(603,1008919573678522415),(613,14430060714),(619,1139547061408727245),(623,126457662529583),(627,1765472083670319150),(640,4612235524110098907218),(645,16980254927),(646,16980246697),(648,562985691509096496),(651,136902151110825),(652,648561780674912271),(653,8966135548799899549850),(657,4722803382616336891921),(658,463919145969926223),(659,76473708765671327157043344),(660,12953518255),(662,15168135341),(663,139104597024944),(666,98967590625448),(667,1139547061408465069),(668,1008891537675518010),(669,1187979),(670,74959009202801907127943200),(679,113257147588662),(684,544988887064903712),(685,16980582593),(688,3800425643785434095641),(689,1022377595532795942),(698,9334921798839721664636),(700,37783433390982034291654685),(701,9150648036530935464136),(702,136902151200949),(704,463901001410535438),(706,544999333096513592),(710,98968060436625),(714,44131105699797613446176793),(717,1008889889078911009),(718,15571099853),(719,139104865894605),(720,4612231017210392829981),(721,15167864971),(722,1035941176878686272),(725,517946946456272922),(727,869296444452053127),(729,139103724495017),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,15101198512),(736,96217603448967),(737,1040443127306215593),(738,6789199049178161004692),(739,120956615057555),(740,133604220297363),(742,15101296827),(743,80273610948675),(745,1135043455203942416),(746,1035908187906162790),(747,16711950543),(749,702641815480746012),(750,1116972981198831736),(751,106114617548942),(753,14765605051),(754,1135030263882932320),(755,124258371461295),(756,1851597),(757,810742502202146832),(759,8265006138415116664865),(760,963853893275631759),(762,7932942210597533524001),(763,562985691509030944),(769,1035924683063926952),(776,12953493680),(789,1139547060267753641),(790,86322065752118),(795,1135009371148263485),(801,109962371203209),(802,810744701695393960),(803,1035924683063902376),(804,544971292731113504),(805,4464548950739855573017),(807,1286294),(808,139104932561077),(809,1117019165250486383),(810,16980541660),(811,105563519238208),(812,106114684625049),(813,120956816359563),(817,86321931640974),(818,139102986379445),(820,127556973363371),(821,133053390217270),(822,837754752641056826),(824,127558181658824),(825,16980082864),(826,16979984445),(832,1008911880117420065),(834,11745443985),(842,8265105217604838694970),(868,1135009370880303128),(869,84672462856327),(872,1135020368278282318),(887,14832836817),(888,4722659247634904252433),(889,4058747620858488348719),(890,576529479498580030),(891,544971292731129894),(892,1135009370343432208),(893,13892763783),(894,119311240405195),(895,6309281903255759478798),(896,1135009371148738588),(897,9335169459979681013789),(898,84672664182919),(899,6309281903255759478822),(900,10537296014),(901,7969682573058819367047),(902,13892788359),(903,139103321661585),(904,16980123835),(905,1094477525801844870),(908,995401079087431744),(909,16980443344),(911,9150593946049359388705),(912,16980394186),(914,96768768655499),(915,8264843959344669401113),(916,15101264079),(917,14429659278),(918,14429667481),(919,123709018407069),(920,11745304721),(923,8486466158039661928582),(924,8965959889170763694214),(925,106114483200145),(927,837755852756664378),(928,139103389049007),(929,7084256871918599192640),(930,1035933475599286319),(931,1134987379708313724),(932,864771402066083904),(933,1008886590141939808),(934,837749804301860922),(936,114363102060679),(937,70376932360251),(938,1013394037120024630),(939,7453254805987469115526),(940,139102986444973),(941,118211057508499),(942,1117005962520567865),(943,1135043461982617789),(944,136355885326525),(945,1116998823077904536),(946,139104060407989),(947,1139544312226742453),(948,15101296852),(949,80273610948662),(950,106114617548957),(951,139101174358189),(953,16980353224),(954,1117015867252219958),(955,113811198787734),(956,123709890855112),(957,13892821131),(958,13893066891),(959,1116977929001156728),(960,113811266068650),(961,15100936337),(962,702641815950508060),(963,11745312907),(964,7084337934513203847201),(965,10336018579),(966,7932780074412939157537),(968,13893157006),(970,1802379),(971,102816149790886),(973,1035951066040360999),(974,106115490054319),(975,133606502359210),(976,76170813065839330475040839),(978,8486511163792654278743),(979,9187527991336195449005),(980,1135030815182258254),(981,138555109933185),(983,136354475286582),(984,9150512881256066572303),(985,16980123821),(986,8301989710653403234502),(987,15101255884),(988,810742502202245148),(990,927847083804196911),(991,927847088032440384),(993,927821796849270862),(994,1117019166458519654),(995,1117022465396441256),(996,86321730297995),(998,563016481593032760),(1000,11745312913),(1002,136351858401432),(1003,517946946456313882),(1004,12617998514),(1005,11476877451),(1006,14429937811),(1007,436897548205604886),(1010,10537320595),(1011,9298010295746184970396),(1014,16242229475),(1015,102816753819802),(1016,3579064714900315496473),(1017,1761427),(1018,14430101658),(1019,4243030392569378160662),(1021,12550815914),(1024,103916332499115),(1025,136354878636147),(1026,55616786497414924738887814),(1031,1035945575932084363),(1032,117657945956491),(1033,1286286),(1034,8265069192108703334433),(1037,123155705282656),(1038,4464503913093844484121),(1039,4058747614811778531342),(1040,11208343687),(1042,9298167931629888307354),(1045,436896997308817433),(1046,1116976274834137143),(1047,106115422855322),(1048,15101141145),(1049,1008923974476701785),(1051,8707872122370828664976),(1052,14765670587),(1053,4501523521823851372599),(1054,4722659249284775673885),(1057,102266259734699),(1059,15570837677),(1061,14161232019),(1065,16980394154),(1066,2040035),(1067,932356185352691847),(1068,517946396499173414),(1070,864793391291850816),(1071,13960339654),(1072,15101305032),(1073,1035924132972314758),(1074,8117522241875204046988),(1075,1139544310079357082),(1076,129757875929289),(1079,1532054),(1081,9298276038911934242894),(1084,10066968622),(1085,14094557338),(1086,15101296855),(1087,10335953035),(1088,15101264077),(1089,98967926169768),(1090,1117016417008984216),(1092,14765605011),(1093,14429593735),(1094,7084252354570109820987),(1096,114363102478511),(1097,1117022465396703432),(1098,134704738697416),(1099,123709622509772),(1100,7084401006900703273116),(1101,136904298930380),(1103,123709286916241),(1108,1035941169227751463),(1109,15101296841),(1110,16980385993),(1112,120960843423946),(1113,1008911879848984609),(1116,1139535513248047272),(1117,14429921343),(1119,16980222106),(1121,4538335941879778246681),(1124,4464404833902378024992),(1125,124808664146098),(1126,129757942915241),(1127,123709622419609),(1128,15101231313),(1130,62871522110316104501043340),(1132,16980394189),(1133,114363102445713),(1134,13892763793),(1135,15168037003),(1136,12953518225),(1137,15101239504),(1138,1139535513248047281),(1140,8486466158589753508040),(1142,96768768532615),(1143,896312544523829383),(1145,139101174431901),(1149,3578961118364319547417),(1150,111064097464474),(1151,139104060244156),(1154,133055068405939),(1155,16980320460),(1156,4722911482202070376473),(1157,139101174407321),(1162,13960224937),(1165,102816284008602),(1166,138554706968699),(1171,139104530301141),(1172,869290946491195534),(1173,1139544312227045589),(1174,12952510513),(1175,14765236363),(1176,106115422855313),(1177,106115422896285),(1178,139103724642473),(1181,680124364347875382),(1182,9150593965844059193473),(1185,9150422813660022513722),(1186,16980386008),(1187,914291202865094670),(1188,1139547610761756872),(1192,436899747295928349),(1194,9334921798841533825192),(1195,9335169527061367455961),(1197,15839338695),(1198,15839338672),(1199,127557309046929),(1201,123709890822301),(1202,14094516411),(1203,102816485294234),(1210,13892796561),(1211,127557241938065),(1215,96218408689806),(1216,116562125742280),(1217,1017924578943811722),(1220,563016481593065532),(1222,134703127920821),(1223,106115020071065),(1224,129757875806377),(1226,106115221594269),(1227,869298643206905910),(1230,1008923428546789520),(1232,66498447057536491931697290),(1233,869296444452053046),(1234,139102315413658),(1235,113813011112134),(1236,1049399193229869094),(1238,136354878316717),(1239,680096875953184838),(1240,8265082710607321956496),(1242,702645114417979425),(1243,8265109701964690702432),(1244,98416425255046),(1245,54408008319310178454085665),(1246,788210208669253766),(1249,118207634554904),(1251,15168299178),(1252,9298275991627162722397),(1256,16980197533),(1259,7084252339176946802713),(1260,9298122867041077305433),(1261,127007553347719),(1263,10537255051),(1264,1117015863091470423),(1265,12550643862),(1266,15168020650),(1270,837768498281513023),(1271,1013422628717961364),(1272,837768498281513018),(1273,11745280135),(1274,11745304711),(1275,96217066496016),(1277,1253523),(1278,864790096045736000),(1280,7084391982655930638369),(1281,9150593972991421718657),(1283,8486466157489234174016),(1285,101716571013289),(1287,1139547060603052205),(1289,127558450053296),(1290,16980443312),(1291,1035929630933377194),(1292,14429692051),(1293,118210050777223),(1294,139100771664029),(1295,16980345013),(1296,62266284428242797739458694),(1297,9298248963432396005392),(1298,136905037242544),(1301,3800466176182080364561),(1302,53199082445646305766228104),(1303,123709823844564),(1304,16980541628),(1306,136902151053457),(1308,13960339598),(1310,106114617491598),(1312,11208450182),(1313,1117015867252736089),(1314,7896134288640320413774),(1316,11745337483),(1317,3800466176732373311510),(1321,106114953125942),(1322,869293696008462390),(1323,15100780698),(1324,972878684850552855),(1326,1139531664621772981),(1328,84122774093878),(1329,10268844167),(1330,563016481593212990),(1331,6530642833789474390030),(1332,1035907082286850064),(1335,13893181575),(1336,8154023897061214609437),(1337,11745280145),(1339,1116991675178483832),(1340,1433739),(1341,896269658066968598),(1344,106115489980561),(1345,7600761203479598972961),(1346,96768768712870),(1347,106115221545021),(1349,103366643605651),(1353,124806650757288),(1354,98967590600871),(1355,1121502422705234089),(1357,106115422830749),(1359,810742502202212376),(1360,15101255889),(1362,927840490828922958),(1363,549472143847800858),(1366,1017924576259162246),(1368,16711688361),(1369,1008905284121591904),(1370,47153494062834282639663137),(1371,7896044216647773003834),(1372,463918595744325646),(1373,118210050629785),(1374,139104462839981),(1375,544999333096521784),(1376,549472143847866394),(1378,36573806464468972835561497),(1379,2914864813214439653390),(1380,4722659249834531618863),(1384,9150688575525121327311),(1385,127558181560496),(1388,698125016478736426),(1390,6862873421734660751393),(1392,846779546430816403),(1393,3800421136337515962385),(1394,113812004118673),(1396,10537345171),(1398,6309142291667310993422),(1399,14765645971),(1400,10537279627),(1401,13960339591),(1402,12953542813),(1403,16980189360),(1405,76171477090079192420417688),(1409,562985691509096480),(1412,70377133686843),(1413,4612203964823819755546),(1414,1679530),(1419,837753101829955608),(1421,127556839334064),(1423,8264848490437457002592),(1424,139101174366377),(1425,4612230989720387510304),(1426,1035951623716331725),(1428,139103724503209),(1429,123709823746201),(1430,1035941176476033082),(1431,136902151151773),(1433,9150598488137800417432),(1434,963885233048445062),(1438,1035951073422860384),(1439,1135033563760001135),(1441,9298167937122211668057),(1442,1540283),(1445,1089994267609227360),(1447,9150593984536695742522),(1451,47153494035810483368894497),(1454,139102315061402),(1455,1035942827086372998),(1456,797190464721084445),(1457,9335169527060696088750),(1458,1139534963223773358),(1459,16980181180),(1461,13892722830),(1462,113812876869786),(1463,130306155225269),(1465,8929156479064548163719),(1466,932341339932147846),(1467,123709555335368),(1469,4243142982560129671193),(1470,1049465170840576134),(1471,120960708993171),(1474,14832787606),(1476,4464630027627574779929),(1477,463919145969901590),(1478,7600743172038122463310),(1480,9187347845152077373612),(1483,1121502421899927724),(1484,15101264029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c20e7c429039d 0x13a209c7691162 0x18fc14b824301ea 0x8dc2e9899505d6) (w 0xf14236889712be 0x1adc15081d3006a 0x13e218844b0dbe 0x104c0278b6f08e9)) (q (w 0xc8c25d81cf049a 0xa840aa8175006a 0x5f41b2817b02ee 0x9d414781df05ce) (w 0x13e21184d30896 0x13c25e84230645 0xb9c0be836502ea 0x28c13a844b03be))) (q (q (w 0x77c173817d06ca 0x2cca027c2750896 0x12b42a4861109de 0x112c173817d06ca) (w 0x2bb42624155806a 0x165c2c986fe82ef 0x251c26341cf83de 0xe2c12987b1039e)) (q (w 0x55427984f106ea 0x9d4147804f082e 0x13e0ef844b0b26 0x1320aac7110069) (w 0x74c01a8a9312aa 0x73e02780350f66 0x9c40e78229079d 0x16f2027c44b009e)))) (q (q (q (w 0x165c1a741cf9542 0xbbc12682a105ce 0x112c0278035042e 0xd40278217039e) (w 0x3fc08982c8839f 0x5b40b781d30486 0x85c3c185bd0716 0xd942a4804f006a)) (q (w 0x112c17381cf02fa 0x13c01a82170612 0xd40278935039f 0xc34156849683bf) (w 0x77c10b862b0ce6 0xd4225804f039e 0x1962027c10703a6 0x9844c641cf842e))) (q (q (w 0x211c01a41df806a 0x904558826e8453 0x8de01a804f0ab6 0xd4133826104dd) (w 0x85c0ef826e8483 0x155c114824105d2 0x8dc02780350ab6 0xc5a0efc5570452)) (q (w 0xb640be85970fee 0x1584093826a846f 0x25c2f484110362 0x159c1f6854310aa) (w 0x77c120854104f6 0x13c01a855b05b2 0x6c2129c55d03bf 0xb8c063823f01da))))) (q (q (q (q (w 0x8da0d8c2d90186 0x1c1c04e4237809e 0x8dc20681ef09d6 0x150c00f80970362) (w 0x12cc13782530a7e 0x150413d817d03be 0xb642cb85930482 0x27602780350ab6)) (q (w 0x84417481c313c9 0x164c2b18035013a 0x9ec0be8229094a 0x27426a8211144a) (w 0x13c01a855b05b2 0x77e2c985628363 0x14fc18b8859003d 0x6c412681df0a5a))) (q (q (w 0x2894252827b02fa 0x27410884d50452 0x13c01a855b05b2 0x24d41b38b66813b) (w 0x13c04e87ab006a 0x8940aa83128363 0x14743d785910a06 0x24f43b3801f1462)) (q (w 0x24d41b386730422 0x2743d584d1006a 0x11dc0bb4155809e 0x2b44135836b02aa) (w 0x24f43b381b1095a 0x28c40f782110796 0x24d41b3858b0ce6 0x1eac26880350b2e)))) (q (q (q (w 0x19ca0aac04f013a 0x5543e287af050a 0x2743d588530346 0xab45b24177809e) (w 0x1eac0e9803502ee 0x23320bbc04f013a 0x13442c988b91352 0x1ebc3e2817d0f56)) (q (w 0x11dc01a804f013a 0x280a0d8c15502ee 0x1fb40d886730ece 0x1eac268815502ee) (w 0x13e01a804f013a 0x34404ec20b0ce5 0x55601a8597009e 0x19120bbc509003d))) (q (q (w 0x55415d82bf1642 0xd42cb804f01a2 0x165c02780d10416 0x14a40684155806a) (w 0x6c601a8597009e 0x61415880b90255 0x282c03c8afb02be 0x15c0f587971426)) (q (w 0x1c940b686590b3a 0x67c27b839d0322 0x13c068820b0362 0x5543d580350b2e) (w 0x82c30883fc8173 0x165c02780d102aa 0x1eac08380b9006a 0x82c06840b982aa)))))) (q (q (q (q (q (w 0x4ae01a8597009e 0x2ac45c884a90c8d 0x2e401a82ef05da 0x165c02780d10256) (w 0x6c629f80b88257 0x13c06881b30255 0xc7418b41df8b2e 0xa5c0d8801f03be)) (q (w 0x55416c812b0346 0x13ca0aac0b90896 0x2a5c13081c70abe 0xd410581550f3a) (w 0x2e42cb804f01a2 0x295428c40358256 0xd414d404f8cfe 0x31c01983688173))) (q (q (w 0x55601986188257 0x62c112824f0375 0x6c61008a848317 0x22a20ddc0350ea5) (w 0x7a02fca6900be 0xd406241c78f3e 0x77e01a86f4818b 0x7a114c873157d)) (q (w 0x14ac00f4237875e 0x93e23e801e8483 0x7a129c713003d 0x143c00f42618a26) (w 0x9be01a82e484d7 0x8c213dc03505bd 0xd4235423189f6 0xa3e01a845e850b)))) (q (q (q (w 0x154214dc0350aa5 0xeac00f42a1806a 0xafe27d83b4855b 0x15da16cc3b3003d) (w 0xd423442df806a 0x8b6116801e85c7 0x1fb2170c03505c1 0x24ac00f42e589f6)) (q (w 0xba601a890885cf 0xc12184c927003d 0x172400f430589f6 0xc4e27d8956861b) (w 0x7a18bc4fb09ad 0x219c00f41038206 0xc8e01a8ac8863b 0x14da1a7c4fb1445))) (q (q (w 0xd4584436589f6 0xdae01a86f086cf 0x15521c9c0350725 0x13ec48e43ab806a) (w 0xece27d8abc875f 0x2d8a1dac4fb1695 0xd411143cf89f6 0xff627d859e8447)) (q (w 0x7fa206c4fb16e5 0xd429141ff89f6 0x104e01a853c8823 0x113a20bc4fb10e5) (w 0xd441e442389f6 0xa46148801e8853 0x46a1b0c03506c1 0x13ec1fd411b806a))))) (q (q (q (q (w 0xd601a82d487f7 0xefa16ac51b003d 0x13ec1bb43bf89f6 0x110e27d866a86ef) (w 0x7a015c4fb0055 0x45400f435d86ba 0x112e27d8526822b 0x241200fc739003d)) (q (w 0x13ec151444f89f6 0x8a627d82288547 0x4e403980f90d01 0xb3c2264451827a) (w 0x7a226c0b9059f 0x44c50d81b307f6 0x2df458d401f8fba 0xa8218dc3eb0636))) (q (q (w 0x95417042a18a3e 0x44c3c3801e88af 0x1d40da8862803f 0x93454341b58006) (w 0x118e218828e88bf 0x762233c88b163d 0x51414741d994c2 0x11ae532868c88d3)) (q (w 0x101430a84690d05 0x18bc1f684310816 0x1a0c1f68462880b 0x15d42fd440b8806) (w 0x52c0a486150cf6 0x100c341840b028a 0x1014345846b0ade 0x2992201c62f031a)))) (q (q (q (w 0x101634580ab031a 0x10143468317120d 0xc5e05584030a86 0xc5c33c818d0189) (w 0x100e21b85a0862f 0x106a202c0c50cf1 0x241a205c461062e 0xa141ba840b0516)) (q (w 0x1daa145c43107da 0x102e53189fb0a76 0x5140a486150bf6 0xa2e317828b08d3) (w 0x18bc1f68469051d 0x1114182428b8516 0x17ea235c2ff067a 0x63405c446d8e1e))) (q (q (w 0x109c1de830488df 0x11be055846e88fb 0xafc05684bf0ff5 0x226c41c8313077a) (w 0x11f4237844306f2 0xc5c1458683087a 0xa2c0ef868c8517 0x2e20efc18d0156)) (q (w 0xd5443242bf8156 0xacc4d043138602 0xbfc1ff83c91022 0x11cc09d81390626) (w 0xace07f843f1156 0x19ec51a899705d9 0x1c40f5431782a2 0x18ba102c181040a))))))) (q (q (q (q (q (q (w 0xef60a283558892 0xef4221c43d0d05 0xaec52a43bd8c2a 0x83c4d182ef05d6) (w 0x17ec0a4844288df 0x1a0a221c3bd08de 0x11b60a5814708da 0xef423684430cf5)) (q (w 0x14c530435586aa 0x1daa1dec137011a 0x194035862d016a 0x18b2043c13b010e) (w 0x472043c08714c6 0x1c2c0748589032e 0x18b408f812314c2 0x24404683bd00a6))) (q (q (w 0x762029c08708de 0x14e029806500d6 0x18b402a80bb0865 0xd540298029005e) (w 0x11b4237867a8053 0x1a0a014c0290c5e 0x18bc029c145037a 0x156014861506aa)) (q (w 0x23cc1768a5d14a9 0xacc22940878582 0x21c33d81510d06 0x154014861506aa) (w 0x8f407382148053 0x11c42c489ef0aca 0x1d644d140558582 0x15434140878c2a)))) (q (q (q (w 0x17ec1aa8087029e 0x162202ac8f30052 0xb044558471112a 0x1a0c0a78086811b) (w 0xd544798055011a 0x274202ac0290bf6 0x11cc229840f0dfa 0x54c0a686830c2a)) (q (w 0x17ec1aa80550cf6 0x28c34340558052 0x19840278ab9010f 0x268c21982ef0406) (w 0x101c48580970eb2 0x11cc23883750516 0x1a0c33d81930eaa 0x5040a481470c2a))) (q (q (w 0xa42fd80550c5e 0x8e2014c56f06aa 0x6341a580b90bc6 0xa4055888108e6) (w 0x1562348682809f 0x1852027c62f009e 0x14e317840b00a6 0x52430a8b2b0d05)) (q (w 0x18bc02985fb0282 0x154317404f809e 0x13a02ac35f00a7 0xa1a046c0530876) (w 0x234029804f065e 0x10e41cc8030816b 0x2d43ea827110c2 0x14c02782ef0c22))))) (q (q (q (q (w 0x13e10d808d00aa 0x50430a810700a5 0x13e317804f0bf6 0x17ec0a1835f0c29) (w 0x19ec0a58683028e 0x3a2027c62f009e 0x196432d819914c2 0x14e02782eb132e)) (q (w 0xaf409881cb05d9 0x14e02780531346 0x19ec0a982dd0d05 0x102c2fd804f00a6) (w 0x54c21f868280a7 0x102c2fd804f0cf6 0x294c32c405380a6 0x13c4c7832b0866))) (q (q (w 0x2984327405380a6 0x2e643414055809e 0x39420585fb02a6 0x13c07d80530272) (w 0x19ec092892e811b 0x38407280e3011a 0x13c02a80fb0272 0x13c159805380a6)) (q (w 0xafa02ac04f1732 0xa4155808d8472 0x17ec52a83170ec6 0x54433d804f029e) (w 0x14c30a80550d06 0x2d42708086816b 0xbbc0cf89770cfe 0x295418b8763132e)))) (q (q (q (w 0x19ec027814f0bf6 0x185402a868302a2 0x2a4068408780a6 0x19fc0438a6509ca) (w 0x1a2c4cb819f12ee 0x295418b876305de 0x5440a7867b0bf6 0x1a3405580550d06)) (q (w 0x14c30a804f0052 0x544308867a8053 0x21e01480530c2a 0x3fc40980850251) (w 0x17ec15c89950476 0x5440a780870cf6 0x14c30a804f0d06 0x3fc52b40298052))) (q (q (w 0xa602a8028809f 0x161a029c4e10171 0x13744ae81c902ee 0x220c42940558ee6) (w 0x1dcc57b816d02e2 0x724187405580aa 0x28c26e80550b16 0xecc22640558746)) (q (w 0x14b4024408580aa 0x150402a82e5010a 0xccc27281f6810b 0x257427882010dde) (w 0x13743b984b1010a 0x214a042c0550766 0x162c25481c305ca 0x21602a84dd010a)))))) (q (q (q (q (q (w 0xad41728a0f079d 0x21e02a808506ca 0x13cc0e184910989 0xd940e4808709ba) (w 0x18fa02ac055010a 0x1aaa042c6ab0e06 0x51c00740878e3e 0x18c40a58696816b)) (q (w 0x239402640bb8d1e 0x1212070ca151462 0x2b7434b40e38576 0x2bc4445874881cb) (w 0x3644db40e79432 0x3ee0a8872681d3 0x55407d89d70d49 0x476224843d01f7))) (q (q (w 0x38c4dd805d0061 0x112410782fd05f6 0xc208fc773023a 0x38c55940318736) (w 0x11043b984450062 0x10f408f811d041e 0x1fcc3a540318892 0x18e2071c88b0a76)) (q (w 0x26d430286210282 0xc6224843d0062 0x4762f581490f71 0x47e31881490bf9) (w 0x18ea092c56f0ae9 0x4a636b86a70296 0x1d403c87890e95 0x4c628f82e880eb)))) (q (q (q (w 0x6363418b7b0d2d 0x1d220c9cb570e91 0x726007874b02a6 0x190a0e5ca450d79) (w 0xe4516805905f6 0xe603681eb038a 0x3420cec3f50339 0x61401c40d188b6)) (q (w 0x814036806703d2 0x19b201cc20900e2 0x22343564067821a 0xa5400a41d98c6e) (w 0x1dc4dc815f02c6 0x7de053801d00fe 0x1752100c3f314f5 0x1bb211dc4e3068a))) (q (q (w 0x18dc347423d9686 0x7dc09d41d983b2 0x7dc099879083ef 0xf941ee80968267) (w 0xe8406181330606 0x7de01580b88267 0x2332143c76d0c89 0x772145c19f09a6)) (q (w 0x17e26f81db00be 0x76e17f833d0609 0x77617a82f70a01 0x82c101898f050d) (w 0x7762b481dc8407 0x9bc1e681ef0ce9 0x15b441d428784ae 0x1aca155c2f505ee))))) (q (q (q (q (w 0xbc41eb83f30546 0x1ac42a086b705ea 0x1ae2151c0a30a92 0x150435b82a303ba) (w 0x1f7c35941dd8146 0x1d4430d838b07ee 0x4f42e780c30e1a 0x1adc03f82f10672)) (q (w 0x1ac40ee81b50746 0xbcc1ab813c8547 0x115406182f109c2 0x77435a82a30d5e) (w 0xaae15582a38356 0x15a41a080530d5d 0x1a442f387410d72 0xa8c17286b50556))) (q (q (w 0x123c333405383ba 0x1ad417b82f100a6 0xa0c333405383ba 0xdc16b82cf0d22) (w 0x81c0f5405380a6 0xa0e07a887a83bb 0x2602029c0530cf9 0xabc57042a38616)) (q (w 0x7760c081dc8557 0xeba157c05d09e9 0x6cc1fd42b58226 0xae62c68a208367) (w 0x3bc27b8b5f07d5 0xb9426281e701e6 0x145bf83b10a92 0x246c0d98967014a)))) (q (q (q (w 0xc6a079c341075e 0x2dfc2a482b901de 0xfec052844f000a 0xd1c1d7829512ce) (w 0xebc08980f30682 0x1d6c15a83fa81df 0x1b2a077c3af01de 0x21bc1d740f381b6)) (q (w 0x36c06c87468367 0xebc07781b70366 0xf8c1b940d98ad2 0x70c29a40ef8682) (w 0x6de0b686028367 0x27b20f3c28d0a51 0x15430882ef02e6 0xa3601b86790416))) (q (q (w 0x82c1b1804f15f5 0x12fc0728222856b 0x7ac27980ff00e2 0x6440cf8a0b0592) (w 0x1a5c45d8ab702da 0x1e9c4234037806e 0xbbc01b89ed04e2 0xad410582ed0c22)) (q (w 0x116c06081e7051a 0x6fc0ff8470806f 0xb3c05540c1887a 0x2ae05c8037806e) (w 0x91a05cc7a50d99 0x138c055416d806e 0x79e2188360837f 0xc020ffc03708ad)))))))) (q (q (q (q (q (q (q (w 0x111c21581db075a 0x91e01b8ac483b7 0x9ba146c0370799 0xdc13d426f806e) (w 0x92601b824884f7 0x92a15ac03705c1 0xdc464424b806e 0xaf601b8a648573)) (q (w 0x16da000c0530001 0x14c2dc42bf80a6 0xb5e02982f8859f 0x23ea170c0370c95) (w 0xdc40e42f1806e 0xbd601b8ac685e7 0x104a029c05302b1 0xdc0644159806e))) (q (q (w 0x17e01b805e8193 0xa1a0fbc03703ed 0x87c0b64037806e 0xbde231842a850f) (w 0x58c18a8aef1559 0x10aa17cc889062a 0x139405542ff846e 0x1b4c4ec8a4a860b)) (q (w 0xc2e3698629018e 0x4ec06781110e8d 0x2b8c06889f5027a 0xdec55c805b06f6) (w 0xc2e346830b0da6 0x95c14d84fd02d9 0xd6c3d4822682db 0xc6e4d388e8862f)))) (q (q (q (w 0x9ba197cb3f0155 0x1384055433383de 0xd2e26f80aa868b 0x2cfa1aacb2d0155) (w 0x2b021abcb2d0bee 0x188a01ec359007a 0x137a1afc607029e 0x96c30e43658146)) (q (w 0x1844322425b8d8a 0x78e27081e2875b 0x184427b819f04e1 0xd0417c419f85de) (w 0x82c0cf43b195e6 0x1c403f8600833f 0x1dec4108b748767 0xef61d986010672))) (q (q (w 0x82c19586110bd5 0xef4270835f0302 0x37c23088b3136a 0x61409d4181829e) (w 0xd6c30885a500da 0x2a1dec07103d2 0x1c40a885a5040a 0x644470400b86b6)) (q (w 0xf340d68644879b 0x5440f483bd0016 0x4ea005c18100e2 0x2c319863b0072) (w 0x51406f84e1041a 0x2e0c0807102a2 0xd0c46e802316e9 0x37c3198a830672))))) (q (q (q (q (w 0x121201cc151028a 0x8c04581350246 0x6e10480710036 0x18440c88b9104e1) (w 0x82400d81c505de 0x94350401b80e2 0x60400580390036 0x25fa005c15101be)) (q (w 0xecc51e401b80e2 0x2c00d88b3029e 0x2cd2011c0df08c2 0x1e44fb82c51432) (w 0x67c30881eb0c8a 0xd7c0d885410416 0x26d4011835b09c2 0x1184005801b1166))) (q (q (w 0xb7a005c14f01be 0x28c26686c7082e 0x37c1388991025a 0x184414b82c10a82) (w 0x166410d848511c2 0x23a00dc0d109ca 0x1cc4ba838f0246 0x6c360821b090a)) (q (w 0x6e06884e309ca 0xe14047806300b1 0xe3c10d848500d2 0x37c00d8a8300e6) (w 0x6e00580d109ca 0x1a44ed87090e91 0x3ec3538073071e 0x54406f801b0f7e)))) (q (q (q (w 0x118400580d109c6 0x37c40989b48037 0x182c1a782e88047 0x17ac10b85171652) (w 0x3c50c80b7012e 0xcac051802300f6 0x18041af80290ef6 0x138c00d88b3136a)) (q (w 0x53c00580d109ca 0xf82005c46101be 0x1dec00583e701f2 0x58c14980148037) (w 0x6c07f877b15d2 0x82c476401b88ba 0x1fc19c813d16ea 0x2a9200dc77b0036))) (q (q (w 0x1394195898f039e 0x2642011c20301a2 0x78c1388a0b04f2 0x82c2a082ef0c22) (w 0x139427080d10c46 0x2c00d80230c3a 0x8941a785028037 0x27942cc8477049e)) (q (w 0xbb40e187b30c16 0xa840e340238422 0x8c0a4863f0c82 0x47c0e881c30f8e) (w 0x211c06b82ed094a 0x9a408e87b30422 0x73c014824d04be 0x12a011c01b136a)))))) (q (q (q (q (q (w 0x35455a80970402 0x201431f80c3019e 0x18d431d870d0a82 0x4cc1414039936a) (w 0x1c3411288050b56 0x52430386010146 0xa9c11f811f0072 0xa5c27284e3023a)) (q (w 0xbbc17580d10422 0xa40e780230a52 0x3a00dc01b136a 0x1a04524845d13f6) (w 0x3c06784508047 0x1804340877b0e1a 0x55401180d109ca 0x8e230801b0016))) (q (q (w 0x1a0201cc9f50e85 0x29243df404b8c9e 0x34c06787490ef6 0x1a0401181530096) (w 0x2c230801b02aa 0x8e39887be8037 0x18d2034c0cf14e5 0x1a406884e50fca)) (q (w 0x1c44de4069819e 0x22e3e184e501a2 0x3442728af10c69 0x554034808b0e62) (w 0x554011814b14c6 0x8e00d84610016 0x6c011807316d5 0x1a62b480aa8047)))) (q (q (q (w 0xae2045c4e1103d 0x108430b40b7853e 0x1e1206bc69d1286 0x26d407cc88b0fe6) (w 0x23cc3328214823b 0x36405540318062 0x6ac00580310247 0x26ea018c145023a)) (q (w 0x28d431889310afa 0x14d454d89f0823b 0x51408e8b2f0e76 0x7da08ec031146a) (w 0x2c0d5812d84e6 0x3e60a280f9023a 0x47609e89df0f19 0x15041128a690495))) (q (q (w 0x8c4061893301ca 0x34407f81ab0272 0x2cbc50c811d13ee 0x118401480f9136a) (w 0x11841198031029e 0x3e601f86208063 0x132a08eca1908cd 0x3a409d8047008a)) (q (w 0x3a601880ff0272 0x1f7429c887f0e95 0x181209ac88b04e6 0x3a431c814101c6) (w 0x1a7a018c03101f2 0x1eda071c69d057a 0x21f421a80e99102 0x69c02940318062))))) (q (q (q (q (w 0x14e5608aa7034a 0x2bea07cc2b31731 0x30c12441818416 0x13449a82e4833f) (w 0x160449687d6834f 0x152425385d50e9a 0x70e068815f0462 0x3432c82650b89)) (q (w 0x1c340e1409f813e 0x3d4395804300b6 0x23cc01641c38e5a 0x70c04085af000e) (w 0x1cac02180d5013e 0x242c01487b30e5a 0x206a016c1ab0062 0x27c3278ab50182))) (q (q (w 0x6ac016876f13ea 0x1cb4395804301aa 0x1752016c0311216 0xbb42a481ef0b02) (w 0x1d340d587d7052e 0x49410780d1013e 0x242c0168a731116 0x10c02d80d50052)) (q (w 0xc439680f50e56 0x44c5858066805b 0x1d1c32780f50bb6 0x1fcc014802d0356) (w 0x354396872b0086 0x15241a540438062 0x101c090409f81b2 0x366400818e8183)))) (q (q (q (w 0x34406a86fb013d 0x6ac021872b00f2 0x193a016c031005a 0xb4035868101b6) (w 0xb4060804a8063 0x36c09c801900d6 0x3c420380308087 0x6600c80db0086)) (q (w 0x1a9c30381530dad 0x36c00c813c8063 0x10e1ef88b28033 0x36c1f58b8508e1) (w 0x12c01680428097 0xb403580211166 0x50431940198032 0x4f2021c22f0bfe))) (q (q (w 0x38a00cc0db0032 0x4140f6404b8376 0x8bc3a4409f83d6 0x225c21a8353067e) (w 0x1fcc00c80e907fe 0xb409c80d501f2 0xa41ca81aa8183 0x3fc32b80670bb6)) (q (w 0xb406080f50222 0xa2060c7f30032 0x195c03385db072a 0xb407a811101fe) (w 0x30411b87f30032 0x176c0a1807c81c7 0x8ba03ec7f30032 0x1f603e872d0a76))))))) (q (q (q (q (q (q (w 0xfc0a0853b0bfd 0x1f431987490e5a 0xfe3f98019005a 0x10fc45583130e5d) (w 0x354327407d8e5a 0x38c03e803e81d3 0x193a01fc0c1074e 0x1d2c3a481511386)) (q (w 0xfc3f98019005a 0x2e00584b680fb 0x29240688155025a 0x3a42f7835d062a) (w 0x1f601f802d00fa 0x4dc03281930e95 0x1f407d868101aa 0xfc3f98019005a))) (q (q (w 0x3fc0c9881a80cb 0x1fcc01f80650222 0x9b201fc019005a 0xea4076802f02d6) (w 0x227c05e83c301d6 0x64016838d0732 0x11d406a84070a86 0x1a14068402f880e)) (q (w 0x1f624984c880cb 0x34205ec0f50341 0x1f7402040c1841a 0x4ec0238045007e) (w 0x2a7a020c03f021e 0x59c0b4814d0e56 0x7c007808102d6 0xb401f87dd0e92)))) (q (q (q (w 0x10542fa400f8032 0xfc3ee8749005e 0x1040078019005a 0x2b942ca89c2801f) (w 0x3c3be874913c6 0x64016803f0fba 0x176c01780b4803f 0x1df43a4801f0bea)) (q (w 0x1f7400c802d001e 0x280409c400f807e 0x3ec34080d5026a 0x3c01f8019005a) (w 0x4740a880e68033 0x6455d81551166 0x3e016803f001e 0xeaa00cc51f0b09))) (q (q (w 0x147c55f401f894a 0xbe18380b8805b 0x5f423283d10495 0xb842b98584807f) (w 0xf62020c0ab04ba 0x7f40db404582da 0x100416d818a808f 0x40415540b58bee)) (q (w 0x38e2a7868681ab 0xb8c1f783f10075 0x9041618a308077 0x3a610682ae81cf) (w 0x3ae23c82cf0bc1 0x1d92076cb230db9 0x2c8c36340f18862 0x1a8434986c50cfe))))) (q (q (q (q (w 0x4062a48b4e81f3 0x1862082c3b70545 0xf044d2410f84fe 0x19cc57b83010a5e) (w 0x1dcc50f411d87fa 0x4962b683048243 0xec2096c3af0155 0xa3209ac50b0ee6)) (q (w 0x45c5bb414183b2 0x49609280d082d7 0x188a0b6c0370d39 0xb1a0c5c63b05ba) (w 0x9d45b38899061e 0x2bdc18e418f915a 0x9ac5b24193917e 0x68626886550b16))) (q (q (w 0x134438d83251125 0x26c40d08426836f 0x264157877311a2 0x686268830915ee) (w 0xec20e1c0e901a1 0xd842ac843106ea 0x2afc2b9828c838b 0x7461738a2e838f)) (q (w 0xc6a0f1c20d04c5 0x134409a850b12b6 0x2aa0f4c3410356 0xfcc29241ed8b4a) (w 0x2d7417f83a10026 0xc2402e41fd8892 0x1bb202ec4d10a1a 0x19ca100c69d0ad6)))) (q (q (q (w 0x2d94429804d0382 0x134446c8836809b 0x80e5c686c48383 0xa6a106c43f10f9) (w 0x1b1420b825b0406 0x80e1e38363020e 0x83e1b988ef10c5 0x2afa075c15b01d5)) (q (w 0x7020adc98908be 0x274074852f02ee 0x27626883090416 0x742074c2e50029) (w 0x70621e84d10112 0x7463948b25024d 0xe1c19880d316e9 0xd6c06888790672))) (q (q (w 0x1ec19887908423 0xfe40b1870d0df6 0xd0410881d3002a 0x2f409c4211862a) (w 0x92c12680c305d6 0x177205ec22510b2 0x6d45ba421593f6 0x256c42f42338672)) (q (w 0x4d6285813509a2 0xbb412682970215 0x5cc322410b85de 0xf3c10582ef0c22) (w 0x23b409e41738ab6 0x8de03f82330416 0x82c2ef81dd0759 0x30c08d41dd80fe)))))) (q (q (q (q (q (w 0x27ec522423f8272 0x5f405e42418f86 0x5ca127c5d50e9a 0x11740af417380aa) (w 0x18441768a170592 0x237c023820b05de 0x109401083ea84b7 0xd409c813d07da)) (q (w 0x93c22e80db1116 0x1fcc12d80d11306 0x168a010c2e502e6 0xb94010825d8222) (w 0x11c1058b968043 0x28ac53185fc84bf 0x4c3498699156e 0x10dc2088a6884c7))) (q (q (w 0x1b9c05c863b14c6 0x98c05e817d1152 0xbbc03187e684c7 0xdd4242821b14c6) (w 0x11741318285006a 0x90404580b8806b 0x4ec061805b0236 0x93c4fd810d0272)) (q (w 0x260c19a8013006a 0x84401825f01a2 0x86172825d02e6 0x96c12f87f31005) (w 0x1a5c05e879b01a2 0xb9410881730042 0x3640b888428043 0x18e0388928806b)))) (q (q (q (w 0x2f609c89f300cd 0x5cc45c81651525 0x85206cc055126a 0x2bea0b2ca4307e6) (w 0x11741c9821b14c6 0x4441a383be82e3 0x19c2e340098012 0x2f421888ed0e9a)) (q (w 0x147c068815b0416 0x1a7c34e8b4f09ca 0xc7c06840678d26 0x1f0c0af815d09ca) (w 0x4e405382f6817b 0x8440b280bd021a 0x27d40c0415b8026 0x1b14201863482bb))) (q (q (w 0x57406884e50d8e 0x4b4033815b08ba 0x15242a082110012 0xc82033c02101b2) (w 0x24c14582c5040a 0x82c17786110c8a 0x2ac27280d1046a 0x3641d780670d7a)) (q (w 0x107a010c0210422 0x82c08540678416 0x285c177410b81a2 0x6cc176415b8416) (w 0x576105815b0c22 0x5dc10b88b91461 0x5ce4fd874a82cb 0xf720d9c1110445))))) (q (q (q (q (w 0x5940264215807e 0x1b2204ec09d0342 0x6ca0b2c1cf0fe2 0x5c41a441b3868e) (w 0x91c364417193f6 0x3440d98171042f 0x1e841f9816502ba 0x28c05582510402)) (q (w 0x2740d580130746 0x1d2a0b2c2110042 0x11dc075825d0022 0x5f403084650192) (w 0x73c4fd815d01a2 0x1b6c183827f0c42 0x59434b86d70d7a 0x6ac00983a30146))) (q (q (w 0x2192008c2110042 0x61402b899d03ce 0x27c3f3806300f2 0x73c14589150322) (w 0x574177861105da 0x6d4023820b02b6 0x2cf432980d10026 0x28c04e83650356)) (q (w 0x8410880110746 0x860f7805e8023 0x17e16484850bd5 0x69c45c81610865) (w 0x134404e80a9079e 0x492030c55b0f66 0x27e33f86790152 0x27c05183450d0d)))) (q (q (q (w 0x84433f80610472 0x3ba008c01100c3 0xb94401801500fe 0x32644880d0813f) (w 0x3ae1f98463143d 0x57a025c3af0095 0x544e381e1021a 0x1bb2077c3150fea)) (q (w 0x1a4a092c6291712 0x1a7c2fe863103ca 0x59615e86dc82c3 0x224a0b8c20901a1) (w 0x251445689070722 0xf2412241a789a2 0x258c03c8471030a 0x23440c887e703d6))) (q (q (w 0x16f417782ed072e 0x56c0ae8047036a 0x342023c41d0416 0x4a0d9c047037e) (w 0x8040d58107042e 0x11c06881b3075e 0x6ce12880aa8027 0x11c06884df0026)) (q (w 0x74c0c340138422 0x61e0d680d0808f 0x3420bfc17f01a1 0x74c040407980f2) (w 0x6b60f580d08103 0x3420f0c20701a1 0x74c0dc41e58416 0x79e0e9821c8373))))))))) (q (q (q (q (q (q (q (q (w 0x342038c07101a1 0xe1c068407f80fe 0x81e4de80d083d7 0x342104c9f501a1) (w 0x1ddc068420b8c8a 0x87642b80d0842f 0x34211cc38301a1 0x29cc06842418e6e)) (q (w 0x560e98014848b 0x1032127c78701a1 0x74c026425b83a6 0x98e3b780d0809b) (w 0x342132c9ad01a1 0x1b406842699502 0x88611080d080db 0x342135c7d101a1))) (q (q (w 0x1e04068426d9236 0x2a605480d084e7 0x34213ac2c501a1 0x170406842798bbe) (w 0x9601280d084ff 0x112a11ac23501a1 0x1cc4068428383a6 0xa6e4bf80d08527)) (q (w 0x342150ca4901a1 0x74c1214195832a 0x6c60d880d08487 0x342070c1d301c1) (w 0x6d40684205840a 0x1d603a80d0836b 0x34201cc03901a1 0x60406842a393e6)))) (q (q (q (w 0xaae2d980d08303 0x3420d0c1d30341 0x74c07441dd83ba 0xd60e9803481d3) (w 0x3420adc15b01a1 0x8cc068406380c6 0x83e10780d083a7 0x342119c25f01a1)) (q (w 0x19c0684237846e 0x5760ae80d080cf 0x34212fca7901a1 0x3c05f40d183c6) (w 0x1de03b880e817f 0x29040bf82bb0415 0x9ac031826902e2 0x2e2c06989e083c7))) (q (q (w 0x4f408680c3040e 0x2fc55c805b0276 0x4344d781388417 0x3840e688b884d3) (w 0x8dc02681771462 0x3c02a8803013a 0x1d5c09c409d8022 0x20dc07f845d097e)) (q (w 0x64414587e700c6 0x56c0ae82ef05da 0x3860f28265036a 0x3fc0b3816900bd) (w 0x4f409c806b021a 0x86c308853b0106 0x86c177824d033e 0x73c22e834880bf))))) (q (q (q (q (w 0x52413486c90e02 0x80437c83f3029e 0x137c05f80ab0f42 0x4362f280aa8107) (w 0x44412e8261085d 0x4340418111868e 0x38426f817d00be 0x274008800f1006)) (q (w 0x137c0d9405f8422 0x17c108809d01c2 0x2aa041c23300bf 0x20c26f809d8092) (w 0x2ad202fc05f0422 0x2a52041c9b50412 0x1c4031861104f2 0x1d32031c20502e2))) (q (q (w 0x47c1048ae90542 0x1ba070c69701ca 0x27ec041406f81fe 0x11ac02b806f136a) (w 0x38202bc263001e 0x17c03180a30216 0x78c02b40638022 0xebc1da826304be)) (q (w 0x17c00880a300c6 0x27ec53180bc80af 0x2c35e861d0036 0x298c3a6400b89ca) (w 0x18c40a28b1713f6 0x15b401583b5023e 0x844004800b0156 0x28c02b8011001e)))) (q (q (q (w 0x17c409d400b80be 0x182008c00f0272 0x69c009400b8016 0x36402540138016) (w 0x2a025c0130146 0x1f2025c04b06c6 0x19c41a687b509a6 0x11cc3948831119e)) (q (w 0x2cca02bc38b11c6 0xd40238057025e 0xe2c0ee89db0126 0xb3201ac00b0a92) (w 0x1f9c0d8818709aa 0x79417682ef05ba 0xc6413a40478016 0x11c0c08271041a))) (q (q (w 0xbbc30885bd072e 0xd400581e500ce 0x15241018096808f 0x36401a804709ca) (w 0xd6005804b0026 0xd8c01a80a30025 0x29c434640138016 0x19e40ef894508e2)) (q (w 0x4c005804f0c5e 0x22b4173857a806b 0x2a4271808d09a2 0x1a2c343800b006a) (w 0x138c1b340358026 0x156c119868d008f 0xd400986870cf2 0x28c0ef8944806b)))))) (q (q (q (q (q (w 0x1684346404b809e 0x10c431786790096 0xd405181df08e2 0x1a2c0058013009e) (w 0x2e01a85410026 0xa8c12289fb0391 0xd600780368027 0x1a3c42e85a50375)) (q (w 0x3c0b6404b8016 0x15e04f804b1006 0x27c02580351005 0xd432981ba806b) (w 0xd604f80570ada 0x81a025c1c5012d 0x10a431f405780ea 0x40c38285d480bf))) (q (q (w 0x4a422480ff0f2a 0x8e2030c00b0062 0x15643524063836e 0x23fc14b828d0016) (w 0x134403183750712 0x18e01a81ab012e 0xdd41bd84090131 0x1a9435083f3050a)) (q (w 0x25c03180370016 0x166a031c0350356 0x34401281d30e1a 0x30c009812a80cf) (w 0x1a841f980139716 0x25c0da86a70d4a 0x18c03380350356 0x15a037c00b09a2)))) (q (q (q (w 0xa4c10483bb15d2 0x5ca02bc1510066 0x1af400989e10412 0x19c03780570dae) (w 0x6d4268800b00c6 0x4e01a81ab012e 0x182c1bd803b0509 0xc1c36f83090386)) (q (w 0x7a432986c509a2 0x1aac36d86e500ae 0x6d40d580970026 0x1a8a009c0350016) (w 0x1c6c1ba85590356 0x13423b848b094a 0x2c353817d09c6 0xd400586ab0d4a))) (q (q (w 0x119435e403b8026 0xdc01d40638dae 0x6840f782d080cf 0x1a7437281e9037e) (w 0x4c01a803b00ce 0x7a423286a08077 0x11dc01a800b0d4e 0xec05f8013009a)) (q (w 0x1cc0db837080cf 0x2964124406f871e 0x129450a81970332 0x5f40738a930916) (w 0xc42cd868109c6 0x15401a800b00de 0x106c009804d08ee 0xc6033803b001e))))) (q (q (q (q (w 0xdb407382191549 0x2fc02a8465102a 0x1d400f8a1480eb 0x5441f9803300c2) (w 0x11dc05f82570016 0x95c0188063009a 0x4c0268477006a 0x7e033803b017e)) (q (w 0x21c03784650d89 0xec05f801f0dca 0x2c009804d08ee 0x4c1b386ac8027) (w 0x9200fc00b0d1e 0x2c353801f09c6 0x1a3c356856b03da 0x19a200fc0130016))) (q (q (w 0x9c0bf81eb0972 0x30c10b818514de 0x9cc0d681750492 0x192415a81ef03b2) (w 0x7c12b80130016 0x11e4379403180fe 0x16ec42c83030bc2 0x7c40fa829906e2)) (q (w 0x192415a838f00e6 0xdac0be84e30c1a 0x1a7c32e86e10dce 0x6fc34c403584ae) (w 0x4c01880351646 0x1a540e34031803e 0xebc12b869f0356 0xebc0d5804a806b)))) (q (q (q (w 0xcbc018c0130062 0xc41aa8b230026 0xebc0d5403b803e 0xec01a801e8097) (w 0x62404840358026 0xdd406080710536 0x8f418582850df2 0x15ac12886d10096)) (q (w 0x5f4066828c8097 0xec12880350096 0xc600f80130062 0xca410781a315b1) (w 0x3b434b40358682 0x7e009801f0062 0x30c1bd82450bfd 0x943508b8b0416))) (q (q (w 0xc635380bf036a 0x3d413e842d026d 0x1ab402380308077 0x4c005868f0d4e) (w 0xc600f80bf07e6 0x14a023c1b500ad 0x92406180cb0076 0x9ec0fa817d0dee)) (q (w 0x1c3411d403b84ae 0xe3c039836f0cc6 0x6c27184df0252 0x11c0a880330156) (w 0x6e005801f0062 0x1d1c025c2d9015d 0x92410f80c30f92 0x14e07f82570dee))))))) (q (q (q (q (q (q (w 0x15ac3e4804b0e99 0x924029821f0186 0x5f407f87050dee 0xebc12887010df2) (w 0x54401980470036 0xc412b814b02a6 0x6e00f80130016 0xa4c3a58ae90d01)) (q (w 0x9c46d40318412 0x1af40d68185071e 0x194060807104d6 0x166c07d88331716) (w 0x3c0da80310256 0xec36b86a5017e 0x1b5c2f286dd053e 0x6c34b86a50daa))) (q (q (w 0x4c005801f017e 0x7e58186ec8037 0x2ac329807f0069 0x1a7410086ed053e) (w 0x2c00d86ab0026 0x6c10086e5037e 0xb7404440138026 0x63c00dc453041a)) (q (w 0xce009800b004f 0x82401c80cf0e91 0xe6503810e806b 0x9600580250b49) (w 0xe2c03f83330329 0xc5a01dc257165a 0x89a023cb3f00fe 0x11a025c38b00fe)))) (q (q (q (w 0x2ac012803b1646 0x49a012c0130066 0xe2c394847306a2 0x1a9c59186e68077) (w 0x2ac01284e30d32 0xf6a012c00b0066 0x13c0a040478016 0x9401980470016)) (q (w 0x106413b40258026 0xae1bb856d0056 0x14e025800b03d9 0xe740608071011d) (w 0x2214027822f00b2 0x9940da800f020e 0x18d40a3860080c3 0xac2031c2dd0526))) (q (q (w 0x18d4033c1bd0182 0x18740a681430c02 0x12c05584e100c6 0x62c0a3860680c7) (w 0x18ea037c0df0526 0x5340a1860700ce 0x14c031806f0c46 0x11a029c013004a)) (q (w 0x94009805300c2 0x2c3a240538066 0x6fc029406180a6 0x16f41ce860680c7) (w 0xa7c13d81ef03f2 0x95c03186990dce 0x4c029803300c2 0x1b240a1870080a7))))) (q (q (q (q (w 0x14c0238107009e 0x9600980250066 0x4c055804b0ca5 0x9437281bf004a) (w 0xcc01382008067 0x4e0058013004a 0x9aa012c25516f5 0x54c10485fd0e7e)) (q (w 0x1a5c34785ef0176 0x13b410e40278016 0x3bc51c82410986 0xe8c172807f0682) (w 0x4c1d180e90026 0x220c14b86508067 0x68c57b835903c2 0x17a426888531292))) (q (q (w 0x12e35f80b4808f 0x1c844a4833500a1 0x582028c5e909a2 0x1d32029c64f048a) (w 0x14402980d3019e 0x2cb4183882b0c2e 0xcc34b86990d26 0x150c04b81b505ca)) (q (w 0x7ec0d440518026 0x32c15f85cb06ae 0x1f5c01e804b012a 0x2cfc14f8543012e) (w 0x1241728225008e 0x193400585a50026 0x2ac01982930c02 0x187402880130092)))) (q (q (q (w 0x12405585a5004a 0x25c028800b0066 0x18ea025c0130a86 0x175406784830c9e) (w 0x6d43eb80f504fe 0x188c149860706f6 0xa7c012804b09c2 0x2cf42d28047167e)) (q (w 0x25c02882250156 0x4c024800b0a86 0x1a02012c2e50066 0x20ac30c8293006a) (w 0x2fc00786a5140e 0x55412a818c808f 0x2c02380570062 0xcc0da8025017e))) (q (q (w 0xd2a012c0130746 0x9400980490066 0xd2009c01306c6 0x82439f40258542) (w 0xce34b80d70e5a 0x1a5c0198585012d 0xce00582a90d3a 0xebc0ec85790c61)) (q (w 0xdc34f851f0066 0x2c34b869d0d1e 0x28c428e85848067 0x15244fe80970586) (w 0x25a01ac0550556 0xd42a486ad0032 0x64012832c8033 0x3ac04b40198d56)))))) (q (q (q (q (q (w 0x154155854913fa 0x1ab2012c0130016 0x6431980250806 0x2c00986ab0d4a) (w 0x2ba43a340198066 0x2dc09282a10412 0xdc2a4809704ae 0x9401b8140804b)) (q (w 0x64019800b0026 0x29dc2248a1e804b 0x177201ac0550556 0xa8410483810f16) (w 0x7e01a801f105a 0x4d41fe8b61106d 0x20b414984d10db6 0xb5a01ac63f0852))) (q (q (w 0x139c0648239020a 0xdf41bd837f0d8a 0xa4c30582e306ea 0x1bb44e48b03105a) (w 0x1b7c36d801f006a 0xcc00c80c5004a 0x5e200cc0130912 0x61200fc6a50046)) (q (w 0x304032826b00da 0x7c02b80311166 0xa4c07d401f8542 0x9c2b6801f0d02) (w 0x66009800b0032 0x1a7c30b8131012d 0x6400d82dd041a 0x5b4347401b8d3a)))) (q (q (q (w 0x76415c401f8016 0x1a3c154801b003e 0x287a00fc00b0d3a 0x1542b789fd0e32) (w 0x9623082ab006e 0x41c19680b30c31 0xa343568549012e 0x13c009802503b2)) (q (w 0x17a012c00b0032 0x7c01286ab009e 0x20b200fc00b0032 0x94355801f020e) (w 0x17f200fc0190016 0x9dc3188293028e 0x7c005868f0036 0x30411088d48037))) (q (q (w 0x164021839d040a 0x97c1bc82350c32 0x96007804f020e 0x31c09c82a30335) (w 0xcb420082a10186 0x8843bc402785ba 0x3c1178885037a 0x6c0128027020e)) (q (w 0x4c00c801f017e 0x75c0dd40198016 0x6412b856d04de 0x7e01583ae8037) (w 0x9614f81d50a21 0x9e00580c50d1d 0xd0407f811711f9 0x4d435684030c66))))) (q (q (q (q (w 0x6435280270f7a 0x2c00986ab0d1e 0xd04093816a8057 0x1ef4018c54906f2) (w 0x4c01580270067 0x4b2013c0190016 0x9c062869d006e 0xd609a86928057)) (q (w 0x40401a802d0d3d 0x2c34e82a90d2e 0xdc09a86c4805b 0x6401584e5004e) (w 0x139400580f8806b 0x11e07f88fc8087 0x6e2024c07b04b5 0x124c5868ad3002e))) (q (q (w 0xbe43bf8b6d104a 0x5408b80470092 0x6c36283150682 0x9c009802d006a) (w 0x5600c802b09ca 0x4c01b80310085 0x5401580270032 0x6e01886c4802f)) (q (w 0xac2728015002e 0x7da00ac0190026 0x2c34b80bb0046 0x32c0bd824a802f) (w 0x21412c809a804f 0xafc2df80f70232 0x55c0d280270002 0xa5c5608359007a)))) (q (q (q (w 0x140c1d2851d1462 0x2fc24483e90a0e 0x623b856d044a 0x132013c0230d49) (w 0x5400b80190002 0x1b72000c0130016 0x15b412b8023004a 0x5c00080c5004e)) (q (w 0x600580150032 0x31400080230db5 0x600a800b002e 0x2c347801f0155) (w 0x1f3200bc001002a 0xcdc394869f07da 0xaa400b84e50d26 0x400c800b0d3a))) (q (q (w 0x108c1444017818a 0x187405986c6803f 0xcc12b81070062 0x6c00f84e5017e) (w 0x54000801709ca 0x600c800b0026 0x150400080a30025 0x31c02240018026)) (q (w 0x560f781588027 0x101200bc2ad0855 0x405440198002 0x84400080e28037) (w 0x19fc27280a8803f 0x64011c2110002 0x19fc07f81fc8033 0x23400c80010422)))))))) (q (q (q (q (q (q (w 0x96000868b0d06 0x84c54980f112a1 0x684268804d00ba 0x1dd4142837b0bf6) (w 0x6c108867f0356 0x19ec012862f0d06 0x23400c80010016 0xcb415a401b8002)) (q (w 0x13c317829d020e 0x19ec343801f0036 0x2e00086790016 0xa400580190145) (w 0x8c04e40018002 0x2e38880018002 0x11245ae84bf08f5 0x42415b80b10142))) (q (q (w 0xa9c00040198002 0x7e0d780008037 0x2011c2530001 0x3f400040258226) (w 0xae14a8000804f 0x2016c22d0001 0xc3400040319196 0xd641780008067)) (q (w 0x201eca1d0001 0x2a2c00040438fde 0x11e4988000808b 0x2024c2cb0001) (w 0x9b4000404b95ea 0x14641c8000809b 0x2029cb450001 0x259400040558522)))) (q (q (q (w 0x1661fd800080af 0x202ec52d0001 0x1734000405f8fb2 0x18e16a800080c3) (w 0x2032c1150001 0x1fec00040678afa 0x1be500800080db 0x206a000c0d50001)) (q (w 0xbc522406f80de 0xbe04b83dd0236 0x5a038c1ff0c41 0xe435540178872) (w 0x1e44dc804c8073 0x9412781390276 0x1d6430842a809b 0x8aa03cc2a50571))) (q (q (w 0x4740d1880314ce 0x1f6172804d10a6 0x68c57b81ef05e9 0x214c26883271292) (w 0x10c175407f809a 0x6401e40438036 0xf61a5804c8033 0x162041c21909f1)) (q (w 0x74040408582be 0x134040c13b0272 0x18641fa811a810f 0x21ea044c6a506d2) (w 0x23e1ea808d8266 0x21602c87db0109 0x24ea044c089012d 0xf4c0e580b9042a))))) (q (q (q (q (w 0x25c061802f0236 0xa5c03886828123 0x22409c80450122 0x2143f989fb0a82) (w 0x2b402f4071809a 0xda415a8051052e 0xcb4147811b0862 0x1c43f98a43012e)) (q (w 0x1882044c08513f6 0x1b6c35286830026 0x1fcc04b8a430112 0x4e038808513f6) (w 0x2e41fa803f0c29 0x25c017811b0396 0x1b2c0108836805f 0x68c026802f0186))) (q (q (w 0x12fc42a85e90a82 0x1402c8543077e 0x8c402440218026 0x79c02d816f00fe) (w 0x34c3278837027e 0x17a425f802114c6 0x16400f804d077e 0x21542a18013000a)) (q (w 0x16c2a4807c8043 0xbe06d8123027e 0x8640f98121000d 0xe7c0c18310800f) (w 0x1c14181e709de 0x7c026811d1006 0xefc25f84c1067a 0x46a003c00500b2)))) (q (q (q (w 0x1b2c53180c31486 0x1a4169403f812e 0x141df8335007e 0x4c026802f000e) (w 0xee436d40218042 0x13407985430c0a 0x852017c6830d4a 0x22c02d813f0186)) (q (w 0x1342a086d7060e 0x1b6c0038164807f 0x25c1df8335007e 0x8434186bd005e) (w 0x212002c013000a 0x23c002800787c2 0x8a2002c025000a 0x1b1433f875d006e))) (q (q (w 0x152435d83f30a82 0x137c2a086c50f7a 0x13400284e50d7a 0x140478007000b) (w 0x20c29a4005804a 0x76c000839b095a 0x3ec02b801f097e 0x26e44fd80a700da)) (q (w 0x13400480850102 0x4e409d801d001e 0xe6c25a4013800a 0x86402b81db097e) (w 0x29c07d80010a6a 0x26e4015815f13f6 0xb9402e825d0102 0x74007804d0026)))))) (q (q (q (q (q (w 0x9400281390276 0x22cc57481c88003 0x4ec00e80730d02 0x1ba007c3150272) (w 0x9c34080fb14c6 0x60028001001e 0xaa002c7f30109 0x29400680570b86)) (q (w 0xd409c8043014e 0x159a007c001010a 0xf141e584b304ce 0x6c028800d08b2) (w 0x17a409c8045014e 0xb94401804b006a 0x214002800f0016 0x1ac09d400d8002))) (q (q (w 0x340018081001f 0xb92006c025009a 0xbec2f48b6d093a 0x340058341104a) (w 0x601280010096 0xac25f88691005 0xa0444f81391372 0x212c02b807505fa)) (q (w 0x40028009010a 0x14004804d0102 0x160af802a8003 0x21a000c0070001) (w 0x234000800f0006 0x6ac000c0250272 0x1e00080a28007 0xe2004c0010745)))) (q (q (q (w 0xc04b80090146 0x552006c67b0002 0x3ec00a401382a2 0x3400080190326) (w 0x17a00ac0250012 0x31c1788297050e 0x18a40e386268033 0x91c36b40198032)) (q (w 0x13400dc6210db6 0x740098018803b 0x290c04b832d001a 0x540048003000e) (w 0x1a2c020868c8027 0x5400986150d06 0x1c26f8097001a 0x2ac02680090006))) (q (q (w 0x4e026800709be 0x4e200ac75f00c9 0xbca00cc00f01ba 0x1340fc860b14d2) (w 0x7e4191401f82b2 0x18a430785f3054a 0x1540328019003e 0x25c00381c1009e)) (q (w 0x402680250356 0x241968013001a 0x5c00a8010803f 0x401283c700a6) (w 0x560048013003e 0x6ac0e080790d19 0x13c317868b0052 0x2419680150002))))) (q (q (q (q (w 0x271a006c013001a 0xcc03d816302be 0x401283410652 0x4e003800300ee) (w 0x1044303400d801a 0x1b9c2ea8437001e 0x2722007c6c10c76 0x3c461804d048e)) (q (w 0x88c1a3805500ca 0x2c00380010096 0xc521800d012e 0x183a007c0250012) (w 0x3c31486270676 0x3404b800b0096 0x1c00e80090006 0x4c0048003012e))) (q (q (w 0x560128242801f 0x90c3b080650031 0x9403081d100a6 0x5e00080a3009a) (w 0x3e00780090006 0x6c012823f012d 0xc04b8a43000e 0xf200cc04d0012)) (q (w 0x24003803b000e 0x10ca003c00f0032 0x1a32004c047146a 0xc0058097033a) (w 0x1c31786150d06 0x52005c00d0096 0xc02680670012 0x2c00b8007001a)))) (q (q (w 0x175c00540078006 0x5c0054007800e 0x18a001c003000e 0x4e401680a70062) (w 0x400180250022 0x21fc01180048007 0x27ec5318001004a 0x44404040038006)) (w 0xc000804d004a 0x26 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h120 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u117 Z2834 117) 120) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u59 := (R u123 Z3018 123)
  have good : Claims4 f s2566906 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u120 Z1212 120),Z2253,Z3906⟩,⟨Z349,(R Z1469 u157 157),(R u34 (R u18 Z2551 18) 34),(R Z4039 u91 91)⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2933 u59 59) u185 185),Z650⟩,⟨Z950,Z2039,Z3222,Z950⟩⟩,⟨⟨(R u65 Z127 65),Z1236,(R u109 Z2309 109),Z3931⟩,⟨(R u65 Z441 65),Z1510,(R u123 Z2640 123),Z4067⟩,⟨Z704,(R u98 Z1826 98),Z2969,Z704⟩,⟨(R u82 Z1012 82),Z2064,(R u63 Z3245 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),(R u109 Z2361 109),Z3960⟩,⟨(R Z510 u66 66),Z1542,(R u117 Z2745 117),Z4108⟩,⟨Z788,(R u117 (R u109 Z1892 109) 117),(R u127 (R u123 Z3049 123) 127),Z788⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3488,(R u82 Z1103 82)⟩⟩,⟨⟨Z316,Z1433,Z2435,(R Z4017 u91 91)⟩,⟨Z593,(R Z1629 u160 160),(R u63 Z2823 63),Z4151⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u167 167),(R u123 Z3107 123),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1155 u151 151),(R u123 Z2204 123),Z3774,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1216,Z2258,Z3915⟩,⟨Z395,Z1481,Z2594,(R Z4047 u91 91)⟩,⟨(R u109 Z654 109),Z1777,(R u123 Z2940 123),(R u109 Z654 109)⟩,⟨(R Z967 u91 91),(R u120 Z2043 120),(R (R Z3226 u125 125) u128 128),(R Z967 u91 91)⟩⟩,⟨⟨Z172,Z1267,(R (R u109 Z2324 109) u111 111),Z3939⟩,⟨(R u65 Z449 65),Z1528,(R Z2670 u56 56),Z4076⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),Z2997,(R Z718 u80 80)⟩,⟨(R Z1046 u53 53),Z2094,(R u63 Z3267 63),(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u59 59) u155 155),(R u109 Z2365 109),Z3988⟩,⟨Z528,Z1551,(R (R u117 Z2751 117) u125 125),Z4115⟩,⟨Z792,(R u34 Z1910 34),(R u127 (R u123 Z3061 123) 127),Z792⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3521,(R u82 Z1113 82)⟩⟩,⟨⟨Z330,Z1439,(R Z2459 u176 176),Z4022⟩,⟨(R Z612 u80 80),(R (R Z1654 u95 95) u128 128),(R u120 Z2897 120),Z4165⟩,⟨(R u82 Z902 82),Z1997,(R u63 Z3125 63),(R u82 Z902 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 Z2216 123),Z3823,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z1223 120),Z2265,Z3921⟩,⟨(R Z404 u80 80),(R (R Z1496 u95 95) u125 125),(R u123 Z2622 123),Z4051⟩,⟨(R u109 (R u79 Z659 79) 109),Z1782,Z2948,(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z998 82),(R u120 Z2051 120),(R u63 Z3232 63),(R u82 Z998 82)⟩⟩,⟨⟨Z186,(R Z1285 u91 91),Z2329,Z3945⟩,⟨Z460,Z1533,(R u120 Z2690 120),Z4081⟩,⟨(R Z723 u80 80),(R u98 Z1841 98),Z3004,(R Z723 u80 80)⟩,⟨Z1063,(R u109 Z2103 109),(R u63 Z3274 63),Z1063⟩⟩,⟨⟨Z261,Z1398,Z2370,Z3995⟩,⟨Z542,(R u63 Z1562 63),(R u120 (R u117 Z2781 117) 120),Z4122⟩,⟨Z796,(R u98 Z1942 98),(R (R Z3093 u59 59) u188 188),Z796⟩,⟨(R u82 Z1120 82),Z2170,Z3632,(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1444 u91 91),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4028⟩,⟨(R Z616 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z616 u80 80)⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),Z3183,(R u82 Z910 82)⟩,⟨Z1184,Z2228,Z3868,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u120 Z1227 120),Z2269,Z3925⟩,⟨(R u1 Z421 1),Z1501,(R u123 Z2629 123),Z4059⟩,⟨Z671,(R Z1794 u97 97),Z2958,Z671⟩,⟨(R u82 Z1008 82),Z2055,(R u63 Z3238 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R u109 Z2356 109),Z3952⟩,⟨Z492,Z1538,(R Z2697 u114 114),Z4101⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u109 Z1880 109),(R Z3015 u114 114),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1070,(R u34 Z2125 34),Z3327,Z1070⟩⟩,⟨⟨(R Z298 u66 66),Z1403,Z2381,Z4012⟩,⟨(R u79 Z551 79),Z1606,(R u117 Z2788 117),Z4138⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R u123 Z3100 123),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1142,(R (R Z2193 u59 59) u171 171),Z3756,Z1142⟩⟩,⟨⟨(R u79 Z343 79),Z1456,(R Z2511 u53 53),(R Z4034 u91 91)⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),(R (R u120 Z2911 120) u128 128),(R u79 Z645 79)⟩,⟨Z926,Z2016,(R Z3200 u190 190),Z926⟩,⟨Z1190,Z2235,Z3900,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1213,Z2254,Z3907⟩,⟨Z353,(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),(R Z4041 u91 91)⟩,⟨(R u109 Z651 109),Z1746,(R (R Z2934 u59 59) u185 185),(R u109 Z651 109)⟩,⟨Z953,(R u120 Z2040 120),Z3223,Z953⟩⟩,⟨⟨(R u65 Z128 65),Z1247,(R u109 Z2311 109),Z3934⟩,⟨(R u65 Z443 65),Z1513,(R Z2643 u119 119),Z4068⟩,⟨Z705,(R u98 Z1827 98),Z2990,Z705⟩,⟨Z1023,Z2067,(R u63 Z3246 63),Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1343,(R u109 Z2362 109),Z3982⟩,⟨Z512,Z1545,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4111⟩,⟨Z789,(R u109 Z1893 109),(R u127 (R u123 Z3050 123) 127),Z789⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3491,(R u82 Z1107 82)⟩⟩,⟨⟨Z319,Z1436,(R Z2456 u176 176),Z4018⟩,⟨Z594,(R Z1630 u160 160),(R u63 Z2824 63),Z4155⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u167 167),Z3111,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,(R u123 Z2210 123),Z3794,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z1217 120),Z2259,Z3916⟩,⟨(R Z400 u80 80),Z1490,(R (R Z2616 u59 59) u179 179),(R Z4048 u91 91)⟩,⟨(R u79 Z656 79),Z1778,(R u123 Z2941 123),(R u79 Z656 79)⟩,⟨(R u18 Z981 18),(R u120 Z2045 120),(R (R Z3227 u125 125) u128 128),(R u18 Z981 18)⟩⟩,⟨⟨Z173,Z1268,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3942⟩,⟨(R u65 Z450 65),Z1529,(R u120 Z2678 120),Z4077⟩,⟨(R Z719 u80 80),(R u98 Z1838 98),Z2998,(R Z719 u80 80)⟩,⟨Z1051,(R u109 Z2096 109),(R u63 Z3268 63),Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1367 u59 59) u155 155),Z2367,Z3991⟩,⟨Z532,Z1552,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4116⟩,⟨Z793,(R u98 Z1932 98),(R u123 (R Z3068 u91 91) 123),Z793⟩,⟨(R u82 Z1114 82),(R u98 Z2160 98),Z3524,(R u82 Z1114 82)⟩⟩,⟨⟨(R u79 Z331 79),Z1440,(R Z2460 u176 176),Z4023⟩,⟨(R Z613 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u120 Z2898 120),Z4166⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3128 63),(R u82 Z903 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3849,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u120 Z1224 120),Z2266,Z3922⟩,⟨(R Z405 u80 80),(R (R Z1497 u95 95) u125 125),Z2623,Z4053⟩,⟨(R u109 (R u79 Z660 79) 109),Z1789,(R u123 Z2952 123),(R u109 (R u79 Z660 79) 109)⟩,⟨(R u82 Z999 82),Z2052,(R u63 Z3234 63),(R u82 Z999 82)⟩⟩,⟨⟨Z187,(R u82 Z1316 82),Z2341,Z3946⟩,⟨Z471,Z1534,(R u120 Z2691 120),Z4085⟩,⟨(R u79 Z761 79),Z1850,Z3010,(R u79 Z761 79)⟩,⟨(R u117 Z1064 117),(R u109 Z2109 109),Z3317,(R u117 Z1064 117)⟩⟩,⟨⟨Z275,Z1399,Z2371,Z3996⟩,⟨(R u79 Z543 79),(R u63 Z1566 63),(R u120 (R u117 Z2782 117) 120),Z4123⟩,⟨Z797,(R u98 Z1943 98),(R (R Z3094 u59 59) u188 188),Z797⟩,⟨Z1129,Z2172,Z3633,Z1129⟩⟩,⟨⟨(R u79 Z335 79),Z1447,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4031⟩,⟨(R Z617 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z617 u80 80)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2010 u111 111) u119 119),Z3184,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1185,Z2229,Z3895,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 Z1228 120),Z2270,Z3926⟩,⟨(R u1 Z424 1),Z1502,Z2630,Z4062⟩,⟨(R Z694 u142 142),(R Z1795 u97 97),(R Z2963 u125 125),(R Z694 u142 142)⟩,⟨(R u82 Z1009 82),(R u120 Z2056 120),(R u63 Z3239 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),(R u109 Z2357 109),Z3955⟩,⟨Z497,Z1539,(R u117 Z2732 117),Z4103⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u117 Z1881 117),(R Z3016 u114 114),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3328,(R u18 Z1077 18)⟩⟩,⟨⟨Z300,Z1404,(R u63 Z2388 63),Z4014⟩,⟨(R u79 Z556 79),Z1617,(R u120 Z2793 120),Z4139⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R u123 Z3101 123),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1151 u151 151),(R (R Z2195 u59 59) u171 171),Z3765,(R Z1151 u151 151)⟩⟩,⟨⟨(R u79 Z344 79),Z1457,(R Z2513 u53 53),(R Z4035 u91 91)⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),Z2912,(R u79 Z646 79)⟩,⟨Z934,Z2020,(R Z3201 u190 190),Z934⟩,⟨Z1196,Z2240,(R Z3901 u91 91),Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1214,Z2255,Z3909⟩,⟨Z382,(R Z1471 u157 157),(R u34 (R u18 Z2560 18) 34),(R Z4042 u91 91)⟩,⟨Z652,Z1751,(R (R Z2935 u59 59) u185 185),Z652⟩,⟨Z962,Z2041,(R (R Z3224 u125 125) u128 128),Z962⟩⟩,⟨⟨(R u65 Z129 65),Z1248,(R u109 Z2320 109),Z3937⟩,⟨(R u65 Z446 65),Z1516,Z2647,Z4070⟩,⟨Z716,(R u98 Z1828 98),Z2991,Z716⟩,⟨Z1025,Z2080,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1025⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u59 59) u155 155),(R u109 Z2363 109),(R Z3984 u91 91)⟩,⟨Z515,Z1546,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4112⟩,⟨Z790,(R u117 Z1894 117),(R u127 (R u123 Z3055 123) 127),Z790⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3495,(R u82 Z1108 82)⟩⟩,⟨⟨(R u79 Z328 79),Z1437,(R Z2457 u176 176),Z4019⟩,⟨Z595,(R Z1631 u160 160),(R u63 Z2826 63),Z4156⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u167 167),Z3113,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,Z2211,Z3813,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1218 120),Z2261,Z3917⟩,⟨(R Z401 u80 80),(R Z1494 u95 95),(R (R Z2619 u59 59) u179 179),(R Z4049 u91 91)⟩,⟨(R u109 (R u79 Z657 79) 109),Z1779,(R u123 Z2942 123),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u18 Z985 18),Z2046,(R Z3228 u125 125),(R u18 Z985 18)⟩⟩,⟨⟨Z175,Z1280,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3943⟩,⟨(R u65 Z452 65),Z1530,(R u120 Z2679 120),Z4078⟩,⟨(R Z720 u80 80),(R u98 Z1839 98),Z3001,(R Z720 u80 80)⟩,⟨(R u117 Z1053 117),(R u109 Z2097 109),(R u63 Z3270 63),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2368,Z3993⟩,⟨(R Z534 u15 15),(R u63 Z1557 63),Z2753,Z4118⟩,⟨Z794,(R u98 Z1936 98),Z3071,Z794⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3559,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R Z1442 u91 91),Z2472,Z4025⟩,⟨(R Z614 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u120 Z2901 120),Z4167⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),(R u63 Z3137 63),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3854,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1225,Z2267,(R Z3923 u91 91)⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),Z2624,Z4054⟩,⟨(R u109 Z663 109),Z1790,(R u123 Z2953 123),(R u109 Z663 109)⟩,⟨(R u82 Z1000 82),(R u120 Z2053 120),(R u63 Z3235 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1319 82),Z2343,Z3949⟩,⟨Z486,Z1535,(R u120 Z2692 120),Z4091⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1852,(R Z3012 u114 114),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u117 Z1065 117),(R Z2114 u97 97),Z3321,(R u117 Z1065 117)⟩⟩,⟨⟨Z287,Z1400,Z2374,Z4000⟩,⟨(R u79 Z545 79),(R u63 Z1568 63),(R u120 (R u117 Z2783 117) 120),Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R (R Z3096 u59 59) u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1130,Z2183,Z3635,Z1130⟩⟩,⟨⟨(R u79 Z340 79),Z1452,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4032⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z618⟩,⟨Z917,Z2011,(R Z3198 u190 190),Z917⟩,⟨Z1187,Z2230,Z3896,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1229,Z2273,Z3928⟩,⟨(R u65 Z434 65),Z1503,(R u123 Z2634 123),Z4063⟩,⟨(R Z695 u142 142),(R Z1796 u97 97),Z2965,(R Z695 u142 142)⟩,⟨(R u82 Z1010 82),(R u120 Z2057 120),(R u63 Z3240 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),(R u109 Z2358 109),Z3958⟩,⟨Z498,Z1540,(R u117 Z2733 117),Z4105⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u117 (R u109 Z1886 109) 117),(R Z3017 u114 114),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3422,(R u18 Z1087 18)⟩⟩,⟨⟨Z306,Z1413,(R u63 Z2390 63),Z4015⟩,⟨(R Z562 u91 91),(R Z1627 u160 160),(R u120 Z2794 120),Z4140⟩,⟨(R u82 (R u65 Z859 65) 82),Z1964,(R u123 Z3105 123),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1153 u151 151),(R (R Z2196 u59 59) u171 171),Z3771,(R Z1153 u151 151)⟩⟩,⟨⟨Z345,Z1464,(R u117 Z2525 117),(R Z4036 u91 91)⟩,⟨(R u79 Z647 79),(R u98 Z1736 98),Z2922,(R u79 Z647 79)⟩,⟨Z935,Z2026,Z3220,Z935⟩,⟨Z1210,Z2242,Z3902,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z1215 120),Z2256,Z3912⟩,⟨Z383,(R Z1473 u157 157),(R u34 (R u18 Z2561 18) 34),(R Z4044 u91 91)⟩,⟨(R u109 Z653 109),Z1763,(R (R Z2938 u59 59) u185 185),(R u109 Z653 109)⟩,⟨(R Z964 u91 91),Z2042,(R (R Z3225 u125 125) u128 128),(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1260,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3938⟩,⟨(R u65 Z447 65),Z1527,Z2656,Z4073⟩,⟨Z717,(R u98 Z1836 98),Z2992,Z717⟩,⟨Z1037,(R u109 Z2091 109),(R u63 Z3265 63),Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u59 59) u155 155),(R u109 Z2364 109),Z3986⟩,⟨Z522,Z1547,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4113⟩,⟨Z791,(R u117 (R u109 Z1898 109) 117),(R u127 (R u123 Z3056 123) 127),Z791⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3496,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1438,(R Z2458 u176 176),Z4020⟩,⟨Z607,Z1643,(R (R Z2829 u53 53) u56 56),Z4157⟩,⟨(R u82 Z901 82),Z1988,(R Z3123 u128 128),(R u82 Z901 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2212 123),Z3820,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1222,Z2262,Z3918⟩,⟨(R Z403 u80 80),(R (R Z1495 u95 95) u125 125),(R (R Z2620 u59 59) u179 179),Z4050⟩,⟨(R u79 Z658 79),Z1781,Z2946,(R u79 Z658 79)⟩,⟨(R u82 Z997 82),(R u120 Z2047 120),(R Z3229 u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z184,(R Z1282 u91 91),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3944 u91 91)⟩,⟨Z455,Z1532,(R u120 Z2680 120),Z4079⟩,⟨(R Z721 u80 80),(R u98 Z1840 98),Z3003,(R Z721 u80 80)⟩,⟨(R u117 Z1058 117),(R u109 Z2102 109),(R u63 Z3271 63),(R u117 Z1058 117)⟩⟩,⟨⟨Z249,Z1395,Z2369,Z3994⟩,⟨(R u79 Z539 79),(R u63 Z1560 63),(R (R Z2776 u53 53) u56 56),Z4121⟩,⟨Z795,(R u98 Z1937 98),(R (R Z3092 u59 59) u188 188),Z795⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨Z333,(R Z1443 u91 91),(R (R Z2482 u111 111) u128 128),Z4026⟩,⟨Z615,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u120 Z2904 120),Z615⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),Z3177,(R u82 Z907 82)⟩,⟨Z1182,Z2224,Z3866,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u120 Z1226 120),Z2268,Z3924⟩,⟨(R u1 Z420 1),Z1500,(R u123 Z2628 123),Z4056⟩,⟨(R u109 Z664 109),Z1791,(R u123 Z2954 123),(R u109 Z664 109)⟩,⟨(R u82 Z1007 82),(R u120 Z2054 120),(R u63 Z3236 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),Z2345,Z3950⟩,⟨Z491,Z1536,Z2693,Z4099⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z1877 u45 45) u53 53),(R Z3013 u114 114),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u117 Z1069 117),Z2117,Z3325,(R u117 Z1069 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1401,Z2375,Z4006⟩,⟨Z547,(R u63 Z1571 63),(R u117 Z2787 117),Z4135⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R u123 Z3099 123),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1136,(R (R Z2191 u59 59) u171 171),Z3661,Z1136⟩⟩,⟨⟨(R u79 Z341 79),Z1454,Z2488,Z4033⟩,⟨(R (R Z640 u15 15) u45 45),(R u34 (R u1 Z1669 1) 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z640 u15 15) u45 45)⟩,⟨Z922,Z2013,(R Z3199 u190 190),Z922⟩,⟨Z1188,Z2233,Z3899,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,(R u109 Z2307 109),Z3929⟩,⟨(R u65 Z437 65),Z1504,(R u123 Z2635 123),Z4064⟩,⟨Z702,Z1799,Z2966,Z702⟩,⟨(R u82 Z1011 82),Z2059,(R u63 Z3244 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1331 82),(R u109 Z2359 109),Z3959⟩,⟨(R Z509 u66 66),Z1541,(R u117 Z2736 117),Z4106⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u109 Z1887 109),(R u127 (R u123 Z3045 123) 127),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3445,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,Z1432,(R u63 Z2399 63),Z4016⟩,⟨Z565,(R Z1628 u160 160),(R u120 Z2795 120),Z4149⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u167 167),(R u123 Z3106 123),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1154 u151 151),(R u123 Z2199 123),Z3773,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z346 79),Z1465,(R (R Z2538 u97 97) u114 114),(R Z4038 u91 91)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1739 98),Z2932,(R u109 (R u79 Z648 79) 109)⟩,⟨Z949,Z2029,Z3221,Z949⟩,⟨Z1211,Z2250,Z3903,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
