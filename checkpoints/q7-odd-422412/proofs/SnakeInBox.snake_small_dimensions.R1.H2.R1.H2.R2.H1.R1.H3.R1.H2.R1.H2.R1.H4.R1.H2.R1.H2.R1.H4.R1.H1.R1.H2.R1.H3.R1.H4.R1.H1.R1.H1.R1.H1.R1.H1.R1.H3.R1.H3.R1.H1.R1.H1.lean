import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2570460 : Store4 := (node (node (node (node (node (lf 90119) (lf 58827831877675) (lf 58829979623499) (lf 132507057856721)) (node (lf 11745222795) (lf 63225878454323) (lf 7852466261) (lf 7785513020)) (node (lf 119307280507029) (lf 66524279136281) (lf 50583642456090) (lf 3293523)) (node (lf 2147663886) (lf 103916399599773) (lf 66528037642343) (lf 117660629778496))) (node (node (lf 11208302727) (lf 129204361715851) (lf 7315529805) (lf 134706483585203)) (node (lf 3422740499) (lf 133602945163411) (lf 1761367) (lf 3326211)) (node (lf 7969822190145161560200) (lf 136901614297257) (lf 6241869901) (lf 3252619)) (node (lf 434221) (lf 35737886392352) (lf 136905372803241) (lf 128657222615126))) (node (node (lf 13490266249) (lf 11611234445) (lf 7583965261) (lf 136905641320661)) (node (lf 86321931657363) (lf 12685090997) (lf 118211661586583) (lf 3211559)) (node (lf 120407060603019) (lf 33539064487963) (lf 6241787937) (lf 102265050841116)) (node (lf 100617059377319) (lf 1630279) (lf 130307900334251) (lf 133057014022256))) (node (node (lf 13624369291) (lf 96218677297294) (lf 133605092925651) (lf 136905641238745)) (node (lf 5838921751) (lf 101717107957927) (lf 5973286937) (lf 3178821)) (node (lf 121508719730843) (lf 102816283967642) (lf 57731273482279) (lf 117659958689846)) (node (lf 3825541159) (lf 7047094345) (lf 132507057873101) (lf 3825541159)))) (node (node (node (lf 1204363) (lf 58827831861259) (lf 129207314784459) (lf 140753663492304)) (node (lf 10805698697) (lf 63225878437907) (lf 7852433429) (lf 2097374)) (node (lf 119309428007063) (lf 66524816023593) (lf 121510733439179) (lf 3162467)) (node (lf 4362346525) (lf 864795044787683484) (lf 66527500754985) (lf 131954281152576))) (node (node (lf 13355835527) (lf 1053937981860438154) (lf 14027432139) (lf 134156727763122)) (node (lf 5570453523) (lf 1089973376486105234) (lf 48384350765126) (lf 3244303)) (node (lf 3959660571) (lf 136901614280857) (lf 761941) (lf 100065759117336)) (node (lf 1482925) (lf 106115490054304) (lf 1080992019110232232) (lf 126458467762266))) (node (node (lf 2885804043) (lf 15906218125) (lf 16174948553) (lf 134706416484532)) (node (lf 954862087250813074) (lf 16443220149) (lf 972895731106496662) (lf 3260715)) (node (lf 837755303000948874) (lf 32989308665898) (lf 5906235424) (lf 119857237147676)) (node (lf 127005875314855) (lf 1468220762355195910) (lf 129758144315562) (lf 127005875314855))) (node (node (lf 11610988683) (lf 96218677297294) (lf 133604958691475) (lf 141303956185273)) (node (lf 118207768879239) (lf 828762948696850582) (lf 119311441764505) (lf 3293509)) (node (lf 121508719730829) (lf 35738222026781) (lf 57181517430822) (lf 131953610063926)) (node (lf 7046897705) (lf 14027399367) (lf 131957302051020) (lf 7046897705)))) (node (node (node (lf 1543626759) (lf 102816082665643) (lf 119860459298954) (lf 64329148555315)) (node (lf 936836692953890952) (lf 102816619602099) (lf 14295916693) (lf 141303889133760)) (node (lf 119309428007061) (lf 94300641436780481642561560) (lf 120410684874907) (lf 3228009)) (node (lf 532513) (lf 1581121) (lf 13282196222757367775272) (lf 1785946))) (node (node (lf 7305658333200028598407) (lf 4094009387) (lf 14832771277) (lf 8121131123)) (node (lf 14161191059) (lf 4094107701) (lf 122610110882003) (lf 3326235)) (node (lf 6107127827) (lf 136901614182553) (lf 121510733389981) (lf 117657945423896)) (node (lf 56628003282983) (lf 140750441873568) (lf 59930565173323) (lf 136354072559706))) (node (node (lf 9597722763) (lf 26941189349391) (lf 63228026200147) (lf 66528305946681)) (node (lf 1677910023) (lf 31339772796967) (lf 5973401685) (lf 3162419)) (node (lf 981886983751221386) (lf 103916399648939) (lf 194621209362531) (lf 133051376877596)) (node (lf 127005338427527) (lf 127007083520135) (lf 7584194667) (lf 127005338427527))) (node (node (lf 13758603405) (lf 62125695688745) (lf 133605361344659) (lf 1153058410180968632)) (node (lf 819738705199775878) (lf 100617260679318) (lf 136903762026649) (lf 3244363)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 128108608413863) (lf 117660227125306)) (node (lf 15637749927) (lf 14564335817) (lf 62129722695761) (lf 15637749927)))) (node (node (node (lf 4764917767) (lf 129205167038635) (lf 5436448843) (lf 63779392602162)) (node (lf 114359947853960) (lf 133603213615283) (lf 16443482325) (lf 3227907)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 990912328639266970) (lf 3309933)) (node (lf 106113677893785) (lf 35737953509409) (lf 132506789404841) (lf 1982578))) (node (node (lf 11342520455) (lf 7315267629) (lf 14832738445) (lf 7852679221)) (node (lf 12013756563) (lf 12416622771) (lf 122610110881943) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 9150418326558640242840) (lf 121510263619740) (lf 131951596797976)) (node (lf 56628003266567) (lf 1679561) (lf 59380809351242) (lf 136354877866086))) (node (node (lf 10403045515) (lf 26391433527310) (lf 12470404365078758055954) (lf 66528238829624)) (node (lf 3691175955) (lf 30790016974886) (lf 66526426882073) (lf 3211577)) (node (lf 3394471143134332141580) (lf 103366643826858) (lf 16242229475) (lf 136351119769646)) (node (lf 1035923583082487942) (lf 5436416071) (lf 7584194637) (lf 1035923583082487942))) (node (node (lf 1171471) (lf 11216124826914795126824) (lf 1089990970954113170) (lf 7852630109)) (node (lf 3246879176145877778452) (lf 35737953558569) (lf 1117012018828214424) (lf 3342673)) (node (lf 2214780943) (lf 106115557187765) (lf 1044962122311188646) (lf 131953878499386)) (node (lf 1044936279962468488) (lf 14564270217) (lf 62129655578704) (lf 1044936279962468488))))) (node (node (node (node (lf 141838208024582) (lf 32438747488267) (lf 58829979607051) (lf 140753663525096)) (node (lf 11745222791) (lf 32439284424723) (lf 5973385237) (lf 7785381948)) (node (lf 101715631349911) (lf 35737953542169) (lf 50583642390554) (lf 3342675)) (node (lf 1745010702) (lf 106115557138589) (lf 62129454243913) (lf 119859653066816))) (node (node (lf 13355786375) (lf 129205167022219) (lf 5436448781) (lf 133605898215603)) (node (lf 5570224147) (lf 133603213598867) (lf 48934106587207) (lf 3350935)) (node (lf 1269787) (lf 136901614297241) (lf 761947) (lf 3187075)) (node (lf 160532187676712) (lf 141300197728441) (lf 132506789159081) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 15906218155) (lf 7583965257) (lf 136905641320629)) (node (lf 117108525670547) (lf 12416622741) (lf 122609976533143) (lf 3309863)) (node (lf 120409073885339) (lf 33539064422427) (lf 6174736464) (lf 105563585773596)) (node (lf 96218610196615) (lf 56630687899719) (lf 129207851638955) (lf 136355548954736))) (node (node (lf 13624500363) (lf 11745444006) (lf 118211795902611) (lf 136905641238713)) (node (lf 100615582834835) (lf 101717107957911) (lf 8120901657) (lf 3195205)) (node (lf 121508719763613) (lf 1548349) (lf 56631493189671) (lf 119858981978166)) (node (lf 7046766631) (lf 5436416009) (lf 132507057873069) (lf 7046766631)))) (node (node (node (lf 9799024774) (lf 10994520702001000833034) (lf 120410282221707) (lf 1153054011597586640)) (node (lf 14026924169) (lf 11289668611578937106450) (lf 14564368595) (lf 17249018097)) (node (lf 119307817394325) (lf 66524816023577) (lf 122610245066955) (lf 3309923)) (node (lf 270365) (lf 864795044787617948) (lf 66528037642313) (lf 133053792796736))) (node (node (lf 11208417415) (lf 1053944578930204810) (lf 14832738507) (lf 1099011914909499570)) (node (lf 10134659219) (lf 1482805) (lf 48384350765078) (lf 3244315)) (node (lf 6107144219) (lf 106115288604825) (lf 761933) (lf 102264782405656)) (node (lf 12081004712) (lf 140750441906360) (lf 1117020816129196200) (lf 128657491050586))) (node (node (lf 5033287691) (lf 1062952877763674252) (lf 131955422757064) (lf 136355885252788)) (node (lf 954862087519248530) (lf 16443154581) (lf 999917878962077846) (lf 3309867)) (node (lf 981870491076804746) (lf 32989308665882) (lf 1859683) (lf 126454307012636)) (node (lf 127004935774343) (lf 1468229558448218118) (lf 1062978719843958954) (lf 127004935774343))) (node (node (lf 95118293049483) (lf 35737416622125) (lf 133605361377491) (lf 141303956054201)) (node (lf 118209782161559) (lf 101167352135846) (lf 136903762043081) (lf 3342661)) (node (lf 6936696433977169445004) (lf 4362575931) (lf 56631426072614) (lf 136351656640566)) (node (lf 3837174995301750325256) (lf 14564270279) (lf 130307833036972) (lf 3837174995301750325256)))) (node (node (node (lf 2617368583) (lf 96218878664843) (lf 128656552321162) (lf 64329148424243)) (node (lf 114358739894408) (lf 100617462112403) (lf 14832836821) (lf 3162371)) (node (lf 119309428072601) (lf 106115288719541) (lf 999920078253867210) (lf 3309929)) (node (lf 4362346525) (lf 35738222010417) (lf 13282196226605859799080) (lf 1884262))) (node (node (lf 1188972293469052934) (lf 7315234859) (lf 15906513101) (lf 66528306159701)) (node (lf 10403111059) (lf 3825639445) (lf 119311441748167) (lf 3178789)) (node (lf 3959644171) (lf 7084382990303170461848) (lf 121510666338508) (lf 119856968712216)) (node (lf 56628540153895) (lf 630857) (lf 59930565173291) (lf 128658296356966))) (node (node (lf 10403029131) (lf 26941189316623) (lf 63228026216531) (lf 66527500640313)) (node (lf 3691192343) (lf 31339772796951) (lf 5973401673) (lf 3277107)) (node (lf 1286173) (lf 103916399648923) (lf 194621209395299) (lf 136349911810076)) (node (lf 127005875298439) (lf 127008023044231) (lf 62129722712109) (lf 127005875298439))) (node (node (lf 13758734477) (lf 62126769446959) (lf 981902380739747986) (lf 1153058410180837560)) (node (lf 963853893275631750) (lf 1515577) (lf 136903761928345) (lf 3260747)) (node (lf 8117414155484147122316) (lf 4362575925) (lf 127008828350631) (lf 119859250413626)) (node (lf 12416524425) (lf 15638077641) (lf 62129722695729) (lf 12416524425)))) (node (node (node (lf 4765048839) (lf 129204227498123) (lf 6241755211) (lf 63228495937586)) (node (lf 1204243) (lf 133602810945683) (lf 14832803989) (lf 3260675)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 999919527894007962) (lf 3285391)) (node (lf 12953329821) (lf 35738154893360) (lf 136904835915977) (lf 2031736))) (node (node (lf 13490004103) (lf 7315365933) (lf 15906480269) (lf 8121131093)) (node (lf 14161240211) (lf 12685058227) (lf 119311441649815) (lf 3309861)) (node (lf 102814874558611) (lf 9150449853405433495704) (lf 14967070935) (lf 133051108442136)) (node (lf 56628540137479) (lf 1745097) (lf 59380809351210) (lf 131957099724906))) (node (node (lf 11476787339) (lf 26391433494542) (lf 12470512451469814947858) (lf 66527433523256)) (node (lf 5838659603) (lf 30790016974870) (lf 8120901717) (lf 3277113)) (node (lf 121506840682651) (lf 103366643826842) (lf 16242262243) (lf 102266795671606)) (node (lf 1035927981128999046) (lf 5973286983) (lf 7584194605) (lf 1035927981128999046))) (node (node (lf 3154239499) (lf 1466419) (lf 5973385299) (lf 7852630077)) (node (lf 3246879176145877778440) (lf 35737953558553) (lf 1794139) (lf 3162451)) (node (lf 1812127759) (lf 106115557187757) (lf 127558852591782) (lf 133053390143546)) (node (lf 1400875) (lf 15638012041) (lf 62129655578672) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 58827831894059) (lf 1486237360156401674) (lf 132506990739664)) (node (lf 95667109314694) (lf 63225878470707) (lf 7852499029) (lf 7248511036)) (node (lf 101715094462601) (lf 66524816023605) (lf 122610379350227) (lf 3342681)) (node (lf 1318945) (lf 106115557073053) (lf 62129454243881) (lf 126456722931776))) (node (node (lf 10134610055) (lf 837765199746654346) (lf 7315628109) (lf 134156727894226)) (node (lf 3422773267) (lf 837769598330101906) (lf 48934106587159) (lf 3178761)) (node (lf 1946378259) (lf 106115288703129) (lf 6241869853) (lf 3219847)) (node (lf 1417385) (lf 141300197728417) (lf 136904835670185) (lf 133055269191766))) (node (node (lf 1138699) (lf 12684992653) (lf 1513271052884082760) (lf 134706483601589)) (node (lf 99516339658901) (lf 16443187381) (lf 999917878962176198) (lf 3162411)) (node (lf 120409073868947) (lf 32439015923739) (lf 6174736416) (lf 1277980)) (node (lf 127005338443943) (lf 56629748359175) (lf 129758144512202) (lf 136355683172466))) (node (node (lf 7453250302387237781643) (lf 11745443982) (lf 133605361361107) (lf 136905641107641)) (node (lf 118207768879251) (lf 101717107859607) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 103914386137229) (lf 35738222026805) (lf 57181517660230) (lf 126456051843126)) (node (lf 3825606697) (lf 7047159881) (lf 130307900154029) (lf 3825606697)))) (node (node (node (lf 1105927) (lf 10994736874783114616842) (lf 129206375243915) (lf 1990771)) (node (lf 14027071631) (lf 11289920813158069854226) (lf 14832804051) (lf 17249018049)) (node (lf 101715094446217) (lf 94298575369917379513745432) (lf 122610245066907) (lf 3342691)) (node (lf 4362346521) (lf 851282596235411612) (lf 66528037642281) (lf 136352327729216))) (node (node (lf 13355901063) (lf 1417261) (lf 15906480331) (lf 133605831098546)) (node (lf 10403094675) (lf 3825639475) (lf 48384350666774) (lf 3277083)) (node (lf 50031738724379) (lf 136902151184553) (lf 761885) (lf 105563317338136)) (node (lf 1368103) (lf 1153027620096901280) (lf 1117024664621220008) (lf 131956025983066))) (node (node (lf 2885902347) (lf 1433647) (lf 1728595) (lf 2039929)) (node (lf 1237015) (lf 9002857885867424759956) (lf 999917328870719638) (lf 3326251)) (node (lf 981886983818403986) (lf 32989308600346) (lf 63229100089443) (lf 128653330300956)) (node (lf 100617059360903) (lf 127008023060679) (lf 129207784521898) (lf 100617059360903))) (node (node (lf 112710479093899) (lf 62125695688749) (lf 120410953375891) (lf 136904835801273)) (node (lf 118209782145171) (lf 101167352135830) (lf 119311441666201) (lf 3211591)) (node (lf 8117288054694580748428) (lf 4094124085) (lf 128108608643271) (lf 105565599039546)) (node (lf 12416524455) (lf 15638012103) (lf 131957301805228) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 129204361732267) (lf 128657491845258) (lf 63779392733266)) (node (lf 114359947870348) (lf 133602945179827) (lf 16443449557) (lf 3187075)) (node (lf 119309428007049) (lf 101717107974297) (lf 999920078253867162) (lf 3342697)) (node (lf 4362346521) (lf 35738222010401) (lf 136905372803303) (lf 1917034))) (node (node (lf 1188989885655097350) (lf 4094042157) (lf 14027432077) (lf 66528306159669)) (node (lf 12013723795) (lf 7852204085) (lf 119311441748119) (lf 3195173)) (node (lf 6107127819) (lf 9150449853405433594024) (lf 121510666338460) (lf 126454038577176)) (node (lf 30239724199943) (lf 696397) (lf 59930564976683) (lf 131956831289446))) (node (node (lf 11476770955) (lf 25841409253391) (lf 63227757748243) (lf 66528238960728)) (node (lf 5838675991) (lf 31339772698647) (lf 8120901719) (lf 3309875)) (node (lf 51131384569883) (lf 103916399583387) (lf 133606435250403) (lf 1425454)) (node (lf 819750800968704134) (lf 117661167575174) (lf 7315742797) (lf 819750800968704134))) (node (node (lf 112711552966797) (lf 62126769446957) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 963870385950048390) (lf 35737953558581) (lf 1117012018962530504) (lf 3342667)) (node (lf 8117414157133615890572) (lf 4362575917) (lf 127558852821190) (lf 126456320278586)) (node (lf 15637881001) (lf 14027399305) (lf 62129722499121) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 102816082649227) (lf 7315497035) (lf 134706483716307)) (node (lf 1812111379) (lf 102816619585683) (lf 16443416725) (lf 3285391)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 1810525) (lf 3309941)) (node (lf 12953329817) (lf 35738154893344) (lf 136904835915945) (lf 119861129461846))) (node (node (lf 11342651529) (lf 7315234829) (lf 8707854109071898132620) (lf 8121131061)) (node (lf 14161436819) (lf 12148170901) (lf 122609976631495) (lf 3326245)) (node (lf 120407060603027) (lf 9150449853405299277976) (lf 14967062742) (lf 136349643374616)) (node (lf 10847144907794660253702) (lf 1745101) (lf 59380809154602) (lf 133056611369066))) (node (node (lf 13624270987) (lf 25841342136334) (lf 12470512453668838203410) (lf 141303956283609)) (node (lf 3691175943) (lf 30790016876566) (lf 5973385241) (lf 3309881)) (node (lf 103914386186389) (lf 103366643761306) (lf 1892455) (lf 105565330604086)) (node (lf 1035927981531652230) (lf 7047028807) (lf 7315497005) (lf 1035927981531652230))) (node (node (lf 3154239495) (lf 32439284441139) (lf 6241820755) (lf 7852499005)) (node (lf 84122774184073) (lf 66524816023607) (lf 51133398278171) (lf 3227987)) (node (lf 2147696662) (lf 106115557187741) (lf 127008761233574) (lf 136351925076026)) (node (lf 32438747504683) (lf 8560262142083443769480) (lf 62129655382064) (lf 32438747504683))))) (node (node (node (node (lf 1204359) (lf 58827026554891) (lf 1486246156249423882) (lf 140753663525072)) (node (lf 10805698701) (lf 63225610002451) (lf 6241820693) (lf 2105567)) (node (lf 119307280507017) (lf 35737953443865) (lf 122610379350219) (lf 3318163)) (node (lf 2214830105) (lf 864795044787683500) (lf 66527500755017) (lf 128655746220096))) (node (node (lf 11208351879) (lf 1053944579064430763) (lf 7315496973) (lf 134156727894194)) (node (lf 5570256915) (lf 1089971177462849682) (lf 48934106488855) (lf 3211529)) (node (lf 1946378251) (lf 136902151184565) (lf 6241869853) (lf 85772107743256)) (node (lf 1482921) (lf 141300197695649) (lf 1117024664621465800) (lf 136353804124246))) (node (node (lf 1812062219) (lf 15906349229) (lf 16174948557) (lf 136905641074869)) (node (lf 117108525703317) (lf 12685058197) (lf 999917878962176150) (lf 3244331)) (node (lf 120409073868939) (lf 270248416591036442) (lf 6174670880) (lf 117658213859356)) (node (lf 100616656707719) (lf 56630687883271) (lf 129758144512170) (lf 100616656707719))) (node (node (lf 10537246859) (lf 11745411214) (lf 120410819158163) (lf 141303956185305)) (node (lf 100615582834823) (lf 100617327796375) (lf 136903762043093) (lf 3260741)) (node (lf 121508719730837) (lf 35738222026797) (lf 57181517660198) (lf 128655075131446)) (node (lf 7046832169) (lf 3837319128084159971336) (lf 132507057627309) (lf 7046832169)))) (node (node (node (lf 1006706695) (lf 10994736881380184383498) (lf 129207314768011) (lf 64329148555347)) (node (lf 87970460827784) (lf 11289920815357093109778) (lf 16443416787) (lf 17248952513)) (node (lf 119307280490633) (lf 94300641405253634983526424) (lf 122610245001371) (lf 3178857)) (node (lf 270361) (lf 864795044384964764) (lf 13282160193960348811304) (lf 1753174))) (node (node (lf 13356032135) (lf 3288703019) (lf 13758980237) (lf 2007157)) (node (lf 12013707411) (lf 4094074931) (lf 47834259308566) (lf 3293467)) (node (lf 3959644179) (lf 136902151184537) (lf 121510733455517) (lf 1245208)) (node (lf 30239724216359) (lf 140750441906336) (lf 1925227) (lf 133055537627226))) (node (node (lf 5033385995) (lf 26941189349415) (lf 63227757764691) (lf 66528306077753)) (node (lf 1677910035) (lf 1499191) (lf 1777753) (lf 3211569)) (node (lf 981886983818403978) (lf 32438948806682) (lf 194620672491619) (lf 131951865233436)) (node (lf 127005875364007) (lf 118210990497927) (lf 1941613) (lf 127005875364007))) (node (node (lf 11611119757) (lf 35737416622121) (lf 133605092909203) (lf 1153058410180968664)) (node (lf 118209782145159) (lf 101167352037526) (lf 136903762043033) (lf 3342663)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 128108608643239) (lf 1523770)) (node (lf 11342766217) (lf 13490512009) (lf 1974385) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 102815948431499) (lf 1679437) (lf 63779392733234)) (node (lf 114359947870344) (lf 102816485367955) (lf 14564368533) (lf 3195139)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 999920078253801626) (lf 3244397)) (node (lf 10805813401) (lf 35738221944865) (lf 132506789404873) (lf 1966192))) (node (node (lf 10268778631) (lf 3288702989) (lf 15906611405) (lf 7852679253)) (node (lf 14161207443) (lf 7852236853) (lf 122610110881991) (lf 3227941)) (node (lf 6107389979) (lf 9150449853405433594008) (lf 121510666272924) (lf 128653061865496)) (node (lf 56628540203047) (lf 178126521466952) (lf 58830516477995) (lf 133056342933606))) (node (node (lf 13624254603) (lf 26391433527334) (lf 63228026183699) (lf 66528238960696)) (node (lf 47832447000599) (lf 30239992635415) (lf 5973401625) (lf 3326259)) (node (lf 3394471143134332141588) (lf 102816351084699) (lf 15705358563) (lf 119858445107246)) (node (lf 1035927981531660455) (lf 126457260597382) (lf 7315742765) (lf 1035927981531660455))) (node (node (lf 918828892453707914) (lf 62126769446953) (lf 1089990970819895442) (lf 1153058409375531192)) (node (lf 1253401) (lf 66524279136309) (lf 977398781112287384) (lf 3260753)) (node (lf 2214813711) (lf 4362575901) (lf 127558852821158) (lf 128655343566906)) (node (lf 15637749897) (lf 15638143177) (lf 62129454063665) (lf 15637749897)))) (node (node (node (lf 10134560903) (lf 129205167055019) (lf 6241787981) (lf 134706483716275)) (node (lf 1812127763) (lf 133603213631667) (lf 9003002018649834406036) (lf 3293443)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 6241869909) (lf 3342709)) (node (lf 105563922071704) (lf 35738154827808) (lf 136905372803273) (lf 126458199326806))) (node (node (lf 13490135177) (lf 12684992683) (lf 1712209) (lf 13724918087124272185396)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 122609976631447) (lf 3162407)) (node (lf 102814874558603) (lf 1531963) (lf 6241853473) (lf 100066027552796)) (node (lf 10847144912192706764806) (lf 14228750536) (lf 58830449360938) (lf 136355146301546))) (node (node (lf 11476885643) (lf 96218744414351) (lf 120410953392339) (lf 141303956283577)) (node (lf 5838659591) (lf 30239925518358) (lf 8120901705) (lf 3350935)) (node (lf 121506572230805) (lf 846779546229620890) (lf 57731273482311) (lf 1490998)) (node (lf 1384489) (lf 5973352521) (lf 13429734148749316948012) (lf 1384489))) (node (node (lf 1215997189164187654) (lf 63225610018867) (lf 7852433491) (lf 7785513052)) (node (lf 101715094462613) (lf 66524279136297) (lf 50583642456138) (lf 3277139)) (node (lf 2147696654) (lf 103916399665309) (lf 1908841) (lf 1572928)) (node (lf 58827026571307) (lf 1663051) (lf 62129386946608) (lf 58827026571307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd23e3c3f1077d 0x138c39c47c989c6 0x4dc0be47cb8f86 0x1f263e487b88f9b) (w 0x13e23e7c12306b5 0x15542ba47d187e2 0x1f5627683be8fa7 0x19523ebc1910a91)) (q (w 0x4dc3ba47d98b02 0xbcc17647db8f52 0x1f7e0f885ac8fbb 0xefa3f0c4290f8d) (w 0xa8417647e3887a 0x87c13447e581c6 0x1fa60db82568fcf 0x48c3f5c1fb06b9))) (q (q (w 0x1fbe14f82ec8fdb 0x1fc607381cd05dd 0xbb23f9c2730741 0x3a426547f5819a) (w 0x1fe609b817e8fef 0x81412c47fb8322 0x152432985fe8ffb 0x7442bd47ff8742)) (q (w 0x200e151800a9003 0x1acc368c7230da1 0xb62146c1a3051a 0x1254312480585fa) (w 0x201e3438461098e 0x192a404c36b0735 0xdb4340480b858a 0x16342fd480d8c7a)))) (q (q (q (w 0x84021480f84e2 0xfa41f884ca9023 0x20562c0865a9027 0x172240bc3e907ad) (w 0xd8c3e7481980ba 0x206e06981808f9f 0xae4152481d831e 0x20861b5839c903f)) (q (w 0x19da411c1cf0aed 0xc940d5482589de 0x20a61a282de904f 0x20ae09e81410015) (w 0x4fc005482d8ee6 0x20b6416882f8276 0x1af41db86a30dd5 0x209e19588269063))) (q (q (w 0x98a3eac4e90fa9 0x11ac2624833839e 0x53c004814c906b 0x53e13d834a829b) (w 0xbc241bc21304c9 0x13543b54839839e 0x13bc339483b8ec2 0x20fe0f881aa907b)) (q (w 0x68c36c87250d69 0xa3c34e86d28db3 0x1b841db469d8d72 0x68c35186bc9083) (w 0xedc15986eb0d47 0x2c02c82688567 0xd741ac80b905c2 0xdec1d546bd8422))))) (q (q (q (q (w 0x19dc321883e9087 0x17c1ac483f8ce6 0x11b4263484586b6 0x212610f8262908f) (w 0x171a425c21f0b91 0x1554316484d8aaa 0x7142cc857a909f 0x126c0b380ca90a3)) (q (w 0xddc1cf42c7858e 0x215610e826890a7 0xc3a42bc5810ad1 0xaf4065430f8db2) (w 0x216e298816c90b3 0x131a42ec8170c11 0x217e274846388c6 0x181c30183f30b55))) (q (q (w 0x1dd4094874a90c3 0xde4148835890c7 0x38c14e82ec90cb 0xfc41fb860890cf) (w 0x21ae2cb83fc90d3 0x21b611f82470b91 0xd32437c4330bd9 0x21ce1b88871840a)) (q (w 0xcde19d81a7066d 0xcee0d281a90671 0x21d602a805b011d 0x180c43bc4330bd5) (w 0x21ee0fa88798c12 0x21f60d281a90669 0x21fe3b181b70f51 0xd6a440c2c10719)))) (q (q (q (w 0x1a4a441c2b90582 0xc35988858e46 0x7fc10388878346 0x222e27186589113) (w 0x1a02446c20504b9 0x125c065488f86c6 0x1efc17e87869123 0x1a5434980029127)) (q (w 0x1a5631886188d27 0x225617d82fd0e79 0x1d663be82050eb1 0x222a44bc3630fd5) (w 0x6dc2b5488b8602 0x226e1b5877e9133 0x227602f80610b99 0x227e02d805d0b99))) (q (q (w 0x9a2450c2fd0741 0x11b428d48a383f6 0x51428a48a5828a 0x22a611f8264914f) (w 0xb62455c2850695 0x1c8c37d48ad836e 0x7e2457c6e10df7 0x1a12458c3ef07da)) (q (w 0xc043c648b38ba2 0x22de235851a916b 0x1d0a45cc5d10bf9 0xbc26648bb86e2) (w 0x124c1df48bd8056 0x12541fc83be917f 0x230e13d82f09183 0xefa462c1a50679)))))) (q (q (q (q (q (w 0xb1432448c7891a 0x1962464c66f0cee 0xae419948cb89b2 0x19cc0fa85a8919b) (w 0x7b40ec48cf8cde 0xbc4469c2ed11a3 0xec416083ae91ab 0xc44286e091af)) (q (w 0xa0c44346e1876e 0xb24325488584fa 0x1ac1c2816a91b3 0x237614f82f091b7) (w 0x159c179857f0ce1 0xa7c1b048df85ba 0x238e1bd835c91c3 0xefa418c8310345))) (q (q (w 0xfac1ea40418082 0x14d41de853691cb 0x14de23584c68a6b 0x18923fbc7d50fed) (w 0x119428a88e78932 0x19bc0fa867291d3 0x1a7634e81a291d7 0x23b621884390125)) (q (w 0x23be07680ef0015 0x1224213823d1061 0x1a0c34283050612 0x8f61ce815702b2) (w 0x1452213c12302f9 0x18b2244c51b0856 0x15cc2ac48f1853e 0x23d614982ec91e7)))) (q (q (q (w 0x13fa47bc6310cb1 0x114c28048f98a46 0xddc095823c91f7 0xfa42bd423d8312) (w 0x155431248fd87e6 0x144c030841291ff 0xddc1ce49018a2a 0x241621b85ea9207)) (q (w 0x10a483c5d10b71 0x7cc484c02307de 0x24362ca86089217 0x140a487c1990759) (w 0x84c0d54911826e 0x244e0e881c50016 0x245615f82c906b1 0x10a48bc12902f9))) (q (q (w 0x246604c8095003a 0x1bd248dc5230a05 0xc20386a10dbe 0x247e14f8626923b) (w 0x17e2490c2b50739 0x192a491c5830886 0x2496312862d057e 0x5f2493c5e30355)) (q (w 0x88c470492981c2 0x7242cc85769257 0x24be2918544925b 0x1512498c4fb0a79) (w 0x14b42a249338a3a 0x89249bc18b126b 0xf5c26449398486 0x24f6291867e9277))))) (q (q (q (q (w 0x24fe0e3831f05dd 0xeda4a0c37d121d 0x38425646eb8dd6 0x25160c8892e9287) (w 0x1a224a3c68d0d11 0x2411249498d16 0xf5c262494b854a 0x253e1b8834a929b)) (q (w 0x131a4a8c19d0761 0x15124a9c4c5005a 0x254c4a64955832a 0xbc01682ee929b) (w 0x256601581d892af 0x25624adc2eb05da 0x256617582ed034e 0xbaa4aec5810ac9))) (q (q (w 0x2dc176495f8632 0x15dc0f6867692c3 0x7242bb49638b3a 0x189a4b3c59d12cb) (w 0x2624b4c643052a 0x1b941db496b830a 0x15dc01783d48dcb 0x15f24b7c57512db)) (q (w 0x19ba3efc5750fbe 0xd3a4b8c5950d16 0x12e441f4973826e 0x25d601b8090907f) (w 0x1a0a4bbc1f10b51 0x1ba41db49798c5e 0x25ee20485128dd3 0x164a4bec4470c0d)))) (q (q (q (w 0x78e2b2856b03c6 0x2532457c8af076d 0x124c289497f89ce 0x260e0a3851a9303) (w 0x10424c2c0e105b5 0x261e2e385c500c6 0x151a4c4c4951299 0xdf41ad498b8a46)) (q (w 0xd4411f8224931b 0x264617d83a0931f 0x264e176802b05d5 0x19ca4cac0610821) (w 0x7bc4084997863a 0x216605788589023 0x236245bc53b116d 0x39442f49998932))) (q (q (w 0x24fe073893e90bf 0xa34fc69f0005 0x1a5c00146a18d42 0x1a6634c80028d2f) (w 0x68a001c69b0005 0x1ad40d1469b8d66 0x1ad635b81a28d67 0x68a35bc6b90345)) (q (w 0x1b8c1db41a38d76 0xede37383b68d73 0x1afa35dc7230e11 0x1c8c36246bf8e46) (w 0x1a5e39286968d8b 0x1ae2359c7250d65 0x1c8437e46b98e4a 0x1b9e39087108dc7))))))) (q (q (q (q (q (q (w 0x1ad234cc7210d31 0x1c8437246b58e42 0x1b2638d86c88dcb 0x1bda379c71b0de5) (w 0x1c6c00146f78e36 0x1ade38d86b68007 0x1aba1dbc71b076d 0x1c1c38046af8e0e)) (q (w 0x1a7e383869e8dfb 0x1ac2374c7070dd1 0x1b7c36646b18dbe 0x1b5e36f86d68d9b) (w 0x17e2350c6df0d41 0x4b44a746df8cf2 0x1c1e171881e8e03 0x17ec34083930cad))) (q (q (w 0x1c4601081d88e13 0x181a38dc3690739 0xf7c4184721886e 0x161c2c488308e47) (w 0x253e02f82288e4b 0x266e00380b711a9 0xd841ad823f0451 0x267e00480bb133b)) (q (w 0x1f3e34187cf0a01 0x239a4d0c69f0da9 0x123c31648e7891a 0x36c35049a38c4e) (w 0x1a8a4d2c18101be 0x19044b849a786ea 0x26ae1c283ae9353 0x18a24d6c0bd08e5)))) (q (q (q (w 0x16c11449af8c96 0x26ce22686289363 0x1f724dac2011061 0x113428a49b784f6) (w 0x26ee25581231373 0x19fa4dec3d30999 0x16c627f86150b62 0x1a0c38086130a01)) (q (w 0x26fe1bb86828e03 0x270e31889c18a4e 0x17344e2c2430bd9 0x272606b84aa938f) (w 0x1fd24e5c0270015 0x18bc30a49cd84f6 0x177c3748718939f 0x1744340423b8476))) (q (q (w 0x176c2ec88308e33 0x274e1bd83ae93a3 0x275635086ef0795 0x19ca4ebc44d098d) (w 0x4b438049d98c5e 0x149c28047018a4e 0x2f44cd49db8256 0x277613d835a9337)) (q (w 0xf0426649df8246 0x278e01484cc93c3 0xe72457c8af08b5 0x18c433f49e5832a) (w 0x17fc0f2865693cf 0x12f43ef45ff8b1a 0x27ae2e8867e93d3 0x132c26280b708ed))))) (q (q (q (q (w 0x177e38b85de93db 0x1c5e1e685970ae9 0x1c5a4f7c3cd0ae9 0x111c1df49f18aaa) (w 0x181c1f9860293e7 0x27de347860893eb 0x17124fcc5551249 0x3ac26549fb8aaa)) (q (w 0x27fe0e482ee93fb 0x12a425680a308b9 0x178420485c49403 0x28161c181aa9407) (w 0x1a3c503c19b0761 0x282e21780909413 0x16e24dec0ef1379 0x1c5220dc4250836))) (q (q (w 0x18c44f54a0d8d46 0x28460a088b6941f 0x284e0a3840f0a2d 0x47250ac03d03f1) (w 0x18bc3134a1790b2 0x15f41f685769433 0x192c40589589437 0x27ec215898692b3)) (q (w 0xf4c2654a1d8aaa 0x288615d82a6943f 0xd72511c36106ba 0x289e1118a25827e) (w 0xe7a514c0c1017d 0x19443414a2b86d6 0x8f6293823c945b 0xd724cfc0bd133d)))) (q (q (q (w 0x17e2517c37b0432 0x165c30445d98bb2 0x28ce06689d69463 0x145451ac44d0c31) (w 0x28e613d8a34946f 0x2ec51dc4130a2d 0x28f648084750012 0x286251fc29f05d5)) (q (w 0x14bc1df4a198a96 0x10dc4e24a418a62 0x151a4e2c5c50b9a 0x29164868a43887e) (w 0x291e35a86c70419 0x1862522c68b1489 0x1a341d54a498512 0xbc0ea4a4b863a))) (q (q (w 0xaa2526c5770aea 0x293e17882ef0572 0x19ca486c68b1219 0x15141798a51899e) (w 0x36c2574a53873a 0x167c1df4a5588aa 0x13ac27383be94af 0x27be2cd89ee94b3)) (q (w 0x25ba52dc0ef143d 0xefa52ec57507d6 0xec252fc4f309e2 0x10c43e34a61865e) (w 0x167c46447c78926 0x19da531c68b0776 0x1452532c68d065e 0x2e41534a67827a)))))) (q (q (q (q (q (w 0x82a534c35906ba 0x1852535c69b0d8a 0xa741784a6d8a9a 0x19bc2bf856894df) (w 0x123c2b884c894e3 0x3ac33b867305de 0xc5c3394a738646 0x29de22684c894eb)) (q (w 0x29e61bf829106b5 0x19da53dc2c90c91 0x29fe2ce8a7d8642 0x1922540c03d023d) (w 0x1822541c5a9034e 0x12dc2ba4a85887e 0x29d63218a74950f 0x2a2614f821906b1))) (q (q (w 0x5f2545c4710c59 0x10c41df4a8d81a6 0x2a461918672951f 0xd6a549c51d0d09) (w 0xa643144a95853e 0x1bc0474a978c86 0x18944d686269533 0x2a6e14f895a935b)) (q (w 0x1c0254ec00501e1 0x17841df470186e2 0x9e435986ce953f 0x1ace26b89c884f3) (w 0x1b3e31782f30ce9 0x27260bf81271349 0xafc550c2c906b5 0x2a9652085169547)))) (q (q (q (w 0x2a9e31c827f0c2d 0x1bb2554c6310d05 0x9dc3514aab8d72 0x6cc2b34aad84ea) (w 0x3840c041b38b12 0x2abe156828c8b13 0x18fa558c31d0759 0x22fa559c6e90e3a)) (q (w 0x12045594ab58856 0x19fc2208ab7856e 0x51c4954ab98d0a 0x11bc07684c69577) (w 0x2afe3208624957b 0x2adc33f4ac188c2 0x51428d4ab78d0a 0xef427a4ac388e2))) (q (q (w 0x173c30244f58772 0x2b1e15d82a4958b 0x2b263038247075d 0xd82565c62f0c51) (w 0xa6c3144acd8546 0x231e21588c6959f 0x299a568c6d30515 0x122c23b4a6788e2)) (q (w 0x1674198867695a7 0x196c2fb83a095ab 0x114c25545f78a92 0x2b6622984a895af) (w 0x1baa56dc80306b5 0x3c236bc28b0dae 0xcb433b4add8056 0x2b8624c8a7a95bf))))) (q (q (q (q (w 0x2742571c4950c91 0x1402572c63d0c76 0x27643414ae7825a 0x2ba62aa87de93b3) (w 0x2bae32581a90bd9 0x2bb601580b70015 0x87c13381d10aad 0x2bc610e835c95df)) (q (w 0x8dc21184830565 0x55e0ac815703ca 0xd820acc30b0ed5 0x15542e64237843e) (w 0x108e271876a8567 0x120e2c5858d13a1 0xe72579c4e30a89 0x4cc3504af58616))) (q (q (w 0xdcc1ce4af7825e 0xad43414af9860a 0x2bf61b9839d15f7 0x2bfe135826f0d35) (w 0x2c0609881350d3d 0xc0e1b283030739 0x2c0e135826f0345 0x2c161ae82bb06c1)) (q (w 0x2c1e24a848b0c49 0x192584c08304cd 0x87c1ae40658442 0x2c362aa8b069617) (w 0x15da587c60d11e5 0xa641ac4b11838a 0x171c21684109627 0xec258bc5cd162b)))) (q (q (q (w 0xc941d64b198656 0x2c76151835a9637 0x281258fc3830759 0x2b40ba4b21870a) (w 0xfec48c40ad82e2 0x76a591c09903ee 0x15544e34b2583e2 0xfdc1df49c793f6)) (q (w 0x2c9e2aa8b0d14ba 0x2ca614c86430c4d 0x6aa595c1c504c5 0xd62596c37b06f2) (w 0x21ca597c35d0172 0xcac0d5412d825a 0x2cce095817e9663 0x2a0e4648a83119d))) (q (q (w 0xa9a59ac62f0ce9 0x2bb42654b37857e 0x6b416e4b39898a 0x90c1324b3b8afa) (w 0x6944304b3d8bd6 0xefc2498514967f 0x2d0e15d838e9683 0x2a5a2cad30995)) (q (w 0x12345474b47816a 0xa92547c51b0a2e 0x2d263168625057e 0xf5a5a5c5d70d01) (w 0x13342638b4d87d6 0x18b25a8c46d169f 0xafc3164b5388d6 0x221a5aac46b0c4a)))))))) (q (q (q (q (q (q (q (w 0xa943164b578462 0x288a5acc46b16aa 0x12245a04b5b843a 0x2d760e782ee9683) (w 0x15d42be81f103a9 0xd841bc82a696bf 0x10dc2f64b6186ba 0x173449c85c496c7)) (q (w 0x2d961e683be9273 0x69c0f682a905d9 0x221a5b3ca4f03b2 0x1a6a5b4c1b90362) (w 0x2aac1e44b6b8d8a 0x2db614282d89557 0x132a5b7c2731321 0x2d325b8c3f707da))) (q (q (w 0x2d3626684c70052 0x15f25b9c2470bd9 0x195a5bac0270052 0xf345a04b778c62) (w 0x132a5a0c4cd098e 0x133c2654b79879a 0x2df627c84c696f7 0x145a5bfc02d0af9)) (q (w 0x2e064c18475091a 0x18a25c1c48d08e9 0xdb41a44b85816e 0xbd44434b8784fa) (w 0x2a7e4348a9e9713 0x762461c1ad1185 0x92c0d54b8b8ae2 0x2e3e15d82a8971b)))) (q (q (q (w 0x1a225c8c54d0c2d 0x10b42e64b938a16 0x12c44d64b958b8e 0x18942048b978d12) (w 0x9cc12c4b99960e 0x24c03c87970efe 0xefc2e2843b0eaa 0xfdc2d481f7160e)) (q (w 0x2e760c889349737 0x1e425cfc77f0e8a 0x6dc12e4ba1925e 0xeac5cc8b9a9747) (w 0x19b40fd821f06a2 0x69c1528b07077e 0x189405e83f70b52 0x2e541df4b998c4e))) (q (q (w 0x12aa5cdcb0707ee 0x2e645cd4ba581c2 0x2e6e29185009733 0x172a5d3c0710131) (w 0xcc40d585e50432 0xae41dc840909ee 0x172e05e881f077e 0x1d7c3c786b30e5d)) (q (w 0x113423585cb09e6 0x18945cc8671160e 0x63c39945cb8c4e 0x2e6619681aa8d67) (w 0x2c1c31285cb172d 0x144728b5e8b97 0x4a43a24b97844a 0x4a43a74ba98ede))))) (q (q (q (q (w 0x24d43a24bab8ef2 0x8c08b8185175b 0x2c0e8857d005a 0xaf40b98b970442) (w 0x13dc0d582bb0532 0x17941dc866d0b3a 0x271c2e68a5d0876 0x142c286850513f6)) (q (w 0x2f434484b1135a 0x2c1c26786270c4a 0x1714219844a8a0b 0x189425889ad0a16) (w 0x172c34483f1160e 0x21a41df45058a0a 0x252425889ad1406 0x14163128b070a0a))) (q (q (w 0xd722e5c5e30b8d 0x91c2e6866d932a 0x2e541df84650b8e 0x23ac15c81ab0432) (w 0x189c05e8673103e 0x26b24cac6250a0a 0x19b24d6c6251726 0x26541dd89ad08d6)) (q (w 0x2e542e685c7048e 0xae40d5881f0432 0x2f428288eb0ce6 0x24a282c6270c4a) (w 0x9cc3bf466d80b2 0x26b603c8092932b 0x2e542e38b7306b9 0x2e4e1b5834896e7)))) (q (q (q (w 0x82c5cbc69f0d95 0x98c02c89ca975f 0x6741d749cb84ca 0xd7459789ca9763) (w 0x6aa5d9c211165f 0x39c1784bb58422 0x268c4054bb7839a 0x8fc1ad4bb98c4e)) (q (w 0xb8419a4bbb86c2 0x146a5dec1ed0572 0x286c1ea4bbf817a 0x2f0e2aa857c9783) (w 0xd625e2c5550aed 0x7b41314bc78582 0x2f2e1e0857c9793 0xd725e6c48d08e5))) (q (q (w 0x2f1a5e7c2111152 0x138c3934bc78572 0x138c3994bd18ea6 0x2dc42d54bd38f62) (w 0x2f5e15c82f097ab 0x104a5ecc46f169d 0xbc25edc51b0912 0xc9c5cc4bdd839a)) (q (w 0xef423b8b7c9733 0x14b43a44b7d8772 0x18c43cc4bdf8a46 0x2f8e2a6876497c3) (w 0x23c04b843500ed 0x2f9602e88b6886b 0x45a5f3c3790759 0x2041324be9807a)))))) (q (q (q (q (q (w 0x99a5f6c21d17d7 0x87c58b4bef83da 0x26ce31789b297e3 0xde45f9cbc90355) (w 0xcb41d84bf586f6 0x2ec3144bf78d1a 0x254c0784bf9963a 0x7441334bfb898e)) (q (w 0x70c5844bfd96ea 0x3006040800a97ff 0x20c1304c038106 0x112a603c1c3180b) (w 0x180621983f30c02 0x3026012802b04cd 0xbbc1758c0b968e 0x303e10a85ca981b))) (q (q (w 0x19c433983f712ed 0xeec4bb86769823 0x304e6088649092a 0x794158841f0e45) (w 0x1a0433f85f9046a 0x50428b47238bf6 0x18c2e24c15881e 0x17c1ad4c178b8e)) (q (w 0xafc16489151833 0x307612182629837 0x307e133805b0455 0x30860f681a51792) (w 0x308e13985810bf5 0x462612c61f0ab1 0x180a613c19d007e 0x1840a44c298b2a)))) (q (q (q (w 0x30b625c82ee9857 0x1452617c449077d 0x17442fc4c318286 0x30d61fb85ac9867) (w 0x21d261bc2050b75 0xfac3e94c39830a 0x16742bb4c3b87ee 0x2d0629d8b40987b)) (q (w 0xbba61fc1f70125 0x7bc0494c418cd2 0x17842cb83be9887 0x311e26a8654988b) (w 0xe261c481a90715 0x26421c5c31d1085 0x15342b54991832a 0x312e1f985ac9893))) (q (q (w 0x1cf2626c31d0ced 0x1cc2627c4d509ae 0xc641d84c5189c6 0x315605e82a898a7) (w 0x1e9a62bc2bf0c42 0x1e3a628cc4f18a2 0x316e3978c5989ae 0x253262ec2bf05d5)) (q (w 0x98a62fc4c507da 0x2d41544c6180b6 0x99a631c2ef05d6 0x125454f4c6198c2) (w 0x2a7e33b88790ce2 0x21e2632c1f104cd 0x61c5464c678b42 0xd7410e8b4698d3))))) (q (q (q (q (w 0x14545ef4c6b86b6 0x1a341d64c6d8a3a 0x1da637c32f06fa 0x191c1df4c7180ae) (w 0x31d6062812098e7 0x31de375807b0d41 0x31e624b80c509f1 0x31d652f832918e9)) (q (w 0x313241ac53b1069 0x6646374c4d8d1a 0x31ee34789d298df 0x298263ec68f0d11) (w 0x1a3c1d54a618d1a 0x2f760778bdc98ff 0x29ca633c1a518cd 0x1a344cb4a7389ce))) (q (q (w 0x2fe61518bf8932f 0x319a5adc00916b5 0x65457a4c678d16 0x1a64354807e95eb) (w 0x268c325862680ff 0x278e01289e28d53 0x522640c1cd149d 0x1452641c005000e)) (q (w 0x15544b64c858a3a 0x15342b3496d8fa6 0x3184121822a990f 0xc4c1d54c8984c6) (w 0xc6418981aa9917 0x323e1dc85ea991b 0x324603c81ad04cd 0x762649c4290821)))) (q (q (q (w 0x132a64ac2a9000e 0x7044304c9787ae 0x941774c99839e 0x16ae64785aa9937) (w 0x16ea647c1cf1821 0x323c1774c9d8ba2 0x15dc50d85ac993f 0x328e041800a9943)) (q (w 0x188c2ac4ca58542 0x17140318224994f 0x28342c84ca98b8e 0x19c415f82ec8b23) (w 0x171c5ca85ec941b 0x1edc2c087c49957 0x1ecc2c087be995b 0x2f065e0857c995f))) (q (q (w 0x32c62ad86230a35 0x1822659c6310f49 0x2cc0a54cb5811a 0x32e610a8262996f) (w 0x21e265dc3fb0085 0x1a3c1c54cbd83e2 0x19c424a8a7a997f 0x33062d08a4b189a)) (q (w 0xd6a661c0b306b5 0x6a4432894f929e 0x3ac1764cc586f2 0x33262e08602998f) (w 0x155a665c29f1771 0x28fc666c6a90392 0x14ec3444ccf853e 0x334e01680f299a3))))))) (q (q (q (q (q (q (w 0x192266ac2910355 0x18c43e04cd7891e 0x336e318876a99b3 0x2efe0a28bbf06b5) (w 0x189266ec21f165d 0x11ac4a94cdf88d6 0x49c09286a099c3 0x49e06886a0824b)) (q (w 0x3352671c40f1305 0x33961b0835d0702 0xd62673c19b075d 0xac1764ce9853e) (w 0xbb2675c29f147e 0x33b601581c719aa 0x2c22677caad0dd5 0xfac45f4cf1839a))) (q (q (w 0x13e245fc4c7099a 0x133424983eb87d6 0xd8c1ac4cf3898e 0x33de1e9857a99eb) (w 0x9c64d4cf98aae 0xfcc1f886769937 0x33ee040826887e3 0x33f614f82910c91)) (q (w 0xd641b080591151 0x16ae2d5887899ff 0x3212680c0ed05d9 0x72466a4c85889a) (w 0x2f02681c2ed05de 0x26cc3414d058392 0x5144e549b38a02 0x342657186769a0f)))) (q (q (q (w 0xcb42ce8d0b8ce2 0x343e10f8b2a9a1b 0xeba688c28505b5 0x178c1238b3d011a) (w 0x7544fb86030866 0xb9401581ab0666 0x25c42bd82c503da 0x1a2c25c84c30cee)) (q (w 0x2f1c5f94b3d8b2a 0x344e19081aa97e7 0x2a8448f4d15862e 0x345e29d83d49543) (w 0x346602f8063116d 0xbba68dc99f0c51 0x6aa68ec31f0382 0x14ec3c84d1f8632))) (q (q (w 0x1e4c0db875e9a43 0x349614982ea9a47 0x1fe4693c1290e91 0x16545264d2982fe) (w 0x349e09b8d269a57 0x1cc607080d30e61 0x34b63ad82050ecd 0x1d02579caf30e75)) (q (w 0x3543b84d2f8256 0x3543b04d318e56 0x1cd2398c7310e52 0x2db23b0c1b701a6) (w 0x22fc28a4d33836e 0x34d629d846b0912 0x34de1f683f71069 0x239c41a856d18bd))))) (q (q (q (q (w 0x22dc69b83bf156a 0x11ac29d85150912 0x34de07082dc98bf 0x96c12b804916ad) (w 0x34ee17983a89a73 0xd8269ecb47098d 0x51c11185cd194e 0x23c2653c6871306)) (q (w 0x2b0c23883610b86 0x247a69fc687028a 0x202a6a0cccb0cbe 0x9cc1cf4d43892a) (w 0x351e17d89e49a8b 0x8326a4cced05dd 0x352e1a4834b009a 0x35361508b8505d9))) (q (q (w 0x17b25c2cb471709 0xad40d14d4f8876 0xc741754d5183c2 0x30a63458c289aa7) (w 0x3946aac0e90015 0x1a342ce8ade9aaf 0x306c661800a95bf 0x1c42994d598592)) (q (w 0x2e326adc16f02d6 0x30da028c05b00a2 0xb841314b8d8ba2 0x85c6744d5d86b2) (w 0xcc40d54d5f86f6 0xa7c3144d618652 0x359605a84c69ac7 0x14da6b3c687017a)))) (q (q (q (w 0x6a44624d698d0e 0x35ae1248094918b 0x2526b6c1ad1941 0x70c1334d6f887e) (w 0x35ce11c86809ae3 0x1a126bac5290dd1 0xdcc4d345dd8bba 0x176622085d8934f)) (q (w 0x318413380831005 0x35e6556871e9aef 0xe726bdc2a31515 0x1241074d7d8322) (w 0x36060c88a2a9aff 0x360e29585290dd5 0x14a415a8d790c7d 0x361620785cc9af3))) (q (q (w 0x35fe12b8d7f04b5 0x1aa457682231229 0xa7c47887ef147e 0x35d23f7cccb123e) (w 0x39c1774d758a56 0x137c2c74d8783a6 0x18346314d898cae 0x363638585509b17)) (q (w 0x110c61983e50a91 0x110c0f485909b1f 0x16645884d918bf6 0x4ec14b835a9623) (w 0x362638a8d889b27 0x32826cac0170379 0x1a8a6cbc57718ca 0x19fa6ccc2ff05ee)))))) (q (q (q (q (q (w 0x87467f4d9b9aea 0xbac0148b4699ff 0x7d46328c6116ba 0x208c0e7857d1942) (w 0x367609d800a9047 0x1aa26cfc06702d5 0x113430a4da1922a 0x369623888a69b47)) (q (w 0x369e6308ca304cd 0x227c6d4c22104c9 0x15f45ba83d49b57 0x19c0324dad9436) (w 0x3032032c40f0102 0x20441b4c0d98c2 0x36c61b183a89b5f 0x27426d9c6a11b05))) (q (q (w 0x25ba6dac4db09be 0x20340d14db78b5a 0x329e2078ca69b73 0x99a6ddc8450015) (w 0x15126decc9b039a 0x2cba516c39d145a 0x4cc3494dbf874a 0x370e2ca86709b83)) (q (w 0x30f26e2c43f0a91 0x1ad42ef4c3d838a 0x1ad609487468bbf 0x17226e3c7250acd) (w 0xefa6e4c5e10812 0xb4c0be4dcb807e 0x6b416f4dcd8696 0x37461c281aa9b9f)))) (q (q (q (w 0xec46e9c3851661 0x1e41334dd5875e 0xe0c192890e9baf 0x9826eacdd51bb3) (w 0xbcc16d4ddb835a 0x190c19386729bbb 0x378606e86929bbf 0x378e1b881290695)) (q (w 0x379615d82b918fd 0x2c926f3c44119dd 0x1afc34d4b25804e 0x37ae06282cc9bd3) (w 0x19da51bc123146d 0x18bc51a4ded94be 0x37be1398a2a946b 0x159c2b583dd0b25))) (q (q (w 0x21a421b83be8b27 0x6bc16c48698c0e 0xa0c1a74df185fe 0x5ec16f4df3825e) (w 0x221a6fbc25d1beb 0xdbc6fb81b5035e 0x37cc1a783490266 0x28643404df3970e)) (q (w 0x66c1d44a19986e 0x37060978dc09bf3 0x3646f04dfb8d36 0x37f619383ac9bc3) (w 0xd226ffc5230d05 0x1aec2a74e01840a 0x18d430b4e038d36 0x18d638581a30a9e))))) (q (q (q (q (w 0x381603e807b0d3d 0xea2703c0bd0549 0x124c4344e09833a 0x148c09b89b290d3) (w 0x38362aa8bc09c17 0x382a707cd751605 0x295a705c137029e 0x295e30386090bce)) (q (w 0x295c617c447185d 0xd240528aae94af 0x25e45294aaf869a 0x294e179839c92f3) (w 0xa046a54e1186d6 0x302a366c6cd155a 0x73c5ae82eb18c2 0x352e2a68c9c9817))) (q (q (w 0x384e60882bf1825 0x2a70ac54d0c35 0x7d44b24e1781c6 0x38660d6856892cb) (w 0x386e2cb84490c11 0x164a70ec54d0b7d 0x38863518e1f8e2a 0x388e15d82c105d5)) (q (w 0x318a712ce051605 0x3141c34e278382 0x2a7e54f86029c53 0x1cfa715c6310ea1) (w 0x26841474e2d85fa 0x268629187b0851f 0x6aa717c27b05bd 0x962718c37f0702)))) (q (q (q (w 0x289244bc39f112e 0x324469b4a25843a 0x24d439f4e338b12 0x38de26a82fd1c6b) (w 0x38dc26a8e331c69 0xd8411f838e9c67 0x38cc3cd4e3586b6 0x24d2719c185032e)) (q (w 0x1e3471bc74309aa 0x13545ce873e9c73 0x1a6435581389c77 0x1ec052892f1c7b) (w 0xb6c0c0817d036a 0xbf407089351a6e 0x1e6c19f84d51c76 0x61471c8e330eaa))) (q (q (w 0x2fb40054e33832e 0x38fe3f888671c77 0xd72720c4d51759 0xc3a721c2470486) (w 0x35f4137826b15fa 0x1d5416780f710a6 0x1d4c1bb852d1c7e 0x38e40c281971c82)) (q (w 0xc3e0cb81851c66 0x39043c689030ea5 0x6140cb830f05e6 0x4e43588702861f) (w 0x25e2358c0a708ba 0x99c3aa49798d0e 0x1e40d682531c67 0xa3e052828e9c73))))))))) (q (q (q (q (q (q (q (q (w 0x1bac2a384210cfd 0x269c26984d11b06 0x391602a81729c7f 0x5f22f2c5e50b91) (w 0xbd45814e47819a 0x392e1bb87449c93 0x2a7a726c37712f1 0x14b44bc4e4f8b42)) (q (w 0xe7a729c3771ca3 0x39267028d7d1c92 0x1d5472ac21d0015 0x19cc26785449caf) (w 0x393672687449cb3 0x1d1272dc21f1809 0x6147268e5d8a5a 0x2c0a187c30f032e))) (q (q (w 0x9ec4c24afd95fa 0x397e1238c289c9b 0x1792730c291071d 0xc3c3bf45e58432) (w 0x398e0668426861f 0x21e2732cbdf0d05 0x306c0d54e678b2a 0x39a634388429837)) (q (w 0x276a735c1f105dd 0x6741874e6d88a6 0x39be2ce857a861f 0xd6a738ce390b11) (w 0x1e6a739c16302b6 0x126467e4e759c82 0x124c1fb84f69cef 0x99273cc6730ce2)))) (q (q (q (w 0xe7c3bf4e7b8422 0x39fe26b85489cfb 0x56644a81590e51 0x22d644a88b50e59) (w 0x38f2740c2190b95 0x7041334e83814e 0x3a1e25285009d0b 0x96a744c8eb0355)) (q (w 0x37844204e8b836e 0x2ccc23d841900f6 0x15141ef85010a06 0x4ac292817d0a8e) (w 0x106403e8c769d1b 0x140c599845708f6 0x151c2a283df0a02 0x286a63bc12b0a4a))) (q (q (w 0x31dc3a64e8f8396 0x38e40c04e918f7a 0x39c41d04e939142 0xc7c18a81aa9ce3) (w 0x1514743817c9d2b 0x3a5674a82ec9d0f 0x15140be84fd0955 0x253e4a7835889fb)) (q (w 0x3a5e34385a10c05 0xbf4749ce9305b9 0x1d7c74cc79b01c2 0x3a762d186089d37) (w 0x352619180e71a91 0x34843af8e8d0e89 0x1d540cb81851d3f 0x14ec3c74ea18a7a))))) (q (q (q (q (w 0x3a861878ea11d47 0x1d3a752c49d10b1 0xddc5164ea786ee 0x3aae17e8d7c9d53) (w 0x1d1c3c081851ca5 0x1322756c30f032e 0x764539857108ee 0x7c4752811d006e)) (q (w 0x209414f867305de 0x14ec66384ef01d6 0xc8c43381971d5a 0x28b2539cea10d0e) (w 0x1d1c3d383770a5a 0xc3c0c28781032e 0x3aa43a24ea194e6 0x14ec5ef879b1d53))) (q (q (w 0x3abe18489a69d5b 0x3a52758c3771551 0x6147564e9599aa 0x1dfc0cb8ea114e6) (w 0x3a1e09b8e8694e7 0x1d12750ce530e81 0x3946750836b1ca2 0x1fd613d87f5122d)) (q (w 0x2802750c1c918c5 0x9443fc4ead87b2 0x4dc1b58a2b069a 0xe7c1b487449d67) (w 0x9445d4834c9d6b 0x3ae6094817e9d6f 0xdac75b8ba902fd 0x6143b781971d6a)))) (q (q (q (w 0x29ce3bf8a730eaa 0x1d8a75ac5950ced 0x8ea75bc79d01c2 0x8ee33f86830842) (w 0x5f412b83630fd9 0x2e923f6c191073e 0x9446fb4e839d06 0x5f43f68e3d014a)) (q (w 0x1ec03e833f0322 0x3a0e741817c9d77 0xf2c31f8a550d3d 0xdd4377871f0346) (w 0x378416e4a55934e 0xdcc1298ebd95fe 0x6442918a2d1142 0x6447494ebf80f6))) (q (q (w 0x151c20c85029d27 0x295471f4ec18a42 0x134471c81b7073e 0x6447418ebb09a6) (w 0x1ec03e80e1067e 0x193427d82f905ea 0x39c475d4a5582a6 0x13ec52a80e10322)) (q (w 0x3840c8818102a6 0x6447294a558f1e 0x1d7c52a8e3f8e8a 0x1e3c74d87550a7a) (w 0xf40474a558322 0x39c610b835c9ca7 0x5c2741ccd512b5 0x1c0a54e9b80de)))))) (q (q (q (q (q (w 0x31dc3d24ebb800a 0x3a9a761c79d0e8e 0x3522753c39d0fe6 0x352601b8c9b1532) (w 0xe040d5805b1ca5 0x29e414f835b06c2 0x85c0d54ec580ce 0x262763ca7919ca)) (q (w 0x3b2e2a48ec9887e 0x3b363438673099e 0x2b8c324849d0241 0x3b14763803d1d9a) (w 0x29e46a4800b00ce 0x6aa324c8670286 0xdc49f8c9b1532 0xf47654d4994f2))) (q (q (w 0x352400580671d8e 0x219c324879b09aa 0x5c2324c1430f1e 0x135411f82411266) (w 0xc7c3cd8ce50356 0x29e43c786490646 0x51400546498286 0x38fa762c1471a93)) (q (w 0x64452a853d0c92 0x1e3c3248e7514e6 0x14f4539819114aa 0xd74120816a8c93) (w 0xe047384a558702 0x39c626a88f69c7f 0x6aa73ac9a71b05 0x1c0a84ecd857e)))) (q (q (q (w 0x31cc3394ecf800a 0x1a1c63a8a5f007e 0x3b4609b875a98eb 0x1f403d812f1711) (w 0x5f46be826b04de 0x384515836b0302 0x6443aa876f0ebe 0x2625c4c6490f1e)) (q (w 0x168433b4ed3806e 0x5c4714816c9dab 0x3b5e2d281aa9c53 0xefc063849902dd) (w 0xe1c33b86731dae 0x1a1c1918c7514be 0x10fc26785489daf 0x39c01b8ed3023e))) (q (q (w 0xc8c0a0813d0016 0x37bc3cb4ed380de 0x64476dc7551db3 0x31c0b64edd8ede) (w 0x295c76e4edf8a5e 0x6440378ed31dbe 0x24fc0054ed38d0e 0x3b5c0d58141027a)) (q (w 0x45a63ac32318ea 0x24fc01b81ab018a 0x50409e800b01ce 0x31d429880711c52) (w 0x1924539853d1da6 0x39425c4cb890646 0x2e265c486490322 0x1ec463ac5231d0d))))) (q (q (q (q (w 0x1d663ac87be9c53 0x1a041ec86311401 0x2c0c2e786fd1aea 0x10fc29483050c0e) (w 0x1a1c2a48a2d1afa 0x1e5c1b584d50322 0x1e6c6c0827309f6 0x1e3c5c4853d0ede)) (q (w 0x5fa324c7550c92 0x6441b98b031602 0x174402784069403 0x11ec22288f90a02) (w 0x1c1433f84e50842 0x269c31786f50df2 0xe8417982f90ce6 0x1a1c497898b07be))) (q (q (w 0x13bc250819101ee 0x192469085230ebe 0x11125c4c191073e 0x262c1ef84e5076a) (w 0x269c38286f9125e 0x9bc0c8852312f2 0x1d5407b8b8904e6 0x13963248d210942)) (q (w 0x1c16005813f1d8d 0x19cc0f880211d4a 0x47c08d8867104a 0x3ac19182ef05da) (w 0x13bc539868709ca 0x48c44b44e58c92 0x1e6a44bc19102fe 0xbf475f44e589ca)))) (q (q (q (w 0x35f474980dd1402 0x25e617e81911142 0x5ec500c0a31735 0xbbc0d687ed1a72) (w 0xe8417983050612 0x1f40758d210322 0x1fb60c8839f112e 0x137c5808ec10889)) (q (w 0x24bc4c58b030df2 0x9cc0c88373134e 0xc7c54046f984de 0x1a7c500817c912f) (w 0x35f41828b031602 0x972500cd210322 0x5fc00b81230fd6 0xd8c37c807d0302))) (q (q (w 0x1ec50046f98322 0xe0465e47eb80fa 0x83c1ae8ce50b5e 0x974091813503f6) (w 0x31dc3a287eb02fe 0xa7c0d686c50f32 0xc1466382ef15fe 0x1e5c37c8d7d05e6)) (q (w 0x3ac3f6827304d6 0x1a1c69089790ebe 0x28b237cc33f0322 0x1d523f5c1910a46) (w 0x139632484e50df2 0x7c40108b8b0991 0x19cc177811f18ae 0x1be61918825198e))))))) (q (q (q (q (q (q (w 0x6443e680d91c91 0x1dbc3af836b0ff6 0x19242728d210eaa 0x1a1c27786f88fdb) (w 0xa5466346f981d6 0x1be43cd4979862a 0x13943248a730fda 0x13941b5876e8df3)) (q (w 0x13943f58d2089cb 0x2aca272c6490df2 0x9cc450464987c2 0x1fae18f89fe8df3) (w 0x1fb642289930015 0x92a4ffc5551a09 0x280603782190bc6 0x15da539ccfd0ce5))) (q (q (w 0x2e260fa8a8183da 0x2420c9c19310a5 0xcc476a48538872 0x190c3394b8b8d0e) (w 0x17844be4cbd8652 0x135432d497d8d0e 0x392614c835a9b03 0x39463ca85d10f2d)) (q (w 0x1d14743c37f0355 0x38b671687529d27 0x3afe3af82fd0f35 0x1baa727c6871c9d) (w 0x1c4228fc5210a3e 0x91c43c471183de 0x148c3d54ec78c06 0xe1c122816c9da7)))) (q (q (q (w 0x3b5e43a82249dab 0x3b762e3823f1951 0x189431380bd103d 0x189470386269dc3) (w 0x3b8e343883c9c0f 0x972772c2470b8d 0x1b6418845b78b6e 0xffc28e85188db3)) (q (w 0x9ec6cc82da9dcf 0x3ba622685189b33 0x1b82775c3b915d1 0x62c3a14eed889e) (w 0x25ce10289729ddf 0x2a778c2f311ed 0x13943bf4ef38542 0x25ce142897289cb))) (q (q (w 0x321a77ac18b0e81 0x34cc3d94ef7836e 0x1dba699c7770ece 0x3be63af81b716da) (w 0x3be43ba89730ec9 0x3a8a4b9c7991a66 0xb743b98d3381c2 0x3a8e3af81b716da)) (q (w 0x344277cc0e10f1d 0x1dd43b287a91a66 0x25ce4b987991d46 0x159c699c54d0f29) (w 0x209477dc57f1d47 0x6dc34384fb0a7a 0x14ec77c82de9dfb 0x3be63bb87ab050a))))) (q (q (q (q (w 0x18bc30b82850edd 0x15342b3857f0ce2 0x1a1c0db8efd1df2 0x1d2a77ec7990ebe) (w 0x38041b18371121e 0x1d943d987b7050a 0x243a77fc6870eea 0x1c046ff874d06c6)) (q (w 0x1efc3188ef90d0e 0x37d41a747018eee 0x1dbc102828504ba 0x1e643af81b70e02) (w 0x253a380ceff1dfa 0x2b8c53d81a9057e 0x1a1c532867109e2 0x1d7c0db8ea294f7))) (q (q (w 0x29ec2bf87990f26 0x1a1c4a04a7b8eaa 0x37d60c5874495c7 0x3be629e8e9f9d3e) (w 0x24da77ecae309f6 0x1e3c3cd874509aa 0x29ec5718efd1a42 0x1c063aa84e50e02)) (q (w 0xdf449bc199075d 0x39c43cd4a7b8d0e 0x25cc53d8e9f0f1e 0x1d5438082f3065e) (w 0x37ca380c79909ca 0x1dbc4b9c205050a 0x2b8e3af87550f2a 0x1d52738c687075d)))) (q (q (q (w 0x13945718a7b1df2 0x34340d54e9f89f6 0x13541bc837b0f36 0x62c18785451ce2) (w 0x34843a2878f0a5a 0x3a7c2728a7b0d0e 0xc3e3cc870115c6 0x3a32380c4d50cb1)) (q (w 0x2b8e3af87450316 0x394746c46f0991 0x3be63438b189d3f 0x189a77ec1d51941) (w 0x4b43d84eff8592 0x4b63be87bf0ea6 0x3c0625f84b10235 0x3c0e27286870761))) (q (q (w 0x345c096c6570259 0x207c317800716be 0xbcc3aa8bb91dc2 0x1324072881e9a2f) (w 0x349c3b74f058c52 0x3c1422685011e0f 0x18bc2a18791099e 0x14f45ef82f3025a)) (q (w 0x3c160948872825b 0x3604784c77d0ea6 0x4b429d878f0f2a 0x10fc2bf8d170ada) (w 0x2184303860313ea 0x6ac1d78385048e 0x3c0c179832b064a 0x1d54272868714c2)))))) (q (q (q (q (q (w 0x2ccc3c8412d861e 0x13940ce812c93eb 0x345e070875e825b 0x37526c0ca6109c9) (w 0x3c362728f0b8d0e 0x8141a68b8d1755 0x152c3aa87950ede 0x155c5a44bab9dc2)) (q (w 0xf54042857b0012 0x25404c801d03aa 0xeec1de85ad0896 0x9145d5880b091e) (w 0xec446b8363071a 0x3c3477c8687075e 0x4b46c0830f09ca 0x1de410287ba825b))) (q (q (w 0x3c2c5718790861f 0x1d54272812d0a76 0x2c6a096c4e5033a 0x2cc2571c68706f2) (w 0x1a1c1d783b106f6 0x67409684e515c6 0x285c663412d89ca 0x1a1c4a84a1781d6)) (q (w 0x4b4598c31b1637 0x62c48b412d89ca 0x34a44fa87409757 0x13940ce8f0293eb) (w 0xebc1928dd29b03 0x14b45544dd38d0e 0x2ea445587989e07 0x21842aa876f0ebe)))) (q (q (q (w 0x22042f1823f0b96 0xd8c195832f1ba6 0x36040ce8687075e 0x112a440c4e5025a) (w 0x2540478429007e 0x142c1dd89ae9ba7 0x15ec208844b0ab2 0xa9404c8c4b0852)) (q (w 0x1c013801d0052 0x3b746e9805d010a 0x6ac123824510da 0x4b4343819d075e) (w 0xcbc44083250656 0x116a00ec4e51b02 0x1a1c5d8412d8df6 0x7600e84e5165a))) (q (q (w 0x7422dc19d1df1 0x2ea40be401d89ca 0xbb44c98e169103 0x1394598801c9763) (w 0x13966f18744803b 0x2a35ac6b50ee1 0x21140a54b31881e 0x1fd46f14d8186b6)) (q (w 0x3b763a787791ba7 0x374e3b98dd30e91 0x3be60c8818f0e59 0x2a1e3438a8712c5) (w 0x13f626b80d509f9 0x1c9a785c6870755 0x334a786c18f0316 0x138c3cd4cd3816a))))) (q (q (q (q (w 0x1a1c6734f0f8e5e 0x1ec409b877c9e23 0x3c56271877c9e27 0x3c5e159824313f5) (w 0x13ec78ccbdf0a89 0x3c5678a872a9e37 0x3c76126801d1e1d 0x3c6e18e8f111e36)) (q (w 0x2f4a78fcd210f1d 0x2eb2790cc510a76 0x7478d8f211e22 0xeba78dc31d049a) (w 0x1a1c78d8f23830a 0x3c9662d8bac9e37 0xeaa793c24d003a 0x24ba78dc6871e36))) (q (q (w 0x32a42094f299e1e 0x2405985ed0a32 0x3cc73c83bd0916 0x166c25c84f70a7a) (w 0x265c338856f1b86 0x388c176895b1326 0x1a1c0d482bb0592 0x7429d8f248827)) (q (w 0x3c6c1c28dd3049a 0x1f405086a09327 0x378c5d586eb00f6 0x1dbc3a284dd0ff2) (w 0x181c76e84410e5e 0x15142a3843f07be 0x148c126801d0d0e 0x6ac1c282471326)))) (q (q (q (w 0x3c6c126801d0826 0x747908bac8827 0x3c742a24993849a 0xe0c4c9c9930a46) (w 0xe144c949979e36 0x104c4cb89938356 0x104e78d8b2d1e36 0x104c189831d1325)) (q (w 0x2c8478644139e36 0x3c6c126801d0826 0x264e0cd8bf68827 0xc644cbc687140d) (w 0x384c1774dd38826 0x14ec6e98f269c47 0x4ac3a24edd8f22 0x7c417780cd02fa))) (q (q (w 0xc642a284cf189a 0x104c76e8dd30a46 0x3c3c6e98bac9dbb 0x374e76e824d003a) (w 0x2f7c76ecf0f0a89 0x3c764cb8f0c9e37 0x7420983191ba6 0xb846504413849a)) (q (w 0x3c9672886849ba7 0x3c9e3d38cb30d05 0x3ca209c4130efd 0x256c17582ed03a6) (w 0x1f40978db29e57 0x6040be844300f6 0x1a3c1d84f2d8f2e 0x3cc63478ce69e5f)))))))) (q (q (q (q (q (q (q (w 0x26ec0be4f33870a 0x1a3455849bb81aa 0x3cd634783ae9563 0x17c633f85f10ca9) (w 0x3cde3b787cd0f21 0x3ce61d58a090719 0x63c2a2851d1375 0x15543f749bb89ae)) (q (w 0x3cee1bd8a888fdf 0x2e8279ec02511b9 0x26ea79fc4d7031e 0x3cfe79f83910826) (w 0xbbc1758cd30af9 0x2712669c1c90aaa 0x3d0628b851b0c46 0x3d0e0d38ea10ab1))) (q (q (w 0x27e440382e716a5 0x3d1623585551942 0xbbc266802f169d 0x3d262138f409e8f) (w 0x3bc7a4840f168d 0x3d144ad8f47019a 0x3d2e213851a9e93 0x2440cd84930a71)) (q (w 0x125448088c10fa2 0x20d4205805d00ae 0x3342b9800b1e96 0x3404175862d0c52) (w 0x104c23589bd05da 0x147476e48c18722 0x3d2c20589011e9b 0xa8423589bd0016)))) (q (q (q (w 0x3d4658389249e9f 0xbbc6b484cd0ae6 0x104c4608f4f019a 0x2306346846b0722) (w 0x262640583bb1311 0x125c7a7c06f02e9 0x320c1e784f91482 0x35a469a84cd169e)) (q (w 0x262431481ab05c6 0x12644804c8388d6 0x1a226b4c80b077a 0x3d227a9c3910826) (w 0x1847a54f4988d6 0x3340778b4711d2 0x256c7a38f55924a 0x11ac7a488c10aae))) (q (q (w 0x31f47a9878f0d1a 0x3dc1c88413049a 0x31f27a4cf3f031e 0x320a7abc3910826) (w 0x1a241d383a31e8a 0x13e2641c31d0626 0x2c1e680611302 0x26f469a84cd098e)) (q (w 0x18a42ab82a105c6 0x11ac6418d690c4a 0x3d2418e8f570f1e 0x3cfc07b83910826) (w 0x69c3478f389303 0x1e3a6b4c319034a 0x2cc47a54f399e7e 0x3d1c06680ef01da))))) (q (q (q (q (w 0x2d1c68c8caa9e8b 0x26f42aa895f05de 0x11ac18c81a50392 0x3d1623583191e8a) (w 0x155c7a38f550c59 0x3d147a9868d1182 0xc646b48f3908d6 0x3dc1c884131302)) (q (w 0xe341d54981831e 0x3c626b4c1a5034e 0xe141d54f398336 0x3d2e0cd81749e93) (w 0x1e447aac1370a01 0x3d6e5ef8f598ede 0x10c41dc819b1231 0x2baa7aecf4b0a66))) (q (q (w 0xbb431384c11dd6 0x3cda575c55508c2 0x3d7e1768eeb819a 0x74c005806b1eb9) (w 0x6ac0648ca1070a 0x11bc7af82950c46 0x3c6c79f878f08c2 0x26047a9868f0d1a)) (q (w 0x2c8a7aec0f7031e 0x13042bd806f1896 0xee42994f6185e2 0x132c03584f91e96) (w 0x74c17285730016 0xe442098bb91ec2 0x11bc23083130192 0x3d2c3118dd29e97)))) (q (q (q (w 0xc4c1d383a30356 0x1e3c07b8f1b1eba 0x1a3c0c78f3f1302 0x32827a5cf530d1a) (w 0x27e42aa880705ce 0x3d761c28df8900f 0x3d8617785730999 0x6ac3468f5d1e35)) (q (w 0x25a7b1cf5f052a 0x2af4005805180a2 0x125402185e90896 0x155440583bb077a) (w 0x3d964de8bb90c52 0xef42f4844b00a1 0x131c1e6890909f2 0xb8c0058807099a))) (q (q (w 0xe9c1d18f650542 0x3d2c4de8f630626 0x3cfc4c0878f01ee 0x1a3c1c88413031e) (w 0x6aa028cf530d1a 0x3dc78d88079eba 0x256c14a868d031e 0x1447a98981049a)) (q (w 0x10c46b5824a9e97 0x54402f80590a66 0x3240378d5b02ea 0x11bc2308f1b0356) (w 0x3cfc4c0878f01ee 0xe9c189868d031e 0x35ae7a98f4b0746 0x13e41de844b012d)))))) (q (q (q (q (q (w 0x13342638909079e 0x18a41718b4f169a 0x3d2c1d38d6b1312 0x3d4c347868d00a2) (w 0x104c79f878f01ee 0x264c6b440518722 0x3bac17749898d1a 0x35a25a6c3190392)) (q (w 0xc644c44a07940e 0x35a643788189313 0x26440987d1192d 0x2c78d819b00ce) (w 0xa840f781c708c2 0x3bac17682ef1e8e 0x2d3418c83910826 0x1e3c02887d19312))) (q (q (w 0x260479f818f01ee 0x26060c787cc80a3 0x262678a8bab17a1 0x3d740cd8a050759) (w 0x2d362188532940b 0x132a6b5c19b1355 0xfe6021890b07f2 0x3b4c70085230ee5)) (q (w 0x69c666895e9217 0x14c02c808e92bf 0x24ac0f783a5199b 0x1fbc005895b108a) (w 0x1a243c7868d1a02 0x3cec6468a3f19d6 0x11bc0054f3b853e 0x23742b981d3099a)))) (q (q (q (w 0x155c0d58d5f11de 0x1a243c7868d0d52 0x3d2e14f8f3b198a 0x3d2c18c8947199d) (w 0x14414f8f3b198a 0x3cfc1c88413049a 0x3cee439874480a3 0x1efa7a5c4270911)) (q (w 0x378c3a94f099e12 0x23dc3e04f638efa 0x1396272876e9ecb 0x38aa7b3c8f70f31) (w 0x1f643a54f698a5a 0x3cb43b74f6b9c56 0x138c796c5450a92 0x3db6066818f0f36))) (q (q (w 0x110422184dd0dd5 0x1d646a587c29edf 0x1d663e287b90f7e 0x3d4c346868f1ed9) (w 0x1e5c2218db29edb 0x3dce2a285491ee3 0x3dd652781d30015 0xfe61d383f9012d)) (q (w 0x3d740488d4f1951 0x133463689090336 0xbb405e80b91ec2 0x15142a4843f07f2) (w 0x1c04280070d1e 0x3447b980451eea 0x3dc1268f2d019e 0x3db43cd84e3031e))))) (q (q (q (q (w 0x3d4c347878f0d1a 0xe442098f3f00a2 0x24240cd80969eef 0x2f405c84cd18da) (w 0x152421f83f905da 0x1340bf43f98a8a 0x2141fc490984ba 0x3447b980451eea)) (q (w 0x63c07b8f2d019e 0x104c79f878f1eda 0x32840e9824d0722 0x1a340288f770ab6) (w 0x3dc7878f530d1e 0x24221fccf530d1a 0x3bc43bd490980f6 0x5fc0d6813305de))) (q (q (w 0x3447b8807b1212 0x3cb42a48545019e 0x1a34028818f0f36 0x24267a9868f1eda) (w 0x266c527802f16cd 0x242426784c70996 0x9343c78f6d07f2 0x14479f83910826)) (q (w 0x266e0d38ea087f3 0x281a750c6310d01 0x21bc0494ef18632 0x32a4112805b00aa) (w 0x3bc434787591956 0x318c0f781f1189a 0x266c48484cf09c6 0x69c0d283191e86)))) (q (q (q (w 0xfe6028824d07f2 0x242618e8cbf1d05 0x3972626c2f31ecd 0xa446624cbf9ad6) (w 0x1a341c58cd49d07 0xe4420989468717 0x3cb64218cd49de3 0x2a7a1cf670f35)) (q (w 0xa4443283791832 0x6ac2138a2e90cb 0x3b40778865019a 0x6ac1bd8dba9833) (w 0x156c7418ca105ce 0x3b4077824d1832 0x3a0e51781aa9833 0x17344798b451ec1))) (q (q (w 0x88c741814700c2 0xbbc0e9800b0522 0x17a2479c2ed053a 0x238c125814716fa) (w 0x6ac1bd821700d2 0xa740e9800b11e6 0x104c17682ef0522 0x3d943e145e98722)) (q (w 0x2df61798f4291e7 0x3bc43c78c190bd2 0x3cfc02883f91eae 0x354a2f4c0f7031e) (w 0x3cb44ad438b8716 0x30663cd8c4d049a 0x85c5a3438b8716 0x6ac1bd842706ba))))))) (q (q (q (q (q (q (w 0x256a6a9c0cd0522 0x1a343cd8d53189a 0x1e3c07781d90716 0x1441fc8f3f031e) (w 0x256a1c5c24d0bd2 0x14460c831d1c46 0x9347ab85e907f2 0x3d7472e438b8716)) (q (w 0xa440d58c198a8a 0x2df4126818f12b6 0x1441fc838b0d1a 0xc6466040518bd2) (w 0xdf46fc438b8d1e 0x14418c8bad0bd3 0x3c3a028c18f07f2 0x14602880f71de2))) (q (q (w 0x1e421fcc2230b99 0x13325bec76f026e 0x5ba1f5c4c707d6 0x374c5dc4c4d8336) (w 0x6942cc88789983 0x68a6e9c68f1aa7 0x17c42a14df984da 0xe2e1c589088be3)) (q (w 0x242654485571995 0x2392711c9350e99 0x3c32472c02d0976 0x1cba741c1ab0706) (w 0x2bac0794f2d80a2 0x894176862d0012 0x6ac6558ca9052a 0x2bae2aa8ca103a6)))) (q (q (q (w 0x1aa4393827b1bc5 0x155457581a91eba 0x2bae347872b049a 0x299c14a88c11e55) (w 0x148c7ae87330356 0x3c142a287270a3a 0x104c1268aeb0e6e 0x3d4c778872b0722)) (q (w 0x3d143e84aeb80a2 0x1f461c8841319a6 0xea4669c3631c01 0x1c9c3e887370336) (w 0x724175827b1bc6 0x1cac7a9868f15d6 0x3a0c1d447d180a2 0x2bae7868f5d030a))) (q (q (w 0x89402a86011645 0x155465585771952 0x380439b4f2b8392 0xea413d83631e56) (w 0x3d7457581c905d6 0x1cac3e881851e1a 0x3d4c3478051049a 0x3cae59083a88fa3)) (q (w 0x25e46db4f3f8332 0x15542f681ab0772 0x1de46f1874e9b6f 0x19c49981749e87) (w 0x67400580c50706 0x3344404f458356 0x6ac14a8f6185da 0x1f446c387e51e8a))))) (q (q (q (q (w 0x36c06f8f729e8b 0x3d127b3c0451102 0x24d43a04c199832 0x36dc12383a89e8b) (w 0x1a3c2aa800b182e 0x35b260bcd870fca 0x81464e82570a96 0x380413d8a189adb)) (q (w 0x28662e883a906c6 0x3cfc3a687410e9e 0x30640c2818b182e 0x3bc47a987d10d1e) (w 0x6640338eca9833 0x3b2e1c683a89b6f 0x69c01e8db7033a 0x242c2a14db7834a))) (q (q (w 0x17402c8d051962 0x9ec04c808f087e 0x242c033838c9217 0x61401e83a906c6) (w 0xbac07589ff1b6e 0x69c0d281c905de 0x1f946c3800b1832 0x1f461c884130fa2)) (q (w 0x1c9a485c2bb1ec1 0x1cac39b8f05140a 0xa042e88634940b 0x1b7418681a1101a) (w 0x19542c5858d1aea 0x1cf431888f70be2 0x68639587390e76 0x23d260cc68d0f35)))) (q (q (q (w 0x3cfc0d048f581c6 0xb3c1c880510aba 0x266c7a9868f0d1a 0x34165d68cb18fa2) (w 0x1a3c3468e090341 0x1442ae87d11ea6 0x2526dbc2cf0722 0x2f7c21f840f010a)) (q (w 0x21b412285450a92 0x674126890b071a 0x18d61408634871b 0x162c2ed84831aea) (w 0x14a432a85ff0d02 0x1d047158aa90a82 0x62c3a787530ea2 0x361c6db8363071a))) (q (q (w 0x1f44347868d0342 0xb3c1c880510aba 0xe3665885af1ea6 0x38ac2e8888f0751) (w 0x62c3a787530e9a 0xe34658819d1a0a 0x3d4c347868d0342 0x1441c882cf0fa2)) (q (w 0x3ac17741a18aba 0x361c60b81c913fe 0x3caa1c6c6890d1a 0x6641c684839336) (w 0x29821c6c3910826 0x1fd47b145ff833a 0x21623e8c77d0ea6 0x331c263811b0922)))))) (q (q (q (q (q (w 0x62c3e847f581d6 0x1fd43c784d50ea6 0x3cb41c68ef1033a 0x68426783910826) (w 0x2b7c2ff8a04871b 0x68426780510d1a 0x281c50247d1871a 0x230414a8f5e90b3)) (q (w 0x3d7462881ab15d6 0x1cdc3958f0517a2 0xe340d087d110b2 0x9ec669485980a2) (w 0x66c42c895f0752 0x1cac39b8f0517a2 0x1440d0838d0fa2 0x223e4bc81aa90b3))) (q (q (w 0x1e3c460c4d50f35 0x133c79f889701d6 0x3c143b8490b833a 0x3c2426a87a10e8e) (w 0x67448589ff8fea 0x133c1c8841310b2 0x21663e8838d0342 0x9c41368d751b71)) (q (w 0x137c3188d6d0cfe 0x1cdc39e873b0ba2 0xea2485c72b0e72 0x6742414a058706) (w 0x266c485819d13fe 0x3d5c1c687d110b2 0xe4420981a1099e 0x66453041a180a2)))) (q (q (q (w 0x120e6098c62871b 0x66c0d583831561 0x9ec6f187271eba 0x1a343958a0712b6) (w 0x684028824d0bfe 0xbc05e8b668fa3 0x331c26584c705de 0x3ac7a3485981d6)) (q (w 0xbbc01781d89217 0x13543c780eb0996 0x133c4ad827b1ec6 0x256c14a81aa93ff) (w 0xedc2ed8922940f 0x18f418686db0d6e 0x17643ec865b0c76 0x284400546b78b02))) (q (q (w 0x31446708abd1662 0x382c35b8733099e 0x281c0ef83a906c6 0xe441678f5d0336) (w 0x31f439c873d0e6a 0x378c4e68baa95d7 0x173c65449cd8e4e 0x1f6432b84db0e46)) (q (w 0x156439d85810c62 0x28247ae8aeb0e72 0x1cac39e8735139a 0x1441c88413049a) (w 0x23a575c7d10342 0x21d403380991ad2 0x281c49f803d0016 0x31f47ae819d0fca))))) (q (q (q (q (w 0x2eae12683910826 0x15147b3814918d9 0x188c485878f1bea 0xea411f82470b8e) (w 0x1f9463e895b140e 0x104c0d0819d1756 0x526575824d0722 0x305e0d381a51d95)) (q (w 0x242c3c784d50291 0x8fc12385c70c46 0x281c13d8f630752 0x9345d58c1712b6) (w 0x1f440d083910826 0x318a0a4caeb033a 0x5aa3e8c95b192a 0x32ac112805500be))) (q (q (w 0x32aa485c383018a 0x242c3e8803d1dae 0x15640ce8a091eba 0x1f4415d83a89217) (w 0x242c5d5cc1712b6 0x934575819d0292 0x286439c41498342 0x1cdc3958a090336)) (q (w 0x1ce2485c0510292 0x1cec2a68c9d1412 0x1cd410289cd1216 0x524028872b0e6e) (w 0x934503490b8342 0x1dd470087b2939b 0x1df470087be940f 0x2bae70087949433)))) (q (q (q (w 0x1de43bb85811865 0x10fc5038a1915d6 0x9ec03383630132 0xf44af800b0752) (w 0x1a343f289cd127e 0x6645048f5d12a2 0x273648581490342 0x281e3ba8de30e95)) (q (w 0x1dd43d98f050e95 0x1adc33c880e9413 0x3d0c4ff87d90a8a 0x1441c88413059e) (w 0x2824126895b04f6 0x2544347868d1e12 0x2734485819d182e 0x1d02407c1a10292))) (q (q (w 0x203c0c5874d1c02 0x256c13d83a906c6 0x9344e6819d182e 0x203e48581490342) (w 0x133c26a88590f1d 0x1eec66c8b9090b3 0x28143e849cd8f82 0x1c624ffc199049a)) (q (w 0x1edc3d98a058c62 0x1b741864a098f6a 0x27345548d75055a 0xf0c35b87c11eca) (w 0x331c066878f095a 0x1a3c1c882cf05da 0xb9c0608116861b 0x2164504830d0552)))))))))) (q (q (q (q (q (w 0xea434783630eb2 0x77c63181ef0762 0x6641c689ff034e 0x1441c88413049a) (w 0x203c48581a10292 0x5240ce8baa8293 0x684126890b101e 0xc4c79981aa8293)) (q (w 0x1cda0d0c1490632 0x33042a58555171a 0x1ce43958319063a 0x1440a4831b0342) (w 0x96c0078034861b 0x68c0d8827103d6 0x1ae4374863d0d4e 0x136c26f85d90cae))) (q (q (w 0xc3439a85810cb6 0x1cf417981a10e72 0xc4c0d5822d063a 0x1440a4831b0632) (w 0x35d431a89d0806b 0x6c63188aa90d02 0x7ae0d189d11b35 0xdb440685d10361)) (q (w 0x195c2c0858d03d6 0x1ce447b84db09be 0xd439d86310342 0x8b418e873d05e6) (w 0x1cac18c83130356 0xd602881490636 0x26cc6288c830e65 0x31f4554873b0a8a)))) (q (q (q (w 0x4a413d88730e6e 0x1c9c29683711bc6 0x1cac39e80351e1a 0x52418d831d0632) (w 0xd602883910826 0x14648b87cd0e91 0x3d4a0a4cd5f0355 0x36741ad41a19832)) (q (w 0x38f20f5c8450363 0x524005430d88aa 0xa7c3f7895f198a 0x85c09f88e28293) (w 0x1a9e0cc83a88c6b 0x1ae618d86b786fa 0x32ac3acc2230015 0x20361bd83a88fdf))) (q (q (w 0x203e4ad82910356 0x133c26a87f50f1d 0xc6c0ce86b7175a 0xe4420980351e5a) (w 0x24fc3f747f58342 0x24aa3f7c867034a 0x2a6c2ab81ef199a 0x2c43281490d52)) (q (w 0xa7c51f8ceb10ce 0x311a0a4c1850636 0x3ac0fc878f0afe 0x6ac68181c9007a) (w 0x219c7158d8710ca 0x19340a4818b0d72 0x614406824d0342 0xd4796831b0fea))))) (q (q (q (q (w 0xd40c2880e8d73 0xd8c38c480f849a 0xea43a68e2b0e9e 0x1a3c40787ef0d6e) (w 0x52435c85590762 0xc6c3fa81850316 0x9340d0864d1e5a 0x135c3d14035806a)) (q (w 0x22cc3d641498e72 0x1c9c26b87468343 0x1fbe78685448d73 0x23c04a83f50085) (w 0x1fd634789aa87eb 0x353a407c1f71975 0x14ec67048598492 0x242e1bf8d9290cb))) (q (q (w 0x38fa4adc68b1b85 0xe14788495f827e 0x28662ce8a8693ff 0x330a506c3171419) (w 0x69c6864a87816a 0x2a861488aa095d7 0x2e125d5c2a31a7d 0xa8c68d4b85800e)) (q (w 0x30660d28e4e982f 0x2baa623c1a7199d 0xe045004aeb8d1a 0x320e0c58b329403) (w 0x31da54fc68b153d 0x27343da4c778316 0xef451d49cd8f86 0x28ee5ed8475091a)))) (q (w 0x2d164f180291689 0x3d1a64ac2430355 0x30aa62ac2ed18aa 0x18b428a85130542) (w 0x1857 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(14,14966702233),(26,12953509935),(32,116561924137097),(40,981870484633419798),(50,8670956099179688181899),(63,207175479470407686),(86,8117414157133615882380),(146,224852074258438),(147,1841985993033531402),(150,14352080346988189212690),(164,1080981568514555993),(166,119859250954395),(167,98410317701146),(171,15287927286549306779912201321480167450),(172,1116992773347090489),(201,4362469405),(208,8855418998929398382652),(209,222104838832168),(216,6936818042712181784710),(217,544992186337779753),(241,108807751488354105707528262),(245,846779546229514374),(283,1058448728716075162),(285,35062981316928900679999560),(286,544985587523264541),(316,4132304886632685076520),(326,34456378341592113233592338),(327,34456525915544701768908806),(345,1094503917571096746),(355,121508719665298),(385,292766414929133593),(390,2332699959924212464562009437978630),(391,8855491099955487432747),(411,1116998273120780440),(413,1116994424628682904),(452,105565801365660),(453,616567288468572639522555617454),(454,136902150955161),(475,220457719136328),(501,74961592138866218084008086),(504,1153058407831904440),(506,6198826668279202939014),(508,1058470170803527819),(521,122607827943471),(525,58830449516621),(529,1116992769119141913),(531,10402136086),(538,6346400623067902591112),(557,122608499892377),(561,8191327264458348347539),(577,5192913425823259307678022973710516),(580,999919527894032538),(626,12483526706),(634,136354006221005),(638,50033617797145),(642,77380440032896890051510454),(655,224306613936200),(666,14832844956),(667,8966117539351138853014),(708,47832447057934),(712,36271648864101102147436584),(713,108807751488354105707266086),(725,633900262407328933055170969768),(728,4280162597887810429010),(731,3948049129371794194446),(741,1085496717980573866),(748,7584153677),(750,50582702751789),(751,33853944816841031007174696),(754,1058458625931436205),(756,106115422945437),(760,544999334170296408),(763,4464621020978478514208),(767,16711688345),(768,15906709713),(794,869297544030822539),(804,297140974715045566830726447156),(822,936833944040595592),(841,213856219643910),(842,66528171671602),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,34456525915544702910005266),(847,222652312666118),(848,224851335921670),(849,224853617901608),(851,869298094524833945),(852,1117026313418735794),(855,3318043),(856,282277532887434866873424109578),(857,119856968712225),(858,963872585308356635),(859,869297544769020057),(860,963856092365529116),(861,3187043),(862,56826413437437686706446470),(863,3186983),(866,3186987),(868,3285291),(870,67959114041414731755368597689827967020),(871,1121523865060548665),(872,3186995),(875,207996898847108949220239237138),(876,36270136028414079079350296),(879,526983285789401168),(880,3099395317538511470598),(881,3252563),(882,218258695880776),(883,3252585),(884,222656742391880),(885,224306009833544),(889,3285323),(891,3285329),(892,4464621008333423632416),(893,3187027),(894,3318099),(896,66528238821432),(898,6899906534668695126150),(899,837771247530205330),(900,4464634545524142047297),(904,126455515504777),(907,1085494518957662409),(908,63779258589244),(909,292766415130460189),(912,1153054010590757069),(913,35063018219430844759179321),(914,36573880323514957748928556),(920,117659959230487),(940,1058448728246075526),(944,8486186851289478258711),(995,14832836817),(996,1117019161626460249),(997,1117024659184681049),(998,50031738748950),(999,6899883988078893424722),(1000,599232499111769452597506064552),(1001,1094503917638443206),(1002,119311441690777),(1003,5906235457),(1004,544999334170386520),(1005,1035947773545725979),(1006,100617260548153),(1007,9150666051479267770566),(1008,119311240405195),(1009,71334740879533037279838348),(1010,1094475876802961555),(1011,1058448728514674830),(1012,463901001410535466),(1013,1040432130579177622),(1014,6936818046012461826194),(1015,85772108267608),(1016,828762948495417479),(1017,508942495779250208),(1018,1085473624679514269),(1019,8191322754810400415879),(1020,50031738748942),(1021,50032141623310),(1022,481917598943272974),(1023,4464621016580431937568),(1024,1044962120431952007),(1025,1094477525801844870),(1026,544971292731129894),(1027,869295895233233053),(1028,35738087784496),(1029,136355885252793),(1030,869297544769151136),(1031,128103306305670),(1032,109962371203209),(1033,999917328803635350),(1034,544997684231733304),(1035,126457864577158),(1036,1062978716085379211),(1037,30238717452302),(1038,3691192334),(1039,837771247731761298),(1040,35738087784480),(1041,9150666051479267631279),(1042,9445854489604284416153),(1043,106115288629401),(1044,2176963522319282823190),(1045,120407060603014),(1046,707150362641645626),(1047,102814874558598),(1048,3099395317540793450536),(1049,127005875364010),(1050,1094495120471548102),(1051,96218878427275),(1052,1040432131183337622),(1053,1117010367546597430),(1054,9445854496201354182809),(1055,5192913426124863505728079415009431),(1056,213310893555784),(1057,1153027620029792429),(1058,103366643826827),(1059,8191340775807120490643),(1060,129205167055014),(1061,1062978718233223343),(1062,1094504467595583658),(1063,1094503917571162290),(1064,1085494517078286505),(1065,8154397742012795306120),(1066,842269348726947979),(1067,544997684231585830),(1068,16108069005),(1069,66196252509633430609363084),(1070,9445818460808272208006),(1071,999917329071677587),(1072,9445849990953869033640),(1073,1035930179346415643),(1074,1094495120471548039),(1075,842274297670213779),(1076,1153054010590830800),(1077,72846304000435343800713352),(1078,129206173802669),(1079,131957301846188),(1080,481918149437284378),(1081,481917598876016666),(1082,94018982731912),(1083,130307833077932),(1084,1153054011463368876),(1085,9445818461904763715753),(1086,1116998273120780461),(1087,8486484158686758821927),(1088,102265050628118),(1089,102816753819802),(1090,17833685210871661313736710),(1091,1918659564040838266886),(1092,32340684347767820887670790),(1093,66528238559257),(1094,481917598876090382),(1095,8966085994359584784537),(1096,977380085656101010),(1097,9150639008432972570679),(1098,1116976274834137143),(1099,7969817691493806317718),(1100,463924642386993199),(1101,12885401659),(1102,129207784136843),(1103,129207784038539),(1104,544971292731113504),(1105,96218408665131),(1106,8191340775256492564627),(1107,8191345281055680061587),(1108,103915594293390),(1109,517946946456313882),(1110,463901551636135983),(1111,34457559077345613054541842),(1112,905332938857848998),(1113,62129588371516),(1114,1116998270905163831),(1115,1094495120404332698),(1116,62129588273200),(1117,864776894657568827),(1118,999917328870465671),(1119,8191349782456284315798),(1120,16643727447),(1121,100615380688935),(1122,1116998273120706712),(1123,121510196502728),(1124,9445854495102983667924),(1125,544999332425170969),(1126,7084382990303103352984),(1127,77380440032895240448442568),(1128,1035929630799093894),(1129,69519986937908557633470598),(1130,8486326530506415587462),(1131,140750441848992),(1132,136355885252797),(1133,58337054090517623562469515),(1134,1094477526070509718),(1135,633900564748860744026118471702),(1136,1094477526070542490),(1137,869297544030929050),(1138,14564253847),(1139,133605831188693),(1140,8966135555399117086874),(1141,1153058410180837545),(1142,121509793349768),(1143,118209782145162),(1144,1094498968359362743),(1145,9150675063618673508408),(1146,828762948898070675),(1147,66528171720760),(1148,6107578442),(1149,517964540790104090),(1150,127007620407462),(1151,1099011915513651410),(1152,8634076146574324023500),(1153,35737886261277),(1154,130307833176236),(1155,62129588420682),(1156,614091710215439258525422248109),(1157,102816485187731),(1158,136905372786896),(1159,9445602263833815261337),(1160,50583642390587),(1161,8523206506205483950226),(1162,134702725243050),(1163,32437740740630),(1164,7674746346958362968204),(1165,6107512858),(1166,3911052058430999183366),(1167,1099011914909311159),(1168,526956894557216800),(1169,62129655570505),(1170,1117026313418997970),(1171,1085497818096238760),(1172,47832447057946),(1173,8966176068551893532811),(1174,1085494518957400233),(1175,6107627552),(1176,14967029851),(1177,14831779872),(1178,5905842205),(1179,1153027620096680089),(1180,8670987639222433071242),(1181,69521204589670402100478086),(1182,7785513051),(1183,100616656593031),(1184,9445602263284059447449),(1185,48384350666807),(1186,6107627585),(1187,16711925953),(1188,16712081630),(1189,56221766037669437796352171),(1190,8486502191785355919560),(1191,8633923006042299809964),(1192,140750441873561),(1193,999917878962176135),(1194,50583440990233),(1195,109413756493959),(1196,74962440756647601322213550),(1197,1121530463808970936),(1198,544997684231815238),(1199,102815948316811),(1200,950360688727310483),(1201,9445854489055267061929),(1202,1040455771153162409),(1203,1121523315976364201),(1204,1121529913046130869),(1205,114358605643809),(1206,8966176093294126874824),(1207,1044962122311319752),(1208,1121530463808970968),(1209,517972784979566639),(1210,7674566194725722882183),(1211,1080992019110232231),(1212,1094492919233421465),(1213,8670969634721743126733),(1214,132506923557069),(1215,75264118773201901591347400),(1216,50031738691606),(1217,8191340772507713495179),(1218,47832514355250),(1219,1062978719844090060),(1220,9150422815862736756758),(1221,6107562016),(1222,869297544366366874),(1223,851278747542053002),(1224,35737819283481),(1225,136902151053469),(1226,105560699969583),(1227,122608500015261),(1228,136355885326525),(1229,8929264565456276480169),(1230,8633918497494601515146),(1231,1053958323832209555),(1232,136354072559709),(1233,133605831123122),(1234,1842020078497939466),(1235,224854490456104),(1236,9187573055923462799573),(1237,1153027619090071709),(1238,114358605643791),(1239,9150679551831715512498),(1240,1053937981860438159),(1241,8965919311140156309530),(1242,264944558653512676857186967592),(1243,100615380738099),(1244,999920078253408339),(1245,122060488237081),(1246,8523395679382683443335),(1247,63777848959005),(1248,63777781850141),(1249,544998782937866269),(1250,1080993118353596618),(1251,8966198612941531087050),(1252,1842020078498062350),(1253,96218677207186),(1254,74962330121231253120090162),(1255,134697892724818),(1256,4169455099202062680104),(1257,1153027620029702304),(1258,3763460089243790032902),(1259,999917878961684563),(1260,9445854480806110265404),(1261,6107578397),(1262,103366643630131),(1263,103366642786331),(1264,999917328870326343),(1265,999917328870269063),(1266,35738154893337),(1267,66528171884636),(1268,614090803558139192280023195848),(1269,63779258589276),(1270,73148203422957272563351750),(1271,1121523315976626377),(1272,8966203116541158547657),(1273,132505379938504),(1274,981886983817396238),(1275,132506722107585),(1276,9150679564477508780242),(1277,1094504467595583690),(1278,8191327264457341984921),(1279,122608499925149),(1280,1085496715363328157),(1281,1085496717980950733),(1282,544998784414605372),(1283,1035930179346415666),(1284,73148867577809210417397820),(1285,7674768884197953224840),(1286,9445854489602136907926),(1287,544998784414605404),(1288,8966104026352293486731),(1289,8670969634721742938251),(1290,1044936279962468505),(1291,534855084556336815274632355976),(1292,9187519004481060266153),(1293,127008761258150),(1294,8966180598543021744346),(1295,8523395679932774531207),(1296,1089975025887764626),(1297,8929066404872709161106),(1298,846779546028187787),(1299,1058449279075721355),(1300,63475173277808086433841299),(1301,35738087718944),(1302,544986136809275424),(1303,1058452027854921882),(1304,1153054011261845705),(1305,999917878961135639),(1306,134704335314994),(1307,67103500542356449185382427),(1308,116010490167411),(1309,599233709365912283561411625098),(1310,599233709365916789913845137612),(1311,1094477526137757862),(1312,121510733349021),(1313,14026506272),(1314,1121528813869301792),(1315,32038452888361113923944458),(1316,522480784196984851),(1317,136902151209143),(1318,8560329705972183711912),(1319,8929061901822569136274),(1320,1153058410180575321),(1321,101709188136992),(1322,6899861494274374975636),(1323,1153058409979478189),(1324,136903762043084),(1325,8523395679932774801543),(1326,1044962122311344342),(1327,136903761952921),(1328,136902150979737),(1329,1121529364297220297),(1330,1121523865061171353),(1331,8966117539901095518355),(1332,8929070911221921120426),(1333,17531343052985563827470346),(1334,522480785875066962),(1335,842273746773524627),(1336,77380440032882037784887334),(1337,633900563716334017194692632755),(1338,9445854495651665469621),(1339,972895730300797011),(1340,842273747780214938),(1341,1004408832326344857),(1342,9445854489604351516841),(1343,9445854489054595702953),(1344,1044962122311082153),(1345,633900564675690833458803409096),(1346,140753663492177),(1347,103366643605651),(1348,8966176069101918019757),(1349,1094498968963268755),(1350,30238717460505),(1351,8191340771957957787802),(1352,9445854496201421283481),(1353,14831943740),(1354,1094478076094898330),(1355,1121529911972421813),(1356,779210707002572936),(1357,73450729886136926427529384),(1358,819738705199775883),(1359,1121528813937164460),(1360,8966135536155247419546),(1361,134702725243034),(1362,8191340768109532520602),(1363,63228495716405),(1364,66528171753532),(1365,3173218324833016274950),(1366,1842034374364004401),(1367,282268465021333457680875208744),(1368,1121502422705299616),(1369,36272091640008665385730100),(1370,121510599155912),(1371,36271980932527024283156552),(1372,297140067983800882908891848776),(1373,8966176086144348250251),(1374,8966117537701804040339),(1375,1121529913046376658),(1376,1121529913046393045),(1377,8966117539350199099539),(1378,132506722107501),(1379,851282596369686674),(1380,9445818447611649433760),(1381,133604757094517),(1382,1094477525197996179),(1383,1099011913835520147),(1384,14757656497436332810258),(1385,1089990971155439762),(1386,9445854489054595588249),(1387,517963990832963606),(1388,517963990832963654),(1389,8965964399367460831366),(1390,819746951604134034),(1391,1121523315305357481),(1392,134706416558269),(1393,8228117154419027738777),(1394,4464639049123836264488),(1395,414381199000559645),(1396,74962367014719950362837190),(1397,1121529363625943209),(1398,116009685147786),(1399,8375664078813198925959),(1400,846779546028163211),(1401,8928908745346887942176),(1402,66524816048153),(1403,224854087524358),(1404,66524815990816),(1405,50581561876533),(1406,14905383578460452413472),(1407,1747432393037717551),(1408,222657211752454),(1409,1819489987075645487),(1410,102816485294234),(1411,133605831155925),(1412,11745411207),(1413,1058449279075868826),(1414,1094503917571219669),(1415,124807925784691),(1416,1085494518957334697),(1417,1094478076094881962),(1418,8670987648019666911370),(1419,1058470171877130378),(1420,1153027618821636249),(1421,122608500015257),(1422,1094478076094660755),(1423,9445602261634590703773),(1424,106115557032093),(1425,1049453073125277836),(1426,1049465169229701263),(1427,8966176092743431536844),(1428,1121529913046163637),(1429,127005338452137),(1430,106115557187752),(1431,103366643802282),(1432,1058466322579603590),(1433,50029926785038),(1434,1121523865061097589),(1435,1103514961828012178),(1436,8191327264457341853834),(1437,8523413684425008275478),(1438,75264524642108318028071063),(1439,9445849990953869033645),(1440,8523382168583801094294),(1441,864795044317855900),(1442,599230082440861437500792627335),(1443,98416425255046),(1444,8966135548799832473746),(1445,63778855551021),(1446,121510666338513),(1447,8486502191235264069766),(1448,69521425968616430548181126),(1449,1094498968963571890),(1450,1094498968963571893),(1451,18438037404183536125165574),(1452,73450582456316567458594962),(1453,8929066404873044705419),(1454,1040432681274695830),(1455,8523413684433464967302),(1456,73147133372170714242826386),(1457,131957301944492),(1458,1040449725651321031),(1459,599232499111764944048062873734),(1460,31131758528153741401669642),(1461,164380478373928),(1462,517946396499173414),(1463,4169256924873861890073),(1464,1049460773398061206),(1465,8855495625550381531290),(1466,127008760782983),(1467,66528171851832),(1468,8523395679932774949014),(1469,999917328065019993),(1470,14631256091),(1471,1040455769877831815),(1472,4908892835657731691631724427624587),(1473,1089992620221554834),(1474,1099011909875818634),(1475,32439284441130),(1476,127008761127081),(1477,9187564038827596390553),(1478,508965588342104111),(1479,1089975026156200082),(1480,522480785875066930),(1481,35738087735338),(1482,129207784546474),(1483,164378196393990),(1484,136902151184556),(1485,6107578394),(1486,5906112541),(1487,12886179928),(1488,14630453280),(1489,463901001343385614),(1490,48384350765111),(1491,936861433173614728),(1492,12483526683),(1493,77682450086326068823122067),(1494,10469703712),(1495,17531121683048928624328710),(1496,828762948696744074),(1497,103366643802285),(1498,842272098110234792),(1499,824256600088977543),(1500,1117026313418776754),(1501,102816283992218),(1502,1116998273120755879),(1503,8191340768108727459987),(1504,1040455773099180166),(1505,1094503917571063974),(1506,1094503917638443174),(1507,102816753819818),(1508,101716571013289),(1509,127008760971335),(1510,995415378779332754),(1511,842269349196808334),(1512,1116978479696125980),(1513,1117012564556595289),(1514,74961998034795331998515350),(1515,833266548525547670),(1516,73450730043779953600913542),(1517,8634076146023963771018),(1518,968374537145409671),(1519,14631010397),(1520,16241336437),(1521,8486321992267675230262),(1522,8966104026349072146571),(1523,9445602263284059644064),(1524,6789163015433339715732),(1525,11745443979),(1526,12550791307),(1527,101716571005070),(1528,8670987648018593210506),(1529,842274846889312426),(1530,7121294495598213718186),(1531,136902151053472),(1532,1099011912359174291),(1533,67103352950441142543122578),(1534,127008761045127),(1535,11745435783),(1536,96217066496134),(1537,11745247375),(1538,96218677297287),(1539,96218677321863),(1540,11745288327),(1541,127005942538415),(1542,101167352111270),(1543,1085496717980590253),(1544,77380440032895240448180391),(1545,633900564675690833456655663271),(1546,8670969634721742692491),(1547,9003105611335123452051),(1548,1121528813333184681),(1549,1103484724587069579),(1550,130303873360038),(1551,8633913992245572624550),(1552,1053944579802652841),(1553,4464621031976145002543),(1554,134705611301043),(1555,7969898769480768733332),(1556,136905372827879),(1557,4929185149688613447311567464358044),(1558,8228225256203448934566),(1559,16174973137),(1560,8191345281055680061597),(1561,62129588469840),(1562,1117024664621359272),(1563,486447590205251631),(1564,94017573421089),(1565,1094503917571219657),(1566,1121523315976298665),(1567,1049453073729175692),(1568,9482747978299311702166),(1569,936841642433953932),(1570,8892398125847945208020),(1571,74962366987671961165291689),(1572,517972787932479526),(1573,1117024664621293736),(1574,8117436690524915581076),(1575,136349643120727),(1576,136353804386393),(1577,1153027619761234080),(1578,4908912643605091443856000754811030),(1579,134704335896755),(1580,14362026009),(1581,14362542169),(1582,1103483076057931942),(1583,1094502817254269082),(1584,11745411211),(1585,8929061902373466046630),(1586,128104850071694),(1587,136905372811433),(1588,30238516133913),(1589,6936818041062713122950),(1590,999914576467411037),(1591,1121502422637977753),(1592,918845935957803149),(1593,1121531011081502901),(1594,50033618018336),(1595,63228025888797),(1596,9150562451642387767445),(1597,1085473625619144864),(1598,16175055041),(1599,132504104698040),(1600,73146875099735434166681735),(1601,6107144206),(1602,999919524135018579),(1603,517972787999858726),(1604,1067481767030939814),(1605,1153027620096893109),(1606,106115288719532),(1607,633900564749477784462659281063),(1608,11744370703),(1609,119860794843274),(1610,130304208887976),(1611,69521425955105635021537414),(1612,77380403125894091969519783),(1613,101167351849095),(1614,62129588420650),(1615,633900564749477784462659281046),(1616,9150666051479267508390),(1617,96217066496138),(1618,8965941876972686794890),(1619,9482684926257677164683),(1621,1080993118353195178),(1622,9150675058121249792105),(1623,9150639029324163661929),(1625,1089988765688963158),(1626,1153054011328569487),(1627,981870491076845706),(1628,129204361732262),(1630,9445854495651665453209),(1631,140750441783389),(1635,968375087236792473),(1636,9445818462457674096811),(1637,9150679559526753444023),(1640,17181663447),(1642,842273747646120104),(1643,134706416476340),(1644,1090003059340124272),(1645,1116992770998689846),(1646,129205234262191),(1647,1099011914909573335),(1649,8670969634171383144587),(1650,6899906535768945041562),(1651,140750441906333),(1652,1094478076094898346),(1653,1094477526137757831),(1654,6899911046515666509959),(1655,34155253799430815851380785),(1656,12282355847),(1657,74961592165889465115672726),(1658,102816283967549),(1659,1044962121572728967),(1660,8634121186418619629703),(1661,96218677297291),(1662,1103498469489172659),(1663,842270998598623371),(1664,968375087236792467),(1665,8523238036351483216022),(1667,986391134476779675),(1668,77380440037399939721396404),(1669,9445854495102983405748),(1671,1058472918575866025),(1672,517946396499173398),(1673,1121498024323219628),(1674,136901614297260),(1675,12214525975),(1676,1094495120404078731),(1678,824254950418882710),(1679,869296445190471852),(1680,14967038042),(1681,126456051392551),(1682,828762948898177171),(1683,119857236893723),(1684,981870484633419790),(1685,75264524642109965081100456),(1686,8633913996085943459883),(1687,837755298705260571),(1688,963872585039691799),(1689,128650578813027),(1690,1094495120403939478),(1691,47832514355238),(1692,151044402599570505968350543878),(1693,106115489857593),(1694,67103352950441142341681286),(1696,9482720952853525373111),(1697,136355885293753),(1698,508942496047685664),(1699,35738154885145),(1700,986391133134340230),(1701,517976086736068650),(1702,1099011912090706067),(1704,1819518574713471015),(1705,1153054011463360681),(1706,968358042658816138),(1707,118207768879242),(1708,9039746868765747503238),(1709,65894279435249244284600468),(1710,6936818046562217615530),(1712,136901614207129),(1713,1099011913835569335),(1714,8191327264458147258515),(1715,1157543865919889555),(1717,140750441783453),(1719,87970460827729),(1720,96218609991815),(1721,63775701344301),(1722,27179851848),(1723,1094477525802148006),(1724,297140974715081600574473838641),(1725,1094498968963342483),(1726,4362567736),(1727,90068884532268669761585190),(1728,8043627195683594010770),(1729,27381178440),(1730,1058470171944239243),(1731,1040432681274515591),(1732,1010195646343062731190167863336),(1733,6863017558368784269427),(1734,222109000056931),(1735,62129588215840),(1736,2434168959531839577024731210448940),(1738,10847144907794660253719),(1739,74962256293718159898493070),(1740,15090242863151857369110),(1742,842259452384067718),(1743,6936696433977169445003),(1744,74962440815202093327859882),(1745,116006262300770),(1746,8966117539901095764115),(1747,11745411218),(1748,129204361478283),(1749,129207784300683),(1750,1040455773099180175),(1751,11745468555),(1752,106115221422141),(1753,418874348972097542),(1754,4464621032524961185832),(1757,846779546229424262),(1758,101167352111239),(1759,9482495751430874677409),(1760,213858971246598),(1762,14026473504),(1763,299612622962857285827539861542),(1764,1085496717511073962),(1765,116561924006025),(1766,2213875032562933694490),(1767,91812912316438),(1768,869298644012302493),(1769,1085496168560468137),(1770,1153027618217631897),(1771,11745411087),(1772,1153027619626918041),(1773,96218677100583),(1774,101708516966422),(1775,9445854495651665551541),(1776,213858702778378),(1778,132504104640691),(1779,34155253821948813988233265),(1780,162181455118376),(1781,73751411801025943633633433),(1782,9445854489603546218649),(1783,508942495980576800),(1784,544965794837422121),(1785,265742617940451370),(1786,1277985),(1787,2029367053930761338907),(1788,14905478146905801613352),(1789,2176950012070290743302),(1790,9445854468161995710624),(1791,7785373756),(1793,3911169165217732329512),(1794,222654258888719),(1795,9003105606937009897652),(1797,133596770172987),(1798,8966176092743229816966),(1799,3431418692620765241391),(1800,101709188128800),(1801,633900564675690833456655655079),(1802,517972787932577842),(1803,824242854582894726),(1804,91816201084998),(1805,140753663484105),(1806,517972787932512298),(1807,123314861323729655803740198),(1808,297139463151911136130586968102),(1809,1053928081825923104),(1810,2398310943704054120463),(1811,73146875104243433854066857),(1812,9150566911255240990752),(1813,1089956879851757596),(1814,9150404801458388541468),(1815,98409981984790),(1816,103916399558813),(1817,11141234734),(1818,7084391996402779259034),(1819,7084252352372630093856),(1820,3288653839),(1821,102816082444422),(1822,27202970889757340920266758),(1824,85770027851808),(1825,130304678666394),(1826,66497856824778177679360139),(1827,10133700634),(1828,1094478076094881946),(1829,10469515325),(1830,98412129615927),(1832,16108044397),(1833,761196308224655500),(1834,842269349062525062),(1835,842267148361449518),(1836,9445854496199273054240),(1837,1058448728514674823),(1838,1278045),(1839,1121528813870096557),(1840,58035413053035810242527388),(1841,10403110944),(1842,119857237360700),(1843,9445854494553362194604),(1844,1004408832326566061),(1845,1049439880529387670),(1846,63228026216477),(1847,1121523314097201318),(1848,122608500048032),(1849,995398333932773533),(1850,418874352126631976),(1851,1103503417291497651),(1852,77380440032884794013974680),(1853,102816082665614),(1854,105557143191584),(1855,47834124779545),(1856,1085496717980688557),(1857,7121294487350735470625),(1858,100617059377294),(1859,851283145454321821),(1860,9445854496201421258924),(1861,463901001410535438),(1862,8966090515553142882451),(1863,1040455772226789511),(1864,73148645865531383233241120),(1865,851283145454321692),(1866,6899906536868456636566),(1867,1121528814205919401),(1868,1116940540706218016),(1869,8117414164280642871450),(1870,1153054009718284457),(1871,8966090515553142907027),(1872,66528171884604),(1873,1053905541703458854),(1874,134702188167317),(1875,8855139752660340957216),(1876,702628068497825824),(1877,66524816048183),(1878,836881924263586380632608612425),(1879,1842038772410589241),(1880,544998783004975133),(1881,409863304178425888),(1882,9445854494553160745144),(1883,981902378725490711),(1884,32437740740622),(1885,119857237680263),(1886,160949132097950102775195287562),(1887,136351656190009),(1888,50032946708506),(1889,73148055830957290370228256),(1890,120409073868934),(1891,1153054011463368893),(1892,87970326577233),(1894,134702188298408),(1895,119859250946183),(1896,837769592356388891),(1897,128657491050589),(1898,4462605538907061055616509398958228),(1900,1080899648656629792),(1901,1080959572443095072),(1902,136349643145248),(1903,66196547657538609962229900),(1904,9003105606937009922230),(1905,9187577549626411516057),(1906,1058470169930997930),(1907,986403777450582091),(1908,990912328102002771),(1909,119859250913312),(1910,284752506234715910802440798214),(1911,105563585773601),(1913,1094475326778589318),(1914,102265050841121),(1915,4243233079294842822703),(1916,12886147105),(1917,1053970413627695142),(1918,614090803558139169737283010694),(1919,1094498966950027442),(1920,67405547493827958780666004),(1921,66528171491357),(1923,119859250954267),(1924,9150639005137793646639),(1925,122608500048056),(1926,10470228001),(1927,16644243545),(1929,1117012566838542363),(1930,1116994972370542650),(1931,1094503917571096749),(1932,119857237131296),(1933,1117012564825538592),(1934,1004408832124977185),(1935,14966014038),(1936,1117015313335664729),(1937,140750441906209),(1938,131957099561020),(1939,9150675049323680153660),(1940,136349643137056),(1943,132504104665248),(1944,132504104698013),(1946,132504104698016),(1947,119859249938454),(1948,981890832444096544),(1949,702620369701691418),(1950,8965959893569615552647),(1951,869295894427836569),(1952,601711403312841325522302951578),(1953,1080966175620202546),(1954,837755298503933984),(1956,1153027619828375709),(1957,8191340772507913551894),(1958,136354274148384),(1959,8117414164280642871444),(1960,1117026313419038930),(1962,50583642456123),(1964,119859250430034),(1965,119859250954322),(1966,106115221528733),(1969,1116994972639232050),(1972,1089956879851757661),(1973,73148498291587041370767388),(1975,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570460,get4 s2570460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c2654c0d5122d 0x50c1ae4cb1889a 0x91c6554cbb86fa 0x330e14e800a9983) (w 0x1dc2662c1cf1941 0xc568477189aa 0x196c47b8cac95a3 0x333649a8f6a995b)) (q (w 0x333e39c8ca90e9d 0x1a022d5c5ab10c1 0x1f62669c6851ed2 0xe1468f4ce189aa) (w 0x341646b83af0762 0x23ca686c3631551 0x32a43a548f3995a 0x32b63cf87750e6a))) (q (q (w 0x333e3d18ccf0ef1 0x1cf43be8ca90ea5 0xc6c1d84d1b8f4e 0x353e01a87549a7f) (w 0x357e2b3801b1555 0x1cba6b4c1c10355 0x15a26b6c8f309c6 0x6b417380bd13c2)) (q (w 0x278615d8c630552 0x6ac48b83850e99 0x18ec5554c638eee 0x30cc340841f07b2) (w 0x2aae00a85d11166 0x318c48b83830e99 0x15a40c08aab0eee 0xbac06681ad0382)))) (q (q (q (w 0x12842c089e105da 0x6b46e3491786c6 0xa0430a82eb08fa 0x17542eb854d04f6) (w 0x27343bc8aa90d02 0x245c3e08cd90f76 0x389a140c3631412 0x274439147c1834e)) (q (w 0x245e23585128e47 0x2c7a4ebc4cf13ad 0x239c49249e18626 0x1f02504c46b1856) (w 0x7ec1a44aab8632 0x307c1314b1f86c6 0x346c40a8cac983f 0x13543d14c2b999e))) (q (q (w 0x1dc43be47a38f86 0x186c461856a8ee3 0x131c265844d0782 0x318e14e8d009187) (w 0x2114656c0b30015 0x39546df4ccf86b6 0x31aa66cc3a71b7a 0x219c17680f30166)) (q (w 0xe9c6de8cd9053a 0x7045964c6b874a 0x353c63583a9181a 0x2ed46ae4c6b8d12) (w 0x336618983190746 0x31ae6a7868918d6 0x31ac6318dbd1c75 0x353c3448cd91a9e))))) (q (q (q (q (w 0x33662a688c298d7 0x2eb2666cc511999 0xf042658d1b899e 0x30340d682e70ad2) (w 0x281c7a18581199a 0x9ec0cd819d1ec6 0xea40c28d4f0d1e 0x2eb2503cc6b0d12)) (q (w 0x3340cd819d1312 0x6146358a0705da 0x36bc0d54a078752 0xa84666c2950016) (w 0x2cc63685449b27 0x67462880f3016e 0x30340e08d9305da 0xea40c28a070336))) (q (q (w 0x3c6a6cdcd4f1b7a 0x2c04082651a32 0x7046c98d9b1a02 0x281c0cd819d181a) (w 0x353c1d48dbd030a 0x364e0e08c60940f 0x2f926cdc2a11a01 0x2f9668c82651396)) (q (w 0x9942a480551add 0x2c845d64d6f8102 0x31ac555879b09aa 0x36de3c78d4f140e) (w 0x35341648dd11759 0x36f41d28d6f0016 0x1e3c26a8c0d0382 0x36a60408da89adf)))) (q (q (q (w 0x353c5038d6f1b6d 0xa5477f4d6f8d12 0x36bc6d481ab0aae 0x26ec39e87e50016) (w 0x7046b7877d1c52 0x31ac3c78db7181a 0x26ee6a78a071b7a 0x3b468082bb18a9)) (q (w 0x35be6d4800b18ab 0x353c344868f0501 0x26ec6de8d6f18d6 0xa066358d4f140e) (w 0x9943df81fb1a95 0x3d8a6b7c0811b52 0x9ec15d81ab070a 0x1f146b7800b1a02))) (q (q (w 0x1a3c14087c30f72 0x30340e08dbd18d6 0x353c3448a071376 0x15444783f48503) (w 0x2c6d7808104ca 0x7041408db79b36 0x36f41d289bb181a 0xa066a78689140e)) (q (w 0x2a3c3a08d270699 0x15401f80951e7e 0x7ec43a805f00c6 0x36bc0408e8304ca) (w 0x26ee0c583a506c6 0x36e674188f50355 0x38ac3a587d90e9d 0x26ec0058db9070a)))))) (q (q (q (q (q (w 0x281c6de868f0316 0x353c6358aab0502 0x36e6344878f09aa 0x1cf43a988f51ba1) (w 0x35bc005818f0316 0x36e43e187b90f8a 0x36f4635868f1556 0x1a241408d4f140e)) (q (w 0xb246e88f0c8f8b 0x2a555cd4d0fca 0x30340e08aab1376 0x281c6de8c6b0f8a) (w 0xa061408d4f0d12 0x1541fa8b8f198d 0x3154005808104ca 0x30340e08dbd074a))) (q (q (w 0xa0460681c11b6e 0x1a2450383a51b7a 0x353a140cc6b1a9e 0x23ca140c2811816) (w 0x1a2462882f30d1e 0x32321d2c2810636 0x30aa3e2c00b1b5e 0x2ec0588d5b1e1a)) (q (w 0x18bc314846908e2 0x1f141508c510e02 0x353c347878f074a 0xc6c1d382f318d6) (w 0xe8e34482810746 0xc6c179868f1ad9 0x353a1d2c6890502 0xfaa1d3c2810f8a)))) (q (q (q (w 0xa840768629092a 0xe9c1f5c46f157a 0xa0418d83a3074a 0xe9607688468747) (w 0x9941d3c24107e9 0x33c41d1879a88d3 0x18bc32c43a39a9e 0xfac1788c51170a)) (q (w 0x318418d82f30542 0x98c64682150ab6 0x353c1d18cc5039e 0x1a2434782810632) (w 0x73c1338c611946 0x1efa1f5cd4f0746 0x8541f587c3193a 0x98c2a58c8d03f6))) (q (q (w 0x1a3c1d181cf198a 0xa0418c86891a9e 0xe8e18587f28503 0x25c0498067033d) (w 0x155c55086a887d7 0x1f1614f892b0e03 0x234e14f88d311b9 0xa04495c6910d11)) (q (w 0x281e1b58af49377 0x2aae14e80ed11a9 0x38c43388d114dd 0x269c581839e971f) (w 0x30ae2a28d831aea 0x3ac2638a3911a9 0x28e63c587810c62 0x28e262ac9a70dd5))))) (q (q (q (q (w 0x336251cc4d5099e 0xdac3bd4c6b81d6 0x33663288631073a 0x293e17880bd149d) (w 0x252678c6a31b05 0x35b60cb808100ce 0x35be0c5882f0e85 0x1c9c3998c770e75)) (q (w 0x1ea463b87b69b5f 0x330c1ad4c778e96 0x36e649985169b6f 0x1e3c39680eb108d) (w 0x211e26784d509c6 0x36fe0608197022d 0x133c26a84c70f1d 0x33407589889b87))) (q (q (w 0x3c543e68bd29313 0x36126e3c0cd01d6 0x65c0b54dd18442 0x87c14e83609bc7) (w 0x38260c88eee9c03 0x1e12713c1910efd 0x6446b74e298322 0x38ae01e8dbe9adf)) (q (w 0x2a2a71fc2bd02e5 0x275c2804a8b8542 0x44419e49d78a8a 0xbc405f81c10586) (w 0xa842378d9b157a 0x3344eb42c381da 0x3344db4e4f82fa 0x26de0be8d7d0696)))) (q (q (q (w 0x5ca315cd430c55 0x122c64b4d43893a 0x398264bc4770776 0x88c1b0835d0b96) (w 0x135429285449cc3 0x1d1a741c7810e86 0x151426a84df047a 0x8f61408e8317be)) (q (w 0x151435083c30a3d 0x2b5c06f80db15b2 0x1e143c5878109aa 0x115c21086d68a3f) (w 0xdcc2d8867f0c2e 0x16c63d28f271966 0x1e842a685231316 0x137c3a3c79f0f4a))) (q (q (w 0x2b6649784d509b6 0x11419f82cf0a3e 0x3c9a28fc7c50502 0xd8c49784d50a46) (w 0x1f1411e851f144e 0x135449a8748847b 0x1b5a28fc23d0f3a 0x185c30a85870152)) (q (w 0x2be429486310caa 0x1eac2a685450836 0x13543d4833f059e 0xd8c7504e838f3a) (w 0x88c2e38a270b9e 0x1e0c3d7851f1d06 0xa043e28559047a 0x36bc6358750847b))))))) (q (q (q (q (q (q (w 0x393c26784e30256 0x31dc7488bdf0a8a 0x31ac3a6451f8eaa 0x4ac393874b0ea2) (w 0x151472784cf09c6 0xa042ac8e6117be 0x1cb23a6c23d1376 0x3ac7874a399472)) (q (w 0x31ae267854d1186 0x3b4c2a386310475 0x137c26d85ef18d6 0xe04246817298d7) (w 0x225c66a84770922 0x3ac0cb88d5098e 0x2439d849180ce 0x31ac24887c8912f))) (q (q (w 0x24bc26784e3112e 0x1d3411e80091376 0x138c51c423d97da 0x1f2601e80928923) (w 0x12446be86511bfd 0x1d345138363125e 0x156444f822304ca 0x1e443e28281047a)) (q (w 0x1d245ef8eb0847b 0x1e842a685b08e9b 0x135426d84df0f3e 0x16c65ef85450a8e) (w 0x24ba44bcaab0015 0xa041678ad90922 0x28e62298e1491ab 0x8f444b833f11a9)))) (q (q (q (w 0x148c11d854691ab 0x136c26f8ad99966 0x23542d7892f09aa 0x8f444b89bb0bde) (w 0x31ae700800a91ab 0x136c26f87470f01 0xb3c3a3c92f09aa 0x2354635833f0502)) (q (w 0x31243c34c77847a 0x36da6d7c7850f16 0xf046d7839d06c6 0x6b449784cf0996) (w 0x318c17980ed14de 0x23546358c770016 0x1c0246ac23d0502 0x1c0614f8361043e))) (q (q (w 0x2c5c2862f1bfd 0xd6c1b1870111a6 0x235611e88d5053e 0x195418485871855) (w 0x29be31888f715f2 0x1d5c44b879d09aa 0xa043c1823d0f52 0x1b5a3abc8d50f5e)) (q (w 0x14a432a86170b0e 0x151420d863115f2 0x153404d833f059e 0x385c46146d78f52) (w 0x133c26a8bd30f3a 0x31ac3d5854d0dae 0x2c3d487af0eae 0x23541408783047a))))) (q (q (q (q (w 0xd8c57a87328daf 0x1b5c3808b1d171e 0x8f446a87830016 0x1354497423d8502) (w 0x1c0664b8b4e8daf 0x1c023abc0091dd6 0x3abc1d047019b8e 0x1bac3748b03073e)) (q (w 0x100657c88f90802 0x148c6e3813713ad 0x1dbc36b878f125e 0x1b5c3c748c3847a) (w 0xb0e161800a91ab 0x195434082390e49 0x18c41b58a2b15f2 0x15242a2841f0a52))) (q (q (w 0x1ea41408783171f 0x1e3c26a87af0ee6 0x325e0e0826298ef 0x383a6d7c5e3167d) (w 0x28ac57c8aa909be 0x20c2700c36b14de 0x136c26f852b0612 0x2aa41ce86810472)) (q (w 0xdac5158b8f15f2 0x1ea414087830c62 0x8f446187730f5e 0x30ac37e8eac9c2b) (w 0x14a457c826f1606 0x13542a485451456 0x398630687731c2f 0x20c4741c3d90ad1)))) (q (q (q (w 0x10fc6b64e918e4a 0x35b43f2800a9adb 0xe7457a82f30e66 0xdac2a2854917be) (w 0x135473087551adb 0x39863b987830f1e 0x9bc557824f1d21 0x2be4294839d04d6)) (q (w 0x152420f836b1456 0xa043c182cf0a8a 0x1a0a748c7a90c1a 0xe7458186511aea) (w 0x137c1b58a2b15f2 0x1e0c3aa8e911d43 0x1812748c2810ee6 0x132c5ea85cf102e))) (q (q (w 0x133c3288dc70d02 0x364c1b58d6d1afa 0x38547308e910586 0x8f446187830ee6) (w 0x2e0211ec9bb0502 0x36da161c0630012 0x1474658481795e2 0x24d42a286150e86)) (q (w 0x1e143c3854d1187 0x12a2578c2810f16 0x30c432a844d0abe 0x151446187430a3a) (w 0x1e2c3188781126a 0x329c63588969187 0x8f457888c319a2 0xa043c586310f0a)))))) (q (q (q (q (q (w 0x1e1453687869187 0x2bc4653868895e3 0x131c226846d0016 0x138c3c0872d01d6) (w 0x18c446184cf09aa 0x230e11e82810f16 0x12ac3cf8a6f0f49 0x19541f08c2a97ab)) (q (w 0xe7c137854917c2 0xd741b1839d060a 0x15fc5624c2b80c6 0xd72562c6550d02) (w 0x2b12161cdb70586 0xd8c2a4843f17c2 0x30c611e89bb0586 0x151428e8c2b0a2d))) (q (q (w 0x230c11e88970eaa 0x1741324c2b9862 0x145c236800b043a 0x30ac2a2851d0a2a) (w 0xe7a615cc31047a 0x2be41b186831c1e 0x137c26a82c31966 0x6ac3e48af29863)) (q (w 0x14742a3843f0d2a 0xa4428d8517089a 0x18c02a805b04f6 0x8f41ae835b042e) (w 0x9ec30c87988f93 0x145c226806306c2 0x1944341851d0a2a 0x225c3e48363073a)))) (q (q (q (w 0x230c11e87551862 0x26e430a47c99856 0x1e84554854d0a3a 0x1e7e3cf87a51966) (w 0xd8c3cf83a51c75 0x133c11e87c9102e 0x36123cfcc2b09aa 0x1e7c3e48c6b043e)) (q (w 0x2a3cfc23d0ab2 0x103c3c787a188da 0x15342af87870952 0x145428b844d0c2a) (w 0x18c42a286550a3a 0x1e143c584910f93 0x2f540668b668923 0x1962461c44d0eaa))) (q (q (w 0x15141858af50cfa 0x1cd4700873a8cfb 0x2d9c075867d0e56 0x8f424880091186) (w 0x230e140879f0eaa 0x1dd45158af91c1d 0x29bc70b877a9373 0x1e3c25483d91372)) (q (w 0x230c3d085490a8a 0x151428e8515089a 0x1e7c248875509f6 0x1dda3d0c23d0502) (w 0xdac3ba877b14da 0x1474461ccd90d06 0x29b628d8517089a 0x18542a68e010eed))))) (q (q (q (q (w 0x2d9e750877a95e7 0x230c5b38af31371 0x3c52461c4df19b2 0x14740758aa906d6) (w 0x230c22685151b86 0x26e626a878f16ce 0x1e3c1d28b310a35 0x19fa579c4cf09aa)) (q (w 0x145c2e7851d19b2 0x26e4005840f0b8a 0x133c26a878f074a 0x12443aa85590f42) (w 0x1246140823d0f3e 0x2bc23d0c7c90f09 0x3ac6e1844d1b56 0x211c3c7872d0016))) (q (q (w 0x18c43d084d509c6 0xe7a3c5c5590f16 0x360c4d386a31ae6 0xc14184865507c2) (w 0x18c42a2854911ee 0x6b47418d748f43 0x7ec10082630346 0x19e432783ff0b7a)) (q (w 0xe7456285170612 0x152428e843f15f2 0x1edc3de836b0a8a 0x36fa33cc7a10ef6) (w 0x2c05b84671b96 0x145c39d82f3081e 0x1d4457a839d0a2a 0xdac2a289350a3a)))) (q (q (q (w 0x156450187a10ef6 0x2582233c78b0cf2 0x119c2484679817a 0xa044dd823d0f3e) (w 0x174031826488cf 0x15646d58a6c8ea3 0x133c1d2800b0ea2 0x1e2c23384d50f1e)) (q (w 0xa0411e879f0922 0x12463e2800a88cf 0x13ec3bf8e170edd 0x2a3bdc7550f1e) (w 0x11ac248877b0ea2 0xa0428a851708e2 0x1d4611e84670c1a 0xd6c23889991ac5))) (q (q (w 0x2492248c29f0922 0x2bcc4c485570a5e 0x13543c7846b098e 0x119c2488545099e) (w 0x8f63a8851d047a 0x1062d1804107f9 0x13547618e47098d 0x2f7c3aa8545099e)) (q (w 0x3c62233c123027e 0x1e92248c00b0276 0x20bc3c0879d0b62 0xb3c44b849109aa) (w 0x16c619f823d0502 0x1e0c3a8c74d0f5d 0x4fc23384790a3e 0x8f414085b10012)))))))) (q (q (q (q (q (q (q (w 0x370c6e3878e88cf 0x29bc3d7451f89aa 0x16c649787830f52 0x147c3c780bb0e01) (w 0x119c3aa85b109aa 0x2faa233c23d0502 0x119c11e851f80be 0x1ebc416874c88cf)) (q (w 0x16c619f87470f06 0x1c0611e84670921 0x119c2d88cad098d 0x133c11e8281059e) (w 0x393c3c145b18e02 0x2f7c72787508e03 0x2c09f8bdf0e02 0xa042d880bb08f2))) (q (q (w 0x1dca23cc23d0246 0x1e0c3d487af171e 0x11e623c8281125e 0x2c65680bb1b85) (w 0x119e11e846708f2 0x1d0a23cc1470015 0x81471145b18a5a 0x15142d8836b069a)) (q (w 0x2fac3aa47019e8a 0x17c0a087010e8f 0x18c456247018246 0xab40f2822f051a) (w 0xd2c1cf834d073a 0x15242d8843f06d6 0x26c09e8f450a8a 0x48c16787010016)))) (q (q (q (w 0x21cc3a1474d9d8a 0x1d1c461876d0f0e 0x48c7238dc3089a 0x2c0a0828100be) (w 0x133c26a878f074a 0xa042338ec50e9a 0x225a233c23d1376 0x12423a6c89d17e2)) (q (w 0x1e72248c559113a 0x135426d84df15b2 0x16bc2f7874d0922 0x8f42ac84671376) (w 0x1d3626a85448923 0x8f444e8d490921 0x31da248c4670ab2 0x1d46248878f0dae))) (q (q (w 0x1d5e3a884910ead 0x1d42146c22f0519 0x2c05d80b3169e 0x334a3a8c23d0eae) (w 0x8bc15683090bbe 0xd341cf834b073a 0x3d142d8841f06d6 0x4f42d785450a92)) (q (w 0x156444e81230016 0x1e3c1d2800a8eaf 0x22743ab84cf09aa 0xa0423384910ea2) (w 0x156411e89bb0bde 0x2c02f8da0874b 0xa7c478891f0176 0x119e2ab83a5047a))))) (q (q (q (q (w 0xe9414088d51cc1 0x24bc748449188ce 0x1d5e23383a50ea3 0x48c6e3852313ad) (w 0x3a44248823d0ef7 0x119e3ab8467074a 0x119c11e851f0015 0x2af43158d0088cf)) (q (w 0x124423380b90176 0x119e2ab83a5047a 0x11e623384790479 0x1e3c26a87010015) (w 0xa0411e846708f2 0x2e405d862c88f3 0x2c0a08a088923 0x124423c846b11e2))) (q (q (w 0x8f41d2855708ce 0x11e61b589b688cf 0xe3c0d38bc71535 0x17c09f884510da) (w 0x18ae14f800b00c2 0x18ac3c784d50ea1 0xe94233823d0502 0x370c3ee86588e03)) (q (w 0x2ec314862f0166 0x8f438087518172 0x2aac3154701874a 0x3a443bd892e8c57) (w 0xe9423387010c56 0x1722315c281047a 0x6ac2f182150822 0xb1440581c1077a)))) (q (q (q (w 0x2ec17682f10c52 0x147c00580b90166 0x119c4dd823d0c56 0x39043c7451f874a) (w 0x1c06249894c8c57 0x11ac28985390776 0x5042e485e10c56 0x8f4005806100be)) (q (w 0x147c1d284671376 0x389c1d2823d0ea2 0x102c552423d8502 0x119e4738532874b) (w 0x150c48d84190e49 0x196432d863d0c76 0xfc4f9451f8a46 0x20443a8edf012a))) (q (q (w 0x3bb2315cbeb00ce 0xdac705475188aa 0x1dee0768d348eaf 0x1cba3c5cccb19d5) (w 0xbc265479f831a 0xdac1bb87408f43 0x1ede0038b448f4b 0x6aa3dec21d06c1)) (q (w 0x11bc31647c5906e 0x2e023eec2a10f93 0x144a423c009028e 0xc8c50b45138816) (w 0x23560768b509187 0x102e20581470a2d 0x24024b0c3ed07ad 0x25944cd45138a26)))))) (q (q (q (q (q (w 0x7ec67a868092cb 0x249446389c49313 0xddc45948c791ce 0x26e65b288349337) (w 0x19cc47588cd0c4d 0x275e6338d2a919b 0x1d724f9cb990759 0x21cc39f48b5916a)) (q (w 0x6843d548738ece 0x282664486068343 0x285e01480250995 0x37f2536c1910f0d) (w 0x61c3964a6f8706 0x63439341878e86 0x1e0c1b581a09537 0x24ce2678932957b))) (q (q (w 0x37640d5803d0131 0x6140c7872f1ad6 0x10e421885351266 0x2cea499c4930a66) (w 0x53c4d94ac58602 0xee41dd8532829f 0x147409b814e9367 0x11347aa4ad986d6)) (q (w 0x1e42579c94d15e3 0x119a598c77f15b2 0x119e50e8555086e 0x276250ecad90efd) (w 0x2b666be89d985e6 0x2d32390c4310e41 0x3d5259dc90d1352 0x3641ef84db115e)))) (q (q (q (w 0x1f344c5892f1d82 0x2343fa4b45826e 0x302c5048267191a 0x1d7c01a8755039e) (w 0x1834250879b168a 0x147419f868f0a6a 0x53c1b18f349413 0x4dc50481850a3a)) (q (w 0x239c57889249413 0x282628e8a090aae 0x4dc0a783631e61 0x2bc659885350a3a) (w 0x2d3600380b51275 0x2af2578caf10f21 0x2af6578851d143a 0xea41d78d67103d))) (q (q (w 0x12843af8b45030a 0x1d540fd8833067e 0x152c2ab8c37193a 0x3d5422686250c52) (w 0x3c9433f83630c5e 0x39443cb87950f36 0x2af4578851d0c1a 0x1474579481f8f22)) (q (w 0x207e40f84671366 0x14740a7836319cd 0x63c76e4abd8a6a 0x4dc55e4b458e5e) (w 0x1e4450e881f0d0e 0x1c1e05a8706903f 0x3c9255ec323198d 0x15b43124b518a3a))))) (q (q (q (q (w 0x34c4c04b678cde 0xcbc4c0c72f0ebe 0x3d725c0c68d0ce6 0x190c0d58981065e) (w 0xd8c0cd8ab11702 0x260629a8adf16a2 0x2602558c9ff0355 0x207c50e8af108ce)) (q (w 0x2bcc4c98ab09303 0x14d44d988cf0c86 0x1a34578851d1302 0x207e3c8881f143a) (w 0x1dfa4c0c1891535 0x28763c887578eae 0x366254dcef90a89 0x210437586291bc2))) (q (q (w 0x18ec201844d0886 0x24447aa85430c5e 0x53c3cb836f0be2 0x1e543af81371412) (w 0xa0429984170f36 0x207c2678b310926 0x24ca2f8c7910a3a 0x63c2a249338d1a)) (q (w 0x207c49985f09413 0x34ec28f45f19662 0x4dc0a7836306de 0x6643c8879b0f26) (w 0x1cba0a7c4cf09f2 0x24ce277851f9412 0x119c0a7851d099e 0x207c24985351366)))) (q (q (q (w 0x53e59885f10a3a 0x28742f8c1991ba9 0x26cc29a868709f2 0x24cc40f8493029e) (w 0x53e40f84cf0a3a 0x15123fbc3cf0fed 0x39408c481f97a6 0x255439749338182)) (q (w 0x287670485449413 0x2bc648f829f12b1 0x234a0c3c981030d 0x31a23d0c8dd0f42) (w 0x1d4c3b589818256 0x276c3a24af38e7a 0x2cc6599874493b7 0x13e25a8ce510cfd))) (q (q (w 0x2e064d98493121a 0xd745c7c2991769 0x2e660ad81631ce6 0x287a5e9cd6517f5) (w 0x289456d4bd59812 0x2a6e7878a9a95b7 0x14d459d851d032e 0x10c40cb8b809857)) (q (w 0x14d461584930a66 0x30c60a7876e9857 0x2e3e1ae8b8f06b5 0x18a261bc1d11611) (w 0x31841a8800b08de 0x6ac63bc1c51656 0x2b6c1c0837f1332 0xe044828c29105e))))))) (q (q (q (q (q (q (w 0x30c461b882f15b6 0x200c4ce49058a6a 0x2bfc098812c991b 0x137c1b98e4f0802) (w 0x35f4450801d09b6 0x3afc3af8a9b0a8a 0x1834250879b0f2a 0x136c457412d8eaa)) (q (w 0x19c03782288803 0x1474482812c9963 0x3bc46e4cb38efe 0x17c6ce4cd383a6) (w 0x23a66ccce9152a 0x6ac4d88c4703e6 0xdfc0b4838106c2 0xa7c6698cd902c2))) (q (q (w 0x241461585351966 0x10c45c049059862 0x2cec24984ef0a66 0x1db2482c791120a) (w 0x389c48249b18322 0x2b6c5ff8b8e920b 0x393c516812306c6 0x1dbc343877f0f36)) (q (w 0x14cc21884370c0e 0x155c473814f0a6a 0x2cee713851d120a 0x2bc4096c12d0efd) (w 0x2cec3b78e270aae 0x155c473814f0a3a 0x1c842994b3b920a 0x1a2c482855711ce)))) (q (q (q (w 0x264439749059676 0x2e063bf8b3b8ebe 0x1e42615c01d1df1 0x374c5584905920a) (w 0x239c31485571bca 0x1c84299848d0932 0x14d4482868f0d12 0x1d7c40d872e920b)) (q (w 0x28946ce8ada9037 0x16b40418c64944b 0x2ac651281d119f2 0x26640d58c3718ed) (w 0x1dbc558837f0702 0x239c4f489249563 0x27a634886891562 0x24aa096ce270259))) (q (q (w 0x12fc46e4ab1920a 0x6ac6b181c915b7 0x33641bf83811332 0x1474558812d19a6) (w 0x24143b789b313d2 0x3c92096c14f0a6a 0x2ac651289e986c6 0xb340d54c7792a6)) (q (w 0x57c10886690b3a 0xd6c1ac83d31002 0x18744f48cb3944a 0x1dbc3448c770c46) (w 0xf40904c778a3a 0x32ca695c33119eb 0x2a659c61d0c46 0x874489859d19f2))))) (q (q (q (q (w 0xdfc1c083610356 0x11bc3118cb302c2 0x20061e988009227 0xe041a88b2b0355) (w 0x199c3148801144a 0x244c54b8c770cba 0x9a2489c76f0d12 0x15ec012859d176a)) (q (w 0x2ed61e981d10992 0x130c10e80bf0015 0x19dc2bd861f1792 0x6ac0e2859d11d6) (w 0x28940b081670702 0x2fe3438a97176a 0x2ed63ca8e510b75 0xd6c63bc1230a01))) (q (q (w 0x188c30e88eb1c62 0x1a1c28e80bf089a 0x6ac108824a817f 0x28940e88cf90b3a) (w 0x35960e28e6e9967 0x35940d583811965 0x12dc21b8439152e 0x244c05f8a590962)) (q (w 0x7442be40bf8ede 0x30f40d5491387a6 0x2ca44898a250702 0x24140a7876f017e) (w 0x200a05fc535025a 0x32ce1ac835d027e 0x187c33a833117f5 0x6ac5438229108a)))) (q (q (q (w 0x6c26b3c4c7152e 0x32cc6b382171006 0x13142b6895319b2 0x53c29a80bf0ede) (w 0x6545b741b1825a 0x1dfc3cb875f0e5e 0x3364659c75516df 0x56c0484d6789de)) (q (w 0x359c6698cb29adb 0x1dbc0d88d6789de 0x241429a812d017e 0x35b41ad41b1829e) (w 0x7e50f8a17003e 0x7c6b9c4ef16dd 0x10e46dd8cd30eaa 0x123431185330862))) (q (q (w 0x2fc3b781b108de 0x53c4828535025a 0x6c666c8b6e803f 0x2dba429c43110a5) (w 0x743aa81b119a6 0x14d405f876f003e 0x267200fc14f120a 0x6c65fd8bd30012)) (q (w 0x10c45b7c05b0129 0x188c005853306c2 0x1dbc0d8846f091a 0xbaa5e9cd2b029e) (w 0x361614f8d150392 0x7cc4ce887506c1 0x1a1c47586770c3e 0x1dbc6c2859d17a6)))))) (q (q (q (q (q (w 0x5a40b08d73029e 0x36143aa816302ce 0x7c1c0837f0356 0x53c48285350ede) (w 0x15ea5e9c0bf025a 0x16745e983d30396 0x7c1bf83810356 0x14d4096814f0ede)) (q (w 0x18845408674803f 0x23b2540c59d17f6 0x6ac2ce857703de 0xd74401805b042e) (w 0x1dbc594882f06b6 0xf4c59c857c91db 0x2a02476c8ed000a 0x2dbc00483611a56))) (q (q (w 0xe045948c8d0356 0x2a044b381aa9503 0x15e2540c3811652 0xf4c0d58b390b3a) (w 0xe040b18a81000a 0x10c4476816102ce 0x5863b78b290872 0x32322bcc95f0355)) (q (w 0x35b44ce48ed905e 0xac01084c90c42 0x334c5ba857d119a 0x15e4476876f07a6) (w 0x584343801d1432 0x1dbc59484390862 0x5844f48d6682c3 0x7c47385330ede)))) (q (q (q (w 0x53c28e812d017e 0x7e3c889050a6a 0x278a05fc37d075d 0x56c343835b0c46) (w 0x31940fa83a90756 0x744489857b0b5a 0x1dbc1be8a2507a6 0x58619586b6825b)) (q (w 0x58427c41b18362 0xd6c31181b10926 0x6d458041b186fa 0x154438585011bee) (w 0x2494226875f176a 0x183428e81b111ce 0x9ec1ae81fb0aba 0x33643aa882f06b6))) (q (q (w 0xd7410b81ab06fa 0x20bc1ad829911da 0x66c05f41b186fa 0x6c4476c687119b) (w 0x24144d9812d0ede 0x6c629a801f029e 0x133424980e909f1 0x147463b4a8192a6)) (q (w 0x26cc1e98a81089a 0xd6c31187de96df 0x53c3b7837d16de 0x14d44d983d31502) (w 0x1f7e0d88905003e 0xd74114833b1cd1 0x1f7c00e8e7102b6 0xdf40d8800519a6))))) (q (q (q (q (w 0x53c4d9812d0ede 0x1e4400f89050a6a 0x66c4e989f2825b 0x1dbc0d8c37d0d1a) (w 0x14d40a7801f025a 0x1e5c6118792803f 0x4b63bf879b1ca2 0x2a6c0cb808312e9)) (q (w 0x24143b7851d1562 0x10e4218814f0a6a 0x7c2ab88e70a66 0x1f7c09687548fbf) (w 0x2d12096c905003e 0x14040918b8f02c2 0x37dc3af47df86fa 0xd6c0fd827b1a46))) (q (q (w 0x1d54280812306ba 0x4b41be87df15e2 0x14d40a7851d0ede 0x155c4738925089a) (w 0x1512096c791003e 0x248c55b87df9c4e 0x25d672887970f26 0x27ce4a68621119d)) (q (w 0x1934306851d12e9 0x239c2998417025a 0x7e482801f0aae 0x7a482c1630131) (w 0x14d40a7876f0362 0x2074395401f825a 0x6c61b18b2e825b 0x2ac617e8975873a)))) (q (q (q (w 0x212e21b842b1095 0x1dfc3af8e271561 0xdf45974ab18f36 0x123424c8d631562) (w 0x14d410f884b0a66 0x1c02558cc31003e 0x58c04a4701891a 0x2c0918a1706b6)) (q (w 0x113423786230a02 0x1dfa578c51d129a 0x88c57884cf128a 0x10e421585c90b8a) (w 0x1c042998431086e 0x119c4d98c310a6a 0x1d8416c4945803e 0x108c4aa476185b6))) (q (q (w 0x108e0ac87610e52 0x1e143ae88b51159 0x1264314827b0846 0x743908533091a) (w 0x14743aa89450d0e 0x108e00f84671562 0x108c394c37d1e61 0x2a6a211cc310a6a)) (q (w 0x2ac428e8945003a 0x8c25d81168ec3 0x18a454084f91016 0x20bc280844d129a) (w 0xd6c091815b02be 0x57e380837d0a3a 0x13e401181990121 0x188c4a689e31502))))))))) (q (q (q (q (q (q (q (q (w 0x10e42188701118e 0x57c1be8a271006 0x108c4d987010a66 0x30c43b0801f08ce) (w 0x14d43b088ed0a6a 0x71c44740239862 0x23bc3d088dd09f2 0x17942e48223112e)) (q (w 0x1c0429984370856 0x24600f84671366 0x57e24684991ac5 0x234c46e80270129) (w 0x14d40488e73097e 0x358c29984390862 0x7c233815f12b2 0x30c45588023053e))) (q (q (w 0x24613982568047 0x10c63cb84239a46 0x27cc226862f0f9d 0x1da221cc94d119e) (w 0x10e225dc7b5036e 0x25243aa851d1ae6 0x14cc618884b0046 0x7c4d984670e02)) (q (w 0x10c6218877e8873 0x13e62e481fb0eaa 0x30c442584390d16 0x14cc21584370046) (w 0x26cc00f84670e02 0x1c065fb81aa8873 0xd641ad821902b6 0x1a3446789f30c86)))) (q (q (q (w 0x147a3b0c37d1292 0x30c46378761099e 0x8c29a851d0872 0x10e600f84671366) (w 0x2e640d589cb14a9 0x2a5c31488eb0546 0x2964246849b0932 0x1a1c10f884b0a66)) (q (w 0xe4c06982dc8937 0x348c5c0872f15b2 0xe4e28e877f0ebe 0x10dc54b8e970355) (w 0x2ad452c84b10bca 0x126c00e87550726 0x1a1c3b789b30a6a 0x7c01184670872))) (q (q (w 0x12644674393829e 0x126e4d9853314b2 0x13e2218c1fb0861 0x126c21b842b1096) (w 0x8c0a7876f0726 0x10e4343801f08ce 0x28bc0ad87f4829f 0x126454b8e8882b7)) (q (w 0xe4e3908533091a 0x56c1c987c710d1 0x39cc5fb415b8d0e 0x233c3218c250356) (w 0x17142f2851f099e 0x56c24d84370856 0x1a1c0a78c3118de 0x8c29a851d0872))))) (q (q (q (q (w 0x53e00f84671366 0x34546758c630eb1 0x10dc21585c90bca 0x8c618815f0a66) (w 0x7e3c8814f003e 0x33a2011cc611005 0x1e6a0a7ca9500be 0x3b4005415b97c2)) (q (w 0x2d720afc2f117ba 0x1654684439394a6 0xbb221bc95b0d16 0x10e60d58cd5178e) (w 0x10e40e08bc905dd 0x119e13287548873 0x1dd224dc64111d5 0x76a1b8c74b06e2))) (q (q (w 0x2c9413244f9804e 0x1f34697451f84c6 0x943db453382fa 0x17963458eb48a6b) (w 0x1baa3acc06702d9 0xcca3b0c4dd09c2 0x302c3aa47a1858a 0x35141ce82f30f6f)) (q (w 0xc5c62e86728f9f 0x2f0410a855a8feb 0x3402405cc3704c6 0x3b423142938526) (w 0x118e120809281db 0x212e049806f033d 0x11042a384250bf9 0x131c15f8cd690d3)))) (q (q (q (w 0x10a4225488f85da 0x231e28e88b2912f 0x5ca467cb710b51 0x33c35048ed8492) (w 0x235629d88d4928b 0x255623e80a70dc1 0x1b824d9c1e104ad 0x2d5a243c487013a)) (q (w 0x27c026801703c2 0x6040bf825b04b2 0x212c04b49f38562 0x166418f8a149097) (w 0x27cc1cf4a158392 0x2740be49f38742 0x19d204ec0cf01f2 0x25dc177488f911e))) (q (q (w 0xc8c265888f07da 0x150a447c01d09de 0x1f1c0904a8189aa 0x1f1c04c4a9b82da) (w 0x43c04c4ab18232 0x69c2d6410f82da 0x110c22086e895e3 0x2d161bb8d44964b)) (q (w 0x39ea5abcad70f05 0x2cc1b04b6f8102 0xb8467f4b71853a 0x2dc5ed4b8198c2) (w 0xd8c4634b99828a 0x2f2611e878c918f 0xbbc17681cd1985 0x18a432f868897a7)))))) (q (q (q (q (q (w 0x2f8619082ec97bb 0x232a5fdc1cf0af9 0xc5417648cb8c62 0x30960a2853c9847) (w 0x24a2618c5a10c11 0x297c5c54c5d8252 0x32362a687be98df 0x211a674cbc714d1)) (q (w 0x22d2423c22900c6 0x211c113415982b2 0x211e091817e844f 0x14602885330ee5) (w 0x14ce2e28429130d 0x1dfa45ac1c11819 0x31942bb4d019d7e 0x992684cca11b5a))) (q (q (w 0x26245da4d2b842a 0xb8433b49899ca2 0x34be343859b1436 0x18a201dc03b0131) (w 0x3b926b3c2c90576 0xde47854d6d842a 0x269c6c488f69ae7 0x2cbc5fa83b09b0b)) (q (w 0x2c645964bf5843e 0xd8c28e816e9b13 0x3676060816c9b33 0x2a6d0c37d06b9) (w 0x2cba6d6ca970176 0x13da6ddc21106f6 0x29744b144f7803a 0x19bc3d0867694bb)))) (q (q (q (w 0x371e72f8bb28f43 0x151a6eac25305b9 0x13e41314ab99572 0x9c0ee44f984ca) (w 0x37f605e82a683bb 0xdcc700c0a10d39 0x9d41ce82d905ba 0x1a72707c3a104ee)) (q (w 0x87c4ba469d855e 0x388e2b786769c2b 0x5f409189dd05bd 0x38ee17e839c93bb) (w 0x31fa720c07902fd 0x12c3704e4f864a 0x2b9c48880a308f6 0x5f40bf80111d82))) (q (q (w 0x151c2a283df0252 0x2b9e20c84049223 0x398626884d30dd5 0x1a12734c52d0a8d) (w 0x155458b4e6f86d6 0x1c6e0c4871a9ce3 0x5f2739c21d19f5 0x155c47841898312)) (q (w 0x87c51f81cf15da 0xbf43b64e83843a 0x4dc3bc4e898efa 0x1a341404e918f5a) (w 0x10942ef42818d0e 0x3a86142834e9d2f 0x35726b9c3131ae5 0x1a1c421821106f6))))) (q (q (q (q (w 0x12bc23d845c9abb 0x121431f445d895a 0x3ab61b58e6f0d02 0x282a757c3db0791) (w 0x267c5ed4a0b8852 0x1f32758c009028a 0x87c1324eb581a6 0x474044811a9d7f)) (q (w 0x3b2e09d816a9d87 0x3b5e18a829105d9 0x29ca76fc19d0131 0x342c2d483bb07ee) (w 0x13da772c291053e 0x36f46614eeb8972 0x21bc2994eed85c6 0x1e4c51c878e90df))) (q (q (w 0x28e63c887990f2a 0x3be2777c18f0e69 0x12aa778c1850762 0x6040be807b061a) (w 0x1e6462d830d926a 0x33419f84fb1e3e 0x39c3438ef1001a 0x330c14f80ef05c6)) (q (w 0x3bfe66180ef0a7a 0x1ccc3ce84d70619 0x3bb477f8754861b 0x3bb673b8e788f3b) (w 0x335c23a848b0ce5 0x48c7788e469dff 0xa741488eff0a2a 0x39c0778eed053e)))) (q (q (q (w 0x3bb63ce82e31986 0x32162a28c850955 0x3be40be812318b6 0x334776868d0f1e) (w 0x330c3ce80ef01ce 0x156c2be8a389ddb 0x1a847304eff8fce 0x1eba782c131125e)) (q (w 0x1104782430d861a 0xc344c5892f0292 0x3be40c0807b02fa 0x1a2c3c78eff0eaa) (w 0xb9c066833f04f6 0x39c1718c9b001a 0xa7c776802d01de 0x5263ce86891986))) (q (q (w 0x353c13083510755 0x330c64d81490502 0x31c20a4c2e305ce 0x2d5c3c0430d885e) (w 0x296452f80f28f03 0x1ebe77586888f3b 0x1414e879d077a 0x342c2cf82e71ce6)) (q (w 0xa44171868b053e 0x4fc6724b578292 0x48c28a8a3898e3 0x334079801d02fa) (w 0xd74122808e9dd7 0x6040be80790246 0x3bac0758043033e 0x16842cf80cd1c12))))))) (q (q (q (q (q (q (w 0x31c42ac85cb0716 0x2d5c3398cd71cee 0x85c002829d04f6 0x10dc68585a10356) (w 0x1a2c739829f0522 0xe2e173814905c6 0x172e73b8d4319f9 0x52410e82e704c1)) (q (w 0x1d545abc1490102 0x31c0808a7298e3 0x382409f806702d6 0x5240c283ad1de2) (w 0x12d44c14a7385c6 0xb0e00281470586 0x29cc28e8e771cb1 0x125c06444b585c6))) (q (q (w 0x5cc0b886730216 0x19c148829d0b96 0xb8c0a484b5027e 0xd7402c80968217) (w 0x2a0c1de844b10ea 0x74079819f0972 0x7dc1d5810b0d12 0x1414e859d0b4a)) (q (w 0xe2c638824d0292 0xa7c14882e31a16 0x2f04261857c8217 0x334213835c896b) (w 0xa4408581ab042e 0x1dfa085ca730292 0x29ce3cb8745168a 0x1eba4cac9950f2d)))) (q (q (q (w 0x19cc338849307ee 0x14ec07947af95c2 0x335c3394a83803a 0x2a0c20585150f3a) (w 0xd41c7479d800a 0x156c25a8ee5034a 0xa44344800505ce 0x5241718c710216)) (q (w 0x2462541c38b053e 0xdec1228d43833e 0x2dcc2ac8a7f0356 0xeec1de844b1506) (w 0x19cc344801d19fa 0x934085835306a2 0xa44171838b18e2 0x133c50e4a7f853e))) (q (q (w 0x1e745ef8a7f143b 0x93408583530f5e 0xa7c14e814918e2 0x31c401a829105c6) (w 0x1e5c6a2877e806b 0x3bc400e868886a7 0xd8c01a837d06a6 0xe2c638824d0216)) (q (w 0x1542e5403585c6 0xd4c1b18e4b06ba 0xe2c3468e630efe 0x1d62085c0350292) (w 0x172e0c28e09027e 0xd743acc36306a5 0xe2c1a9479d8eaa 0xd8c5ab868d0eaa))))) (q (q (q (q (w 0xd40a4805906ba 0x1ebe01a868d1c4e 0xd4a53fc5230f21 0x2a0e1ae83631df2) (w 0x51c09f8bdf0fdd 0x133c34680eb1506 0x51c44e8a389507 0x2ad44c14c718ab2)) (q (w 0x31c45b98a390a2a 0x3cc27884f308ea 0x23942bd85591506 0x11d63aa8687000a) (w 0x33f4085849d0b95 0x2d5c3aa81491cee 0x23a085c0350d1a 0x4fc672806703ee))) (q (q (w 0x1e74472c1851c12 0xfcc44b479d8d1a 0x2d5c1c5879c912f 0x109c0a480350f5e) (w 0x1a340a480cd11ca 0x19d23cec7af006a 0xa7c13d879d08ea 0x52417382e3053a)) (q (w 0x42c01a8b570716 0x6146ad8e0888eb 0x3ac27380c91742 0x15dc26782c31472) (w 0x23a161c55b0cea 0x2f7c2a3479d830a 0x27b407981970f5f 0x10fc547844b077a)))) (q (q (q (w 0x15402d88750126 0x1e7400283d700c6 0x6ac2d2859d03ee 0x15403182c30cce) (w 0xd441ab82170446 0x1a34085847500b6 0xa7c13d80350d0e 0xb9c1718291053a)) (q (w 0x2f7a01ac38b0292 0x2dca079c147027e 0xfd2085c223113a 0x762034c00500d2) (w 0x342a0a4c2ef086e 0x104a161c3210b42 0xbcc2bc8187073a 0x52418e87550646))) (q (q (w 0xa4401a80050586 0x1641ae8363053e 0x67c034438b80b6 0xc742bc81ab0716) (w 0x1416181490646 0x2fb4148829f006a 0x2e040e78c128293 0xa7c10e843918c2)) (q (w 0xbba161c0350522 0xe2e01a82911a26 0xe2c1708d031c25 0x1d521c5c035053e) (w 0xb844218e0914e6 0x524161838b12be 0xbcc75384128873 0xc743aa895f030e)))))) (q (q (q (q (q (w 0xe2c21c82ef0646 0x52601a81490586 0x6aa161cd5d1a9d 0xd446a78291192e) (w 0xa4468f82c31e16 0x35cc6b442c38586 0xbac34388431a9e 0x35740d542c38586)) (q (w 0xb0c6a783190626 0x1a1c668801e8587 0x70418c8c0c8717 0x1e9c654873c8633) (w 0x10e63d8818b0a76 0x10e423ac19d1a7d 0x26ac0d544398d0e 0x66c3438d048f4f))) (q (q (w 0x10e621c875311cb 0x1d4c4f6c5231221 0x1d4c0c582c30efa 0xb0c3be843911ca) (w 0x6143438d3e8873 0x27843d34a739e1a 0x1a1c0c28c5314e6 0xc6618c81aa8f4f)) (q (w 0x1a1c66382bb0755 0xa5461149e18626 0x24c64f089309507 0x235c0cd89110e4d) (w 0x10e4343854509c6 0x1d543d383191262 0x24444728bde9223 0x1e9c49748e589f6)))) (q (q (q (w 0x3c544f087709223 0x1d5418c88e51222 0x11d478a47718586 0x148c2a282c30d0e) (w 0x155c5dc44758f4e 0x9940e782e1042a 0x283c39b48e584ce 0x138c3e585230e76)) (q (w 0xc6c4728c9911e6 0x73c121821505e6 0x22a413382650756 0x1fe218dc4390d0e) (w 0x1dc423a831b00f2 0x29ca18dc7550f4e 0x11d634381851356 0x10e678f84390e9a))) (q (q (w 0x1cde45480791d71 0x1dcc29d819d1a61 0xec439b8b330302 0x1cde34388a900f2) (w 0x1ad406a819d0e4d 0x5fc0c08d290a76 0x1e41d887370e82 0x11d43438f491152)) (q (w 0xc76161831d1496 0xc6c21c8687197d 0x322a18dc31d049a 0xc4c34382ed0576) (w 0xb0c0c288808577 0x33434383ab0706 0xc4c1d883130576 0xc6c18c42bb8d0e))))) (q (q (q (q (w 0x32da15dcd4f0576 0xcca161c83919fe 0x19044d4895b09e2 0x6940d4868b14ae) (w 0x7b444181aa8627 0xc6e3208c2e8633 0x73c5e08b7504cd 0xf641ee85f8863b)) (q (w 0x135c06b84ac8707 0xa0614086888873 0x11d60d581c1183d 0x24f2140c2bb0501) (w 0x15c44bb42bb8ba2 0x1ad601a82ee89e3 0x2a82305cc2f0c15 0xa7c354878b1d8a))) (q (q (w 0x38240318db88e4f 0xb0447a837f0016 0x1e6c3c784d50502 0x2a5447086890d16) (w 0xc7c62347379d8a 0x2a5411f87370356 0x8f4762855511c2 0x1a2434587270f36)) (q (w 0x1d141c089088e4f 0xbc45ce81ab03a6 0x24fc67580e7062a 0x1dfc14f87270e6f) (w 0x1e6c3c784d50502 0x1cda393c6890d16 0x1cde140877f053e 0x6ac3a2838119b1)))) (q (q (q (w 0xa043bf831f173a 0x135414087de8e77 0x1e44291879b0f1e 0x1c9e344868b0e4e) (w 0x1d1466c836315e9 0x1c9c3978771973a 0x1a2c3cd878f09aa 0x1e9e140877f0d12)) (q (w 0x50c47085c31b71 0x15ec2ab84fd0f22 0x71c0fa88dd005a 0x33ac140877f032a) (w 0x1f2e5cd8790832b 0x48c0a187df889a 0xcf416288831ac6 0x1e9c675878b032a))) (q (q (w 0x1c9c3978b9d0e8a 0xa043bf878f09aa 0x656344868b0f36 0x1e4439b85231411) (w 0x22f459c846b099e 0x1407782f1005e 0xa043bf868b053e 0x1dc2393c1950d12)) (q (w 0x1cde140877f09c6 0xbc439d857316f5 0x25e466380eb0d52 0x1c9c11e87370e5e) (w 0x1a2c14f879b032a 0xc6417841958d12 0x8fc14f8b851a9a 0x358c05d8a9511c2)))))))) (q (q (q (q (q (q (w 0xbc01688dc8e4f 0x1cee0138f3c8e6f 0x19a43cd84d90cb5 0x35042ab857b0afe) (w 0x1366397878f05e6 0x13643f387f30ea9 0x39c077872f031a 0x33ac179873711ba)) (q (w 0xa043bf87970e76 0x2f1c0fd8090831b 0x24241b1839a89b3 0x9cc17984d90356) (w 0x1d121cdc2810efe 0x2e7454484d98702 0xc8c0d58b3918b6 0x141cd83170cd6))) (q (q (w 0x1dfc3cb8ceb0e6e 0x7343aa81c7035a 0x654140818d03a6 0xe6c2ab8d408737) (w 0x654675818d03a6 0xe6e0ca89ba831b 0x6ac67f87270015 0x23441cd83170cbe)) (q (w 0xe6e0f6818d053e 0x316c0a78b9d09b1 0x15cc4cf84cb0016 0x6ac48f8d630aaa) (w 0xc5c335865f0646 0xe6c41c81ed031a 0xa043bf82e5053e 0xe6c14086908737)))) (q (q (q (w 0x8fc543439b832a 0x152c4c444d996e2 0x85c12386a9109a 0x6a426c800b029e) (w 0xe6c176818d032a 0x6aa32fc62f053e 0xbb40c6865f1ab2 0x197e0e4829f0736)) (q (w 0x22ca335c0910f2d 0x1c9e76287910a4e 0x3a4c33581fb06c2 0x19ae1b187950f2e) (w 0xe041b087270e89 0x53c1b1866b042e 0x358c2aa8aed0f2a 0x1dfc3cb829f123e))) (q (q (w 0x1d540e481ad0502 0x38241a9466b839e 0x2c0a783630702 0x197c32181ab09b2) (w 0x73c0e487550cd6 0xbb40c681950502 0x1d120a7c29f0736 0xd84091882f0312)) (q (w 0x334140877f053e 0x2c3f2879e8313 0x1c44139839f1872 0xd8c0c48e830eaa) (w 0xa043bf8797031a 0x53c14f839b05da 0xe6c1768ccf032a 0x1dfa0a7c18d053e))))) (q (q (q (q (w 0x333c1b1828113ca 0x6ac18f872f053e 0x333c1608189047e 0x53c46e8a3f05e6) (w 0xc620a7c18d053e 0xbc454a88e1047e 0x1a220c4c29f05da 0x276c3c8414f829e)) (q (w 0x6561aa8d06831b 0x152218cc1d11435 0x1ad4175439b89aa 0x197e0e3832109b3) (w 0xea2335c891023d 0x245c246b58656 0x1dc629d89168e4f 0x1ad23c5c68d1bbd))) (q (q (w 0xc5447a479f833a 0x1f960038aaa8f4f 0x30c23f3c00711a9 0x1a2c52b48918d0e) (w 0x1fde1dc87f691a3 0x1a246ac0091731 0x13bc4614069834a 0x239605e8b4c9187)) (q (w 0x10227ec18f09f9 0x69423440418776 0x18ae0cb862a88d3 0x8542f1881904c9) (w 0x8f6326823c9033 0x2f9221bc1a9086d 0x112402048f38012 0x11263478bf48083)))) (q (q (q (w 0x223a315c1410c55 0x13bc432488f81d6 0x2434189887691eb 0x91c2f548779852) (w 0x1ef60a387bc8bd7 0x23a484ce391a6d 0x1f5408c4911832e 0x1874262411980e2)) (q (w 0x24c61b78b4a922f 0x13c24adc8a9075d 0x39a435c43ed87da 0xc6c30344f18a92) (w 0x6a43e8868b048e 0x13da4c4ce5f034a 0x13de3128b070962 0x5b4030850f1925))) (q (q (w 0x1f8424b8549030a 0x10fc27b85570b92 0x1640344497899e 0x1f1c24b868889ef) (w 0x91c3038245047e 0x6940d487d10712 0x262433982811cbe 0x2b621c4c68b0b3e)) (q (w 0x104c5ef8543099e 0x14ec3ce84f0892f 0x1a2c00e8755092e 0x1c441c0824506c6) (w 0x1a2464d8e5f09b2 0x10fc1c484d903b2 0x694123868b0c0e 0x125430543899cbe)))))) (q (q (q (q (q (w 0xe2433882470cee 0x30bc30343898d16 0x3bca24bc68b048e 0x125c24586290102) (w 0x91c34586030cc2 0x8fc1328263039a 0xc6c33943898712 0x1a2c30383890d16)) (q (w 0x1c1c314431b848e 0x122e3208b668713 0xa0429d8e0913e9 0x13c678689f4892f) (w 0x992305c89f1d7d 0x36ac0054671913e 0x23fc2aa846f1226 0x182e3058bf08e23))) (q (q (w 0x8844268c451955 0x11bc25e800b0fa6 0x244c0d4864513f2 0x324c2e447d18aaa) (w 0x178c10a88190c0e 0x20663438d528fc3 0x261a426c10b17e1 0x14cc30345ed8bda)) (q (w 0x24f43c849898bc2 0x1184312862f0a76 0xef429d89870b9e 0x212e021884a927b) (w 0x61e0c2816f030d 0x278639980d30ec5 0x1ccc3d8888b0ec5 0xbc13349e58a46)))) (q (q (q (w 0x3a42648a098052 0x295e10e8b2e9497 0x1e0c16f8e391141 0x37fc3d887630302) (w 0x39941b1837d0b96 0x132452b80cd06c6 0x7452583d70016 0x172e29d88e504f6)) (q (w 0x292e1b189e50d05 0x3b740c283af1df1 0x2d242e58a4b13ca 0x18bc560838b0d0e) (w 0x14ec2308625093a 0x2c1c1dd89a311ca 0x1e0c18586588b97 0x268429187331e42))) (q (q (w 0xf5a525cef91dba 0x7407584c91412 0xeec2e582811496 0x18943178ac1160e) (w 0x2a2e5c53b08c2 0x1f74504c1cf18c2 0x292e2e5801d1226 0x99c76181f50669)) (q (w 0x1e9451643358aee 0x2aae7b1877f14e7 0x46c0c2819717be 0x2d2405a8335177a) (w 0x9ec583801d1496 0x189424e8ac11346 0xcd62e5853b08c2 0x18bc56089e51db9))))) (q (q (q (q (w 0x3be429d84610c4a 0x14c0ba4a4b866a 0x1d120a6c151029a 0x26fe3aa8413137e) (w 0x3b7255aced502dd 0x2b6619a8ef91582 0x148c3998a070ee5 0x244c5044a078826)) (q (w 0x2b644d08a070eaa 0x14ec19a8a4b0fba 0x13c219ac5cb1582 0x3c7476e44f18a76) (w 0xd8c3414a079712 0xce4525c3ab1413 0x2b0434389e5140e 0x172c29d86250c5e))) (q (q (w 0x281e23083350502 0x1a1c0ce8a09075d 0x2b660cc89aa9413 0x1a1c56c8bdf1411) (w 0x6ac1158b2a9413 0x24503801d1412 0x14ec19a82811692 0x24f423086250c5e)) (q (w 0x6c46ff43358b96 0x15e20d8c803043a 0x1a0c3d68bdf1032 0x1eac52b83630e32) (w 0x18bc48988030362 0x14ec49e84610c4a 0x6c64d183350b96 0x61477c80bf1e19)))) (w 0x172e725877e817f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(14,14966702233),(15,133605495619799),(17,8965959891371196465286),(26,1121499123834839191),(29,936859234150219911),(32,8892303533211192443049),(40,981886983817396246),(50,8670956099179688181899),(52,779210706667028619),(63,207175479470407686),(72,508942495175229478),(78,396347555681869843),(86,8117414157133615882380),(95,140750038958113),(118,8191327264458348617875),(121,102814740209757),(133,1080993118353318027),(135,544759209185847611513894019212),(140,532362579718464875734703906952),(146,224852074258438),(147,1841985993033531402),(150,837753097467387918),(164,77380439938290508061106315),(166,544759510679549847462451773586),(167,133605562474679),(171,15287927286549306779912201321480167450),(172,1116998272919207993),(173,16644980853),(175,7932924208295196278922),(176,869297543762387097),(195,66498004475290311619412001),(196,1094477526070411414),(198,14631010386),(201,4362469405),(202,986392234793754779),(208,8855491117546331652156),(209,222104838832168),(216,73450582474330967779999919),(217,544992186337779753),(238,1035927981531652239),(241,108807751488354105707528262),(245,846779546229514374),(275,599233709365912283562754015403),(283,1058448728716075162),(285,35062981316928900679999560),(286,1035949972367917177),(316,4132304886632685076520),(320,1581239),(326,282266651374322594358569009170),(327,34456525915544701768908806),(329,968375087236817043),(345,1094503917571096746),(349,63779258589275),(353,4685776416824698670783515229126811),(355,121508719665298),(385,292766414929133593),(390,111611974221965),(391,8855491099955487432747),(393,75264598474125005643235501),(396,1040455772226838663),(397,75264598474101915362189485),(398,1040455773099319471),(410,73450582474330967780049076),(411,1116998273120780440),(413,1116994424628682904),(425,1080969467712102432),(440,1035930179346415677),(449,62129655324743),(452,9003105598140916899991),(453,133605629862103),(454,136902150955161),(457,69822218379288215059660832),(461,66526292607008),(465,4464621008332886638617),(466,67103463585864089290883211),(467,52292351241498629002870918),(475,220457719136328),(501,7674710309364042915976),(502,131957033328807),(504,1153058407831904440),(506,6198826668279202939014),(508,1058470170803527819),(512,299615947176828843780154654738),(517,8191345281055344517259),(521,122607827943471),(525,58830449516621),(529,8486321991165344604202),(531,10402136086),(536,8855473088860211470383),(538,6346400623067902591112),(539,9187568552323835166893),(540,47833453879321),(548,8892389095555858817184),(557,122608499892377),(558,102158438020456770957393938),(561,936843841725644936),(563,11409670190),(564,6457139636505010094214),(570,8633913996644156039340),(572,824194469896388634),(577,5192913425823259307678022973710516),(579,28110329535413350150782982),(580,999919527894032538),(581,633900564712543781512793440455),(584,133605830647955),(587,8228216233061208260622),(589,9445854495651665715369),(602,8523413698176286384262),(605,8855473083357954695207),(620,1121499123901980838),(626,12483526706),(632,8228216233059396288526),(634,136354006221005),(635,779210706868437131),(636,1035927981598785704),(638,6107619353),(642,77380440032896890051510454),(649,8634076146574324023435),(655,1049465169229766826),(665,1062978719844090065),(666,8929224050653896237191),(667,8966117539351138853014),(700,842272097640358027),(708,47832447057934),(712,36271648864101102147436584),(713,108807751488354105707266086),(725,77380403125892995611984040),(728,105563586011200),(731,3948049129371794194446),(741,12886179901),(748,7584153677),(750,50582702751789),(751,33853944816841031007174696),(754,1121528813870317752),(756,106115422945437),(757,130307833036989),(758,8855495625552462184620),(760,140750441652377),(763,4464621020978478514208),(767,16711688345),(768,15906709713),(773,1058470171877269679),(789,8892317028064202793099),(794,869297544030822539),(804,297140974715045566830726447156),(815,1121499123834757255),(821,3732409073848838952774638649884808),(822,936833944040595592),(824,1058470168991449227),(828,116010826260627),(830,544983937785790489),(841,213856219643910),(842,66528171671602),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,34456636623030742931537938),(847,222652312666118),(848,224851335921670),(849,224853617901608),(851,869298094524833945),(852,1117026313418735794),(855,3318043),(856,282277532887434866873424109578),(857,119856968712225),(858,869298093518225561),(859,869297544769020057),(860,963856092365529116),(861,3187043),(862,56826413437437686706446470),(863,3186983),(866,3186987),(868,3285291),(870,67959114041414731755368597689827967020),(871,1121523865060548665),(872,3186995),(875,66526561099808),(876,36270136028414079079350296),(879,526983285789401168),(880,3099395317538511470598),(881,3252563),(882,218258695880776),(883,3252585),(884,222656742391880),(885,224306009833544),(889,3285323),(891,3285329),(892,4464621008333423632416),(893,3187027),(894,3318099),(896,1121502422168338592),(898,6899906534668695126150),(899,102266997989527),(900,4464634545524142047297),(904,9003105611887832391855),(907,1085494518957662409),(908,63779258589244),(909,35738087784477),(912,140753663402189),(913,2353039319907827473887442137153576),(914,36573880323514957748928556),(915,134156727279763),(916,132504104689821),(920,117659959230487),(923,1094484123408851079),(925,1094477526070321287),(931,11409645614),(934,66526628208672),(936,34759827421229969580310534),(939,133603548422203),(940,1080969476369145888),(944,224306345377817),(952,1094495670428688586),(957,8966104026351018393747),(960,65894353240215193989414934),(965,1121529912375124149),(974,78074721927201),(975,106115489931417),(976,633900564306647844700552495256),(977,1117024663345430617),(978,102265050898493),(979,100617461899411),(983,119857237065760),(987,127005942538286),(990,986391134678147211),(992,8929061902373466005673),(994,810744151469572235),(995,14832836817),(996,1094498968694833299),(997,14630404122),(998,50031738748950),(999,8523219982912391184416),(1000,5030644245775778653231108641431727),(1001,1094503917638443206),(1002,119311441690777),(1003,5906235457),(1004,544999334170386520),(1005,1035947773545725979),(1006,1094498968694874259),(1007,14631460890),(1008,9445818462456734146733),(1009,71334740879533037279838348),(1010,8486470650642897944723),(1011,1035948325248360595),(1012,463901001410535466),(1013,1040432130579177622),(1014,6936818046012461826194),(1015,85772108267608),(1016,828762948495417479),(1017,508942495779250208),(1018,9445854480806043885734),(1019,999917328266371207),(1020,50031738748942),(1021,50032141623310),(1022,481917598943272974),(1023,4464621016580431937568),(1024,1044962121572802695),(1025,1094477525801844870),(1026,544971292731129894),(1027,869295895233233053),(1028,35738087784496),(1029,8929264580848835207334),(1030,869297544769151136),(1031,128103306305670),(1032,109962371203209),(1033,999917328803635350),(1034,544997684231733304),(1035,6936818045462168944774),(1036,1085496168560713897),(1037,100065758937102),(1038,3691192334),(1039,9150566928847762833440),(1040,35738087784480),(1041,9150666051479267631279),(1042,9445854489604284416153),(1043,106115288629401),(1044,2176963522319282823190),(1045,120407060603014),(1046,707150362641645626),(1047,102814874558598),(1048,3099395317540793450536),(1049,127005875364010),(1050,1094495120471548102),(1051,96218878427275),(1052,1040432131183337622),(1053,1117010367546597430),(1054,9445854496201354182809),(1055,5192913426124863505728079415009431),(1056,213310893555784),(1057,1153027620029792429),(1058,103366643826827),(1059,10402136078),(1060,129205167055014),(1061,515043509718027865225952346246),(1062,8855495625552462045359),(1063,1094503917571162290),(1064,1085494517078286505),(1065,995408228329308296),(1066,842269348726947979),(1067,544997684231585830),(1068,16108069005),(1069,66196252509633430609363084),(1070,9445818460808272208006),(1071,999917329071677587),(1072,9445849990953869033640),(1073,1035930179346415643),(1074,1094495120471548039),(1075,842274297670213779),(1076,62127574745120),(1077,72846304000435343800713352),(1078,129206173802669),(1079,8855495625552462225580),(1080,481918149437284378),(1081,70728875764892618084179994),(1082,94018982731912),(1083,75264598474126657528004790),(1084,1153054011463368876),(1085,9445818461904763715753),(1086,1116998273120780461),(1087,8486484158686758821927),(1088,102265050628118),(1089,102816753819802),(1090,17833685210871661313736710),(1091,1918659564040838266886),(1092,32340684347767820887670790),(1093,66528238559257),(1094,481917598876090382),(1095,616567288431679163469495910553),(1096,1121528813333381289),(1097,9150639008432972570679),(1098,1116976274834137143),(1099,131957033410763),(1100,463924642386993199),(1101,12885401659),(1102,129207784136843),(1103,129207784038539),(1104,544971292731113504),(1105,96218408665131),(1106,8191340775256492564627),(1107,8191345281055680061587),(1108,103915594293390),(1109,517946946456313882),(1110,463901551636135983),(1111,34457559077345613054541842),(1112,905332938857848998),(1113,62129588371516),(1114,101167352111273),(1115,1094495120404332698),(1116,62129588273200),(1117,864776894657568827),(1118,999917328870465671),(1119,8191349782456284315798),(1120,16643727447),(1121,75263565325826098019377288),(1122,1116998273120706712),(1123,121508719370347),(1124,9445854495102983667924),(1125,544998782669357081),(1126,140750441898141),(1127,72544146395566073649102998),(1128,136905372631213),(1129,73450729886136376067539078),(1130,8634076146022420242579),(1131,140750441848992),(1132,136355885252797),(1133,58337054090517623562469515),(1134,1094477526070509718),(1135,633900564748860744026118471702),(1136,1094477526070542490),(1137,869297544030929050),(1138,8486475169636828995731),(1139,133605831188693),(1140,8966135555399117086874),(1141,1153058410180837545),(1142,71636972226331059042861204),(1143,118209782145162),(1144,1094498968359362743),(1145,1094495120404111499),(1146,9187573043827760636039),(1147,66528171720760),(1148,6107578442),(1149,517964540790104090),(1150,127007620407462),(1151,1099011915513651410),(1152,8634076146574324023500),(1153,35737886261277),(1154,8154397733216500940936),(1155,62129588420682),(1156,391843957598199823),(1157,102816485187731),(1158,136905372786896),(1159,9445602263833815261337),(1160,707149263667298440),(1161,1040455773166362759),(1162,134702725243050),(1163,74055672591455035493900486),(1164,7674746346958362968204),(1165,6107512858),(1166,3911052058430999183366),(1167,1099011914909311159),(1168,526956894557216800),(1169,62129655570505),(1170,1117026313418997970),(1171,1085497818096238760),(1172,47832447057946),(1173,136355549790400),(1174,1085494518957400233),(1175,6107627552),(1176,63778855542829),(1177,65289927079803932852248712),(1178,5905842205),(1179,1153027620096680089),(1180,8670987639222433071242),(1181,69521204589670402100478086),(1183,100616656593031),(1184,9445602263284059447449),(1185,48384350666807),(1186,1841985993033465862),(1187,16711925953),(1188,16712081630),(1189,56221766037669437796352171),(1190,8486502191785355919560),(1191,8633923006042299809964),(1192,140750441873561),(1193,999917878962176135),(1194,28110587807869520008265734),(1195,109413756493959),(1196,74962440756647601322213550),(1197,9445602256686251507854),(1198,544997684231815238),(1199,102815948316811),(1200,128108541304966),(1201,9445854489055267061929),(1202,8929264587446643253417),(1203,1121523315976364201),(1204,1121529913046130869),(1205,114358605643809),(1206,8966176093294126874824),(1207,1044962122311319752),(1208,1121530463808970968),(1209,517972784979566639),(1210,6899870506965013037088),(1211,1080992019110232231),(1212,1094492919233421465),(1213,8670969634721743126733),(1214,132506923557069),(1215,75264118773201901591347400),(1216,50031470288921),(1217,8191340772507713495179),(1218,47832514355250),(1219,1062978719844090060),(1220,9445818462457271369933),(1221,6107562016),(1222,869297544366366874),(1223,851278747542053002),(1224,35737819283481),(1225,136902151053469),(1226,131954280636463),(1227,122608500015261),(1228,136355885326525),(1229,508965587939500061),(1230,8633918497494601515146),(1231,1053958323832209555),(1232,136354072559709),(1233,133605831123122),(1234,1842020078497939466),(1235,224854490456104),(1236,9187573055923462799573),(1237,1153027619090071709),(1238,114358605643791),(1239,9150679551831715512498),(1240,105565598990369),(1241,256731570193645609),(1242,264944558653512676857186967592),(1243,6751801097942783492122),(1244,73450766923757856256327884),(1245,136355549790391),(1246,8523395679382683443335),(1247,8228072111274250371164),(1248,63777781850141),(1249,544998782937866269),(1250,1080993118353596618),(1251,8966198612941531087050),(1252,1842020078498062350),(1253,96218677207186),(1254,74962330121231253120090162),(1255,134697892724818),(1256,4169455099202062680104),(1257,1153027620029702304),(1258,3763460089243790032902),(1259,75264524655623515695136942),(1260,9445854480799935987769),(1261,10469728338),(1262,6936817975084229853206),(1263,103366642786331),(1264,981884784526180375),(1265,999917328870269063),(1266,9150566945344463994973),(1267,66528171884636),(1268,131957100355676),(1269,63779258589276),(1270,50031738748957),(1271,1121523315976626377),(1272,8966203116541158547657),(1273,292760367212527630),(1274,981886983817396238),(1275,132506722107585),(1276,9150679564477508780242),(1277,1094504467595583690),(1278,8191327264457341984921),(1279,122608499925149),(1280,1085496715363328157),(1281,1085496717980950733),(1282,544998784414605372),(1285,923349534779752584),(1286,9445854489602136907926),(1287,544998784414605404),(1288,8966104026352293486731),(1289,8670969634721742938251),(1290,1085494516071604377),(1291,999917878961627271),(1292,9187519004481060266153),(1293,127008761258150),(1294,119309897793628),(1295,8523395679932774531207),(1296,1089975025887764626),(1297,8929066404872709161106),(1298,8965964399368870273158),(1299,1058449279075721355),(1300,63475173277808086433841299),(1301,35738087718944),(1302,544986136809275424),(1303,1058452027854921882),(1304,1153054011261845705),(1305,999917878961135639),(1306,134704335314994),(1307,67103500542356449185382427),(1308,8929278100446696357938),(1309,599233709365912283561411625098),(1310,599233709365916789913845137612),(1311,1094477526137757862),(1312,121510733349021),(1313,14026506272),(1314,1121528813869301792),(1315,32038452888361113923944458),(1316,522480784196984851),(1317,1153027619827908700),(1318,8560329705972183711912),(1319,8929174493463661822102),(1320,1153058410180575321),(1321,101709188136992),(1322,6899861494274374975636),(1324,136903762043084),(1325,8523395679932774801543),(1326,77380439978847096849219753),(1327,136903761952921),(1328,136902150979737),(1329,1121529364297220297),(1330,1121523865061171353),(1331,8966117539901095518355),(1332,8929070911221921120426),(1333,17531343052985563827470346),(1334,128655746220065),(1335,9445854468161525776541),(1336,77380440032882037784887334),(1337,6862891423488451026976),(1338,9445854495651665469621),(1339,972895730300797011),(1340,842273747780214938),(1341,1004408832326344857),(1342,9445854489604351516841),(1343,1785949),(1344,66526628208720),(1345,1094475326912929942),(1346,140753663492177),(1347,103366643605651),(1348,8966176069101918019757),(1349,1094498968963309715),(1350,30238717460505),(1351,8191340771957957787802),(1352,9445854496201421283481),(1353,14831943740),(1354,1094478076094898330),(1355,1121529911972421813),(1356,779210707002572936),(1357,4239479217460481894408915371786376),(1358,819738705199775883),(1359,1121528813937164460),(1360,8966135536155247419546),(1361,134702725243034),(1362,8191340768109532520602),(1363,63228495716405),(1364,66528171753532),(1365,74960485203586612071907360),(1366,1842034374364004401),(1367,282268465021333457680875208744),(1368,66799055180945065252061320),(1369,36272091640008665385730100),(1370,544751652587908354480348020884),(1371,36271980932527024283156552),(1372,297140067983800882908891775008),(1373,8966176086144348250251),(1374,1121514516997619865),(1375,1121529913046376658),(1376,1121529913046393045),(1377,8966117539350199099539),(1378,69823804902845401920643094),(1379,851282596369686674),(1380,9445818447611649433760),(1381,133604757094517),(1382,1094477525197996179),(1383,1099011913835520147),(1384,17531416866987303042629638),(1385,1089990971155439762),(1386,9445854489054595588249),(1387,517963990832963606),(1388,1153027619090047129),(1389,73450471757835527735664806),(1390,819746951604134034),(1391,1121523315305357481),(1392,134706416558269),(1393,8228117154419027738777),(1394,4464639049123836264488),(1395,1486237360491945994),(1396,74962367014719950362837190),(1397,1121529363625943209),(1398,116009685147786),(1399,8375664078813198925959),(1400,1117024664621220021),(1401,9150404801464227528795),(1402,66524816048153),(1403,224854087524358),(1404,66524815990816),(1405,50581561876533),(1406,14905383578460452413472),(1407,1747432393037717551),(1408,222657211752454),(1409,1819489987075645487),(1410,102816485294234),(1411,133605831155925),(1412,11745411207),(1413,1058449279075868826),(1414,1094503917571219669),(1415,124807925784691),(1416,1085494518957334697),(1417,1094478076094881962),(1418,8670987648019666911370),(1419,1058470171877130378),(1420,1153027618821636249),(1421,122608500015257),(1422,1094478076094660755),(1423,103915324923954),(1424,106115557032093),(1425,1049453073125277836),(1426,222658688614481),(1427,8966176092743431536844),(1428,1121529913046163637),(1429,127005338452137),(1430,106115557187752),(1431,103366643802282),(1432,85768014135310),(1433,50029926785038),(1434,1121523865061097589),(1435,1103514961828012178),(1436,8191327264457341853834),(1437,100065759207472),(1438,75264524642108318028071063),(1439,9445849990953869033645),(1440,8523382168583801094294),(1441,864795044317855900),(1442,508942495175147549),(1443,98416425255046),(1444,8966135548799832473746),(1447,8486502191235264069766),(1448,131957099757660),(1449,1094498968963571890),(1450,1094498968963571893),(1452,73450582456316567458594962),(1453,8929066404873044705419),(1454,1040432681274695830),(1455,8523413684433464967302),(1456,73147133372170714242826386),(1457,131957301944492),(1458,1040449725651321031),(1460,31131758528153741401669642),(1461,164380478373928),(1462,517946396499173414),(1463,102816082665611),(1465,8855495625550381531290),(1466,127008760782983),(1467,66528171851832),(1468,8523395679932774949014),(1470,14631256091),(1471,1040455769877831815),(1473,1089992620221554834),(1475,32439284441130),(1476,127008761127081),(1477,9187564038827596390553),(1478,508965588342104111),(1479,8965964399368870363290),(1480,522480785875066930),(1481,35738087735338),(1482,129207784546474),(1483,164378196393990),(1486,5906112541),(1487,12886179928),(1488,14630453280),(1489,463901001343385614),(1490,48384350765111),(1491,936861433173614728),(1492,12483526683),(1493,77682450086326068823122067),(1494,10469703712),(1495,17531121683048928624328710),(1496,828762948696744074),(1497,103366643802285),(1498,131957099610154),(1499,824256600088977543),(1500,1117026313418776754),(1501,102816283992218),(1502,1116998273120755879),(1503,8191340768108727459987),(1504,1040455773099180166),(1505,1094503917571063974),(1506,1094503917638443174),(1507,102816753819818),(1508,74961887318285597900062784),(1509,127008760971335),(1510,995415378779332754),(1511,842269349196808334),(1512,1116978479696125980),(1513,6899911046515867697290),(1514,8523395679932774736007),(1515,833266548525547670),(1516,73450730043779953600913542),(1517,8634076146023963771018),(1518,9187573045476692795570),(1519,14631010397),(1520,1121496924475957398),(1521,8486321992267675230262),(1523,9445602263284059644064),(1524,6789163015433339715732),(1525,11745443979),(1526,12550791307),(1527,101716571005070),(1528,8670987648018593210506),(1529,842274846889312426),(1531,136902151053472),(1532,1099011912359174291),(1533,1040455772025577647),(1534,127008761045127),(1535,11745435783),(1536,96217066496134),(1537,11745247375),(1538,96218677297287),(1539,96218677321863),(1540,11745288327),(1541,127005942538415),(1542,101167352111270),(1543,1085496717980590253),(1544,77380440032895240448180391),(1545,633900564675690833456655663271),(1546,8670969634721742692491),(1547,9003105611335123452051),(1548,1121528813333184681),(1549,1103484724587069579),(1550,130303873360038),(1551,1053944579131539622),(1552,1053944579802652841),(1553,824258249557745814),(1554,1004420377198420115),(1555,7969898769480768733332),(1556,136905372827879),(1557,122608432824353),(1558,8228225256203448934566),(1559,16174973137),(1560,1153058409979445417),(1561,62129588469840),(1562,1117024664621359272),(1563,15503581319),(1565,1094503917571219657),(1566,1121523315976298665),(1567,1049453073729175692),(1568,9482747978299311702166),(1569,936841642433953932),(1572,517972787932479526),(1573,1117024664621293736),(1574,8117436690524915581076),(1575,136349643120727),(1576,136353804386393),(1578,3099395317541666005032),(1579,134704335896755),(1580,14362026009),(1581,14362542169),(1582,391845606865502237),(1583,1094502817254269082),(1584,11745411211),(1585,968376736571383955),(1586,128104850071694),(1587,136905372811433),(1588,30238516133913),(1589,71031291808897980798419078),(1590,999914576467411037),(1591,9187564038826791084185),(1593,1121531011081502901),(1594,50033618018336),(1595,85218325913682),(1596,9150562451642387767445),(1597,1085473625619144864),(1598,16175055041),(1599,132504104698040),(1600,73146875099735434166681735),(1601,6107144206),(1602,67103463356118930945212438),(1603,517972787999858726),(1604,1067481767030939814),(1606,9150638968851158327395),(1607,633900564749477784462659281063),(1608,11744370703),(1609,119860794843274),(1610,130304208887976),(1613,101167351849095),(1614,62129588420650),(1615,633900564749477784462659281046),(1616,9150666051479267508390),(1617,96217066496138),(1618,8965941876972686794890),(1619,9482684926257677164683),(1621,1080993118353195178),(1622,85222285721734),(1623,9150639029324163661929),(1624,1053937981793214605),(1625,1080969475900424344),(1626,1153054011328569487),(1627,981870491076845706),(1628,129204361732262),(1629,986394433816969373),(1630,9445854495651665453209),(1632,8855504637700055998634),(1633,842273747645841542),(1634,74962256293718160435437736),(1636,9445818462457674096811),(1637,9150679559526753444023),(1638,73448995856160251901526150),(1641,8966158069546815512711),(1642,842273747646120104),(1643,134706416476340),(1645,1116992770998689846),(1646,129205234262191),(1647,1099011914909573335),(1648,544999334170386519),(1649,8670969634171383144587),(1650,6899906535768945041562),(1651,140750441906333),(1652,8929070911222122463402),(1653,1094477526137757831),(1654,6899911046515666509959),(1655,34155253799430815851380785),(1656,418874351254077480),(1657,74961592165889465115672726),(1658,7969822195093433688212),(1659,1044962121572728967),(1660,8634121186418619629703),(1661,96218677297291),(1663,842270998598623371),(1664,136352328237113),(1665,8523238036351483216022),(1667,986391134476779675),(1668,74962256293718162515812518),(1670,103911969939548),(1671,1058472918575866025),(1672,517946396499173398),(1674,136901614297260),(1675,12214525975),(1676,1094495120404078731),(1677,14563901472),(1678,824254950418882710),(1680,14967038042),(1681,126456051392551),(1682,828762948898177171),(1683,119857236893723),(1685,129204361732238),(1686,8633913996085943459883),(1687,616563963369134864528970277043),(1689,128650578813027),(1690,1094495120403939478),(1691,47832514355238),(1692,151044402599570505968350543878),(1693,106115489857593),(1694,67103352950441142341681286),(1697,62871522182373698807464076),(1698,508942496047685664),(1699,35738154885145),(1700,986391133134340230),(1701,517976086736068650),(1704,1819518574713471015),(1705,1153054011463360681),(1706,968358042658816138),(1707,118207768879242),(1711,257522661627163368079881732167),(1712,136901614207129),(1714,1121523314097250473),(1715,133604757184693),(1717,140750441783453),(1718,1058470169931014317),(1719,864793943195303969),(1720,96218609991815),(1722,27179851848),(1723,1094477525802148006),(1724,297140974715081600574473838641),(1725,1094498968963342483),(1726,4362567736),(1727,90068884532268669761585190),(1728,8043627195683594010770),(1729,27381178440),(1730,2454458798891716173517393928585256),(1731,1040432681274515591),(1732,9445602264383772426393),(1733,6863017558368784269427),(1734,222109000056931),(1735,62129588215840),(1736,2434168959531839577024731210448940),(1737,100617059377291),(1738,10847144907794660253719),(1739,74962256293718159898493070),(1740,5903665253400881897533),(1741,1094492919300546707),(1742,66496823744058005826723980),(1743,6936696433977169445003),(1744,869297543829495962),(1745,116006262300770),(1746,8966117539901095764115),(1747,11745411218),(1748,15772016779),(1749,129207784300683),(1750,75264598230903135491145862),(1751,9445849990953801924781),(1752,106115221422141),(1753,418874348972097542),(1754,4464621032524961185832),(1755,6936818045460759527558),(1757,106115422871725),(1758,101167352111239),(1759,6789108968389319221384),(1760,213858971246598),(1761,999914576064487513),(1762,14026473504),(1763,9187564043223696793773),(1764,1085496717511073962),(1765,116561924006025),(1766,2213875032562933694490),(1767,91812912316438),(1768,1058470171944280203),(1769,1085496168560468137),(1770,2066283061176164335631),(1771,11745411087),(1772,1153027619626918041),(1773,96218677100583),(1774,101708516966422),(1776,213858702778378),(1777,6936682921528952782988),(1778,132504104640691),(1779,34155253821948813988233265),(1780,162181455118376),(1781,73751411801025943633633433),(1782,9445854489603546218649),(1783,508942495980576800),(1784,544965794837422121),(1785,265742617940451370),(1786,1277985),(1787,2029367053930761338907),(1788,14905478146905801613352),(1789,2176950012070290743302),(1790,1089987120515678387),(1791,7785373756),(1792,34456525915544702910005271),(1793,3911169165217732329512),(1794,222654258888719),(1795,9003105606937009897652),(1796,12886179873),(1797,133596770172987),(1798,8966176092743229816966),(1799,282284483509808785101831847968),(1800,101709188128800),(1802,8670811983985437507616),(1803,299615947213726825630455423008),(1804,91816201084998),(1805,140753663484105),(1806,517972787932512298),(1807,123314861323729655803740198),(1808,297139463151911136130586968102),(1809,77380439974341297527259303),(1810,2398310943704054120463),(1811,1572897),(1812,126456722931745),(1813,6789163013784072274067),(1814,9150404801458388541468),(1815,98409981984790),(1816,103916399558813),(1817,11141234734),(1818,7084391996402779259034),(1819,7084252352372630093856),(1820,3288653839),(1821,544971293066715168),(1822,27202970889757340920266758),(1823,66497856869826268782346380),(1824,9596829722),(1825,130304678666394),(1826,66497856824778177679360139),(1827,10133700634),(1828,1094478076094881946),(1829,10469515325),(1830,98412129615927),(1831,1085473625686319257),(1832,16108044397),(1833,761196308224655500),(1834,842269349062525062),(1835,842267148361449518),(1836,9445854496199273054240),(1837,1058448728514674823),(1838,1278045),(1840,224306345467980),(1843,9445854494553362194604),(1844,5368971293),(1845,1049439880529387670),(1846,63228026216477),(1847,59379802447931),(1848,8966176092743498285194),(1850,418874352126631976),(1852,77380440032884794013974680),(1853,102816082665614),(1854,105557143191584),(1855,47834124779545),(1856,1085496717980688557),(1858,100617059377294),(1859,851283145454321821),(1860,9150449853946866901047),(1861,463901001410535438),(1862,8966090515553142882451),(1863,1040455772226789511),(1864,1080983769819512859),(1865,851283145454321692),(1866,6899906536868456636566),(1867,33853944816850376856010792),(1868,1116940540706218016),(1869,8117414164280642871450),(1870,1153054009718284457),(1871,8966090515553142907027),(1872,517946396431958042),(1873,1053905541703458854),(1874,134702188167317),(1876,702628068497825824),(1877,66524816048183),(1878,112434528956207939050758196),(1879,1468222412562161670),(1880,8634076146022420430995),(1881,409863304178425888),(1882,409860005374984217),(1883,981902378725490711),(1885,119857237680263),(1886,160949132097950102775195287562),(1887,129205167054990),(1888,50032946708506),(1889,7969822186296669536399),(1890,120409073868934),(1891,1153054011463368893),(1892,87970326577233),(1893,56826413324833400558870668),(1894,134702188298408),(1895,119859250946183),(1896,837769592356388891),(1897,128657491050589),(1899,842273747780182166),(1900,1080899648656629792),(1901,1080959572443095072),(1902,136349643145248),(1903,936854835633946760),(1904,9003105606937009922230),(1905,9187577549626411516057),(1907,986403777450582091),(1908,990912328102002771),(1911,126454038577185),(1914,102265050841121),(1915,4243233079294842822703),(1916,12886147105),(1917,1053970413627695142),(1918,614090803558139169737283010694),(1920,67405547493827958780666004),(1921,66528171491357),(1923,119859250954267),(1924,9150639005137793646639),(1925,122608500048056),(1926,10470228001),(1927,16644243545),(1929,1117012566838542363),(1931,1094503917571096749),(1933,1117012564825538592),(1935,14966014038),(1936,1117015313335664729),(1937,140750441906209),(1938,131957099561020),(1940,136349643137056),(1943,132504104665248),(1947,119859249938454),(1948,981890832444096544),(1949,702620369701691418),(1952,601711403312841325522302951578),(1956,1153027619828375709),(1957,8191340772507913551894),(1958,136354274148384),(1959,8117414164280642871444),(1960,1117026313419038930),(1964,119859250430034),(1965,119859250954322),(1966,106115221528733),(1969,1116994972639232050),(1975,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570460 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c2be802b0991 0x279405f8edc927b 0xcd414f81b1003a 0x268c56086250c5e) (w 0x6c629d868708c2 0x2d7c0e285791e35 0x249440184bd0afa 0xa7c05f81b10a76)) (q (w 0x71401143358d0e 0x189433084c88047 0x12c4310867293cb 0x2d7c6dd833313ca) (w 0x28640d586870aea 0x281e151829f01e2 0x67c10b84f706b9 0x210c78687550eb2))) (q (q (w 0x16542b8866318c2 0x36ec3d047598d0e 0x12f43128759149a 0x200c2bc8a07096e) (w 0x1a1c19a8a190356 0x2dbc4014335853e 0x8c19a81ab003a 0x5ca011c335003a)) (q (w 0x38ba19ac06f0702 0x1d7c2be81ad01a6 0x741e9872f053e 0x1f2a011c0231226) (w 0x11345dd85798246 0x7c40d5862d0a76 0x18b425e85750afa 0x5b478640238046)))) (q (q (q (w 0x2df43e54759830a 0x14ec011862d089a 0x19b633681728f97 0x3d8c7258bdf1459) (w 0x924300896b0cda 0x14ec3aa84130716 0x38247548f628c03 0xa043aa841317be)) (q (w 0x17c125466d8a76 0x1ac1c5860102e6 0x2bd4397406b8cda 0x13dc55a46018f36) (w 0xd8c300496b830a 0x1a1c258867300d6 0x6c4064880f0826 0x6ac0e982e10016))) (q (q (w 0x7462b87550392 0x11bc152857d039e 0x1f2c13d84bd0aea 0x130c177406b8046) (w 0x15f62bb857d0cc6 0x1a1c25b85710ced 0x15d64f285748c03 0x15f417382e10c02)) (q (w 0x1f2c0d8864b0c4a 0x13c22bec06b0c4a 0x22a41c289e580f2 0x97c043824a940f) (w 0x92e1a4876e810f 0x5cc3b78d27069d 0x21c13281fb0482 0x2792043c53b0716))))) (q (q (q (q (w 0x3254124826502e6 0xccc50383af010e 0x21e0ea838b0d0e 0x38243b788210efd) (w 0x7540cb8ab483ab 0xbcc1c5808714ca 0xd3e10a8e70810f 0x12dc2b880870c01)) (q (w 0x92c44d876e810f 0x2340fd823f075e 0x99c039843d04c6 0x10541c58687183a) (w 0x3cec3ca424b8a76 0x15c629d876f1a4e 0x5cc1b1818506a5 0x1d40b68f490c03))) (q (q (w 0x1a1c12587550ae2 0xeac42540758716 0x225c11f801d010a 0x1d478b8e71069e) (w 0x21c2bb85950cc6 0x27bc0d583bf0aea 0x2bc05a89251432 0x2d2400380090922)) (q (w 0x9ec03586250afa 0x14ec34380230f96 0x227c1f540238362 0x91c64a83ab162e) (w 0xee41f883fb130e 0x7434381a50b52 0x1dc21d85c480d7 0x67c5918875061a)))) (q (q (q (w 0x745ef8a4b03ee 0x1ac0d58cab10de 0x8c34385050cc6 0x2fdc77c40758a76) (w 0x92e40d8087830a 0xd3e0388859130d 0x27821f8c0790126 0xfc412545718a46)) (q (w 0x21bc0d581f700ea 0x8c29d801d00d6 0x1ae34385050cc6 0x6ac03ac21509f1) (w 0xfc640d80870497 0x15d675287c90195 0x1eb43bc87fb0f11 0x47c0cb85748afb))) (q (q (w 0x6c41f88d57023a 0x1e434385050046 0x7c40fb8c6518c2 0x1984331806b0496) (w 0x1ae34385050046 0x10ee21d842f0b89 0x2e5410a886f135a 0x14ec343867714b2)) (q (w 0x1f2e5f7824a8aeb 0x15d4275881104cd 0x1e43e58677104a 0x20941f845758d0e) (w 0x239431643f18d0e 0x17b41dc8ca308de 0x8841f886650f96 0x15d412581a51956)))))) (q (q (q (q (q (w 0x1a1c28280230a76 0x21c4d6881a87e3 0x17b421d886f03e6 0x15122bac53b034a) (w 0x3240b98bdf0eb2 0x252c151835106ae 0x19dc26784b10c5a 0x32ac2f6843b0aea)) (q (w 0xe2c29d8687034a 0x15d61f8801d0362 0x2d240b9844d1eb5 0x1c76787598192) (w 0x740d8838b0a76 0x21402180928f97 0x14cc4c383b90f96 0x8fc10d82410486))) (q (q (w 0x14ec0d5801d0432 0x15c12387588087 0x171c004810b113a 0x6ac0218b170b9a) (w 0x1ac1f8801d0aea 0x1ae29d81b10716 0x2fc21d81731e35 0x8641ab80c90bda)) (q (w 0x213458b898f003a 0x2494703846f0216 0x1a1c03586a90c96 0x1ae0d8838b0a76) (w 0x8641f8c65f0355 0x247c58b800b12b2 0x2522bac10b053e 0x227c0b98759833e)))) (q (q (q (w 0x8941c3843b113a 0xa041c5886f0bda 0x1f742ba801d0192 0x14ec0d8802300d6) (w 0x67c1dc89188f97 0x14ce0b98533130e 0x86c120824302a2 0xe2c3e581a5047e)) (q (w 0x15d400e80c90502 0x6c4011806b0fba 0x67c1fa45758a76 0x227c02b824702e6) (w 0x171c0d28005113a 0x15d46558b170b9a 0xe2c29d801d0192 0x1ac14087dd0362))) (q (q (w 0x3a1469581aa8aeb 0x213403589f500f2 0x5423e5c53b0aea 0x35b41c347fb913a) (w 0xd3e1a781729023 0x3241a781870f95 0x1f743fd81b10716 0x15d429d884d1022)) (q (w 0x2c5a3e5c06b0502 0x1fee10a86718ce2 0x3ac408cd1d0356 0x14ec03585750f96) (w 0x21344088e0680d7 0x20c7424575803a 0x85411081ab0016 0x14ec4268e070ce2))))) (q (q (q (q (w 0x1ac317862508de 0x2f7c7868edc8ce3 0x8944c7835702e6 0x1d623e5c38b0a76) (w 0x381c1408387069e 0x1f2c085889d113e 0x6ac2f688eb0876 0x189c3438cab10de)) (q (w 0x12fc2ba80c90962 0x189423781b10a76 0xe2c035862f0ce2 0x1a60cf80688877) (w 0x171c1408247069e 0x227444f821b1c0e 0x12fc2ba80c90216 0x189423781b10a76))) (q (q (w 0x10ec1c5806b0c5e 0x3b3c1408532869f 0x86402182430482 0xd3c58b898f0016) (w 0x324338843b034a 0x189425f846f0aea 0x14ec035862f0c4e 0x102021c1b10716)) (q (w 0x6c41df8a59079e 0x26244c385e30356 0x1ae29d80430d0e 0xd3e23782a30c59) (w 0x24941e784b10081 0xd3c005806b077e 0x6ac0d88b17044a 0x1a1c4c489870bc6)))) (q (q (q (w 0x102035c0430a76 0x29f2020c4b1097a 0x168c020892514b2 0x178c0d581b1077e) (w 0x14ec3438989130e 0x1041df42258086 0x261c2f181ab0362 0x10c29d86871312)) (q (w 0x296442e84c88083 0x8940788041124a 0x1400483bf0b46 0x8c0d8801d00d6) (w 0x26244c385e30356 0x10629d80430d0e 0x192c035cc2f1861 0x10430581b11c0e))) (q (q (w 0x26244c385e30356 0x89629d80430d0e 0x99c6c987dd1945 0x6ac02082250382) (w 0x1a1c4c489870bc6 0x39aa020c0430a76 0x249425f887903ea 0x10e0d2868718ce)) (q (w 0x12fc49280871e6d 0x28fc17780cd01d6 0x1e42043c1b10a76 0x104c77c876f1d66) (w 0xc8466584750eaa 0x8960d28281063e 0xf3e3b78e271db1 0x61e0c2814d030d))))))) (q (q (q (q (q (q (w 0x10ee3aa83cf0825 0x12fc46944bd8502 0x71c0e084bd11e2 0x6c402080430046) (w 0x71e56d88f08087 0x12fc31682e3010d 0x89417740878086 0x10429d8043010e)) (q (w 0x21e6a2857c8087 0xa043ee8da70875 0xff43f14225838e 0x2184644801c87fb) (w 0x6ac4688687067a 0x10401181b1044a 0xbbc0e380430502 0xcf602c8150844b))) (q (q (w 0x61e14081871e6d 0x104c4b58079010d 0xfcc3aa8b4707d6 0xc6c11f85a904c6) (w 0x8c1c5818706c6 0x3340e382810a76 0x10c0d587dd0192 0x18b41718677101e)) (q (w 0x6c425f89250972 0x89407780eb0d0e 0x21c7048050810f 0x14ec0e38225019a) (w 0x12fc31640878502 0xe843bf418785ce 0x73441b800a838f 0x6ac31789bf044b)))) (q (q (q (w 0x21c02187dd0c4e 0x125c03c853b17be 0x73423481aa85c7 0x12c462b86730cda) (w 0x1e4140819f0d0e 0xc6e170827b092e 0x1d5420988d1079d 0x24940d5822507d7)) (q (w 0x125c03c82e30636 0x21c02187dd0362 0x188449d42258502 0x2af4277882507f6) (w 0x1a1c32583231186 0x7340c380230362 0x189a171c087003a 0x734171831b999a))) (q (q (w 0x10c3ee8225003a 0x1f7418d4225810e 0x21c00e81cd0086 0x18844b084c885c7) (w 0xc8c55e84ef104a 0x740e682e30c96 0x61c01181b10d0e 0x84c0a842e3810e)) (q (w 0x1bc454826502e6 0xfac109c1cd1802 0xa041c5853b0356 0x32411280870086) (w 0xc6e3ee81b105c6 0x5cc1238861079d 0x1d540ec84131d9e 0xa04343806f0426))))) (q (q (q (q (w 0xb8c064831b0356 0x8c0d8838b044a 0x21c02187dd0a76 0x62422685788087) (w 0x21c0c3804311e2 0x24443d740438a76 0x9043ce83fd087e 0x1e840d284f90486)) (q (w 0x35ac3d74087834a 0x10fc0478185010e 0x13e4121824107fa 0x69429d838b0d0e) (w 0xfcc23184f8810f 0x2d24258808712ee 0x39ec703864b000e 0xbc29d8005082a))) (q (q (w 0x75c0ed8021004e 0x8c0208043034a 0x381c32588d10362 0x75c0ed80271cf6) (w 0x69402180230362 0x61e248833c810f 0x27d403c83cf1c65 0x14ec4688e090efe)) (q (w 0x10c703864b010e 0x8fc1d541d78362 0x1a1c00e832f04c6 0x84e75a872e83b3) (w 0x99c3aa88730f22 0x3c343b78d2700f2 0x14ec0eb81d909e2 0x381c32580870082)))) (q (q (q (w 0x6020ebc1b10086 0x27fc0eb422593c2 0x5cc057862c85c7 0x98c600823f08de) (w 0x61c1c5806f0106 0x75c04382670a76 0x32405787c8810f 0x12443ef8b488193)) (q (w 0x61e021853b0246 0x1bc0c386011569 0x743aa80c911a2 0x192c0eb82e3010e) (w 0x10c0d8838b1c0e 0x61e19a819e810f 0x348c39780d313b9 0xdec10887550ebe))) (q (q (w 0xe2c0c2818711c6 0x32404380430046 0x1a1c4e941878362 0x10f401d83be83af) (w 0x2c20a8547087e 0x2f7c1ae8241042e 0x1e440d403b9e1a 0x9142a3843f012a)) (q (w 0x29545ef8f0d0076 0x1041c58e43030e 0x21c1a780430a76 0x52a01dc1b10192) (w 0x61e1c0809589ee 0x21c1a780950075 0x14ec0c38f4f0a76 0x324043834f0716)))))) (q (q (q (q (q (w 0x1cba04ac03b0362 0x614064c75f151a 0x10c01d8123012a 0x25610884f88077) (w 0x694043803b003a 0x7201dc0430046 0x1cba043c34f1b4e 0xab41474187903a)) (q (w 0xa3e16f82dd048b 0x1cbc0c780d302fa 0x18340c3807b00fa 0x1d543af8793036e) (w 0x21c1a7833f1b4e 0x3c92043c0230086 0xeac1b181f110f2 0xdf45ef81ed0d0e))) (q (q (w 0xb8e34381ed0756 0x1104221848118a9 0x15145a88f250efe 0xb8c3cb8a7f0a8e) (w 0x1a1c0ef81f110f2 0xec471342e38356 0x6ac0c2868703da 0x10429d808705c6)) (q (w 0x248c3d440878076 0x1dcc1b7836d1062 0x14a429585d10e32 0x77c5a88ed30a46) (w 0xb8e29d81ab0f2e 0x192c1718c670355 0xec0438e070c5e 0x8c0d880410086)))) (q (q (q (w 0xefc6178e9c8047 0x3ac68e403b8d0e 0x5c47044041803a 0x6443c64043830a) (w 0x6c6744875a810f 0x1da43c482fd0f85 0xc6e5d981aa85c7 0x14c2e4842f0821)) (q (w 0x274c77c42498492 0x7434380c9030a 0x6ac1ae81230636 0x262c790431b853e) (w 0x10fc05f83358a92 0x2ed43438c290c0e 0x8441218557003a 0x152c18d81fb0432))) (q (q (w 0x1fba18dc0230356 0xccc76e868714a2 0xfae29d8e0917be 0x98c0138b6f0015) (w 0xa8c1f5801d1152 0xe0430f8351053e 0x8c0d5831b06f6 0x13242778d428637)) (q (w 0xef431483d70c96 0x104465b846f0772 0x3aec030800b1926 0x9241bd838110da) (w 0x14ec10c855506b2 0x8c0d5831b1776 0xd6404283a68493 0x67c1a98363108a))))) (q (q (q (q (w 0x14ec75d801d0eaa 0xe9e0d5831b1776 0x8441ac8e411151 0xc6c5dd8123074e) (w 0x391c26443a78356 0xfae34386730c3a 0x133c52c8dc50879 0x90400e833307d6)) (q (w 0xd641e982110486 0x257c1c0882f082a 0x2eec0918313074e 0xe2c0d5831b0a76) (w 0xc4e01182490aae 0xcce33284b10c51 0x2eec60b8d6b0295 0xdec29d88451b76))) (q (q (w 0x2a1c56e43a78d0e 0x290a1f5c4c90af6 0xefc417843d17be 0x198c1f583cd07a6) (w 0xccc1d3861d0c82 0xd6420a82430482 0x210c1bd801d108a 0x2eec34383131b76)) (q (w 0xe2c0d5831b0a76 0xc4e01182490aae 0x3be400e80831cf5 0x2eec0c281d71ade) (w 0xe9e24a864a83af 0x11bc2b986290992 0xe040a58cb704c6 0x14ec1088cff06b2)))) (q (q (q (w 0x3221f5cbbb0046 0x75c18983eb003a 0x6ac18d8bbb0246 0x32601182490aae) (w 0x22cc3cd8a450f2d 0x1e543978e4b15ea 0xb0c00e87550826 0x334c4178bdf1c12)) (q (w 0x14ec5dd80c90502 0x9242ab81ab0636 0x33402840c98046 0x15cc005846f0992) (w 0xccc13387c5186e 0x13c478580790672 0x6ac0648281140e 0x92629d80230aae))) (q (q (w 0x13bc0ec832f1c45 0x40c74641d98d0e 0x1a1c4ad87c50016 0x1e44fa41038356) (w 0x74458d81030587 0x155c29d80c90ae6 0xb0c13341038046 0x12c427489ae8627)) (q (w 0x32408183128637 0x9240ec831b0a76 0x35ac01185570356 0x92a081c1ab0d0e) (w 0x8c08181d98aaa 0x84c3af41038502 0x34c79b42138502 0x1dba124c75f0e5e)))))))) (q (q (q (q (q (q (q (w 0x1d6a109c7910426 0x922096c7f9025a 0x32429d8103003a 0x27fc3a241038502) (w 0x3a7c005424b8316 0x98c01380810ae6 0x7418d88a909f2 0x8fc1d88281065e)) (q (w 0x1a1c0818185075e 0x27fc78680230356 0x6aa013c1ab0206 0x14ec16141038496) (w 0x133c08987ee8497 0x99c78585730992 0x155c125895b1152 0x188c0d5868703b2))) (q (q (w 0x32415280b50046 0x2f7c08180270502 0x7410940278a76 0x40c064853b004e) (w 0x9e0d586871ad6 0x1dba081ceab0f61 0xbd455641138eae 0x44e089879083b3)) (q (w 0xbf441042138a76 0x32401381128497 0xdac6a340278a76 0x1d7c3b7877f0e5e) (w 0x23bc65282f08193 0xb0e01381c11d0a 0x27d2189c0e51b7d 0xcce1c78e0919ba)))) (q (q (q (w 0xce610f882f1599 0x1dca112c7f90449 0x14ec77c8225025a 0x24cc03887d4825b) (w 0x4b401e8197015a 0x14ec1998339070e 0x2c16181a50716 0x4b60138da917fe)) (q (w 0xc4c112cef90491 0x9c0f781ed0a76 0xf5c50e84c88493 0xcce29d8bdf0772) (w 0x24c26483e90895 0x39419980770faa 0x7bc1248435033e 0x4b403c8ebf04ce))) (q (q (w 0x11bc1618555034a 0x36a40118bff0016 0x65c4994077804e 0x18242e0851e8127) (w 0x24ca096c6870c0e 0x61477c803d0faa 0x39432081588493 0x1e0c264849f1042)) (q (w 0x15244c584cf0ee6 0x11bc013838b0492 0xeec1eb853b0186 0x30e0138bff0076) (w 0x1eba124c4e70935 0x2cc77c82370186 0x14ec47284c901ca 0xeec1eb800b08de))))) (q (q (q (q (w 0xec096843f17fe 0x8c2aa807712fa 0x30e0138da90586 0x133c2748ef90a91) (w 0xec096843f0186 0xb0c2aa807712fa 0xee0138da90046 0xec00e8ef90669)) (q (w 0x9c124806a80ef 0x1e42035c0770d0e 0x14ec77c80779e52 0xec00e85a10187) (w 0x1ac21f8609004e 0xbec707406b8d0e 0x1d7c3cb8d230e5e 0x32419f877f1df2))) (q (q (w 0xe8c3cd40c98c1a 0x322096c7970e5e 0x743aa80230aaa 0x30b2064c06b0076) (w 0x92634388eb1822 0x187c5f0883f05d5 0x8c3438d150492 0x4b2124c027034a)) (q (w 0x1d5400e84131df2 0x1ac06482490076 0xf3a01dc0230aaa 0x11d43aa84131aa6) (w 0x7240d2868711ba 0x9c011803b0aae 0x318451f843a80d7 0x23bc2bd859903ea)))) (q (q (q (w 0x9c0e4806b0986 0x1ae011803b0aae 0x19da064c53b044a 0x1a1c2ce8d65096e) (w 0x1dbc6eb87f8825b 0xc4c00542258f22 0x92661b803d18c2 0x30840e282251c12)) (q (w 0x9c29d80c9003a 0x326011803b0aae 0x71470482491df1 0x15b418d84c8844b) (w 0x35dc00581f908de 0x355c0648c37007a 0x155c01381c518c2 0xd6a124c0230076))) (q (q (w 0xb0e6be8363108e 0x99c03c831b8efe 0x8940e280c91aee 0x8c013803b0aae) (w 0x896035824902b2 0x2c0498e090635 0x33e403c84b71006 0xcdc1338c610af6)) (q (w 0x89417981f503e6 0x9c0e280c900d6 0x24e011803b0aae 0xcc477c88471c69) (w 0x714096826700f2 0x12dc475861f0192 0x9c01d85571aca 0x89601180930d0e)))))) (q (q (q (q (q (w 0x28941b1839d0efd 0xcc477c82f3044a 0x167467c80c9025a 0x155c01381c50126) (w 0x32ca049c0230076 0x20640358093003a 0x9c01d80230aae 0x8c22d80268047)) (q (w 0x1ae0c7872e8077 0x2fc1b18e0b0e55 0x1a1c0c2818f075e 0x37fa049c0230076) (w 0xeac31780bf86c6 0xcb449784cf11d6 0x1a1c013803b1dba 0x1e4429180930046))) (q (q (w 0xdc08c40238a76 0xe2c1bf8a2502ea 0x65c01180c5003a 0x6143218076804f) (w 0x67416282c9075a 0x1a1c16483ad0a76 0x1da01dc023058a 0x3ce2049c72f031e)) (q (w 0x12c46b383ad030a 0x24c3c58327099e 0x24e011853b0d0e 0xa641bc8bf91b01) (w 0x11ec05188ae8193 0x27d40bd8ec10a02 0x24bc2a383df00a2 0x18342508d210233)))) (q (q (q (w 0x1a1c6ec80c917be 0xec049853b0046 0xec0c288d68077 0x48201dc0230d0e) (w 0x47a049c1170972 0xaf431484b1097e 0x24e01180930596 0x204132821d0225)) (q (w 0x3262ab8c370016 0x13e410f81190f21 0x69c30684a10e22 0x7401d8e090046) (w 0x2b3a089c53b17be 0x322096c02308de 0x7401d853b0226 0xa6455540c9825a))) (q (q (w 0x8c064862704f6 0x14ec5ef803b1c12 0x3241948ee28193 0x4643d840c98046) (w 0x99a089c77f14e6 0x155c2648ec30ae6 0x3604237834f01ca 0xafc30684a10226)) (q (w 0x133c16482cb058a 0x743218bdf0a8a 0x382401180c90a76 0x76c13341138076) (w 0x47476180370233 0x44c3e88da91aae 0xb2c5ef8545099e 0x740648643058a))))) (q (q (q (q (w 0x382401181a70a76 0x138c39640c98076 0x15145e8890315e6 0xec704881f02b2) (w 0x44e29d8bdf0192 0x18a42588a530ce5 0x190c01d8e090d0e 0x396208ec1130046)) (q (w 0x3824343811d0572 0x2f7c01186430076 0x360208ec53b0226 0x4741b187a50532) (w 0x44c321812d0a76 0x26043a141138046 0x44c3ae87830e5a 0x32601d853b0192))) (q (q (w 0x84a081c1030ec5 0x44e01182990076 0x100208ec14d02dd 0x1e6c760850101b2) (w 0xf7c0be87910ebe 0x1284096c5450a8e 0x3340138570829b 0xd6c091814d02fa)) (q (w 0x324306811306fe 0x14020a6c53b0046 0xca40be89e114fe 0x2a5c22684b10ce6) (w 0xd6c091814d0c86 0x324343811306fe 0x1cca0a6c53b0046 0x351c17986431dc6)))) (q (q (q (w 0x1dcc1b588210206 0x8c01d87630f06 0x3d62081c14d0a76 0x4b2109c629089a) (w 0x1834321876f026e 0x128408185230426 0x53429d80230226 0x1c46e580928207)) (q (w 0x18a40ba8645058a 0x3140c281131ace 0x32401d81031df2 0x472049c38b0046) (w 0x11bc78080270582 0x3be40628093097e 0xec0648103030a 0x9e011838b0a76))) (q (q (w 0x29d414089790185 0x1a1c01180270962 0x19c21381728077 0x1fb406688ef00a2) (w 0xb141658d9b05da 0x3be401d8d670c52 0x9c140829512f2 0x8e29d838b0046)) (q (w 0x17ea013c07102e1 0x2e0c28d403b9ca2 0x32542e640678a2e 0x1a2c5e440938b8a) (w 0x1e9c3f8800a8187 0x7140fc40c9862a 0x44e07087648207 0x24a096c40f1421))))))) (q (q (q (q (q (q (w 0x14120a6c55512c6 0x14520b9c64312d2 0x254c20784c7195a 0x84e011877108d6) (w 0x1d7a112c57f1c31 0x88467d4249974a 0x1341178a468583 0x55a18dc34b0692)) (q (w 0x304765415787be 0x20c01b8a988667 0x1d9c45087be866b 0xda43bf43398f0e) (w 0x71468443878e8a 0x2e4057816c8717 0x3b443b140b98552 0xe8e63287548553))) (q (q (w 0x15ea1e7c73707a9 0xf5e0e48a3f03ea 0x114c47d89df0c31 0xfce6af856487d7) (w 0x2f621fec8b7003d 0x3a52200c0070046 0x1834531442f9a3a 0x106421085b88877)) (q (w 0x7a40f085668897 0x30a4219890c88c7 0xa84059883888d3 0x125e2aa849088eb) (w 0xf3461d8b391435 0x34f224dc5550046 0x118401189a3160e 0x12c65018988893f)))) (q (q (q (w 0x1dd225bcee10ce5 0x1d9a25ec7770a9a 0x13e400e44bf97c6 0xf8e1f184868987) (w 0x83a243c8e91249 0x11ac4f144e98d96 0x200c11b44f18a76 0x14ce1bc8e4889ef)) (q (w 0xefa2b8c3791625 0x200a2bacb0d1876 0x14b44cd457997fe 0x15f633484d88af7) (w 0xbbc17881f519a9 0x16a60038c808b47 0x28ac2a385f51cdd 0x8dc5a18b0a8b83))) (q (q (w 0x178e60487548b9b 0x1d52300c2730ffd 0x11c4243460b90e2 0x2e92243c4910d0e) (w 0x3d444a9461f89aa 0x198e0158b7e8c43 0x19965ba81d11b2d 0x19a62bb81f51941)) (q (w 0xfee1fd81f70b59 0x16b61d089090b11 0x2a336c1ad1a6d 0x1a1c6e1467181ce) (w 0xc2432987228d97 0x113434a4653860a 0x1c8e07385a88e23 0x3632396ccc10b8d))))) (q (q (q (q (w 0x8143fe87e91c0a 0x38145d185508e6f 0x9c434d81a30d76 0x8145c6873704da) (w 0x1a2432e88fe8aa3 0xfa448b87168d77 0x25c40118609077e 0x1a2c2348a591352)) (q (w 0x11844a643e98b2a 0x139e01183bb09ce 0x1cde1528ac71c7d 0x13121c4c3890ce9) (w 0x8c52c83bf0916 0x2cb472781aa898b 0x1d5e6c483ae8e87 0x235c63d81f50355))) (q (q (w 0x3ab20fac68f0762 0x2ab430887598e3e 0x17445c385bb1726 0x1d623b9c36b0e32) (w 0x19242fd4759955a 0x16ec5c987730c22 0xdac38c8485170e 0x19262e88e6f083e)) (q (w 0x107c32483e11369 0x202445c85fb05f2 0x39bc1b58719090a 0x36d42a446498ba2) (w 0x110c6c147738bea 0x37ea3cec5450a92 0x1cb466e47a18606 0x74472d47af843e)))) (q (q (q (w 0x343c5968cdc8f93 0x1f460a1898c8f97 0x1f7613783070741 0xe72087c197021d) (w 0x14b449a8e6902ae 0x1a1c1948dec82af 0x1f8e19482cc8fbf 0x1f8a3f7c21f1229)) (q (w 0x7c460f47e3818a 0xc8c17647ff834a 0x10862108ab29013 0x2c4459585991991) (w 0xae441c480f8d0e 0x20664a287609023 0x2ab44d389210e31 0x207e24e88ec9037))) (q (q (w 0x20de0e681cf0479 0x5f41ce834105b5 0x2116140877e907f 0x8ac00580e31189) (w 0x231c1ae48478502 0x16ec1ff81fb0a2e 0x1822425c5d1120e 0x276441047ff8ffe)) (q (w 0x4ac399484d86d6 0x21765e1879890b3 0x1542430c2051be5 0x2184142827d0506) (w 0x14bc52c89b884fb 0x2d4c3cc45318a62 0xa1451b8ea08aa3 0x84e2ba821290db)))))) (q (q (q (q (q (w 0x21be0c2868d075d 0x264c6b58a6f0355 0x18b43cc48738d1a 0x21d644283488c5b) (w 0x3b1a44bc44d0955 0x9a20fac3af03ea 0x3b9c4834269917a 0x2f3c0d5489b9166)) (q (w 0x230e5668798915f 0x2c72200c4010f31 0x124431389a311b2 0x1b2c2a248c58546) (w 0x1e1c5028788918f 0x2396632867691a7 0x2fb42bc48eb8662 0x3c322bcc2990356))) (q (q (w 0x23c60c28ef91356 0x38245b783351005 0x1a1c2bc88f11b76 0xdf44374579830a) (w 0x15e400e8ef91e1a 0x1c6405b8aca8af3 0x1e2400583631b7e 0x2ffc60c8bed144a)) (q (w 0x29b40d58331007a 0x15e470481d70322 0x38241bf8dea83af 0x15e40eb83290c86) (w 0x3c320ebc18514c2 0x75c77c8687119a 0xdf44ff894e83af 0x75c00e8c2b1e1a)))) (q (q (q (w 0x21cc78641d78af2 0x3be400e8329830a 0xca477c4579803a 0x21ce0c8884490df) (w 0x1904468c8d10355 0x133c25549078c86 0x12de31284b7089a 0x21dc6338557120e)) (q (w 0x1a1c25b46258d0e 0x6b44148182896f 0x7ec132826300f2 0x157c1c185909053) (w 0x22e4619894303ce 0x24c44f585410a7e 0x32742a584b70c5e 0x1e242e88829170e))) (q (q (w 0x1d743b680e10c4a 0x1e3c326819114da 0x298443981d70046 0x75e0c2857910de) (w 0x1eea1c1c2390bbd 0x191447f44b7995e 0xbd418d455f93f2 0x22d22bcc1e5050a)) (q (w 0x95416f4591863e 0x5ca312cea1050a 0x1a345f341738aaa 0x56c32c4645864e) (w 0x11ae23587989053 0x1e6214ac2950f31 0xa6c3cc42998532 0x190e32187988537))))) (q (q (q (q (w 0x1e62313c6270f31 0x15543cc46298c52 0x200e40187988aab 0x1e622adc60d0ab5) (w 0x18743cc46238c46 0xa9e30682a68c3b 0x1e6223bc60d08ed 0x11943cc446188c2)) (q (w 0x11c6238879888cb 0x1e62237c46f0f31 0x19043cc429f853e 0xa8e15187988c83) (w 0x1e62150c2a10f31 0x18342ac486f916e 0x21ce30688c88ab3 0x1e6245ac8e90f31))) (q (q (w 0x23743cc48b7924a 0x23764fc87989193 0x1e62474c9f10f31 0x239c3cc47d38fa6) (w 0x23fe4fd879891cf 0x28f241ac8350f31 0x2b0c3cc49078c1a 0x244657487989213)) (q (w 0x1e6248aca670f31 0x2d543cc491796b2 0x141628287989233 0x1e6248fc9c70f31) (w 0x18345b049219652 0x24ce3068b5a924b 0x1e6249dc60d15c1 0x18346094945964e)))) (q (q (q (w 0x253658e87989297 0x1e624accbf90f31 0x1aa43cc495f9772 0x25864b687988d53) (w 0x1e62432c8650f31 0x33ac3cc496b99be 0x25de51f879892db 0x1e624bcc60d15d5)) (q (w 0x2d243cc497d952e 0x263e68c87989313 0x1e624cdcaa10f31 0x317c3cc49a39512) (w 0x26ae69a87989353 0x1e624d6cbab0f31 0x1c9c3cc49af9af6 0x25a64b487988e4f))) (q (q (w 0x1e62159c2b30f31 0x381c3cc49b59b4a 0x120e3068482937f 0x27324e3cf410f31) (w 0x18343e049cd8c1a 0x276654587988f83 0x293a29ac60d0a69 0x23cc3cc49dd8c1a)) (q (w 0x1dee3bd879891e7 0x1e624b2c60d12c9 0x7c3cc44918922 0x277e5128798803f) (w 0x1e623b8c7710f31 0x183451049e5971e 0x26e64dc879893df 0x10da0adc60d02b5))))))))) (q (q (q (q (q (q (q (q (w 0x23843cc44378c1a 0x89e306822691c3 0x223a4f8c60d1475 0x1834674488f8c1a) (w 0x27e63068a6893eb 0x1e624fdcbdd0f31 0x1834405478b8f16 0x27fe3068b369017)) (q (w 0x1e62503c60d19ad 0x213c3cc4a099b5a 0x28465e28798909f 0x1e6250cca950f31) (w 0x53c3cc4a1d9ace 0x21de43b8798829f 0x1e62510c60d1471 0x183451141898312))) (q (q (w 0x28963068ad29447 0x1e6247ac8f50f31 0x122c3cc473b8e76 0x28de55f87988917) (w 0x1e62033c60d00cd 0xff43cc43d787ae 0x5360a6879887fb 0x1e62011c0230f31)) (q (w 0x183405c412d825a 0xd3e1a787988173 0x1e621e7c3cf0f31 0x14cc3cc449b8936) (w 0x15c62b887988a67 0x1e6224bc4970f31 0x13143cc45758aea 0x16a630685a8898b)))) (q (q (q (w 0x1c8a1c4c3890f31 0x13dc3cc47238c1a 0x127e24f879889ef 0x1e6251ccabb0f31) (w 0x11d43cc45378a6e 0x28ee3068dfc88eb 0x1e621f4c3e90f31 0x139c3cc46218c42)) (q (w 0x121e243879889cf 0x1e6235dc6bb0f31 0x38343cc44f189e2 0x14c62988798947b) (w 0x1e62109c2130f31 0x32f43cc48c5918a 0x290e5418798947f 0x1e620ebc1d70f31))) (q (q (w 0x5cc3cc455f8abe 0x1836306882882e7 0xd9c1a3822f073d 0xbe417a82d30d36) (w 0x1e660cb885a868f 0x21ea0fac68f03e9 0x39541ae4829834a 0x11ac5ed485b929a)) (q (w 0x87c51184f690f7 0x292e02f8e44948b 0x1e54527c54d0b75 0x18443404a518f26) (w 0x29561b586808c23 0x295e06688391d6d 0x2b6056815102e1 0x17f20a8c581190d))))) (q (q (q (q (w 0x110c6f34a619b22 0x1e1c77b875c94c7 0x9ec3144a678f0a 0x29be2aa87ae94d3) (w 0x29ce3be8c5d0ea5 0x25253ac26f1c41 0x365416c4095834a 0x135440a4a7d85b6)) (q (w 0x189631281829507 0x18b2544c18b0e91 0xb2c75280cb0162 0x2d44d540cb893a) (w 0x127648b85510922 0x185248bc62f14d1 0x1592242c44f090a 0xa9a1f0c3e10786))) (q (q (w 0xd6c0b782bd015e 0x73c40581aa857b 0x203c2ad8b1094d3 0x1f263e4800a901f) (w 0x2a2e14089f50751 0x22ea546c8d30f19 0x8cc10748bb8f4a 0x2a5e09b88aa952b)) (q (w 0x2a8617e84d50bed 0x151a2d4c0ef0b51 0x1e943b64aab94c6 0x1b404747a59176) (w 0x22ee3ea819900b2 0x1b445d8a9b1dbd 0x40408481070faa 0x14078819901ea)))) (q (q (q (w 0xf4078406d8502 0x7a080c281000a 0x2c846cf410788ee 0x1407881990202) (w 0x236c41341018502 0x3c40cc81010242 0x4060368281000a 0x3fc7ae879f0355)) (q (w 0x140788101018a 0x2df40c141098502 0x664047807906fa 0x265c047805d0a2e) (w 0x3f4084816702ca 0x664066810101fe 0x3f6140800501e2 0x2c840ae882719e9))) (q (q (w 0x23a080c199070a 0x1640cc86a7020a 0x1b407e810100a6 0x14e140800501e2) (w 0x3552036c5a11049 0x20a42d540fd80a6 0xe746bc839e8203 0x3ea082c7191166)) (q (w 0x3e620f80f907c6 0x6a418b8ced09b1 0x59e16a83a08213 0x5ba1f1c9990c51) (w 0x14020b7ca41027a 0x15e451544778256 0x84a2bcc36b1042 0x280c4b583bf0932)))))) (q (q (q (q (q (w 0xefa109c55511d2 0x3b3440444999436 0x20a65138db68d4f 0x31aa45dcdd70301) (w 0x236e0e68dd11a92 0x23721f8c10907e1 0xa54526447388e6 0xa92474c555034e)) (q (w 0x284447480930392 0x14e448048e98aaa 0x265e140875e9203 0x1ab2093c0cf024d) (w 0x13c09c84050de6 0x266652785bf083a 0x279254dc1c504cd 0x8c29e4aad9d0e))) (q (q (w 0x142628488be956b 0x1d245fc46f0015 0x25542554075834a 0x34dc02382449577) (w 0x916494858905be 0x297255ec59d1421 0x239252ec6870aaa 0x18c415d48e580f2)) (q (w 0xaee3c687830f0e 0x18c44f581910671 0xe5c1b987728673 0xce413b8dff0cfe) (w 0x18c415d89eb0f56 0x137c2c688308673 0x23dc1ba83730e12 0x1d8c50285d105fa)))) (q (q (q (w 0x14a429585231da6 0xce615d86310672 0x9dc17c80870741 0xe5e1cb8aaa8e13) (w 0x68c1cb8b251171 0xdd41b986370e12 0x1dac3df88b313d6 0xaee15d83391342)) (q (w 0x8c1df857516f1 0x131c50f88be8673 0xbf432d43978046 0x24bc3d887830ec6) (w 0x1c240c28a0a8e13 0x24442f088ff18fa 0x1412384c7d30afe 0x11ac38486610cce))) (q (q (w 0x217426681d30042 0x126c26785750fa6 0x1450f83d316ea 0x1e42010c5550046) (w 0x237224dc5450a4a 0x1554004846f093e 0x1f0c1258778893f 0x23a2330c7890ed2)) (q (w 0x3bf2152c2a515e2 0x88415286a9034e 0xce41dc8b95085a 0x2c2aa898908c2) (w 0x131a152c021093e 0x8c2ba833908c2 0x10b41fc82a48673 0xce42aa85e10016))))) (q (q (q (q (w 0x23a2152c021093e 0x227c35481ab187e 0x1e941a9442d8aaa 0xb2c0218a4b06a7) (w 0x10b414a862711b2 0x1d542f082a50502 0x23fc219805507fa 0x18c110821b0446)) (q (w 0x8424f800b00be 0x155419c8b95077a 0x259c4b481aa8087 0x310c55e42a58aaa) (w 0xb2e2aa889f0356 0x189c39b8e0906a5 0x12cc165878b0c86 0x10cc1528b5f1312))) (q (q (w 0xff42e287550bc2 0x1034110821b0446 0x84004889d00aa 0x10c2aa8339172a) (w 0xe5c23786ba80ab 0x8c02180550016 0x34043f940438042 0x86e1c880558f2e)) (q (w 0xe8403e82530489 0x2752152c0e10302 0x134c0238131002a 0x2b5c0c0817d095e) (w 0x6ec46f42cb88a6 0xf6c32a433981ba 0x181a1a9c5870aca 0xe5e3438265192a)))) (q (q (q (w 0x2134097800d1b65 0x2f3c133876f03b6 0x24a403c8123008e 0x75c3bf875f0b12) (w 0x743438075034a 0x8c267878f09a6 0x6ac472858883b7 0x389c343875f1ac2)) (q (w 0x743438a3f03b6 0x8e26780230f1e 0x2bc2e388ed03a9 0x2c10a8d6d05e6) (w 0xc6476686771006 0x19041df862d0b36 0x1024283850b0a1e 0x15540a685051ba2))) (q (q (w 0xe6c3cd414d8d0e 0xda409489b683ab 0x2fc444e893283b7 0x162403c8ebe8633) (w 0xac1e9885c881b 0x6443c440218042 0xe0410c89f88057 0x15540308b72885b)) (q (w 0x1d3a030c2230566 0x79455744338316 0x21ea230c39f073a 0x1c542c7449f8a76) (w 0x741918c9e8967 0xfc52045058d0e 0x1bc0cb80b91562 0x35440dd869e8173))))))) (q (q (q (q (q (q (w 0x161e070898505be 0x95a2cdce150ea9 0x34422e2c88d1c4a 0x1eea313c2fb01a6) (w 0x2c7c1d446678a9a 0x294c17646bb84c6 0x1cde07284c68e13 0x9e62eb81e504f1)) (q (w 0x1da43aa84bb05b9 0x196448b82da8977 0x2136347877e8fa7 0x14a29bc53b0a6d) (w 0x41c5e640538012 0x1b6345806c820f 0x249243dc53b1149 0x1a1c0a4488d8502))) (q (q (w 0x10b60d4842c8293 0x1d8244fc18b13d9 0x14863eb85470a42 0x1f5e1cf834304b1) (w 0x302a452c28705bd 0x237600e88bf8646 0x219c00581490f79 0x219e00e83230fe2)) (q (w 0x145246fcb8b09f1 0xd3c24e48e588d6 0xf6420f895491d3 0x1514023801511db) (w 0x63c40e89291cfe 0xb6a06bc0d70956 0x184e17e86590c26 0xe841ba83090d35)))) (q (q (q (w 0x24ba47fcaf9073e 0x3c71e49118ec2 0x27602380fb013a 0x1524007813501f1) (w 0x3ec0be881d0a8a 0x1cba007c0d3031e 0x2c6207cc79b0602 0x15544c440fb8d1e)) (q (w 0xcc452f81208603 0x2b5c29f88fa8243 0xe7a0bcc17902ee 0x1d520abc37702ae) (w 0x29644b841038206 0x10dc54f437788d2 0x29642f244378b2a 0xb141bb459588d2))) (q (q (w 0x20445ae42c58b2a 0x245e0e784b51023 0x1d12160c2c111dd 0x1dfa0f5ce9303d6) (w 0x36ec680892592ea 0x14ec53f49718422 0x1a1c6e38e6693ab 0x19fc31b83f293db)) (q (w 0x181c30485cf0afe 0x151421f83df0896 0x27b43c9854d1316 0x1e5429d8ab50d0e) (w 0x27b62508f1f13aa 0x279c21f85cf0c0d 0x27544f6879b1316 0x3c7c29d8ab50d0e))))) (q (q (q (q (w 0x31dc58549d58942 0x37fc11d836308a2 0x2f1c0d549ed8b5e 0x18bc0ad88910ce6) (w 0x10fc26783df13da 0x17bc53f898b125e 0x275434387e1043e 0x128478f853b156a)) (q (w 0x12c22b891c8fc3 0x224653f891b0a02 0x1fe43e68ec10022 0x128478f8ab50b5e) (w 0x14ec3f08b7d0ede 0x114422b86e0923b 0x246c28083df0806 0x3b0453f898b125e))) (q (q (w 0x2ad43fc87cd0022 0x2df43b784a11e3e 0x24743ca853b0fc2 0x114610a88328807) (w 0x3454160c2c116b9 0x2ad42ac81cf0ab6 0xb042ad44578a76 0x14ec55a8559039e)) (q (w 0xc5402081aa8583 0xb0417985f71e1e 0x156c22884570f36 0x1e5c29d8ab50ab2) (w 0x106140877f0806 0x29fc160c5c10edd 0x2d745c481ab0d7a 0x244c1b18917096a)))) (q (q (q (w 0x1e5c29d81cf0f9e 0x104140877f0806 0x2ecc410876e88a3 0x1dfc179839d06c6) (w 0x1a1c4a544578502 0x12d60d4853b156a 0x2ad425a84d91b15 0x23ba25ac1a90a76)) (q (w 0x1e5235ec2ef18c2 0x1af40d681510ff6 0x2ad422b84b50f36 0x10420187970a76) (w 0x1e5222bc4510f26 0xb0225ac1511b56 0x1e6c6478a7f1836 0x6ac149800b096a))) (q (q (w 0x1a1c0d681c1039a 0x100c3cb853b156a 0x1e4c02082810efe 0x2df2020c45708a2) (w 0x6040be807910aa 0xbac06680ef168e 0x10629d804105de 0x57c66187f90edd)) (q (w 0x99c63080790106 0x17da160c4a11e3e 0x308c18b879b1e1e 0x70417281ab05c2) (w 0x115c02082f30582 0x100c3cb82810efe 0xc9410f82ba8083 0x1e5c4b881ab178e)))))) (q (q (q (q (q (w 0x84449241ed83da 0x1cbc0f68d61065e 0x2db416e876f01a6 0x7b60d6875f05e6) (w 0x6a410880bf13f1 0x33453b8618817f 0x2fc3b787cd050a 0x20f427783ed0c5e)) (q (w 0x1d7c78f8687104a 0x2ad4201804103da 0x2eea15dc4a10a76 0x34c3b7817d0246) (w 0x3c7c15d872f1d6a 0xb06020875f0942 0xbec170c98d0efd 0x5f416e87450246))) (q (q (w 0x2d42172c0d31302 0x18bc0d587ef14fe 0x1cbc412883d03e2 0x1d7c78f868705ca) (w 0x100c02081ed035a 0xb04250853b156a 0x243c1a3877e8583 0x1cbc1b180490d26)) (q (w 0x3a84008874501b2 0x227c3e68eb51156 0x1dbc5be8b6d0ff2 0x137c26d8cee868f) (w 0x17dc4508805055e 0x1d7c3bf8d011c76 0x12c03f43ed8f36 0x1d1429284518a06)))) (q (q (q (w 0x5fc76083ed14f6 0x1cbc1608797049a 0x2ad40f6834705ca 0x100c0d686870a76) (w 0x36406e84a11e3e 0x234a1f6c0410ebe 0x1d141b189411c76 0x48c095823706b6)) (q (w 0x115c1f6817c88af 0xb94160872f0f36 0x1d7c0d681ed068e 0x128478f84030082) (w 0xb06343853b156a 0x2cc4292812b08a1 0x7c476642e58e8a 0x3404412883d0576))) (q (q (w 0x34c39782e51282 0xb7c16c80dd01b2 0x7b41a382c104f6 0x14ec55a8687035a) (w 0x100c12684a11e3e 0xc4a0f6c0410ebe 0x27fc05f81ab03ee 0x209441e862f057e)) (q (w 0x2ad434382f31a02 0x29ec2508f1f0a76 0x6f415b8b9083e3 0x5fc58086c30346) (w 0x38e413b82750f2a 0xb641d0839d1c2a 0x14ec55a827b03e2 0x3641728a7b0efe))))) (q (q (q (q (w 0x1e5c020875f01ba 0x128478f824d0806 0x38e416a82c283e3 0x20c41741f782ce) (w 0xe741b1826706b6 0x244c56a81ea8577 0xc643ca8c870f26 0x18bc05f86170a96)) (q (w 0x209441e84ef0afe 0xaec17982d31a02 0x29ec3bf81f103ee 0x37406c82e502a6) (w 0x3c7c29d8ab50d0e 0x1043af824d0942 0x2fe0f688bb03da 0x2fc3978dd71039))) (q (q (w 0x2fe0f680410ebe 0x1fe475080791145 0x7b405f876f16fa 0x14ec55a80410ebe) (w 0x68a020c4a11e3e 0x26dc18183670fba 0x33c3af869f0826 0x1f3475a807d00f6)) (q (w 0x24343cb40bf8ff2 0x2df405f41eb84e6 0x128478f853b0ede 0x10400e872f0eaa) (w 0x2c0a487ec817f 0xbcc26c8c6303a6 0x2fc1cf83a106c6 0x52602087550826)))) (q (q (q (w 0x132467283d3105d 0x12541908c950e8a 0x30a41bb8c83091e 0x30bc59e82c50b2a) (w 0x3c7c13981eb0f2e 0x1d540a484130942 0x52605f8041003a 0x1254721893d105d)) (q (w 0x30a41bb855b140e 0x7ac3cb8a01185e 0xc5c1d087f30356 0x14ec55a82f30642) (w 0x1043aa8413017e 0x74c0e4870483d7 0x2fc0f584d918c6 0x10400e806883d7))) (q (q (w 0x306c25c867280d3 0x72400580691a06 0x1a1c26c8c6303a6 0x52403c8281017e) (w 0x392c1ce406983d6 0x104c0f5806905e6 0x2062034c0410eaa 0x1ec2a2817d1d82)) (q (w 0x2cc4292812b00fa 0x49c48841498e8a 0x8ea093c17d1d82 0x78c27f860f0a9a) (w 0x1d841e484410832 0x29fc2a284dd09c2 0x1a8438986ef0a42 0x1ec09381311602)))))))) (q (q (q (q (q (q (w 0x6aa093c64d00fa 0x181c3048e430b42 0x1e5c53c8521087e 0x9cc09181350d42) (w 0x27cc0bf80d1019e 0x1e4c0a481270302 0x14ec55a868700d2 0x7439784a11e3e)) (q (w 0x1043aa8413017e 0x10400e853b00ee 0x9ec4c882e080d3 0x1de16e82db04a6) (w 0x1dc17d88cd0efd 0x5240c0817d0246 0x2fc034875f01a6 0x1043aa801d0e5e))) (q (q (w 0x10634384a11e3e 0x1a7a034cbd705dd 0xdac4554077819e 0x1a1c7918e26817f) (w 0x349c45540cf8082 0x235c0d583851dea 0x1a1c58c83630eae 0x389c140875f030a)) (q (w 0x10429d8ab5019e 0xdf454b872a819f 0x61434383af06c6 0xa043af86b31e1a) (w 0x63c77c853b156a 0x18a2020c0cf0082 0x3d72067c29b0c86 0x221a093c2810676)))) (q (q (q (w 0x1d120a4c1fd0406 0x68a0f5caa90a4e 0x155452641ed9c0a 0x7de34b86ec83e3) (w 0x150a14dc6250edd 0x10fc2148a8f14fe 0x43c26784ed0faa 0x57408f82c702ca)) (q (w 0xcac18980fd022e 0x1ac020879f007a 0x204c1df410f830a 0x3fc047809700e2) (w 0x10408e80c7021a 0x44450b40ff8752 0x104037800b02ea 0x5960878b2082bb))) (q (q (w 0xea4192810f0355 0xaee035818502ca 0x1fdc54c8a4102b9 0xafe020800b006e) (w 0x290408688130131 0x14c0a0817102d6 0x10415d806f057e 0x6140b283a900d6)) (q (w 0x5bc2768c268133 0x59404c80e50182 0x131a04cc18500d6 0x378c55880bb022a) (w 0x3040d5806f015a 0x2b6020800901ca 0x104263848d020d 0x1f1c5d3410d823a))))) (q (q (q (q (w 0x47408687d5022a 0xcf474d81aa821b 0x444263810701fe 0x2b4020810d018e) (w 0x2b407e83a9064a 0x61403583a9064a 0x43c5908099021e 0xdc29a8a988133)) (q (w 0x10454582170016 0x7c0ae40ad86fa 0x2b400580371532 0xafc1be86350d6e) (w 0x6ac03786350666 0x26435b837d064a 0x1ae087818500d6 0x1d1204cc44d0c59))) (q (q (w 0x185a035c18b00d6 0x22da056cdf11c06 0x1ac71340c78aae 0x3f61b58aa880d7) (w 0x3fe45583951a21 0x27f2083c0410999 0x9843aa410d8082 0x4460dd807e821f)) (q (w 0x27ca072c0e50801 0x8d4342411584e6 0x17e42fd81a30a82 0x18ec2ec8ae50dd2) (w 0x110c36f8a80823b 0xbfc17b8655023a 0x254208ec4d50cb6 0x18f4678415d8656)))) (q (q (q (w 0x5f4519850082cb 0xbfc32b416b8082 0xdbc2ee83b682df 0x8d618886d90db6) (w 0x8d611a82b115f5 0x98622784d10955 0x152215dc2851309 0x360c73084ad07b2)) (q (w 0x35c4a142bf8a56 0x4c00a8c4881af 0x16e41d984048583 0x226c1e3823303c6) (w 0x18c41b184590416 0x1b8c37386c90de6 0x7ec35586ad06ba 0x54c4cc8e3d0272))) (q (q (w 0x11343b787910246 0x186c053861708fe 0x2a4c28c42c38a9a 0xd741b183ff0b6a) (w 0x3822170c79103f6 0x37c3af81810502 0x1b1c37184590b0e 0x8cc5d7820b0582)) (q (w 0x48c3b782e10b72 0x186c053847f089a 0x82e161854d0c2e 0x37c1e384d30959) (w 0x1bc478f86990dca 0x10741ff84050a36 0x48c1058a4f0b7e 0x185c23f844d0f22)))))) (q (q (q (q (q (w 0x82e2a6861b014e 0x13e026804f0b7d 0x15ac70481bb132d 0x21ec3c783c71392) (w 0x1a6400682c11caa 0x54c20286f10dea 0x16fc4cc841d07fe 0x2941b081fb149e)) (q (w 0x1534027820b04f6 0x1dbc3c887550246 0xb0e07082de8417 0x1a1c337864710e5) (w 0xb9614282de85c3 0xc0e3a48b9d0f05 0x14f2189c1e51365 0x36ec3aa43198082))) (q (q (w 0xcee10887548667 0x316219ec0410f1d 0x19ca1a3c72f0082 0xdbe34388831546) (w 0xdba1c2cd650ea9 0x2b5c3d843958246 0xede33287548767 0x1e6c3bf83470cf9)) (q (w 0xfb61408ef90502 0x446099812f0221 0x1d52200c40d0ea9 0x225c3e9440392ea) (w 0xfb61f6875e880b 0x1e3a206cebf0ea9 0xfb4020834701ae 0x2ab41c089e481af)))) (q (q (q (w 0x104e30984aa87db 0x1cba20cca6f0ea9 0x107c55d40d781ae 0x15141ec8015008e) (w 0x1524256817d0302 0x15144768548883b 0x5f40c08047002a 0x35420e44298956)) (q (w 0xefa1a3c347067a 0x119451b444f9a5e 0x1042ce8a5c88a3 0x123600a807e88af) (w 0x28dc316844f0299 0x24c204850b0aea 0x28320a6c4570aaa 0x3be41a3444f844a))) (q (q (w 0x123e56b879088af 0xd1c22b832901ad 0x1d6140807481af 0x1cba194c6871591) (w 0x73c45d40d781ae 0x115e460833c868f 0x3343f5881114d1 0x35c00e8041068e)) (q (w 0x125668b841c868f 0x115e19e8457068e 0x12ae0de869f0d85 0x344416f82f90026) (w 0x1d7c3b78285025e 0x604023855d049a 0x22ba256c77f02fa 0x1e4256836f86de))))) (q (q (q (q (w 0x2b540be81810246 0x1e3c68b80d70d0e 0xd1c00e84cf0082 0x1e3a22bc0d708ae) (w 0x345c22b8041083a 0x389c02083470f1e 0x1e0420983b2868f 0x104e4b28cc48767)) (q (w 0x13e405a8bbd1c55 0x236c11b85cd148a 0x3afc4248d070106 0x36bc6e880d7043e) (w 0x16440d544578d0e 0x12b66e880d70192 0xaea172c0e105c9 0x1dbc19e875f1a02))) (q (q (w 0x1a1c6d78457095a 0xd1c2ac80410a7a 0x338215dc0d7003a 0x1e5c3c9879b02b6) (w 0xd1c15d84578f1e 0x167c63942bb8082 0x6ac6b087df0ce6 0x35c3438c6f14be)) (q (w 0x7415d8c0f1406 0x1564020853d01ae 0x32424144ad868e 0x12d606b86870646) (w 0x24a42c4811105c9 0x9343b787930ebe 0xaec25684b50f1e 0x1564020853d1ba2)))) (q (q (q (w 0x1ebc06b801d068e 0x156406b801d095a 0xc7c3e04111868e 0x18ac3a542bb81ae) (w 0x6ac0ed80c9095b 0x35c00e87850eea 0x36c06f8692896b 0x12144208045083a)) (q (w 0x32426a874d07c2 0x6ac3cd854d0896 0x1e3c25a879503aa 0x10406b801d0576) (w 0xf861a381110632 0x1dd400581db0959 0x1fd2256c0d70f0a 0xc8c3438677044a))) (w 0x113c03444b581ae 0x12d4267841d019a 0x44f8d0e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(7,409875948360884249),(14,14966702233),(15,121510666362994),(16,1058472920454586482),(17,616563661026859866146051342425),(19,8117490733720645378202),(21,131954281152545),(26,1121499123834839191),(29,1080992561013522480),(32,1827031),(33,1058472920454709362),(39,58830448975883),(40,981886983817396246),(41,106113409409163),(42,74962256118053577792282656),(48,8855495628299160346738),(50,8670956099179688181899),(51,67103463626397585247453299),(52,100617462005910),(53,1761313),(54,9187564034427402395801),(58,1058472369222705325),(59,1823971594523983878),(63,207175479470407686),(67,136352327729185),(72,508942495175229478),(73,1058470170803470504),(74,1035930730847658157),(76,124256760250451),(78,14955599948243395616461589835073896463),(86,20106926480519125504680028174729732140),(92,36391389358510871187885824850875547763),(95,517949695235383322),(97,636374026459819421294994178112),(99,9150639029330808291442),(100,824258249356419210),(101,1103506163989913714),(103,1121511768084078706),(107,1826968),(114,1035946122064060530),(118,8191327264458348617875),(121,102814740209757),(124,136349642858551),(125,1085473624411078809),(126,544998783004975163),(127,34759015656392787813941270),(128,77380403125892995612090540),(129,8560329682881566801966),(130,36271980955053267146473504),(131,118211594469526),(132,1121499123834855559),(133,1080993118353318027),(134,972895730301067417),(135,93469629595694),(136,1058468520864407584),(137,1035927976699158551),(138,508942495175147534),(140,8486322025257118056582),(142,4464621029776047923233),(144,75263159303789047847223432),(146,224852074258438),(147,1116998822071083160),(150,8670956121169920614514),(164,17833574512392270791196678),(166,5050901892951424381287661049340018),(167,122058341539954),(168,4464630041924447559718),(171,35736275623962),(172,1116998272919207993),(173,16643956851),(174,140750441750681),(175,7932924208295196278922),(176,869297543762387097),(178,4464639038126236729384),(179,2398324453952643661847),(181,7969961764346053001242),(183,544999333566013481),(185,9445854491254625575026),(188,517963990765412367),(195,10200997902),(196,842273745968218226),(198,14631010386),(201,4362469405),(202,986392234793754779),(208,8855491117546331652156),(209,222104838832168),(216,9150449853955188408377),(217,544992186337779753),(227,105556874756128),(234,136345280970784),(235,1121524965041913889),(236,15089945594790259646513),(237,824194469896388637),(238,1035927981531652239),(241,108807751488354105707528262),(245,702628070041542716),(246,1918673077040220094479),(248,71032952232041246404968562),(250,1085496166010282144),(251,179771359182854),(261,34760565381072606151950363),(265,8892389116448727556210),(269,9150666024530427109408),(274,128104312660038),(275,579423041849184350846082965619),(282,2434116958795527792160894007705624),(283,1058448728716075162),(285,35062981316928900679999560),(286,1035949972367917177),(290,282276625233713352284232138758),(292,100061464420434),(293,544971292999606304),(304,63227757764630),(308,67103316034415754728292487),(316,33853944821334185274122286),(318,508965585724825647),(320,1581239),(326,282266651374322594358569009170),(327,282267860410764114538807771142),(329,968375087236817043),(330,100617462112370),(332,102816485367922),(333,6862706739616824901654),(335,102816619585650),(336,100617327632498),(337,102816350888050),(338,282276625491981290012196331552),(339,819754100241612915),(340,981886985562406939),(345,1058472919582457970),(349,8228085627022210310259),(350,544750443698991235197847158899),(351,1837519781096587286),(352,517972787932028935),(353,47832447205414),(354,1121528813870309557),(355,121508719665298),(357,4243210554148806459414),(368,9187523506430950154355),(369,9150666030035837517881),(370,517961789863288870),(384,71032915243979706371031154),(385,981890282352754776),(390,111611974221965),(391,8855491099955487432747),(393,31339235852329),(396,1827034),(397,262461424392744853085664690216),(398,1040455773099319471),(404,8892335060607070216352),(409,106115422855214),(410,6457139636505345728647),(411,1116998273120780440),(412,77380440032819915042250759),(413,102815948431406),(414,1826902),(419,127008559857779),(423,1017931725836279922),(425,544999333499256905),(439,616561545148398601667641294990),(440,1035930179346415677),(443,1121530463808970967),(449,33853944816841031007215656),(450,1121523314097201198),(451,105563585749051),(452,616567892599378012461369319538),(453,74962256293718162515812521),(454,136902150955161),(457,69822218379288215059660832),(458,9187482970184066965531),(459,72846008816485972521058446),(461,66526292607008),(465,128104447197230),(466,67103463585864089290883211),(467,136355885293748),(473,5030577388247358108008081149845526),(475,9150666051479267237934),(487,7896107292887120011378),(491,8523287577596651708530),(496,5030634336209248649441448203018272),(497,9150580471538992431218),(500,1121528813870309490),(501,56826413126651923451830359),(502,6899870505871676227698),(504,1121499123834781831),(505,31435871780659590830063688),(506,6198826668279202939014),(508,1058470170803527819),(509,136355549880457),(510,995413728706117746),(512,8670811935606254714912),(513,6899847931241911664672),(514,36574212297355938035589142),(517,8191345281055344517259),(518,129205166784558),(521,614090803558139171936910303347),(524,8855495628299160141870),(525,58830449516621),(526,48384350355478),(528,297140974715063581229235896372),(529,8486321991165344604202),(531,10402136086),(532,396364600729403414),(534,8670811987840976789619),(535,6899906538517992513686),(536,8855473088860211470383),(537,131951865233441),(538,6346400623067902591112),(539,1121528813870055539),(540,47833453879321),(541,1121528812863561843),(548,8892389095555858817184),(549,58830449418317),(551,616561543930886431617191559200),(552,1121520566727778418),(555,1117024664420008051),(557,122608499892377),(558,102158438020456770957393938),(560,282269976215510471314017435680),(561,56631425966121),(562,120410819158130),(563,11409670190),(564,136905372786893),(565,120410953375858),(567,118211661160562),(568,120410684416114),(569,614089292400828640248531665010),(570,8523220017003292156018),(571,50583642456093),(572,824194469896388634),(577,5192913425218427264829751012262003),(578,517967839459205205),(579,9482743470853809397874),(580,999919527894032538),(581,633900564269754368099884785778),(582,319780863518826506),(583,981847946591658006),(584,124255217016946),(586,100061464420384),(587,1058472916428152946),(588,1040455772965273766),(589,119852673269789),(590,8338914727845095194738),(591,8634062633022300176498),(597,30829305680793252013359110),(598,2687552893257180057574366918004078045286940704),(600,1153054011530428621),(601,15053047625036465766440),(603,9150666053128802877545),(605,72544035498902454085812246),(606,8634112156672665083962),(607,8634112154473641828406),(609,8486506676690265374873),(610,633900564269749862850587328626),(620,1121499123901980838),(626,12483526706),(627,1121522765482598514),(628,14905446625006609326090),(632,986406525491798130),(634,136354006221005),(635,71031291772857637833588850),(636,1035927981598785704),(638,6107619353),(642,75264635363105154784239766),(644,67103537435899028404002966),(649,8634076146574324023435),(655,1049465169229766826),(664,75264155662188648540119154),(665,869297544567668850),(666,8191336271652905345139),(667,986407080079573106),(680,1017933926738837618),(682,129208120270962),(684,15436898419),(685,15705333875),(687,9150643533480057020530),(696,869297544567799922),(698,1058472920589369458),(700,34760528316430630261211168),(701,62129588150301),(702,9482747978299580276902),(707,289709102242615255323354742794),(708,47832447057934),(713,108807751488354105707266086),(717,8670811923511693918240),(721,8597025012095827361942),(724,7932937721842857205875),(725,77380403125892995611984040),(726,391848905467682848),(728,105563586011200),(731,3948049129371794194446),(736,508957339790303264),(738,264938815628590130272194052114),(741,12886179901),(742,71031476294353117611524250),(748,7584153677),(751,33853944816841031007174696),(753,10134544430),(754,1121528813870317752),(756,106115422945437),(757,130307833036989),(758,8855495625552462184620),(760,140750441652377),(763,4464621020978478514208),(767,16711688345),(768,4464621016580431929376),(773,783685163061567514),(774,1116959235759603768),(776,517973337419776051),(782,134705409843314),(783,66526292623415),(784,74961739744345654419316850),(785,124808731189362),(787,517949695235383321),(788,134154512908402),(789,8892317028064202793099),(790,124258908258418),(800,136905641074802),(801,136905640812658),(802,1121502422638174368),(804,297139765530791377438882824240),(809,299616552525195877981169918009),(815,1121499123834757255),(816,74962256118055784667807776),(817,127008760848519),(818,9150666051479267565703),(819,8855491060922825105507),(820,9150666051479267647654),(821,3732409073848838952774638649884808),(822,91815059849271),(824,824242854582960266),(828,116010826260627),(841,213856219643910),(842,66528171671602),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,34456636623030742931537938),(847,222652312666118),(848,224851335921670),(849,224853617901608),(851,75264671999860084890083478),(852,1117016964482875506),(855,3318043),(856,282277532887434866873424109578),(857,119856968712225),(858,869298093518225561),(860,963856092365529116),(861,58337459986446187787411506),(863,3186983),(866,3186987),(869,1157540563022454873),(870,67959114041414731755368597689827967020),(871,1121523865060548665),(872,3186995),(875,66526561099808),(876,36270136028414079079350296),(880,3099395317538511470598),(884,222656742391880),(885,224306009833544),(891,3285329),(892,4464621008333423632416),(893,3187027),(894,3318099),(896,1121502422168338592),(899,102266997989527),(900,6752310054179102490656),(904,116006597845042),(907,1085494518957662409),(908,63779258589244),(909,35738087784477),(912,140753663402189),(913,6863013050369298194547),(914,36573880323514957748928556),(915,134150553231474),(916,132504104689821),(918,1080993118353334442),(920,117659959230487),(923,8191327264458147045523),(925,842273745229897842),(929,8892199941071967682713),(931,11409645614),(934,66526628208672),(936,34759827421229969580310534),(940,297140067983800868063471370289),(952,990912328974811250),(953,36574175498424140867895328),(957,8080642278820318175346),(965,1121515067424546930),(972,66196252496120982392701068),(974,224307956088864),(975,106115489931417),(976,160950038386432391582746615814),(977,1117024663345430617),(978,105565599793213),(979,100617461899411),(983,1080993118353318063),(987,127005942538286),(990,986391134678147211),(994,810744151469572235),(996,8671010148973494288522),(997,1058472918978617519),(998,50031738748950),(999,8523219982912391184416),(1000,986394433817034909),(1001,63473070155292609173970966),(1002,119311441690777),(1003,19647221500737044600807438),(1004,544999334170386520),(1005,1035947773545725979),(1009,75264635128894884081279129),(1010,8486470650642897944723),(1011,1035948325248360595),(1012,463901001410535466),(1016,828762948495417479),(1017,508942495779250208),(1018,9445854480806043885734),(1019,999917328266371207),(1022,481917598943272974),(1023,77380144839936469682741417),(1024,1044962121572802695),(1025,842271545871089778),(1026,544971292731129894),(1027,869295895233233053),(1028,1121496924475826326),(1029,8523359628592948756595),(1030,869297544769151136),(1031,8892371097649218396275),(1034,544997684231733304),(1035,6936818045462168944774),(1037,123616834501677389017579552),(1039,606662256222175263997708968090),(1040,35738087784480),(1041,9150666051479267631279),(1043,106115288629401),(1044,71031328720404924974973062),(1045,120407060603014),(1046,707150362641645626),(1047,102814874558598),(1048,3099395317540793450536),(1049,127005875364010),(1050,986407080079966322),(1051,999899734335611001),(1052,1040432131183337622),(1053,1117010367546597430),(1054,9445854496201354182809),(1055,2398342472750273396758),(1057,1153027620029792429),(1058,1499200),(1059,5030616993865876554747850454548614),(1061,67103463504774004277600354),(1062,17248952384),(1063,1058472920119394418),(1064,1085494517078286505),(1065,995408228329308296),(1067,544997684231585830),(1068,981868283596857368),(1069,6936818041062712983666),(1070,1058472919313989746),(1071,999917329071677587),(1072,481917599413059631),(1073,1035930179346415643),(1074,986407080079450226),(1075,9187482971833334423705),(1076,62127574745120),(1077,72846304000435343800713352),(1078,549711876442984031727257051178),(1079,986406529451376754),(1080,481918149437284378),(1082,148570638399424978352305422342),(1083,75264524655623513413435506),(1084,1153054011463368876),(1086,1116998273120780461),(1087,8486484158686758821927),(1088,102265050628118),(1089,102816753819802),(1090,17833685210871661313736710),(1091,1918659564040838266886),(1092,32340684347767820887670790),(1093,66528238559257),(1094,7121285479051029528691),(1095,616566683599766903093516771443),(1096,539776617656859333420493430790),(1097,9150639008432972570679),(1098,1116976274834137143),(1100,463924642386993199),(1102,129207784136843),(1104,544971292731113504),(1105,96218408665131),(1106,517944196267687955),(1107,8191345281055680061587),(1108,103915594293390),(1109,517946946456313882),(1110,463901551636135983),(1112,905332938857848998),(1113,62129588371516),(1114,8338928240844812271730),(1115,1117016966630621298),(1116,62129588273200),(1118,999917328870465671),(1119,1121523313090617497),(1120,16643727447),(1121,842266599142613106),(1122,1117016964952383602),(1123,9482572292279950344224),(1124,842273746773524594),(1125,544998782669357081),(1127,72544146395566073649102998),(1128,1121528812594954408),(1130,8634076146022420242579),(1131,140750441848992),(1132,136355885252797),(1133,71032730817071915745009831),(1134,1121523315775037593),(1135,5050916747929664337431005769318553),(1136,842273747041992818),(1137,869297544030929050),(1138,8191345281056015335538),(1139,124259646742642),(1140,8338914727844826472562),(1141,77380439906758712660009102),(1144,140749099434017),(1145,986406527639314546),(1146,9187464955233519591538),(1147,66528171720760),(1148,6107578442),(1149,517964540790104090),(1150,127007620407462),(1151,1747463180235702304),(1152,70730351788229414482444444),(1153,35737886261277),(1154,8154397733216500940936),(1155,579423041886100378984556101747),(1156,8191340768108660023410),(1157,102816485187731),(1161,1040455773166362759),(1162,8191345281052122964082),(1164,1017933926738862194),(1165,6107512858),(1167,8855495628300301713522),(1168,1121520564580032626),(1169,62129655570505),(1171,1085497818096238760),(1172,47832447057946),(1173,136355549790400),(1174,1085494518957400233),(1175,6107627552),(1176,63778855542829),(1177,6899902034917157068915),(1178,5905842205),(1179,1153027620096680089),(1180,8670987639222433071242),(1181,134705007009907),(1183,100616656593031),(1185,48384350666807),(1186,8671010165468786425970),(1187,16711925953),(1188,16712081630),(1190,846779544618819698),(1191,8633923006042299809964),(1193,999917878962176135),(1194,28110587807869520008265734),(1195,109413756493959),(1196,1098981675721973874),(1197,9445602256686251507854),(1198,544997684231815238),(1199,1117016964818419826),(1200,8671014676764995158130),(1201,9445854489055267061929),(1203,1121523315976364201),(1204,1121520564311597170),(1205,1099002568590942322),(1206,842274297670066290),(1207,1044962122311319752),(1209,517972784979566639),(1211,842274297670320242),(1212,1121523313761656947),(1213,8670969634721743126733),(1214,1121511768487010418),(1215,75264118773201901591347400),(1216,50031470288921),(1217,8191340772507713495179),(1218,47832514355250),(1219,1062978719844090060),(1220,8338874179505261527154),(1221,6107562016),(1222,869297544366366874),(1223,986406527370879090),(1225,136902151053469),(1226,131954280636463),(1227,1581110),(1229,8338770595064497520754),(1230,8633918497494601515146),(1231,1053958323832209555),(1232,136354072559709),(1233,8670816494190054449266),(1234,1842020078497939466),(1235,224854490456104),(1236,1049459124130234482),(1237,986406526230118514),(1238,77682154866345702977593458),(1239,1017933924859535474),(1240,105565598990369),(1242,8191345281054136230002),(1243,6751801097942783492122),(1244,69823546729544850863652978),(1245,136355549790391),(1246,8523395679382683443335),(1247,9003029023752843591794),(1248,63777781850141),(1249,544998782937866269),(1250,1080993118353596618),(1251,594282251440225659523716825202),(1253,96218677207186),(1254,74962256307231153776885810),(1255,134697892724818),(1256,4169455099202062680104),(1257,1153027620029702304),(1259,75264524655623515695136942),(1260,1017933924591100018),(1261,10469728338),(1262,7785363769252576936051),(1263,6936818041062914310258),(1264,981884784526180375),(1265,999917328870269063),(1266,6936818041063652671602),(1267,66528171884636),(1268,131957100355676),(1269,63779258589276),(1271,851280397144834163),(1272,579423041849184339849221587059),(1273,292760367212527630),(1274,6936818046562150465651),(1275,132506722107585),(1276,6936818044912748806259),(1277,9187478463285770469490),(1280,1085496715363328157),(1281,1085496717980950733),(1282,544998784414605372),(1283,134704335847539),(1284,75262532168530987465097330),(1287,544998784414605404),(1288,1058473471284396146),(1289,8670969634721742938251),(1290,1085494516071604377),(1291,999917878961627271),(1292,846779546565034098),(1293,127008761258150),(1294,115461405974642),(1295,8523395679932774531207),(1296,8634112174271495036978),(1297,6899902032168378056819),(1298,981904029939548275),(1299,1058449279075721355),(1300,63475173277808086433841299),(1301,35738087718944),(1302,544986136809275424),(1303,1058452027854921882),(1304,1153054011261845705),(1306,134704335314994),(1308,8670956105778502656114),(1309,950359589014364275),(1310,8671010163816297185394),(1311,9445854480805909438578),(1312,121510733349021),(1313,824258247879999602),(1315,32038452888361113923944458),(1316,522480784196984851),(1318,8560329705972183711912),(1319,517973337956999210),(1320,1053968764360294442),(1321,101709188136992),(1322,63778922700859),(1323,69823509827029160740732951),(1324,136903762043084),(1325,8523395679932774801543),(1327,136903761952921),(1328,297139765567851497672801648684),(1329,4169342507561641214001),(1330,1121523865061171353),(1331,579425458704555252495883436079),(1333,17531343052985563827470346),(1334,128655746220065),(1336,77380440032882037784887334),(1337,74960263707529947191369760),(1338,19940691821694616254324426744403427366),(1342,88859811129698100147765288),(1343,1785949),(1345,544997684231725112),(1346,140753663492177),(1347,103366643605651),(1348,119857237147681),(1350,74962256307210263055564860),(1352,9445854496201421283481),(1354,10994750418568285085706),(1357,127005338443918),(1358,819738705199775883),(1360,4464621020428722692128),(1362,8191340768109532520602),(1363,63228495716405),(1364,66528171753532),(1369,36272091640008665385730100),(1371,36271980932527024283156552),(1372,297140067983800882908891775008),(1378,69823804902845401920643094),(1384,17531416866987303042629638),(1386,9445854489054595588249),(1388,1153027619090047129),(1391,1121523315305357481),(1393,8228117154419027738777),(1395,1486237360491945994),(1398,116009685147786),(1399,8375664078813198925959),(1401,9150404801464227528795),(1403,224854087524358),(1404,66524815990816),(1406,14905383578460452413472),(1407,1747432393037717551),(1408,222657211752454),(1409,1819489987075645487),(1410,102816485294234),(1412,11745411207),(1413,1058449279075868826),(1415,124807925784691),(1416,1085494518957334697),(1418,8670987648019666911370),(1420,1153027618821636249),(1421,122608500015257),(1424,106115557032093),(1429,127005338452137),(1430,106115557187752),(1431,103366643802282),(1433,50029926785038),(1434,1121523865061097589),(1436,8191327264457341853834),(1437,100065759207472),(1439,9445849990953869033645),(1440,8523382168583801094294),(1442,508942495175147549),(1443,98416425255046),(1447,8486502191235264069766),(1455,8523413684433464967302),(1457,131957301944492),(1458,1040449725651321031),(1460,31131758528153741401669642),(1461,164380478373928),(1462,517946396499173414),(1463,102816082665611),(1465,8855495625550381531290),(1466,127008760782983),(1467,66528171851832),(1470,14631256091),(1475,32439284441130),(1477,9187564038827596390553),(1480,522480785875066930),(1481,35738087735338),(1482,129207784546474),(1483,164378196393990),(1486,5906112541),(1487,12886179928),(1488,14630453280),(1489,463901001343385614),(1490,48384350765111),(1492,12483526683),(1494,10469703712),(1495,17531121683048928624328710),(1496,828762948696744074),(1497,103366643802285),(1498,131957099610154),(1499,824256600088977543),(1503,8191340768108727459987),(1504,1040455773099180166),(1507,102816753819818),(1509,127008760971335),(1513,6899911046515867697290),(1514,8523395679932774736007),(1517,8634076146023963771018),(1519,14631010397),(1524,6789163015433339715732),(1525,11745443979),(1526,12550791307),(1528,8670987648018593210506),(1529,842274846889312426),(1531,136902151053472),(1533,1040455772025577647),(1534,127008761045127),(1535,11745435783),(1537,11745247375),(1538,96218677297287),(1539,96218677321863),(1541,127005942538415),(1542,101167352111270),(1543,1085496717980590253),(1546,8670969634721742692491),(1551,1053944579131539622),(1554,1004420377198420115),(1559,16174973137),(1561,62129588469840),(1562,1117024664621359272),(1563,15503581319),(1566,1121523315976298665),(1568,9482747978299311702166),(1572,517972787932479526),(1573,1117024664621293736),(1574,8117436690524915581076),(1575,136349643120727),(1576,136353804386393),(1581,14362542169),(1582,391845606865502237),(1584,11745411211),(1585,968376736571383955),(1588,30238516133913),(1590,999914576467411037),(1594,50033618018336),(1596,9150562451642387767445),(1597,1085473625619144864),(1598,16175055041),(1599,132504104698040),(1602,67103463356118930945212438),(1603,517972787999858726),(1606,9150638968851158327395),(1608,11744370703),(1613,101167351849095),(1614,62129588420650),(1615,633900564749477784462659281046),(1619,9482684926257677164683),(1621,1080993118353195178),(1624,1053937981793214605),(1626,1153054011328569487),(1627,981870491076845706),(1628,129204361732262),(1629,986394433816969373),(1633,842273747645841542),(1642,842273747646120104),(1645,1116992770998689846),(1649,8670969634171383144587),(1651,140750441906333),(1657,74961592165889465115672726),(1659,1044962121572728967),(1664,136352328237113),(1665,8523238036351483216022),(1667,986391134476779675),(1670,103911969939548),(1672,517946396499173398),(1675,12214525975),(1677,14563901472),(1678,824254950418882710),(1681,126456051392551),(1682,828762948898177171),(1685,129204361732238),(1686,8633913996085943459883),(1689,128650578813027),(1691,47832514355238),(1692,151044402599570505968350543878),(1693,106115489857593),(1698,508942496047685664),(1701,517976086736068650),(1704,1819518574713471015),(1707,118207768879242),(1712,136901614207129),(1718,1058470169931014317),(1719,864793943195303969),(1720,96218609991815),(1722,27179851848),(1726,4362567736),(1727,90068884532268669761585190),(1729,27381178440),(1730,2454458798891716173517393928585256),(1731,1040432681274515591),(1733,6863017558368784269427),(1735,62129588215840),(1740,5903665253400881897533),(1742,66496823744058005826723980),(1744,869297543829495962),(1745,116006262300770),(1748,15772016779),(1749,129207784300683),(1752,106115221422141),(1755,6936818045460759527558),(1758,101167352111239),(1760,213858971246598),(1764,1085496717511073962),(1766,2213875032562933694490),(1767,91812912316438),(1768,1058470171944280203),(1769,1085496168560468137),(1770,2066283061176164335631),(1773,96218677100583),(1774,101708516966422),(1776,213858702778378),(1778,132504104640691),(1780,162181455118376),(1783,508942495980576800),(1784,544965794837422121),(1785,265742617940451370),(1786,1277985),(1787,2029367053930761338907),(1788,14905478146905801613352),(1789,2176950012070290743302),(1792,34456525915544702910005271),(1794,222654258888719),(1796,12886179873),(1800,101709188128800),(1803,299615947213726825630455423008),(1805,140753663484105),(1806,517972787932512298),(1807,123314861323729655803740198),(1808,297139463151911136130586968102),(1811,1572897),(1812,126456722931745),(1814,9150404801458388541468),(1816,103916399558813),(1817,11141234734),(1819,7084252352372630093856),(1820,3288653839),(1821,544971293066715168),(1829,10469515325),(1830,98412129615927),(1832,16108044397),(1833,761196308224655500),(1835,842267148361449518),(1838,1278045),(1840,224306345467980),(1844,5368971293),(1846,63228026216477),(1847,59379802447931),(1850,418874352126631976),(1852,77380440032884794013974680),(1854,105557143191584),(1856,1085496717980688557),(1858,100617059377294),(1861,463901001410535438),(1863,1040455772226789511),(1864,1080983769819512859),(1867,33853944816850376856010792),(1868,1116940540706218016),(1872,517946396431958042),(1873,1053905541703458854),(1879,1468222412562161670),(1880,8634076146022420430995),(1881,409863304178425888),(1883,981902378725490711),(1886,160949132097950102775195287562),(1889,7969822186296669536399),(1890,120409073868934),(1892,87970326577233),(1899,842273747780182166),(1900,1080899648656629792),(1901,1080959572443095072),(1902,136349643145248),(1908,990912328102002771),(1911,126454038577185),(1915,4243233079294842822703),(1916,12886147105),(1917,1053970413627695142),(1921,66528171491357),(1923,119859250954267),(1924,9150639005137793646639),(1926,10470228001),(1929,1117012566838542363),(1938,131957099561020),(1943,132504104665248),(1957,8191340772507913551894),(1958,136354274148384),(1975,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570460 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c25189cf1521 0x1b82251c0d70d0e 0x151406d841b090a 0x153402284a3083a) (w 0xf0c1e387950016 0x6ac3d384ad089e 0xaec391878f07c2 0xc6402080d7003a)) (q (w 0x29521e3c3470222 0x173c3b7877f02b6 0xf1c1a38687167e 0x2ec406080b887c3) (w 0x76c00480e30e96 0x1c8c3c28775095a 0x740d483470632 0xf1c1f080d70646))) (q (q (w 0x15fc54285488173 0x15346248c870946 0x362c0d680b90f2a 0xf1c0d483e10646) (w 0x1043c780d70d0e 0x1ef400540b98222 0x14f426a879b006a 0x33407180e7083a)) (q (w 0x10406b801d085e 0x91c4338b3e83b7 0xc6406b86871766 0x35c00e833d03b6) (w 0x46205cc3470172 0x133c26a879b1716 0x1e3c1a380d7003a 0x16c02080050172)))) (q (q (q (w 0x92428e8ee880b7 0x17c031805b0a8a 0xc6402080b90f1e 0x16e06b801d17d6) (w 0x133c26a88df0f35 0x1e3c1a380d7003a 0x16c11580410172 0x1a1c3ff405f8222)) (q (w 0x17c2a4843f09f2 0x35c00e805b0456 0x16e08883470172 0x1e402fcd170301) (w 0x1e4c75181ad04ce 0x90c301857f0f1e 0x16c34381a50986 0xd1c08880d7003a))) (q (q (w 0x24a202dc0b90082 0x1e3c3b281ab072a 0x1e41b740638082 0x4660be81810246) (w 0x6ac2b2857f05c1 0x46425380e1097e 0x18c26780410f1e 0x133c26a879b1716)) (q (w 0x1043c780d7003a 0x10424a878e80c7 0x4441a380630172 0x7404a805b0172) (w 0xd1c02d80b901ae 0x18e0d68efa80b7 0xc5446087f50cee 0x133c06b86870356))))) (q (q (q (q (w 0x1a60d680688173 0x44419e80b90f25 0x35c00e82bb068e 0x6ac03481508173) (w 0x1a63c987950f2e 0x1a43cd86a70a09 0xcf405c841d019a 0xaec1a3811100b6)) (q (w 0x120a034c0d7003a 0x35c34387b90646 0x18c6c540b98352 0x2e446083230cee) (w 0x35c34384cf09aa 0x6a4088834700b6 0x12143748d5080c7 0x5442218a830fb2))) (q (q (w 0x1e4c3ca87970a9a 0x2e62a28549083e 0x18bc13d8d330c2d 0x1e6c1918c9f1012) (w 0x10743c980cd0172 0x16c19e868700c6 0x35c00e83470222 0x892031c069045a)) (q (w 0x46426c8677094e 0x1a1c26788c10646 0x2f4a034c0d7003a 0x3343cd8b6f0646) (w 0x1e4c034841d0172 0x18c0ed81a5045a 0x16c06b801d067a 0x1d42031c3470222)))) (q (q (q (w 0x186c71c804710d2 0x162449482e50376 0x1d7c3b7854d050a 0x125426987970f2a) (w 0x4441a3805b0f26 0x16e02080630f1e 0x24a2034c4430a91 0x1e4c3ca875f0416)) (q (w 0x74126831909f6 0x1e3c088834701ae 0x16c19f804100c6 0x46403c88ea80b7) (w 0x35c34380e10b12 0x2e64a184cf00c7 0x2c0a02dce2700b5 0x37bc2bc41118d3e))) (q (q (w 0x1d7c62e876e8233 0xa043c781db8e8a 0x17c2105c04100b6 0x82a112c0d70d0e) (w 0x8ae02d82250f96 0x235c0d58ad91be9 0x8ac0c282439632 0x8ae02d80d70d0e)) (q (w 0x210c1bd821113e9 0x84602d82810d0e 0x15241cd8a731075 0xc940d58329087e) (w 0x35c58d819d0bfe 0x16c11282810f1e 0x1d0a15dc041101e 0x35c40782bb0422)))))) (q (q (q (q (q (w 0x67457142bb80b6 0xe2a170c05b01ae 0x84417081ab12f2 0x10411282bb0416) (w 0x8ae115805b0ab6 0x8ac0c582250e89 0x24a43af422580b6 0x35c112801c8457)) (q (w 0x1a1c2f8820a844b 0x6aa105c0d700b6 0xebc46b84c3047e 0xa0434381851632) (w 0x8440d542bb81ae 0x82c06b801d05c2 0x57402d82250576 0x16e02d80d70d0e))) (q (q (w 0x73c18a829505d5 0x412105c05b01ae 0x160408e421186d6 0x11c45fe800a844b) (w 0x16c2aa855f1ba2 0xa5618c80d7003a 0x382415dcd010739 0x24a2170c7a50efe)) (q (w 0x82c0ed42eb9752 0x35c020878f003a 0x2d476141db9c12 0x32c1d3800b0c5a) (w 0x19942858d2b10fa 0xc7460789bf1ba2 0x1042aa80930356 0xc6406b801d00b6)))) (q (q (q (w 0x211c15088388197 0x20cc61b83258016 0x16c0e78c61181a 0x7406582e10653) (w 0x21da065c1db01ae 0x35c00e88bf00b6 0x104175878e83b7 0x7406588bf0ebe)) (q (w 0x307a065ce0901ae 0x6940e28bff147a 0x35c00e805b0082 0x34da065c0cb05c3) (w 0x7460f81ad1a02 0x1043c7875f01ae 0x7410581a9052a 0x143450e420b81ae))) (q (q (w 0x65c038879902ea 0x28fc2798a5f1482 0x31418c86870416 0x5d602d80d70196) (w 0x143c283881f0c95 0xc744df8d6d0b8e 0x1042aa8093042a 0x6ac06b801d00b6)) (q (w 0xca400e420b8632 0x32c0ba820b01ae 0x151c21f8a308417 0x367210ac51d1482) (w 0x8540058295827a 0x65c037862b186e 0x7418c80cb0d0e 0x290414a421581ae))))) (q (q (q (q (w 0x1bc3158e1b0016 0x1a1c10a8185066a 0x32c18c80d7003a 0x1dfc550879a842b) (w 0x8543af8e270cc2 0x6ac020878f0416 0x237406b420b82ea 0x1d9c1088768842b)) (q (w 0x3b2214ac75d0eb6 0x14745208547007e 0x22a40b842eb832e 0x24a42c4812300f2) (w 0x1bc0ed829505d6 0x1043c781d7032e 0x35c00e814d0c9a 0x6ac065805b042a))) (q (q (w 0xb8418c820b02ea 0x746d4800a80df 0x36a406440cb81ae 0x2ec20a6c0d7003a) (w 0x20c00582a114a6 0x5340d58d2b1b52 0x74704877f0f4a 0x1920a6c05b01ae)) (q (w 0xc5406487f11056 0x19618c80d7003a 0xa84071813d1451 0x36a419a800b08e2) (w 0x5340cb80650356 0x16c18c80d7003a 0x24fc07180ca80cb 0x35c00e80651a3a)))) (q (q (q (w 0x3263a6879a80cb 0x1dfc3b7824b0f35 0x389c03280cb8ebe 0x35c011841c827b) (w 0x19468b806f027a 0x389c02d80410f1e 0x4f6460841c80cb 0x1e4a0a6c0410f1e)) (q (w 0x300c1cb417580de 0x110c184816483b7 0x76c3cb87d90bee 0x75426a874d087e) (w 0x6ac116877f0f36 0x2764020878f02ea 0x7468e83190aae 0x1940a680cd1486))) (q (q (w 0x389c02d80d700de 0x1e3c68b813c829b 0x389c0a6804102cb 0x20474287c4829b) (w 0x155c4ec89690016 0xc6402d806f00ca 0x740a683230fe2 0x8c24a417581ae)) (q (w 0x5d43c7805b01ae 0x75c0a6806f0082 0x8e02d8065029a 0x2c0718c250311) (w 0x10414f87bd176e 0xc6406b801d00b6 0x1354070840480cb 0x16c3cd875f1a02))))))) (q (q (q (q (q (q (w 0x8c03280410f1e 0x1be6f48a7c80b7 0x1e3c06b80630039 0x10a405c40638082) (w 0x1e3c07080d7003a 0x1d7c03184cf0082 0x8e011805b00ca 0x8a02dc0e10279)) (q (w 0x16244cb40239c4e 0x235c0d5895b00f2 0x74343845b033a 0x8c020878f01ae) (w 0x8fc336826280c7 0xec446b81ab05e6 0x6143af8b19075e 0x8c140878f00c6))) (q (q (w 0x35c0208687003a 0x8e350870c803b 0x99a020caf915fd 0x18e0bf8079039e) (w 0x1554021870712bd 0x1945fe83d480cb 0x73c6058bfb1436 0x2fc3b540658aaa)) (q (w 0x3341c940b98f1a 0xc9205fc36b0f9a 0x318461b826300ca 0x23da06bc1cf1816) (w 0x1d52071c77d0362 0xaec3bf8eb3017e 0x1e443bf876f06d6 0x155441140bf9c4e)))) (q (q (q (w 0x1d043d28f02827b 0x5d67088c0a829b 0x28aa0c4c2510699 0x10603e8dc10082) (w 0x2be45548e970d01 0x9bc135836b0c62 0x28aa0d8c0410fae 0x6c40bf836b0312)) (q (w 0x1dbc3cd81750eaa 0x8320bac5ef0b5e 0x5d40654189972e 0x28c3198a4882eb) (w 0x370434986eb02fa 0x1ec1b3869b0d46 0xc24220844300fa 0x180408a8d45060a))) (q (q (w 0x7449541b18fe6 0x1ba0bac17503af 0x1be1b3836504ee 0x76e27d8e170f35) (w 0x34040ed80650ea9 0x2fc109878f1042 0x22744d440658ede 0x15441738b471422)) (q (w 0x82e2aa80430042 0x1e3c09e81db0ea9 0x2fc3b780650416 0x2a843c7413d82ea) (w 0x1e5c09e875f093a 0x5d42aa879b00ca 0xc02032c77f017e 0x155445a8465092e))))) (q (q (q (q (w 0x644032413d803a 0x5d61e8886a80cb 0x1df2032c0650efd 0x2aa4784414d829a) (w 0xe741798c0b0eaa 0x76e28e80650f4a 0x38b40948aa90171 0x14740a687a5073a)) (q (w 0x3243c740b983b6 0x76e5fd8754829b 0xf3476e84ed0219 0x2e452080cb029a) (w 0x21a05cc51d017e 0x147405c89b101fa 0x145426089dc8173 0x18c5fd88370246))) (q (q (w 0x60207ec01d0ab6 0x1046e085c5002e 0x2e4c1a68aff0512 0x8141b58a2b15f2) (w 0x3f43aa40418f2a 0x2fc05c879b0082 0x255c1ea40fd80ca 0x2ddc3aa82f317f6)) (q (w 0x25bc2bf879b0082 0x1943b7855b01fa 0xeec38b89068083 0x156c05f80410772) (w 0x32c00e80b900ca 0x1dbc0d887968083 0x156c20987550f36 0x1ba05cc04100ca)))) (q (q (q (w 0x1546be83a1050a 0x15743cb8d010ebe 0x1be0378e3a80ab 0x10405c80550edd) (w 0x113430f40418322 0x106020877e80ab 0x4a41b48dcd0e35 0x147409188e48173)) (q (w 0x3f600e854502fa 0x151c73784210d05 0x24c4351410d86d6 0x43429582bf1566) (w 0xbd464284d309a2 0x5f441f812305f2 0x2a086c01d01c2 0x18c30541b18a26))) (q (q (w 0x1943ca8ba9070e 0x3ac7a640638ede 0x18c41589ab11ca 0x10405f846b137a) (w 0x385c3aa4063803a 0x10405f84fb01ae 0x1e6c031878f0ede 0x18e00e86888083)) (q (w 0x10606581910081 0x102032c9ab0f1d 0x48c64240418322 0x1dfa05fc01d02fa) (w 0x228c3aa40418082 0x82e6ed875481af 0x83600e85a90479 0x228417e86f900dd)))))) (q (q (q (q (q (w 0x1be3da8765050a 0x1a04184852b0705 0x20845158af90d06 0x1e6c0ad821386d6) (w 0x8563b785ef0b5e 0x24bc26d84df0475 0x195a116c5231316 0x1f6426d84df0ca6)) (q (w 0x1de43ba85810c62 0x7543c7423b8efa 0x1d54340820d0bea 0xdac3cb8a2b1bde) (w 0x10411d879b0c62 0x137c32941d5842a 0x1bc29482e30fb2 0x18c41b58a2d073a))) (q (q (w 0x10411d879b03aa 0x1754222406f842a 0x1bdc6ba89e70a8e 0x151a0eac6d30daa) (w 0x39d426d87250896 0x6cc071865706ea 0xa2c16782fd1c76 0xd4c30b80a903aa)) (q (w 0x18c430a85ef15f2 0x1ddc3ba84bd0476 0x175c2dd40e38efa 0x36f411e41d58402) (w 0x37ec438420d803a 0x8e4109820d0eaa 0xbcc18283090d02 0x8f40068a2b073a)))) (q (q (q (w 0x3600e836b0bde 0x12fc3b283531061 0xbf418283091262 0xe74109852b0a52) (w 0x34318836b145a 0x38c2f7879b0c62 0x360a006c04100de 0x22cc40d85d11246)) (q (w 0x8363dc87bf0f86 0xd4a109c7730f75 0x28143da88310a9a 0x14ac29482390426) (w 0x18c457c8a2d0d02 0x28ac41081e5041a 0x104071800d06d6 0x1c4428a400d80de))) (q (q (w 0x279c340851d0682 0x1be00e81230c62 0xbba006c00d0efd 0x8f2071c01d106e) (w 0x8364d5801d01de 0xc2c07180e70e5d 0x38403240e385e6 0x740d84065819a)) (q (w 0x1dac6e6839c81cf 0x20e04187548363 0x32c5be84790edd 0x24bc267816a8197) (w 0x2c0c47f42138a46 0x2be403d8e050d26 0x14bc20780c6842b 0x3bc10687530016))))) (q (q (q (q (w 0x1dec4d5886f11ca 0x31e00e812308d6 0x8f470b80e30ea9 0x13ec00e836b073a) (w 0x4a4063879b0f1e 0x1dbc065800d0082 0xc14050828c818f 0xd2c1a681e501c7)) (q (w 0x1e6c515839d02fa 0x1dbc063836b059e 0x355c4d540c7801a 0x155c7168123025a) (w 0x1d7c24e80b91b9a 0x12a205cc36b073a 0x26942268d8307b2 0x321428e817b0a2a))) (q (q (w 0x92c41d874d0736 0x1e3c09181330f36 0xdac1ce81590172 0x3406580c70ede) (w 0x5f2020c01d0082 0x37341a5834d01c6 0xe740f280410362 0x31c3b7836b1456)) (q (w 0x60a006c77f001a 0x644006404180f2 0x744a4800d8efe 0x261c4b189268173) (w 0x5cc2aa84b10aea 0xdac3e740c78d16 0xbe413b83a08197 0x3be18b829281c7)))) (q (q (q (w 0x84a096c01d1291 0x15fc3674173826e 0xdac61987191042 0x5cc63a878e8363) (w 0x1e3a106c7910ede 0x4dc115823b8426 0x33da11fc7910ede 0x281c263424b83a6)) (q (w 0x74234837714b2 0x208417984368513 0x145a146c76f001a 0x32c3cb4293938a) (w 0x26e2065c76f051a 0xa561dc83bb09d6 0xefc62084650915 0x284442e8a1b005a))) (q (q (w 0x103c2ba800b03a6 0x27644b480930812 0xe92150c55512ce 0x1e5a0a0c01d0282) (w 0xa843ca812d0422 0x34326876f0196 0x117c4bf40cb841a 0x13ac21d42a1803a)) (q (w 0x9ec1a0870885c3 0x3345a7844d0c36 0xb8e00e818102fe 0xdac4db812f00fd) (w 0x1e542a682e30582 0x16a400580451ba2 0x1dbc3c98559049a 0x1dc0be42e38fce)))))))) (q (q (q (q (q (q (q (w 0xd941b387a10346 0x1cbc03e807b060e 0x223c08a87f31a8a 0x83400682e30eaa) (w 0x1de05c87970ede 0xf0c2c1844307cd 0x14ac6c180331cc2 0x1a9451585c104ee)) (q (w 0x37c06a8dc115ee 0x1dbc3c9818102fe 0xb0436640338f2e 0x4bc0bd807f057e) (w 0x17044db82750266 0x934019836b1456 0x2e43cb876f0f26 0x3b6c06580770f1e))) (q (q (w 0x992019c76f0172 0x245400581fb1936 0x1d541798c1508c2 0x1e5413a851d1cba) (w 0x28ac2e08def1042 0x2e43cb836b0422 0x83432680330ede 0xce00e800d059e)) (q (w 0x1cbc179862f1079 0xa1431388210c2e 0x1e543c9875f0a9a 0xa843b783bf1406) (w 0x1de2ac868b05c2 0x1e40d68d2301ad 0xa142c482e51726 0x1dc3c7876f0ebe)))) (q (q (q (w 0xcc106800d051a 0x32e019875e80ef 0xbd42778a630361 0x28ac41085290e5e) (w 0x1e5c31381190b82 0x3403b80cb0ede 0x35e009807e8197 0x1dbc1728ed9025e)) (q (w 0x1d7c2c48929008e 0x1dc01980cb0f1e 0x19047a589b880ef 0x20d4066856d0712) (w 0x7424e846b0a6e 0x122406984268197 0x32c2778a590e56 0x32e00e875f08d6))) (q (q (w 0x32c3cb82110f29 0x193424e8555025a 0x3403b8033041a 0x17040ec82be8197) (w 0x1dbc3cb883f1456 0x1e3c05c875f01c2 0x12aa05cc0330196 0x264c59040cb83c2)) (q (w 0x146346805119ce 0x133c277892f13c1 0x466140823e81bf 0x19cc197817313c1) (w 0x131c22686190c5e 0x334346828101be 0x744bd40df803a 0x132c22f8b6482e7))))) (q (q (q (q (w 0x12220d8c01d098e 0x131c48987d51056 0x1a5430b844d0a96 0xa143cd815b09ca) (w 0x8a0ecc01d0ede 0x37cc30b854f0406 0x8e142815b10c2 0x1e3c39781d90eaa)) (q (w 0x38406c80dd01a6 0x1dbc08c855d019a 0x1b0401181bc83b3 0x4bc17f80130d2e) (w 0x5f416d82df008e 0x1dbc14281d90302 0x2eb2011c55d0f36 0x133426783d31056))) (q (q (w 0x1e3c23589ab0a6e 0x46401180cd01c2 0x135405f41bd803a 0x133c29789b883b3) (w 0x11ac07e88e50912 0x48c5d481d90f1e 0x6f43cd801d02fa 0x131a011c1190046)) (q (w 0xcbc277883d146a 0x4bc06582de81fb 0x1cba065c2851a22 0x384069878f01fa) (w 0x1dbc142868d019a 0x36c41a440fd803a 0x32c12a819b037b 0x11c5d482f30026)))) (q (q (q (w 0x6040be8d1105be 0x15743b7828501fa 0x13bc29b42038046 0x384069878f0e5e) (w 0x3d2c262423f819a 0x74346846b052a 0x2b54197880684ef 0x22042678c5b0f16)) (q (w 0x8fc13b878f017e 0x464011868d0406 0x502011c2810ebe 0x1f540d841198772) (w 0x2c02286a08283 0x131c20b846d0dd6 0x36406e8141143e 0x15d2022c01d019a))) (q (q (w 0x18c4445420389ea 0x299211fc7b10e66 0x6141d8427789de 0x9660a48258851b) (w 0x185a0dec24f0379 0x1ff412c854f056a 0x6bc57b870d037a 0x4bc17982e5036a)) (q (w 0xa1414d82db02ee 0x1d7c07081850aba 0x8c035878f0502 0x6b435d41b58ede) (w 0xb6c17982e5037b 0x1d7c0708185050a 0x1dbc035878f0502 0x23c40d5424f8046)))))) (q (q (q (q (q (w 0xa34197832d064e 0x6d4127875484b3 0x93e1798984836b 0x1d543ca827d0f2d) (w 0xa4a14dc2810ebe 0x2bb408f4293803a 0xb7413d82f30c5a 0x286c01f81ad05be)) (q (w 0x103c2048945077e 0x46449c403f8aaa 0x1d14397803f123e 0x3840c2818b031e) (w 0x1d7c035878f0aaa 0x6d414d8023027a 0x24180403f8502 0x14041ff844d1272))) (q (q (w 0x1e442aa8a7f1236 0x6d414d828116fa 0x14fc459403f807e 0xb7c5d283410f46) (w 0x2f044c481ad089a 0x1d7c0708665090e 0x74344806b0f1e 0xb7c17981bc8233)) (q (w 0x152c5da413d85b6 0x1e5408c8345037b 0xd341798db08233 0x9940d681fb05ba) (w 0x6140c1807904ce 0x1d7c035878f01c2 0x251c08c42658502 0x9940c280e1027a)))) (q (q (q (w 0xa043af806b0f1e 0x74011803f036a 0xfc011826516fa 0x2e9408d8c508233) (w 0x213c22680b70162 0xb7c16e827b05e6 0x199451e800b035a 0x15544a38dab0406)) (q (w 0x3840c2803f0232 0x1ac3c782810ebe 0x31f400e81b50046 0x1f4a011c76f003a) (w 0x34b464e403f889a 0x25cc25f87670ed2 0x2c63ca80230502 0x2e1c36e84d70621))) (q (q (w 0x381464281d90626 0xa041c8827d0976 0x48c0708795040a 0x1d542c48929025e) (w 0x9b444240b7803a 0x2dc4cb411984e2 0x1d54058849d0f1e 0x2de01182810aae)) (q (w 0x2e8c08dc27d0f69 0x34ec16e41b5840a 0x21c41b1811b036e 0x1d7c0c281b502ee) (w 0x46e3af80e10502 0xa0424e878f016e 0x2c43ca80230aae 0x31d411d40b18eaa))))) (q (q (q (q (w 0x2c415480b78ec6 0x9f474841778502 0x81610987ac836b 0x6d4494878f04fa) (w 0x2c43aa879502ee 0x1ac08d878e8163 0x8c14087550162 0x17fc3dc40b18f2a)) (q (w 0x8c39a85d100de 0x185c23f84588237 0x46c2a681778c36 0x3740698af70e06) (w 0xa14097813701c2 0x174c1008a4e8237 0x32c2a686171aa2 0x344416f80130d3e))) (q (q (w 0x4cc126811b0302 0xa009c285025e 0x11fc22c86ff0672 0x186c30b85870c5e) (w 0x27342a681d50d1a 0x8c14280130f6a 0x4e0978133026e 0x218c39a838d0f71)) (q (w 0x147455c40cb8046 0x17442de83ff0a2e 0x161c38c411b803a 0x46c1a283430402) (w 0x134c0ec812f0266 0x7409180e1190a 0x135c06587970f2a 0x1e3c07081d9190a)))) (q (q (q (w 0x155c1408013093a 0x8c4cb80b10f2a 0x16f2009c01d0246 0x6842a3834315ce) (w 0x32e2e886f51b06 0x5402888571e25 0x2bdc06e81bb0302 0x3a442e889230196)) (q (w 0x4dc09980130fb6 0x4e01189970f2a 0x743dc88cf04ed 0x18c42c6816e80a3) (w 0x66434d86b500a2 0x1e3c1b8873506da 0x5dc2a687b506c6 0x82434980030dfe))) (q (q (w 0x22ac1428ea10462 0x1e3c14084fb093a 0x12c02485bc8007 0x1460bf85d100fe) (w 0x37406c824d0f2a 0x34c001820502fa 0x1e3c06680d901ba 0x155c009892902fa)) (q (w 0x8c4cb80b10f2a 0x9ec04c8ba48007 0x1ee409e84d500de 0x1ed477785d10bfe) (w 0x6143ca85570f52 0x1d7c3c780e10162 0x8c140800300d6 0xffc70e4013826e))))))) (q (q (q (q (q (q (w 0x11342c3851b0402 0xa142a6861b0c2e 0xa043af806b0f1e 0x7409781330246) (w 0xd142b18c9c80df 0x1e6a04cc9851a6e 0x1a34243898900aa 0x1e3c04c82f3051a)) (q (w 0x156140806b0ebe 0x27ac459836d0c7d 0x14fc26884d50e3a 0x15422e89430dfa) (w 0x4dc3af878f01c2 0xa04035806f025e 0xc3ca85570f2e 0x3c4a02ac0130046))) (q (q (w 0x3a4435985ff044a 0x1d7c3c7801300aa 0x4dc140800300d6 0xe058800304ca) (w 0x21b2009c0230f25 0x74066850902b6 0x60464882de80ab 0x7ec142894700aa)) (q (w 0x35c1724055803a 0x154037c78f0b12 0x32ac0978133049a 0x48c149840900ea) (w 0x15600180230ab2 0x24da04cc28501bd 0xd8c22686550d96 0x160434a86311aae)))) (q (q (q (w 0x884789823f0692 0x1d4655894703f6 0x8c2ac80130006 0x1547838e91050a) (w 0x934037801d026e 0xa043af812f0266 0x1fdc072800a80ab 0x14c28e8a411dba)) (q (w 0x251c4d588e50e8a 0x16c3c74053803a 0x74011894700a6 0x137c26d83f280a7) (w 0x2bdc386879d0aa6 0x215a02dc5810bb2 0x3740dd8181002a 0x16c730879c80df))) (q (q (w 0x16042ec806f15ee 0x16bc0298e911e26 0x251c00981290246 0x1d7c00e800300aa) (w 0x8c40c440138502 0x22ac75080d90092 0x5f40bf875f0022 0xc2d7824d0026)) (q (w 0x9a45a740538502 0x151428e87710b86 0x12742358537099e 0x345c3c74055803a) (w 0x3340bf807900aa 0x8c140805302fa 0x1e42029c0030026 0x16e3c780558426))))) (q (q (q (q (w 0x4c0be805301c2 0x14c0098281016e 0x14e69182de8027 0x79444382f70f35) (w 0x2e8c7458b6d03fa 0x1c0c0bb854f036e 0x5ec57b80fd0e1a 0x13ec2d78133025e)) (q (w 0xc02980e101ba 0x8c0098755050a 0x67469d406f8502 0x348c397836316da) (w 0x14c069806f1156 0x8c00987550502 0x1cb41d4406f850a 0x27840fd82f3033a))) (q (q (w 0x21fc16f8df716da 0x15643aa8281026e 0x246a03ac2850046 0x1f0c3d88869080e) (w 0x2c46f881488163 0x2db437882b10132 0x1e3c12a82510d32 0x3a8406c80dd00f6)) (q (w 0x5f40bf89291156 0x16bc142806f00ea 0x1be00987550006 0x1d61a281190fd1) (w 0x1f402987930f2e 0x48c09980650302 0x5cc3ea872e8133 0x11ac26785450a3a)))) (q (q (q (w 0x334069878f0a6e 0x26604c817d1252 0x159c789857f04ed 0xb646fd855305ee) (w 0xd140fe82710e1a 0x27845d18e8b15ee 0x1f6c0bd80dd1d6e 0x4dc140802310fe)) (q (w 0xb7c03e80748163 0x3a4443f80b10302 0xa0409b81330fb6 0x24a402d40758046) (w 0xa04037809900ea 0x4c3aa80030b5e 0x137c03440038046 0xe00189968027))) (q (q (w 0x1ac3c782250f35 0x1e4c3cb82810ebe 0x8943c7405b928e 0x8c02d800280d3) (w 0x1ac0344003803a 0x16e00e8c7c8047 0xf22001c76f0006 0x38406e80d903ee)) (q (w 0xa1c13f888880d3 0x1be0c082df00fa 0x11c0db807d051d 0x8bc34f84e880eb) (w 0x5ec5d18e8b009a 0x602058c0d901ba 0x205203ac17d00ea 0x1e4c3cd80f9189e)))))) (q (q (q (q (q (w 0x18c411640b78f2e 0x268426a8ba08197 0x11b439b40c98192 0x18c45c840d7803a) (w 0x1e3a06fc7930f36 0x7426540fd893a 0x46e00e851a8233 0x1452094c01d098d)) (q (w 0x7442f412f803a 0x4f600e88bc826f 0x22d20a4c01d0911 0x744a9416f803a) (w 0x62600e8a1282ef 0x296a0d0c01d143d 0x7448441b5803a 0x7de00e88a683b3))) (q (q (w 0x2ce20fec01d1305 0x745a74201803a 0x82600e8bda840b 0x278a110c01d19c5) (w 0x745df4225803a 0x8fe00e8c6c8477 0x2a92128c01d1369 0x744e34255803a)) (q (w 0x8f600e823c84cb 0x14d2133c01d1375 0x742894269803a 0x9de00e840a84e3) (w 0x285a13ec01d17a9 0x74113428d803a 0xa3e00e89f0844f 0x235214dc01d13f5)))) (q (q (q (w 0x7407642a1803a 0xaa600e8eb081db 0x251a15ac01d1909 0x740a742bf803a) (w 0x19e00e8066829f 0x1882061c01d0185 0x7442542e3803a 0xbae00e883685cf)) (q (w 0x33ca177c01d1201 0x744724301803a 0x7060e08754803b 0x1d5210fc21f0ea9) (w 0x7443aa41cd839a 0x70e0e1875483a3 0x8a2131c2630ea9 0x8743aa4229849a))) (q (q (w 0x73e0e78754843b 0x21212fc25f0ea9 0x2043aa4085849a 0x7160e287548103) (w 0x2932182c24d133d 0x21443aa4307849a 0xc6657787548623 0x2d7a18ec9330ea9)) (q (w 0x2cac3aa4323849a 0xca65978754864b 0x1d52197cc070ea9 0x2fc43aa43359396) (w 0xcf660787548673 0x1d521a0cd710ea9 0x2c443aa434397e6 0xd1e6838754868b))))) (q (q (q (q (w 0x1f921a4cbed0ea9 0x23cc3aa434b849a 0xd9640b8754869b 0x275a1b3c62b0ea9) (w 0x277c3aa4369849a 0xdbe4f2875486db 0x26721b8cc3d0ea9 0x244c3aa4377849a)) (q (w 0xe1e61b87548707 0x32c213ec27d0ea9 0x20043aa4389849a 0x57e0af87548717) (w 0x89a1c8c51f0ea9 0x2f4c3aa4227849a 0xe5658587548727 0x1d5211bc2370ea9))) (q (q (w 0x11243aa43979016 0x77612681dc874b 0x1d52154c24d0551 0x6543aa43a78f7a) (w 0xebe5ff8754832b 0x1d521d8cbfd0ea9 0x11d43aa43c389ee 0xf463d78754878f)) (q (w 0x1d521ecc5cd0ea9 0x32e43aa43e19066 0x1016126894e87cf 0x1d52175c2eb0ea9) (w 0x2543aa440794ae 0x102e3e48754812b 0x1d52209c85b0ea9 0x2a6c3aa441791b6)))) (q (q (q (w 0xfb61f687548837 0x1d52210cc050ea9 0x9340f844299612 0x936035878e83e3) (w 0x32217c2f30cb5 0x15fc59a44378006 0xf0422685690c32 0xb7c06681190252)) (q (w 0x1116001877e8877 0x389a03bc00300ee 0x112e03b84498006 0x17cc3c980150ad1) (w 0xbd4515875900fe 0x20846e681330302 0xb4c168879706d6 0x79417a831b0506))) (q (q (w 0x16bc1b588211456 0x111422584370c9a 0x26410641e58ede 0x112c16781e50ede) (w 0x7960178e328133 0x8d204cc4490131 0x98429f84d303c2 0x3844a182e5130a)) (q (w 0xa1477c80f7049a 0x10dc0968098841b 0x8d600189b08133 0xc1a130cb150565) (w 0x15541fd8a1103de 0xc05c877e8567 0x26604c80031c4e 0x35a05cc0030171))))))))) (q (q (q (q (q (q (q (q (w 0x4cc07f40d789de 0x26140f085870db2 0xa1412680e105ca 0x185c31881d50c72) (w 0xa142a6861b08aa 0x8d477c80f7049a 0xc03b8a6d1c52 0x199c3da40778132)) (q (w 0x111405c807681ef 0x6b45e5820c81ff 0xc00682e50c9a 0x3604c824d0ab6) (w 0x1e540158a050f35 0x3fc11a836b0132 0xe644c241d58006 0x93438c86390c92))) (q (q (w 0x1934015828506d6 0xc3ca800d03aa 0x3fc11a80770132 0x1de1ba8a60801b) (w 0x120431f40ff8ba2 0x39d20eac9eb0a8a 0x269c38f81d51b1e 0x10dc326810506e6)) (q (w 0x3407180030eda 0x1ddc3bc80030eda 0xbd403b41058132 0x1be413987f31a8a) (w 0x41611a810480ef 0x1ecc0dd83c50ad1 0x291c43a89d10be6 0x9d43ac82110a52)))) (q (q (q (w 0xbd41b58a2b0b82 0x3f20ddc82105f2 0x6ec3dd8e91021a 0xdac4108dcd0266) (w 0x1934082800d059e 0x2642ab8445086e 0x3812006c4450172 0x2e8c5c98b030506)) (q (w 0x1ed41878a2b170e 0x3422281051bde 0x112422280b90132 0x7fc13587e8801b) (w 0xe841b98a748133 0xbe471040b9873a 0xdcc1378e0081fb 0xe741d082d905ba))) (q (q (w 0x4364d384b2820b 0x4ce17984cf0bc9 0x3621b812d0019 0xb8452c80ed077d) (w 0x3fe15880fe81db 0x33a0ddc17b0595 0x343af40cf88de 0x112422280030066)) (q (w 0x8f417584288007 0xce19f8002801b 0x756001855907a1 0x78620680830785) (w 0x329c0f0420d8006 0x18c10f83470006 0x2dda0eac00303aa 0x1d9c3df84b71126))))) (q (q (q (q (w 0x8466a5879283c3 0x8f63ca82358f2e 0x32ec001427583f6 0x27c0278bae8507) (w 0x43c03c817f0302 0xec0d6801b045e 0x15342c0815112ba 0x1e5c11a87930066)) (q (w 0x1d140c5879b0037 0x75413a87950506 0xd740a185ca8077 0x78413a8a0506c6) (w 0xec3cb879b0006 0x1a3412c403b83aa 0x7860ea827482a3 0xd8418e8a3b0411))) (q (q (w 0x1fa11ac003160a 0x124008875f01b2 0x17fc39c42598422 0x5f412c876901a6) (w 0x78411a812302fe 0xec0ea879502a2 0x96614880028077 0xa13ac2970005)) (q (w 0xde400142858532 0xa5e1bf80028523 0xa10cc2190005 0x87c00142238446) (w 0xa664018002843f 0xa0a3c1470005 0x50c0014145828a 0xac61ab80028287)))) (q (q (q (w 0xa09fc13f0005 0x4ec00142cb86fa 0xb861ac80028277 0xa172c35d0005) (w 0xd6c001430f86be 0xcfe1b080028637 0xa2a107c033041d 0xcc09c428b8066)) (q (w 0xa7e14f80028273 0xa19dc33b0005 0xdec001421d843a 0xa8e151800286af) (w 0xa14ec29d0005 0x85c001435186a2 0xd661c08002842f 0x20b21aac3550005))) (q (q (w 0x2324001435b8066 0x6260c4800286bb 0xa1afcc7b0005 0x289c0014305860a) (w 0x7660ec800286c3 0xa1b5ca2f0005 0x7dc00143198632 0xdd6461800283ef)) (q (w 0xa1bccb730005 0x248400141fd83fa 0xdf6446800286f7 0x2eba18ec31d0005) (w 0xca4001437f8066 0xe064a680028653 0xa1ccc8e30005 0x256400143398672)))))) (q (q (q (q (q (w 0x10de4418002878b 0xa222cbc70005 0x884001444999aa 0x112e0198a6a8443) (w 0xa227c9770005 0x8ec0014455965a 0x116e0198d7e8477 0xa22ec97d0005)) (q (w 0x340c001445f994e 0x11a64cd800288c3 0xa23ac9a30005 0x242c00143438686) (w 0x11fe4d6800288f3 0xa240c9af0005 0x9440014347868e 0xd261a4800284a3))) (q (q (w 0x1ac2241cec50005 0x280400144858066 0x12262f48002890f 0xa245c80d0005) (w 0xd2c001449593a6 0x125e63180028697 0xa1b2c3650005 0x35bc001427784ee)) (q (w 0x128e6db8002893b 0xa253c82f0005 0x100c001436d86da 0xdbe1b780028807) (w 0xa0b0c1610005 0xfe4001437786ee 0x12a6470800287f3 0xa1c9c3930005)))) (q (q (q (w 0xe5400144ab93f2 0x8de11b8002872b 0xa150c2a10005 0x38c400144ad9412) (w 0x12d66d080028967 0xa25bc98d0005 0x286400143a5874a 0xaa615480028973)) (q (w 0xa25dca870005 0xccc00144bd8b36 0x53e0a780028667 0xa1d3c3a70005) (w 0x65400144c38cbe 0x131e26c8002832b 0xa01ac0350005 0x3cc00144c99446))) (q (q (w 0x132e740800281e7 0xa266ced70005 0xf5c00144d98e76 0xd3e1a7800287af) (w 0xa1e7c3cf0005 0x1ca400143eb87d6 0x137e299800289bb 0xa270c5710005)) (q (w 0xf0c00144e58b46 0x13a651c80028787 0xa275c03315a1 0x103400143d187a2) (w 0x13b63e88002881b 0xa1ecc3d90005 0xb9c00144f38afa 0x13d6322800285cf))))) (q (q (q (q (w 0xa27bc8c50005 0x25b400144f9960a 0x1016202800289ff 0xa281ce570005) (w 0xcc54a42bd857a 0x25604a80028a0b 0xa205c40b0005 0x7d400144138826)) (q (w 0x426084800283eb 0xa20cc4190005 0x330c0014417882e 0xfc61f880028a0f) (w 0x9121f6c3ed0005 0xcc15242458066 0x14264148002854b 0xa200c4010005))) (q (q (w 0x184001442d885a 0xe085800280c3 0x2c204ec0330139 0xcc34e40b18066) (w 0x1d601980748217 0x2942019c0330209 0x8c473e41058ba2 0x12fc30d422f845e)) (q (w 0x142e06c80a10146 0x844024822f06fd 0x142c0bf80110f2a 0x84611a812302fa) (w 0x8443c481570e9d 0x78411a81230286 0xb9a0f0c1d50076 0x382471481430a9a)))) (q (q (q (w 0xec0f0802b0f2a 0xac424f403b83aa 0x158c3c941e18aa2 0x54122879505ce) (w 0x82422684af0f2e 0x38449485890246 0x8740f0878f0ebe 0x78601d81d50aae)) (q (w 0x11ac47482e30015 0x82e03c820a8423 0x84432588e704e1 0x84648c896b08d6) (w 0x20d40d583ef0241 0x29641df835902c6 0x1407882c705de 0x127c4d5801d0292))) (q (q (w 0x2192090c46b05ca 0x50c0a382991a36 0x246410884510242 0x7542ab88e90aa2) (w 0xb7a0b1c1e10076 0x1d7c07085890416 0x1cc2105c33f04f6 0x1cfa117c17d0bfe)) (q (w 0x24a4138c75d02ae 0x48c0a1822f058f 0x58c0b2878f0416 0x5843a9416383c2) (w 0x6ac1248c4f09aa 0xcec10484df089a 0x50c3a241e1843a 0x7540c5824d03c2))))))) (q (q (q (q (q (q (w 0x58c713803b02c6 0x1d4c011874a83c3 0x82e141818b0866 0x9ec3bf82fd05b5) (w 0x38240a1833f01c2 0x9340f0820b010e 0x7e20f0c1630ebe 0x95400585a50386)) (q (w 0x17442de83ff03b2 0xac0a18d61007a 0x6ac5fb8e091df2 0x6140fd833b043a) (w 0x47a0ecc37b0f2a 0xa6407a827714be 0xcc401e832f0a3a 0xd8c1ac81ab1166))) (q (q (w 0x50c172833f06ea 0x5447048ef90056 0x1e540f0837b03b2 0xec0b1818500d6) (w 0x99c01dc1d50aae 0x1d142bd879482c7 0xc840e084c683ab 0x46c18683f483b3)) (q (w 0x349433c819f04be 0x6ac18b84790f4e 0xcec1f88503028a 0xec0b181d90502) (w 0x67e0e684208237 0xcfc1d381450016 0xe4a0f0c03b0236 0x1dfc1ce82f30692)))) (q (q (q (w 0xd414082e506c6 0x51c0cf8506806b 0x58c0f0811b006a 0xec1408e270076) (w 0x1e3c4608248806b 0x46e1d781aa8077 0x824236800b052e 0x25418d821d043e)) (q (w 0x67e2d88aa882c7 0x78625f8cdb0c29 0x35f20cfce3b033d 0x1e340c98a4f04f2) (w 0x1d140cf87b90f7e 0x17bc0d582ab0522 0xebc10f836303f6 0x11b4005816303c2))) (q (q (w 0xc6c104844d0076 0x87c10e8035012a 0x64e34785aa82c7 0x133c14681e50231) (w 0x1e3a0cfc5e3126a 0x9c43a2819f1252 0xd404a83af0326 0x50c10e81450016)) (q (w 0x58e0b1821f0246 0x18b40c9c44d0075 0x87c2ab81630aa2 0x18c464687b882c7) (w 0x82422686190c36 0xac413d821d043e 0xebc1b7419f82c6 0xac41a8819f0532))))) (q (q (q (q (w 0xcfa0b1c21d02c6 0x24120cac2e1032a 0x5a64fb838f02d2 0x23429783a507b1) (w 0x98c0f78169185e 0x13e405e81ab03ee 0x23620683950992 0x2541c88195068e)) (q (w 0x18a0b4c163006a 0xcd40e183c308be 0xa1415181ab04c6 0x58c04a8169032a) (w 0x58c1a3823482d3 0x64c0fe416982d2 0x70c005834d00ba 0xa8c0d5826308ce))) (q (q (w 0x58c0b48195050a 0x2341e14163812a 0x119c04182370722 0x3be4704814306ce) (w 0xd404a821f074a 0x368c104408d830a 0x389a0b4c54d0c62 0x614046819583ea)) (q (w 0xd2046c03502c6 0x105a046c08d025a 0x87c25482630ab2 0x10a20b1c21f068e) (w 0x67e3f38503039a 0x16ac08081c105d1 0x30c52986788383 0xa841b283630382)))) (q (q (q (w 0x67c1478007053a 0xa0419d821d0412 0x98a061c12d02c6 0x4b4061879b05d6) (w 0xa7c23486a88187 0x155c061819f825a 0xd9c0b440c382c6 0x1e5477c8e091c52)) (q (w 0xa040cf80c3010e 0xd40b18557025a 0x178c1784035811a 0xcd41588503039a) (w 0xd60468035028a 0xbc1008a250279 0xbe00382691c66 0x123a046cbdf1551))) (q (q (w 0xec26a84531d6e 0x8f201dc06b049a 0x30e0fd855907a2 0x6a09ec4b50e89) (w 0xec3cd855907a2 0x1e6c2ac83d10f2a 0x46a00dc0350186 0x140c0eb833b09be)) (q (w 0x6c064878f069e 0xee01a821f0aae 0x932061c1610e89 0x58e3af80b7816e) (w 0xcec26f80c30355 0xec0c581631c4e 0xd24005403b8036 0xdd41cc81ab065e)))))) (q (q (q (q (q (w 0x6e00d803b09f2 0x1d7c00d8e3b0efd 0xec17283630f36 0x62c09e8e268037) (w 0xce200dc03b0036 0x1e4206403b913a 0x30e00d812302fe 0x5f406e80d900a1)) (q (w 0x30c3cb875f0f2a 0x1e4a00dc01b0246 0x8e3cd87970046 0x6e00d80518ebe) (w 0xee01d831d0671 0x3784034870f03c5 0x112c2c283f28187 0x153411882b70c6e))) (q (q (w 0x39443ca8f250cfe 0x15641e884410f26 0x4f609a85231316 0x58e25082130f2e) (w 0x4c409a848d095d 0x8ac22980e10b12 0xf7c11e81630f1e 0x1d7c5d087911316)) (q (w 0x832098c55907a2 0x84c091840d0102 0x58e01a81310f22 0x1d7c0b184010f1d) (w 0x11047288ab682c7 0x24bc4c5852307be 0x58c32687970f22 0x4c600d80350262)))) (q (q (q (w 0x6c0b1c1511c4d 0x156401d401b8262 0xe941c88cb48077 0x4c610f868f081a) (w 0x1e6c3bf82fd0979 0x8b4328840282d3 0x1dac3b1875d125e 0x16bc2f7813102d2)) (q (w 0x4b401a801b043e 0x129c1e141698036 0x38243a384670106 0x87c01d813102d2) (w 0x1e6a01dc01b006a 0x20e1b182cb011a 0x236347810118fe 0x40643c857f16ed))) (q (q (w 0xc6c51d8523118d 0xd8c25d84a708f2 0x392c01785031c76 0x16b4201878f043a) (w 0x25417e8e3b0202 0x1dfc3af87910f36 0xd400d8095011a 0xd041b7408d8076)) (q (w 0x84c0058123051a 0x133c26a878f069e 0x100c1b1821d125e 0x1e6c2ab82fd1c76) (w 0x16c3bf875f0f22 0xec00d8035011a 0x652046c01b025a 0xec0468095830a))))) (q (q (q (q (w 0x14017401b8036 0x6c006879a805f 0xee09683d0801b 0x7ec1b18123061d) (w 0x6ac18b84c6811b 0x4060ec833b04be 0x8f410989230279 0x1e4c3c884a11ca2)) (q (w 0x3c9404688fa8263 0x288453f823d04f6 0x1e5c09887910f1e 0x342ac803b006a) (w 0x1cc390843c811b 0x3b40d584470bce 0xd2420a800b01de 0xec017868b03b2))) (q (q (w 0x18bc548402f8ab2 0x24bc3978615099e 0x1e3c2a684fd08a6 0xbc3c887930f2a) (w 0x23434585590076 0x389c00d800d006a 0x6c0a7801b0502 0x6e29288fa801b)) (q (w 0x87c281846d0411 0x60459989e0805f 0xa9c15c83aa806b 0x28143b4403b93de) (w 0x140a039c76b0ece 0x1c02046c33b0236 0x38ca076c33b09ea 0x440be40ef80f2)))) (q (q (q (w 0x714077401182fe 0xa4403981ab0b12 0x37d2039c3630676 0x12dc3a240ef89da) (w 0xedc281411b8316 0x3411b855b0263 0x1e3c0178082827b 0xc6c006821d00e6)) (q (w 0x46c09e8007046e 0xd8c15d8a8c80e7 0x20e18d8073046e 0xac5028d99141d) (w 0x3be470480870182 0x20c0c282370f2a 0x1aa2039c13d00e6 0x75c11b84df037a))) (q (q (w 0x822039c1fb00e6 0x1cc19f408388e2 0x156c098800c80e7 0x31343a24087843e) (w 0x1e7c39880350602 0x71471980790302 0x9d405a82090356 0x87c04380bd015e)) (q (w 0x1cc1a8821d0676 0xa8c0464035801a 0xd60398035050a 0x6ac0e286690751) (w 0x341db850304ea 0xa62043c3510676 0x21c2ad83ed075e 0xd40c2818b0e8a)))))))) (q (q (q (q (q (q (w 0x75c039821d043e 0x1ce19981aa806b 0x21e006832509f2 0x6aa01ac1d7006a) (w 0x379418d408d864a 0x346e981ab08aa 0x30610f833b006a 0x24d208dce3b1c6d)) (q (w 0xa3a098c73f1076 0x87400685030706 0x1e6a09ec21f0ab6 0xa5c1b181310236) (w 0x87c2ad83450356 0x4f4236878f0676 0x87401a800d0412 0x55a09ec21f0182))) (q (q (w 0x55e3c687b10256 0x5a63a28bdf1552 0xc6c1b1813d052e 0x156c1a281ab0182) (w 0xcec0068035043e 0x4f61c385028183 0x156c1a281ab04ea 0x30419d800d006a)) (q (w 0x11e40d540c1843e 0x38241c383450a06 0x156c060818503ea 0xd4006821f0676) (w 0x4c408d878e8183 0xcf42b981071c12 0xd8c0d5842d07ce 0x132404380bd016a)))) (q (q (q (w 0x1e6c11b839509f2 0x3040068035064a 0x46e0608086817b 0xd8c0d5835902d1) (w 0x8d419282e509f2 0x2f400680c10236 0x25601a80bd012a 0x2f623883e304a1)) (q (w 0xa620d80290621 0x87400680830279 0x4f2060c095043e 0x34164862908de) (w 0x181404581028237 0xef409b85eb066e 0x140c237862911b2 0x6ac20d85990052))) (q (q (w 0xd4006805b0236 0x87c04a831b0676 0x1d7c71d81568117 0x1812081c7450efe) (w 0xf541dc88fd0bd6 0x7142cc83110052 0x22c08182970356 0x16c18d83630182)) (q (w 0xcec10f8035001a 0xa64014836e8117 0x30610e800d06a2 0x16c0608e270115) (w 0xa6201ac035012a 0xcfc13181d10e8e 0xd60068095006a 0xe0c045c22b0f1d))))) (q (q (q (q (w 0x48c00681450a06 0x25610f80350ab6 0x1d1409484cf0935 0x2cc09d80c18176) (w 0xd400683830a06 0x22c04a821f0ab6 0x3ba045c0350246 0x2560a18e090562)) (q (w 0x1d1439988270911 0xcec0c5818f02f2 0x3840c18e27049a 0x22c126875f012a) (w 0x4f2045c0350246 0x6c39f4095828a 0x1e3c0be80e1080e 0x1d8c4e0875c8037))) (q (q (w 0xe2c1d18c3481df 0xc2081c86509e2 0x5f4066817f00f2 0x51408185028063) (w 0xfec0184103801a 0xc60e8838b07a6 0x140c1b680b30181 0xd5409181030062)) (q (w 0xc6045800d006a 0x51428181bd076d 0x87c01a800d03f6 0xc6018878f0192) (w 0x25600680950069 0x89430e842f0599 0xc642678c790f36 0x6ac2bf859704fa)))) (q (q (q (w 0xdb41d880290716 0xd415883550676 0xa6006808b0062 0x1dfc3af82fd0cb1) (w 0x4a431784cf0f36 0x52c65b80bb078a 0xd41aa821d0052 0x254045803100b6)) (q (w 0xd541c3836c8053 0xb1c006808b006a 0xc402d80290f1e 0x37d2014c0350246) (w 0x74471940318286 0x1e4006835506da 0x48c12680e10306 0xa46fa80350ebe))) (q (q (w 0xa440d540298116 0x744210408b8666 0x5fc03c8466812b 0x30601480350246) (w 0xccc1a1808b0751 0x22e0c2800d064a 0x3409d813f0815 0xa401a808b1c12)) (q (w 0xedc253408b8182 0x3042ad8df5001a 0x7d2045c0350116 0x4ec19a4103874a) (w 0x61404581031c12 0x22e01480350182 0x3419284e100e5 0x1e3c2c480ee80e7)))))) (q (q (q (q (q (w 0x15cc31481070c5e 0xa8c05980bb0e8a 0xcd425380790922 0x1cc1a3826308ce) (w 0xd4014808b001a 0x3be00383348183 0x1cc077849d0181 0xa601a80290116)) (q (w 0xd60e786690f6d 0x73c2ad821f04c5 0xd60068029006a 0x2c1dd88d90e4d) (w 0x38cc1eb84d9079e 0xd7425c84370356 0xa7c0af833b089e 0x38ca039c21d039e))) (q (q (w 0x1cc1e3800b09b2 0xd4039c3e1043a 0xd60068029039e 0x1394016815f1781) (w 0x24b42bb81db0892 0x87c19d821d0ab6 0x340148035039e 0x3401481cf04c6)) (q (w 0x3401481cf00e6 0xb619383aa8053 0x9c201ac1870ebd 0x1fa039c17b01c2) (w 0x12bc0be8015008e 0x11343c7805f00e6 0x26c10e8209005e 0x140c03184790d1a)))) (q (q (q (w 0xa42ad83710356 0x5610f833b001a 0x1e44267812b02d5 0x1e4202fc49b005f) (w 0x17c00d80738256 0x11e43a2801517be 0xdc40d5850304ea 0x34014821f0ab6)) (q (w 0xec400640158676 0x382203fc21f0ab6 0x156c1b881ab08f2 0x3b419d800d043e) (w 0x140c00a8029030a 0xb1c3c7401580fe 0x50c0a285030706 0x1a34091821f0ab6))) (q (q (w 0xa4006801500c6 0x87c2ad83b080ff 0x2f7c02f801a8117 0x1fc04584a70e8a) (w 0x3400a82b10246 0x31433181168037 0x3be42538d61006e 0x1a3400d81851c12)) (q (w 0xdc40d5801500c6 0x3410f833b0ab6 0x10043ae40158052 0x124c33a82f3073a) (w 0x12cc1cb85390ade 0x8241e883250356 0x5245a0893b0f1e 0x2d451d8363025e))))) (q (q (q (w 0x132419f831d05ca 0x34014808709f2 0x114c23b401b802a 0xb9202fc4010ec6) (w 0xb0c3af407f8966 0x34192807e810f 0x17c3c7407f802a 0x2f7c1318b0f020e)) (q (w 0xc7451d8b470e8a 0x6c00a83d1046e 0x2f7c4f4405f80fe 0x5403f82e50117) (w 0x5427c801b00be 0x17e0a3800a8037 0x1e3c03fc12300a9 0x120c091875f1252))) (q (w 0x10b4046401b8036 0x21a046c2bf1c12 0x6b4259830f04f6 0x5447044087849a) (w 0x156c1928bc1010e 0x25400d806b011a 0x21e0068029002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,131957167767691),(6,1884206),(7,409875948360884249),(8,2147696647),(9,66528037380128),(10,100067034685486),(13,8855256884187763163168),(14,990912328974418034),(15,121510666362994),(16,1058472920454586482),(17,1117024664418705441),(19,8117490733720645378202),(20,2031662),(21,131954281152545),(22,1153058406758056117),(23,8043748740640756989981),(24,14698111009),(25,282269976067918500477540810784),(26,12215058446),(29,9445602260534944743539),(31,36574212297353739012333590),(32,9596780566),(33,1058472920454709362),(34,4685778901470669912730818713149463),(39,58830448975883),(40,1117024664419745825),(41,8486321959278500765718),(42,119861196095514),(45,1974465),(47,120406926311558),(48,1080993118688469106),(49,256),(50,986372988440338455),(51,8080637785666051260531),(52,324298209524637706),(53,1761313),(54,9187564034427402395801),(55,2332742040212813377453618920423446),(57,14629969947),(58,4206321549807121072150),(59,34156139360236095259664416),(63,119861197103136),(64,9597706286),(65,8634062599486725767282),(66,78624343506991),(67,8855256909479148412974),(69,1080992568060649628),(72,508942495175229478),(73,1058470170803470504),(74,127005002620974),(76,3948067138273282482221),(78,1825634758701706757424795370045455),(86,20106926480519125504680028174729732140),(88,3911173644627768205335),(91,9150666050924544712737),(92,19940691821694616254342440043199905824),(94,9150571452794127147122),(95,986336702744494102),(97,297139463151911147126441304074),(99,9187564045425673191538),(100,136354072289312),(101,4464630041374624538656),(103,1121514516863148146),(107,1121516718168154259),(111,1117019159143473202),(113,508942495712092192),(114,1035946122064060530),(115,8634067138824708964486),(121,10403012701),(123,8855491124144945102947),(124,136349642858551),(125,1085473624411078809),(126,19940691821694616254346948041410707494),(127,297139765530958013924033110064),(128,1121496924005982254),(130,8634112117639868145706),(131,118211594469526),(132,136901480063111),(133,4206132396423546994706),(134,33853797224871844670578728),(135,93469629595694),(136,19646963250823611354791942),(137,1035927976699158551),(138,508942495175147534),(140,118761685827734),(142,4464621029776047923233),(144,338960121814511499895195946880787280969842),(146,224852074258438),(147,1116998822071083160),(148,118761685926038),(150,2040049),(153,1121528813869277241),(156,10404368996933625331722),(160,8523382168583398432918),(161,14698127515),(163,14698111115),(164,120410617782426),(166,136353803894816),(167,1499250),(168,16711688225),(172,1116998272919207993),(173,16643956851),(174,140750441750681),(176,106114214764697),(177,2039841),(178,136353804632096),(179,2398324453952643661847),(183,1017933926604423282),(185,1058466873409683661),(186,72846304000435343800205447),(187,118761685926023),(196,129207382007947),(198,14631010386),(201,136353804869814),(208,1040450275608019079),(209,222104838832168),(216,8523382169133892862102),(217,544992186337779753),(218,1040450275608289415),(221,34760380859587022515560463),(226,127004935774254),(227,105556874756128),(231,127005875298350),(234,128653330358337),(238,1035927981061693487),(245,702628070041542716),(246,1918673077040220094479),(248,71032952232041246001872943),(251,120960977617043),(254,120410617757835),(257,9150643533480527052914),(258,1035946125889290374),(260,1053962723422060682),(263,1342130966025822218),(264,74962034910267431640809586),(265,118203607154714),(266,36572404331758890657112070),(267,11611234443),(268,15772000427),(269,9150666024530427109408),(270,11476754478),(272,129207314825355),(273,15771984011),(275,70730241085224981237751855),(276,1053936882281431087),(277,100061396860954),(285,120410080772243),(286,1080992568865349674),(287,115459191160925),(289,1153027618217599009),(290,34457595840204629315076102),(293,1044962121572868231),(294,704545),(295,101710664491058),(300,12282405043),(304,71032915316054891789631602),(305,11409866798),(306,72544220132991775053922418),(307,16644964535),(314,12148170899),(320,1581239),(321,120409476645021),(322,12148170866),(324,75264524642103917632733299),(325,1378131176279400466),(327,70730241085215083955568755),(328,12953559221),(329,8855495625552529277082),(330,9187519000632232583282),(331,12685058205),(332,98415552807026),(333,1121511768352768114),(335,12282388594),(336,128657558528147),(337,12013690994),(338,34457595885250522737139744),(339,819754100241612915),(340,128657558495279),(344,12013887643),(345,614090803705735640322612805679),(346,8080367507011749019670),(350,66497856874319423049252979),(351,2040001),(352,517972787932028935),(354,1121528813870309557),(355,7084369465204394950682),(357,12953559197),(368,12617924778),(370,12617859226),(385,981890282352754776),(386,128657021624367),(387,8560329705972183662639),(391,103366039781530),(393,31339235852329),(397,12617924762),(401,8523413684433464639535),(404,12617859118),(413,11611234350),(415,11946770586),(419,120407933018158),(421,1035946124077326383),(423,124259243548786),(425,544999333499256905),(426,12684976283),(427,12953559213),(428,12684992669),(429,86322065752154),(431,132504104575136),(432,129205234016395),(436,75264524655623515695136815),(437,129205569691802),(443,1053940179675463727),(444,1080993118353178778),(445,136904365744242),(446,869288196906827891),(448,103364428980338),(450,1121523314097201198),(451,15503253550),(452,1053936331586117679),(454,136902150955161),(460,106114483306650),(461,66526292607008),(471,11342503982),(473,5030577388247358108008081149845526),(482,134153036259442),(500,1121528813870309490),(501,6936498252499659743319),(502,756691059396722734),(504,136901479989383),(508,129207784521867),(510,995413728706117746),(514,1053945678844493871),(521,846761401334513710),(524,1080993118688264238),(526,48384350355478),(529,8486321991165344604202),(531,10402136086),(536,8855473088860211470383),(537,131951865233441),(538,6346400623067902591112),(539,12416622746),(540,47833453879321),(541,5050854846392788943917650935169062),(546,12416622762),(552,1121520566727778418),(555,1117024664420008051),(557,10994736875882827579430),(558,136903292002418),(559,1157554312287314059),(560,1040432681274671254),(561,56631425966121),(562,120410819158130),(563,11409670190),(565,120410953375858),(567,118211661160562),(568,120410684416114),(569,614089292400828640248531665010),(570,1058449278807416946),(575,9482684920207946965106),(576,124259511984242),(577,14698111110),(578,34457706651298199509360650),(579,132506923147421),(580,12953518237),(581,106115221528736),(586,140750441783456),(587,118209849516179),(588,1040455772965273766),(590,105563519238177),(591,8634062633022300176498),(593,846777345595490438),(595,10537361542),(597,846776797584769139),(598,9187293785461324038258),(600,1153054011530428621),(602,106114281873562),(603,106114818744474),(605,12617703571),(609,136901479964807),(610,633900564269749862850587328626),(611,136901547188390),(612,819748601005752435),(613,132506923581613),(614,100617461899414),(622,16174817437),(623,106115020046450),(624,106115020177522),(627,1121522765482598514),(628,1058466321237368946),(629,1992482575180009390086),(630,120409476710557),(632,986406525491798130),(633,1157562009069740198),(634,136902151151776),(635,136354609651826),(636,12148097178),(639,101167351783538),(641,94018043166766),(642,1342132619454013450),(644,8670816491989286207622),(645,8634112154473641205779),(664,75264155662188648540119154),(667,986407080079573106),(680,1017933926738837618),(682,129208120270962),(684,15436898419),(685,15705333875),(687,9150643533480057020530),(708,47832447057934),(713,108807751488354105707266086),(731,3948049129371794194446),(751,33853944816841031007174696),(758,8855495625552462184620),(767,16711688345),(774,1116959235759603768),(776,517973337419776051),(785,124808731189362),(788,134154512908402),(790,124258908258418),(800,136905641074802),(801,136905640812658),(817,127008760848519),(821,3732409073848838952774638649884808),(824,824242854582960266),(841,213856219643910),(842,66528171671602),(844,218254266155014),(845,213308745809960),(847,222652312666118),(848,224851335921670),(852,1117016964482875506),(855,3318043),(860,963856092365529116),(863,3186983),(866,3186987),(872,3186995),(875,66526561099808),(884,222656742391880),(885,224306009833544),(893,3187027),(894,3318099),(907,1085494518957662409),(920,117659959230487),(975,106115489931417),(1002,119311441690777),(1004,544999334170386520),(1009,75264635128894884081279129),(1012,463901001410535466),(1017,508942495779250208),(1026,544971292731129894),(1028,1121496924475826326),(1043,106115288629401),(1058,1499200),(1062,17248952384),(1065,995408228329308296),(1067,544997684231585830),(1068,981868283596857368),(1074,986407080079450226),(1076,62127574745120),(1083,75264524655623513413435506),(1091,1918659564040838266886),(1092,32340684347767820887670790),(1093,66528238559257),(1096,539776617656859333420493430790),(1098,1116976274834137143),(1100,463924642386993199),(1104,544971292731113504),(1106,517944196267687955),(1110,463901551636135983),(1112,905332938857848998),(1113,62129588371516),(1115,1117016966630621298),(1116,62129588273200),(1125,544998782669357081),(1128,1121528812594954408),(1146,9187464955233519591538),(1147,66528171720760),(1148,6107578442),(1153,35737886261277),(1172,47832447057946),(1178,5905842205),(1181,134705007009907),(1183,100616656593031),(1194,28110587807869520008265734),(1200,8671014676764995158130),(1212,1121523313761656947),(1216,50031470288921),(1223,986406527370879090),(1225,136902151053469),(1226,131954280636463),(1235,224854490456104),(1237,986406526230118514),(1249,544998782937866269),(1254,74962256307231153776885810),(1261,10469728338),(1267,66528171884636),(1269,63779258589276),(1273,292760367212527630),(1281,1085496717980950733),(1282,544998784414605372),(1283,134704335847539),(1288,1058473471284396146),(1290,1085494516071604377),(1293,127008761258150),(1309,950359589014364275),(1311,9445854480805909438578),(1312,121510733349021),(1319,517973337956999210),(1324,136903762043084),(1331,579425458704555252495883436079),(1336,77380440032882037784887334),(1343,1785949),(1348,119857237147681),(1358,819738705199775883),(1363,63228495716405),(1364,66528171753532),(1378,69823804902845401920643094),(1391,1121523315305357481),(1401,9150404801464227528795),(1404,66524815990816),(1406,14905383578460452413472),(1407,1747432393037717551),(1408,222657211752454),(1409,1819489987075645487),(1437,100065759207472),(1440,8523382168583801094294),(1442,508942495175147549),(1457,131957301944492),(1460,31131758528153741401669642),(1461,164380478373928),(1466,127008760782983),(1482,129207784546474),(1486,5906112541),(1487,12886179928),(1489,463901001343385614),(1494,10469703712),(1519,14631010397),(1524,6789163015433339715732),(1531,136902151053472),(1572,517972787932479526),(1573,1117024664621293736),(1576,136353804386393),(1581,14362542169),(1588,30238516133913),(1664,136352328237113),(1670,103911969939548),(1677,14563901472),(1681,126456051392551),(1691,47832514355238),(1692,151044402599570505968350543878),(1698,508942496047685664),(1701,517976086736068650),(1712,136901614207129),(1729,27381178440),(1730,2454458798891716173517393928585256),(1731,1040432681274515591),(1764,1085496717511073962),(1767,91812912316438),(1770,2066283061176164335631),(1774,101708516966422),(1776,213858702778378),(1786,1277985),(1788,14905478146905801613352),(1794,222654258888719),(1807,123314861323729655803740198),(1811,1572897),(1812,126456722931745),(1817,11141234734),(1821,544971293066715168),(1829,10469515325),(1830,98412129615927),(1832,16108044397),(1833,761196308224655500),(1838,1278045),(1844,5368971293),(1846,63228026216477),(1850,418874352126631976),(1852,77380440032884794013974680),(1861,463901001410535438),(1863,1040455772226789511),(1868,1116940540706218016),(1879,1468222412562161670),(1886,160949132097950102775195287562),(1902,136349643145248),(1915,4243233079294842822703),(1916,12886147105),(1926,10470228001),(1943,132504104665248),(1975,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570460 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6c046c2bf0939 0x340148015012a 0x6c04680868137 0x340148015012a) (w 0x5404d84f88037 0x2240b640158036 0x2ac03881f91c66 0x19743208129077e)) (q (w 0x11bc1e686290536 0x7141c2806307fa 0x6e00680290b3a 0x38cc6b080790069) (w 0xcec0d5833b03f2 0x105400d83d507de 0x104c14c838f0106 0x5420c82bf0a06))) (q (q (w 0xe142ce81c5043a 0x34014833b0356 0x6e19d81ab075e 0x119c19f80810531) (w 0x6c04a80150036 0x22c41ea401b801a 0xf1414d865d0252 0x18c28180b30176)) (q (w 0xa41c282b106aa 0xebc00a800d038a 0xd600d833b0356 0x129c1a3808b0651) (w 0xd400d800d0832 0x3401a8095002a 0x1e3c03982c68037 0xafc00580cf08e2)))) (q (q (q (w 0x1d1427c821d08ba 0xa400d81a707da 0xd60068387002a 0x19d426785010605) (w 0x3cc222810f0ade 0x129c281848300b2 0xdec00682bf095a 0x2ec091844d0c86)) (q (w 0xe1c006405988ba 0xa400d803500b2 0xa5c3f14035802a 0x190c01a8df51df2) (w 0x5415f801b050a 0x56014812d0052 0x73c719810104c5 0x3600a800d0052))) (q (q (w 0x97200acaf30f61 0x6e21a80791a46 0x674014ce5d1db9 0x6e3a2818b0036) (w 0x88c0fd800d0072 0x2c25b82190356 0x7ec11e82a70446 0x10fc6288542806b)) (q (w 0x28ec28e8097040a 0x12dc25d82bd03e6 0xb2c0cd81610912 0x6ac0038009010a) (w 0xf401440398432 0x34004801b0316 0x7ec10c81ab0e8a 0x8f400680350072))))) (q (q (q (q (w 0x135c42c400983f6 0x61420e817d0d72 0x264c0ae8bf70e62 0x2200dc78f0d1a) (w 0x15641bc4009857e 0x6745f440298012 0x7ac3d540358656 0xd44e68015140a)) (q (w 0xaa413d80af016a 0x132419f81ab06c6 0xa425a83990956 0x39e200ac009001a) (w 0xd400d81f71276 0x2d4102832d0d1a 0x6ac0038a3b015e 0xdac25584c9067e))) (q (q (w 0x8fc4598796800f 0x132418283630f2a 0x5400384b50956 0x1dfa003c00d0012) (w 0x5600680098436 0x1d7426a80e10765 0x5fa00dc78f0f1a 0xb92014c1810162)) (q (w 0x2dac22d403983f6 0x2dac28240598462 0x34e41cf40718466 0xd8c01c842280e7) (w 0x83a01cc77f1a8a 0x1a403740798d8a 0x1be2c18585040e 0x299c0db8d4b1892)))) (q (q (q (w 0x1eca040c7850f0e 0xbd416c408381fe 0x3f405c408584fe 0x21e07b87bb0132) (w 0x1c00680390f2d 0xc4c7028df88073 0x2260db8ba304ae 0x9fc04481fb067d)) (q (w 0x34dc16f827b050e 0x6440708785036e 0xac006875f049a 0x1e00380390057) (w 0x142c06e826f1111 0x2140c08e8b0052 0x1b6198806c8073 0x2282045c05b000d))) (q (q (w 0x1dfc68080851d7a 0x22c0db808d80f6 0x1e6c00685af0052 0x2661f2810c812b) (w 0xbf471d81df1b09 0x1ee43c281ab0c62 0x1c26585ef012a 0x1962045c08b0ab2)) (q (w 0xbf471d86570132 0x22e045875e812b 0x26613f82f705b1 0x153434f81b30345) (w 0x142c06e820703fe 0x2640c08ba30052 0x8e40f6409b836e 0x6cc4448a4f04ae)))))) (q (q (q (q (q (w 0x1e5406f854d050e 0x6dc04c809b00fa 0x1a8470f40ab801a 0x142c06e81e7040e) (w 0x159c0c08e8b1746 0x2ac3cd40af836e 0x1bec58084588157 0xf942c7870f0e26)) (q (w 0x23dc32b861908f6 0x18c40d782d505ae 0x79c32b40b381ba 0x96c12e888905fe) (w 0x1e4a04cc0b30132 0x12c44340ab8156 0x293c2df82c10bae 0x10944aa404b9746))) (q (q (w 0x13ac1578aa90d02 0x6462440a98152 0x5fc02780a90372 0x661a986170302) (w 0x13e04580ab0ebd 0x3843c78a590875 0x6dc16c82df05e6 0x7a469b408b801a)) (q (w 0x159c2c983dd0792 0x29c2054c1b71132 0x4a408c8a070782 0x334070878f14b2) (w 0x1ca059c00d036e 0x1a4c3bf82f915fe 0xa403d807d057e 0x22c13f82870b5e)))) (q (q (q (w 0x6dc34580b305ba 0x1a2c2588793001a 0x1ce2ac8007009e 0x2be014854d015d) (w 0x118c025c8890095 0xb7416f80a5055a 0x31241ee80c302fa 0x1ec3ca854d1dee)) (q (w 0x17bc0db80af00fa 0x1cc3c9800d0c9a 0xc6a027c007009e 0x13c3af407386ae) (w 0xbcc7978e26809f 0x3840c281b705ba 0x2ce006824d0ebe 0x1cd43dc82f31195))) (q (q (w 0x6ac07d8bf71e5e 0x1c0598e2906be 0x1e027824d030a 0xb7c06c80890f2d) (w 0x1ba2027c1b705b2 0x1c2c2c5847d083e 0x153c2fe85fb13ce 0x2b430b826d0bb6)) (q (w 0xb2044c6310d2a 0x2243dc80ad8d1a 0xa44155804f0f6a 0x13e418d81fb04f6) (w 0x16bc00680070522 0x1c21884f8809f 0x1a6a027c04f001a 0x164048407980f2))))) (q (q (q (q (w 0x9cc6a287f305f2 0x13e027875e80b3 0x13e2059cd4b0f29 0x2ce05980b583f6) (w 0x6cc143807d0095 0x3dc3dd89cd0136 0x12e15580b30f86 0x2d43da81050f65)) (q (w 0x12e14880ad0096 0x3bda04dc3dd00d1 0x1be0db8c4900de 0x8c4037807b00f1) (w 0x1fcc17c80910072 0xe60db80811a8a 0x193401c80870f11 0x2615581b70012))) (q (q (w 0x35143f982fd0105 0x243da878504e6 0x34027875f0096 0x9d401d4009800e) (w 0x1c34782910636 0x184405440398012 0x1a841b186ef0e2a 0x22c13d8287061e)) (q (w 0x7ec2e38b950b9e 0x1ec03e85590fd2 0x193400685af0052 0x378414380528097) (w 0x1dfc5818aff1c0a 0x17bc00382ab0096 0xa403d80390012 0x12e00685af0f26)))) (q (q (q (w 0x1e6a027c0d91149 0x16bc014804b011a 0x343c981b70072 0xb6148802c8073) (w 0xe43af404b8d16 0x8c41cf87868073 0x2a42a6820f0096 0x1a8436386ef0e2a)) (q (w 0x17bc027807d0d32 0x3a2c024864d036e 0x343c980070fd2 0x12600480390156) (w 0x1f403d81110efd 0x17bc155804f015e 0x1a2c024802d036e 0x2400380ab0c9a))) (q (q (w 0x1d7c00687930072 0xa4421b83ac8013 0x240c28e270d1e 0x10dc1d44039800e) (w 0x614003802b0522 0x2b2003c0390012 0xf6c03440098522 0x56c3cd87d910ae)) (q (w 0x1e4c0db80090f2e 0x16c0bf807b02fa 0x1d7c00680070246 0xae24a81aa8013) (w 0x215a01ccbf70d1a 0x56c3cd87d91d5e 0x67435086ef0072 0x1e4c0db87970e5e))))))) (q (q (q (q (q (q (w 0x2449480d301b2 0x5fc03d817d0022 0x34003812300b6 0x18c404a40098ebe) (w 0x854096879a8093 0x442d780290efe 0x48c006817d01b2 0x1d7c00480070f26)) (q (w 0x38c1b980708053 0x1ed46a280770846 0x34e2025c5af0f0a 0x2146a2827301c6) (w 0x12c0db877f0f2e 0x440bf80d900f6 0x24003812302fa 0x263af800d0052))) (q (q (w 0x1e5477b809b1891 0x1ec0be8793036e 0x1c091800902fe 0x34e2003c75f001a) (w 0x3514071816705ea 0x1dfc3cb89950fe6 0x2603e817d01b2 0x1e6c04682531141)) (q (w 0x59c12d40118efe 0x103c11185c88053 0x13e15f877e8097 0x1e5a029c5890f1d) (w 0x340c0802904e6 0x2c0c2a78aa680d3 0x13a037cb010e16 0x88c005404f80d2)))) (q (q (q (w 0x684094846d06fa 0xbdc169808880d3 0x1e6c3cb807191ee 0x48c3bf8069099e) (w 0x15740c080cd02fe 0x13c029800d0b5e 0x9ec25b4069800e 0x1e443cd869513b6)) (q (w 0x1e6a03cc129089a 0x16bc03c84cf00e2 0x5fc0918181019a 0x1f0c06587ac80f3) (w 0x3843c7877f00f2 0x16bc2ae80690302 0x86c003804f001a 0xa22027c00d009e))) (q (q (w 0x14c0c080cd058a 0x13c02d877e80d3 0x97416b861a80f3 0x5242a581fb089a) (w 0x1cf2040ca031b92 0x504267889511ee 0x33400680810362 0x12403787b08103)) (q (w 0xa4091808104de 0x60406980dd02fe 0x17bc2d7855d001a 0x1c03c806900a6) (w 0x29c30c404f809e 0x68c02c8e0505a2 0x176c17c82f50cf6 0x2403b87f31a8a))))) (q (q (q (q (w 0x263bf855d0f2e 0x16bc02782bf025a 0x3432029c007001a 0x16625b831b1cba) (w 0x9ec16d82f70111 0x16bc0be812300b2 0x136c022879080b3 0x5ec0388213099e)) (q (w 0x4c445872f00b2 0x162022c5af0aba 0x24022878f01c2 0x16bc003855d0f2e) (w 0x34029879b02b6 0x16c0084009809e 0x13c0068053008b 0x1cc0d540098012))) (q (q (w 0x1a34154802d0076 0xb4226818c805b 0x1dfc56f8129071a 0x1e5c397811509de) (w 0x334069878f0246 0x340c0858902fe 0xe2016c0070012 0x3dbc734403989ea)) (q (w 0x1d145d68c69024a 0xe40ce819b0e5e 0x1e5c72880770efe 0x1c2ae802d00fa) (w 0xb92016c009001a 0xaf201dc1710712 0x5541b187450332 0x1cbc4f386810a3a)))) (q (q (q (w 0x39440ad879b0efe 0x6040bf80d30246 0xaf2027c00d0436 0x48c0aa87450336) (w 0x360a029c3630a3a 0x5f406c86a10026 0x1e5c03e807b00a6 0x279c0ad86810022)) (q (w 0xb4027879b1ca2 0x262008c00d0012 0x3643c687870c62 0x2904013402d81ba) (w 0x240c1b18753032e 0x222412e4027873a 0x14e17a82d5009f 0x2c043d880270281))) (q (q (w 0x14c1ce83731606 0x36406687bf0e7a 0x5fc09180dd01a6 0x340c0802904de) (w 0x1574014826f0092 0xb2013c00d0302 0x17bc2ae802700b6 0x604006817f06d2)) (q (w 0x156c2c4878f0e2e 0x1c0088369008a 0x1d7c004800d0ab6 0xc2c6c3872e800f) (w 0x26140877f05e6 0x2d8a008c4a70a11 0x88c02582e5048e 0x92a013c189028e)))))) (q (q (q (q (q (w 0xa603181d309e6 0x50c26381d30945 0x35143a282f306c6 0x343bf8b450fe6) (w 0x9c3cb80070502 0x1c03182810d22 0xd8c0088e4a804f 0x34140877f1a8a)) (q (w 0x18c14086910052 0x2242014c797000e 0x21a43c8807d0376 0x1dfc3cb8273022a) (w 0xa0401380290f1e 0x1c2ae85af001a 0x72410c81aa804f 0xbb4178833f086e))) (q (q (w 0x104428881768053 0x8641bc8b9514b2 0x130c08483f10126 0xd2c2ac80030016) (w 0x99c003800d004e 0x36c0be4003800e 0xb9436381230d32 0x95c0fd8231041e)) (q (w 0x4540d6807b00fa 0xbcc1b184c70f1e 0x16bc3f98d4504e6 0x34140877f0f2e) (w 0xc22b8003000e 0x3fc6a24003804e 0x2654013c7950fe6 0x1c140855d0efe)))) (q (q (q (w 0xb63268003001a 0x269c4f586370dd5 0x21a422184631cea 0x1fcc6a288b90a9a) (w 0x1dfc13987930f2a 0x340038281005a 0xc2473a402d8006 0x1fcc6a2801313d6)) (q (w 0x1dfc3cd815b0f2a 0x34003802d0502 0x1852001c7970006 0x4b400140138032) (w 0x1afc0df804e8033 0x2d02016c26f15fe 0xa413d8695089a 0x126107825c808b))) (q (q (w 0x13e31c83730d05 0x14e291852d0271 0x85405380a50d29 0x1660c0817d00fa) (w 0x12a034c281038d 0x2c07581410bc2 0xc2c00484970e5e 0xa043bf806905e6)) (q (w 0x1643cd404b8f36 0x6400682810efe 0x1143cd4069800e 0x6ac2438bac808b) (w 0x13543978a15099a 0x1cba037c0cd01aa 0x34423081ab063e 0x2c0c3a28b01090e))))) (q (q (q (q (w 0x29fc3c8804f0256 0x1e3c014804504b2 0x3343cd812300de 0xa6140877f001a) (w 0x85405080a30d29 0x34014817f00fa 0xa63cd82810efe 0x50c23083590a11)) (q (w 0xe843a282f30012 0x12c3c784d5173a 0x263cd82810efe 0x183426781b50021) (w 0xd8c243846105e6 0x270c1cf878f0e8a 0xa400487910dae 0xa043bf8069019a))) (q (q (w 0x1c00180190f36 0x9742d989e68013 0x400b861700a6 0x5ec04f802d0516) (w 0x2bfc3688b030d5e 0x28405186188003 0x4702817e8023 0x602c80111606)) (q (w 0x27cc00bc07d0429 0x2be402c80110002 0xb3c00680090f2a 0x18c4140877f0aba) (w 0x600380190f36 0x279a004c845000d 0x11641da847d0bbe 0x1bf4368828b0d2a)))) (q (q (q (w 0x9ac1378b0315fe 0x122014caf913e6 0x9ac57f8b690d8a 0x158432a402d93e6) (w 0xa2c34a8617094a 0x134368802904ba 0x27cc0168aff026a 0x1640088af902fe)) (q (w 0xa42a680128053 0x4400b40138c62 0x1e6c0ad801300b2 0x6400080090f26) (w 0x17bc00382cf001a 0xe0b180018006 0x286c2e1823b00cd 0xaf416f8a41035a))) (q (q (w 0x13b414182cb04f6 0x1d7c03581850286 0x1d7c070877f1bea 0x6a003c001049a) (w 0x39b43a2400980d6 0xfaa008c24d1512 0x9340ad879114fe 0x2600480110596)) (q (w 0x6440018001000e 0x61401540038002 0x1dfc27a868d12f2 0x89a003c001030a) (w 0x50c141828f042e 0x1ac3bf8df50552 0xe00680010006 0x400180070011)))))))) (q (q (q (q (q (q (q (w 0x2001c0010322 0x90c78640079c4e 0x2626e868f030a 0x1d7c0c280390045) (w 0x1c00480030002 0x40c888450002 0x10c1a780f08003 0x53a001c0210aaa)) (q (w 0xbec3af40078002 0x16644b040118e5e 0x22dc2af83bb0356 0x1d2009c5550996) (w 0x1d7c3c9801781a6 0x3be400680010e5e 0x4152875e8033 0x463c78011001a))) (q (q (w 0x34c01982530301 0xfa40ac872f0ebe 0x2cec139826b0f2e 0x2a7200dc00d0002) (w 0x8e4d5849f0542 0x443bf8ef90035 0x1c00c877f1df2 0x2b141e084388023)) (q (w 0x3a3c0d540198aaa 0x102410c800b077e 0xde41bd848102de 0x42aa80610526) (w 0xee42ce89608037 0xdec10c85ed0356 0x155403082610aaa 0xae05882128053)))) (q (q (q (w 0x400680750f25 0x1d7c0008018805b 0x1e3c398879b0e5e 0xa0400082bf0006) (w 0x400b40038022 0xc3c9872f001a 0xe00882810ebe 0xa0400084270045)) (q (w 0x1d12001c0030022 0x1e4401c819b1302 0x1e3c62d80be802f 0x34c00880170006) (w 0x44140875f0e5e 0x5f449a809c8007 0x34c271800f0302 0xc397879b01f2))) (q (q (w 0xe00882810ebe 0x32007c4e10355 0x131200bc00100ea 0x414a846b0292) (w 0x8e10b83988033 0x5bc20481cb0931 0x50c14282650356 0x42aa801109da)) (q (w 0x17b41de84728067 0x155427b800b0066 0xd84001806b0002 0x1d7c05b80110596) (w 0x54409384dd0502 0xce00880031e1a 0x101413d8ddd0911 0x1cc43af800d0066))))) (q (q (q (q (w 0x49c165828100d6 0x440018f0d02a2 0x8411082988007 0x42aa846b0aa2) (w 0x35c110800a8023 0x400188f508d6 0x884432800a8067 0xb201cc00108d6)) (q (w 0x1263c7804581c2 0x6c025c1230455 0x1d7a00dc0330f1e 0x6c019804d8092) (w 0x3a6200dc0630d22 0x443c7877f0d16 0xfe2019c0630036 0x5d41df404f881e))) (q (q (w 0x2c009803708ca 0x1dac1cd843f009e 0x1204501878f0066 0x42aa80110406) (w 0x18c00d868b0006 0x133c0a18b9e8027 0x2c07481771356 0xc000846b01ca)) (q (w 0x4c0b2806308be 0x4e031801b0d16 0xa7c00186711011 0x213200dc6910002) (w 0x6ac23a8363073a 0x13fc49f82f3062a 0x11fc274801b0016 0xc00080630026)))) (q (q (q (w 0xb405880548027 0x6e3af800d0f26 0x2a019c5af009a 0x42aa8021069e) (w 0x40308029009f 0x16bc00d40298026 0x13200dc0290026 0x5600a801b0052)) (q (w 0x1ee43d8802b002d 0x1c00a4017801a 0x6e00080c6802b 0x1b42738a3f11a1) (w 0x1a2c000800309de 0x12400980150036 0x1d7c00980150036 0x16646e78a108037))) (q (q (w 0x157c31681ab04f6 0x8406683230982 0x1554265800d0086 0x3243c740218002) (w 0x5400980210053 0x201200ac75f0036 0x9bc3c981b70216 0x22841ce80d904d6)) (q (w 0x16bc00b82fd005a 0x1d7c0248001001a 0x6c00a80130efe 0x4e7138001029e) (w 0x23d406b805f0031 0x5634580010006 0x50c00085310039 0x660ea8796802f)))))) (q (q (q (q (q (w 0x341528133017d 0x543c780e10002 0x269c1cf40158032 0x9141e582530dde) (w 0x11c242807d095e 0x60426984d105f2 0x415a82a502fa 0x50c0a9855d09f6)) (q (w 0x40a18065001a 0x5600a80170f1e 0x39c0fe842b0a71 0x11ac06b85510532) (w 0x4228800311ea 0xa644c78120802f 0x35c2a8801706b6 0xdec27d800311ea))) (q (q (w 0x124000855708a2 0x56009877f002a 0x1d7a00bc00110ed 0x9cc0134015802a) (w 0x342ae864d0f2e 0x4c00b877f0026 0x23e40bd85b6802f 0x1e5402a8d230ad6)) (q (w 0xf0422687930f22 0xb406681190252 0x4c006800309de 0x5c0248015002e) (w 0x375445040138ebe 0x560c0879b1a02 0x19429b81431a35 0x43bf8015019a)))) (q (q (q (w 0x1dfa00bc00d0026 0x3840068019802a 0x1d7c00980170f1e 0x29fc5808afc802f) (w 0x228406e817f0f22 0x6c0bd80548037 0x343bf80150f36 0x6200ac0170026)) (q (w 0x3400a878f01c2 0x389c003875f0026 0x47432789ea800f 0xf4c0834013849a) (w 0x312c04b401581d2 0x47c19581f1002f 0x16c1598003033a 0x1c140800d0002))) (q (q (w 0x2c101866316ea 0x4415f84810033 0x1c02d855500c2 0x394c0d540118002) (w 0x137c1cc805d00ae 0x2c0a3898f03fa 0xaa4000846b002a 0xc003819d001a)) (q (w 0xc2ff8006802b 0x51c26f81aa8037 0x3a00ec0070002 0x57424a801d0452) (w 0x1c0ce8001001a 0xb2c335400f8006 0x209c3cf803d006a 0x51c26f8023003a))))) (q (q (q (q (w 0xa0400080f50016 0x760018007033a 0x188c1208b75011d 0x41bb82090732) (w 0xdc002819d001a 0x10d2010c0070006 0x188c1148b750506 0x341bb82090042)) (q (w 0x14003819d0002 0x12c010c003006e 0xa0400a878f003a 0x44003800d0552) (w 0x7ec72682e0804f 0x17443af854b0b76 0x840a180270866 0x1e3c3ca82a9003a))) (q (q (w 0x54140800d00b6 0x122c17983570022 0x9e0018007033a 0x9c5ba8017060d) (w 0x7401b819d034a 0x5402d82810036 0x1c00680110552 0x38402040178006)) (q (w 0x50c3af8017086a 0x1401b80210246 0x67400a878f003a 0x4415482810006) (w 0x5ca008c007001a 0x13c401b87d510a6 0x394110800b0072 0x674008800108d6)))) (q (q (q (w 0xe02005c003000e 0x5600082a3017a 0x7e408f83f70b4d 0xc00681dd004a) (w 0x10d200bc0070502 0x209c0d580170912 0x1c0ce8005006e 0x5400e40058006)) (q (w 0xdac26f8015800a 0x1d7a00bc0070002 0x2c3c78011008a 0x44a010c0070502) (w 0x9613d82db115a 0x4400d8031002d 0x8400480210016 0x64c1044009800e))) (q (q (w 0x42ab82110046 0xa0400880090036 0x84426f8015000e 0x400885570036) (w 0x2e00382810012 0x122c35482f30049 0x674000800d0352 0x5600382810006)) (q (w 0x54002822909c1 0x1d7c0058147003a 0x8443c7800d0552 0x400885570036) (w 0x1600382810012 0x24002868f001d 0x13c00c4005800e 0x155403082bf09ee))))))) (q (q (q (w 0x26003800100b6 0x2e5ef802f1759 0xa0400480050065 0x2400d8051000e) (w 0x1c02d80070502 0x534002800a8013 0x1400d8bdf0e8a 0x67401d800c8017)) (q (w 0x1fc00382cb0006 0x6c0148001003e 0x2e00580050012 0x2a006c05b000d) (w 0x93c245400f9bea 0x137c18d81ab04f6 0x1c3cf819d0002 0xfc28040038006))) (q (q (w 0x93453f84d50026 0x48c3cb879b0f22 0x1e5400080e10006 0x34005875f049a) (w 0x14004801b0502 0x3800f0596 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h39 h48 h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570460 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1032,Z1860,Z2897⟩,⟨(R u72 Z329 72),Z1242,(R u34 Z2131 34),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z595,Z1404,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3704⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1534,Z2652,Z4068⟩⟩,⟨⟨(R u65 Z117 65),Z1065,(R u34 Z1917 34),Z2948⟩,⟨(R u1 Z420 1),Z1277,Z2170,Z3327⟩,⟨Z617,Z1429,(R u48 Z2331 48),Z3854⟩,⟨(R u18 Z894 18),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2691,Z4119⟩⟩,⟨⟨(R u72 Z186 72),(R u82 Z1108 82),(R u48 Z2025 48),Z2994⟩,⟨Z486,(R u82 Z1325 82),Z2211,Z3500⟩,⟨Z653,Z1453,(R u48 Z2450 48),Z3945⟩,⟨Z948,Z1746,Z2733,Z4162⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1176 u88 88) u95 95),Z2093,Z3111⟩,⟨(R u15 Z531 15),Z1369,(R u48 Z2241 48),Z3632⟩,⟨Z707,(R (R Z1499 u95 95) u125 125),Z2598,Z4039⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),Z2782,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1043,Z1886,(R (R Z2910 u88 88) u119 119)⟩,⟨(R u72 Z384 72),Z1254,(R u34 Z2137 34),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨Z601,Z1412,Z2307,Z3765⟩,⟨(R u15 Z780 15),(R Z1549 u126 126),Z2656,Z4075⟩⟩,⟨⟨(R u65 Z127 65),(R Z1072 u81 81),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z426 1),(R Z1286 u81 81),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3385⟩,⟨(R u15 Z621 15),Z1436,(R u62 (R u48 Z2341 48) 62),Z3923⟩,⟨(R u82 Z910 82),(R (R Z1653 u88 88) u95 95),(R Z2696 u114 114),Z4127⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R u72 Z2056 72),(R (R Z3016 u114 114) u126 126)⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R Z2220 u123 123),Z3522⟩,⟨(R Z665 u79 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3951⟩,⟨Z952,(R (R Z1768 u33 33) u39 39),(R (R Z2750 u119 119) u125 125),Z952⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z1181 u95 95) u119 119),Z2100,Z3115⟩,⟨Z547,(R Z1388 u95 95),Z2253,Z3639⟩,⟨Z717,Z1503,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4046⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),(R (R Z2800 u114 114) u126 126),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1051,(R (R Z1900 u97 97) u103 103),Z2921⟩,⟨(R u72 Z401 72),Z1262,(R u98 Z2152 98),(R (R Z3316 u112 112) u126 126)⟩,⟨Z607,Z1420,Z2320,Z3795⟩,⟨(R u48 (R u15 Z787 15) 48),Z1606,(R Z2671 u50 50),(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨Z139,(R u18 Z1081 18),(R u98 Z1942 98),(R u62 Z2966 62)⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2197,Z3449⟩,⟨(R u15 Z631 15),Z1440,Z2364,Z3929⟩,⟨Z924,(R (R Z1657 u88 88) u95 95),Z2706,Z4131⟩⟩,⟨⟨(R u65 Z221 65),Z1132,Z2070,Z3087⟩,⟨(R u15 Z517 15),Z1343,(R u48 Z2224 48),Z3553⟩,⟨(R Z670 u79 79),Z1478,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3958⟩,⟨Z962,Z1782,(R u62 Z2755 62),Z962⟩⟩,⟨⟨(R u72 Z288 72),Z1189,Z2109,(R Z3119 u123 123)⟩,⟨(R Z559 u79 79),(R (R Z1393 u95 95) u123 123),Z2265,Z3665⟩,⟨Z721,(R u62 Z1510 62),Z2630,Z4054⟩,⟨(R u82 Z1000 82),(R u98 Z1836 98),Z2871,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1058,(R u34 Z1906 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R (R u72 Z405 72) u88 88),Z1268,(R u98 Z2160 98),Z3321⟩,⟨Z613,Z1425,(R Z2327 u125 125),Z3816⟩,⟨Z815,Z1623,Z2680,(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨(R u72 Z173 72),(R u18 Z1089 18),(R u98 Z1949 98),(R u62 Z2972 62)⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2203,Z3493⟩,⟨Z643,Z1444,(R (R Z2381 u112 112) u126 126),Z3936⟩,⟨Z936,(R u98 Z1735 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4156⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2086 u33 33),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z524 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2233,Z3582⟩,⟨(R Z695 u142 142),(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4032⟩,⟨(R Z966 u81 81),(R u34 Z1800 34),(R u62 Z2767 62),(R Z966 u81 81)⟩⟩,⟨⟨Z300,(R Z1205 u8 8),(R Z2116 u97 97),(R u62 Z3194 62)⟩,⟨(R Z588 u140 140),Z1399,(R Z2275 u112 112),Z3696⟩,⟨(R u15 Z729 15),Z1527,(R Z2644 u123 123),Z4061⟩,⟨(R Z1021 u88 88),(R u98 Z1840 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z1021 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1037,Z1872,(R (R Z2907 u88 88) u119 119)⟩,⟨(R u72 Z332 72),Z1247,(R u34 Z2132 34),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z597,Z1406,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3706⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1538,Z2653,Z4069⟩⟩,⟨⟨(R u65 Z118 65),Z1069,(R u34 Z1918 34),Z2958⟩,⟨(R u1 Z421 1),Z1280,Z2172,Z3328⟩,⟨Z618,Z1430,(R u62 (R u48 Z2332 48) 62),Z3866⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1645,Z2692,Z4120⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1109 82),(R u48 Z2028 48),Z2995⟩,⟨Z492,(R u82 Z1328 82),Z2214,Z3505⟩,⟨Z654,Z1455,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3946⟩,⟨Z949,Z1754,Z2745,Z4163⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2094,Z3112⟩,⟨Z541,Z1370,(R u48 Z2242 48),Z3633⟩,⟨Z713,Z1500,Z2610,Z4040⟩,⟨(R u18 Z974 18),(R u34 Z1812 34),Z2783,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1044 u17 17),Z1887,(R Z2911 u88 88)⟩,⟨(R u72 Z386 72),(R Z1256 u17 17),(R u98 Z2145 98),(R u127 Z3295 127)⟩,⟨Z604,Z1413,Z2313,Z3773⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1550 u126 126),Z2664,Z4076⟩⟩,⟨⟨(R u65 Z128 65),(R Z1074 u81 81),(R u98 Z1936 98),(R Z2962 u123 123)⟩,⟨(R u65 Z434 65),Z1288,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3445⟩,⟨(R u15 Z622 15),Z1437,(R u62 (R u48 Z2343 48) 62),Z3924⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1654 u88 88) u95 95),(R Z2697 u114 114),Z4128⟩⟩,⟨⟨(R u1 Z207 1),(R Z1126 u88 88),(R (R Z2058 u103 103) u112 112),(R (R Z3017 u114 114) u126 126)⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),(R Z2221 u123 123),Z3524⟩,⟨(R Z666 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2488,Z3955⟩,⟨Z953,(R (R Z1769 u33 33) u39 39),(R Z2751 u125 125),Z953⟩⟩,⟨⟨Z281,Z1184,Z2102,Z3116⟩,⟨Z548,(R (R Z1389 u95 95) u123 123),Z2257,Z3641⟩,⟨Z718,(R u62 Z1504 62),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4048⟩,⟨(R Z995 u148 148),(R u98 Z1827 98),(R (R Z2804 u114 114) u126 126),(R Z995 u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1052,(R (R Z1901 u97 97) u103 103),Z2922⟩,⟨(R (R u72 Z402 72) u88 88),Z1264,(R u98 Z2154 98),Z3317⟩,⟨Z610,Z1421,(R Z2323 u125 125),Z3799⟩,⟨(R u48 Z793 48),Z1617,(R Z2673 u50 50),(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z162 u2 2) u8 8),(R u18 Z1083 18),(R u98 Z1943 98),Z2968⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),Z2198,Z3488⟩,⟨(R u15 Z632 15),Z1441,(R (R Z2376 u112 112) u126 126),Z3930⟩,⟨Z926,(R u34 Z1719 34),Z2707,Z4153⟩⟩,⟨⟨(R u65 Z225 65),Z1135,Z2076,Z3091⟩,⟨(R u15 Z518 15),Z1344,(R u48 Z2228 48),Z3559⟩,⟨Z671,Z1479,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3959⟩,⟨Z963,Z1792,Z2757,Z963⟩⟩,⟨⟨(R u72 Z289 72),Z1191,(R Z2112 u97 97),(R Z3120 u123 123)⟩,⟨(R Z560 u79 79),Z1394,Z2269,Z3666⟩,⟨Z722,(R u62 Z1513 62),Z2636,Z4055⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2872,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1059,(R u34 Z1910 34),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z406,Z1271,(R u98 Z2161 98),Z3323⟩,⟨Z614,Z1426,(R Z2328 u125 125),Z3823⟩,⟨(R u72 Z817 72),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2681,(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨(R u72 Z174 72),(R u18 Z1094 18),(R u98 Z1950 98),(R u62 Z2977 62)⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2205,Z3495⟩,⟨Z650,Z1445,(R u127 Z2420 127),Z3937⟩,⟨Z937,(R u98 Z1736 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4158⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2088 u33 33),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z525 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u48 Z2235 48),Z3585⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4034⟩,⟨(R Z967 u81 81),(R u34 Z1801 34),(R u62 Z2768 62),(R Z967 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),Z1235,(R u34 Z2119 34),(R u62 Z3195 62)⟩,⟨(R Z590 u140 140),Z1400,Z2276,Z3697⟩,⟨(R u15 Z735 15),Z1528,(R (R Z2645 u119 119) u123 123),Z4062⟩,⟨Z1023,(R u98 Z1841 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1038,(R (R Z1874 u33 33) u39 39),(R (R Z2908 u88 88) u119 119)⟩,⟨(R (R Z352 u79 79) u103 103),Z1248,(R u34 Z2134 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z599,Z1407,Z2303,Z3732⟩,⟨Z777,Z1540,Z2654,Z4073⟩⟩,⟨⟨(R u65 Z125 65),(R Z1070 u81 81),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z423 1),(R Z1282 u81 81),Z2174,Z3351⟩,⟨(R u15 Z619 15),Z1432,(R u48 Z2333 48),Z3868⟩,⟨(R u82 Z906 82),Z1648,Z2693,Z4121⟩⟩,⟨⟨Z194,(R u82 Z1119 82),(R (R Z2034 u8 8) u39 39),Z3001⟩,⟨Z497,(R u82 Z1329 82),(R Z2217 u123 123),Z3517⟩,⟨Z663,Z1464,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R (R Z3949 u39 39) u103 103)⟩,⟨Z950,Z1756,(R (R Z2747 u119 119) u125 125),Z4165⟩⟩,⟨⟨Z244,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2096,Z3113⟩,⟨Z542,Z1375,Z2247,Z3635⟩,⟨Z714,Z1501,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4044⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),Z2789,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1046 u17 17),Z1888,Z2912⟩,⟨(R u72 Z388 72),(R Z1259 u17 17),(R u98 Z2148 98),(R u127 Z3297 127)⟩,⟨Z605,Z1415,Z2315,Z3774⟩,⟨(R u15 Z783 15),(R Z1551 u126 126),Z2665,Z4077⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3446⟩,⟨Z628,Z1438,(R u62 (R u48 Z2345 48) 62),Z3925⟩,⟨Z917,(R Z1655 u95 95),(R Z2699 u114 114),Z4129⟩⟩,⟨⟨(R u1 Z211 1),Z1129,Z2064,Z3071⟩,⟨Z512,Z1337,(R Z2222 u123 123),Z3525⟩,⟨(R Z667 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2499,Z3956⟩,⟨Z960,Z1780,(R (R Z2752 u119 119) u125 125),Z960⟩⟩,⟨⟨Z282,Z1186,Z2103,Z3117⟩,⟨Z554,(R (R Z1390 u95 95) u123 123),Z2258,Z3644⟩,⟨Z719,(R u62 Z1507 62),Z2623,Z4050⟩,⟨(R u82 Z998 82),(R u98 Z1828 98),(R (R Z2805 u114 114) u126 126),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1053,(R (R Z1904 u97 97) u103 103),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R (R u72 Z403 72) u88 88),Z1265,(R u98 Z2157 98),Z3318⟩,⟨Z611,Z1423,(R Z2325 u125 125),Z3800⟩,⟨(R u48 Z796 48),Z1618,Z2678,(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z163 u2 2) u8 8),(R u18 Z1087 18),(R u98 Z1944 98),Z2969⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2200,Z3489⟩,⟨(R u15 Z633 15),Z1442,(R (R Z2378 u112 112) u126 126),Z3934⟩,⟨Z934,(R u34 Z1723 34),Z2710,Z4154⟩⟩,⟨⟨(R u65 Z226 65),Z1141,Z2080,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z519 15),Z1349,(R u48 Z2229 48),Z3560⟩,⟨Z681,Z1481,Z2525,(R (R Z4022 u39 39) u103 103)⟩,⟨(R Z964 u81 81),(R (R Z1794 u97 97) u103 103),(R u62 Z2761 62),(R Z964 u81 81)⟩⟩,⟨⟨Z293,Z1197,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨(R Z564 u79 79),Z1395,(R Z2270 u112 112),Z3670⟩,⟨Z723,(R u62 Z1515 62),(R (R Z2641 u119 119) u123 123),Z4059⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),Z2875,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1063,(R u34 Z1911 34),Z2946⟩,⟨(R u1 Z411 1),Z1273,(R u98 Z2163 98),Z3324⟩,⟨Z615,Z1427,Z2329,Z3848⟩,⟨(R u72 Z820 72),(R (R (R Z1629 u31 31) u64 64) u160 160),Z2682,Z4114⟩⟩,⟨⟨(R u72 Z184 72),(R u18 Z1095 18),Z1955,(R u62 Z2978 62)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2207,Z3496⟩,⟨Z651,Z1446,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3938⟩,⟨(R Z940 u17 17),(R u98 Z1739 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4159⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2089 u33 33),Z3109⟩,⟨(R u15 Z529 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u48 Z2236 48),Z3586⟩,⟨Z703,(R (R Z1497 u95 95) u125 125),Z2594,Z4035⟩,⟨(R Z969 u81 81),(R u34 Z1802 34),(R u62 Z2773 62),(R Z969 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),Z1236,(R u34 Z2122 34),(R u62 Z3196 62)⟩,⟨Z593,Z1401,Z2283,Z3701⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1529,(R (R Z2646 u119 119) u123 123),Z4063⟩,⟨Z1025,Z1850,(R (R (R Z2883 u55 55) u64 64) u184 184),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1039,(R (R Z1875 u33 33) u39 39),(R (R Z2909 u88 88) u119 119)⟩,⟨(R u72 Z381 72),Z1251,(R u34 Z2135 34),(R u127 Z3251 127)⟩,⟨Z600,Z1411,Z2304,Z3756⟩,⟨(R u15 Z778 15),(R Z1548 u126 126),Z2655,Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R Z1071 u81 81),(R u34 Z1924 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z424 1),(R Z1285 u81 81),Z2179,Z3352⟩,⟨(R u15 Z620 15),Z1433,(R u62 Z2339 62),Z3918⟩,⟨(R u82 Z907 82),Z1651,(R Z2694 u114 114),Z4122⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),(R u72 Z2053 72),Z3007⟩,⟨Z498,(R u82 Z1331 82),(R Z2219 u123 123),Z3521⟩,⟨Z664,(R (R Z1468 u31 31) u157 157),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3950⟩,⟨Z951,Z1766,(R (R Z2748 u119 119) u125 125),Z951⟩⟩,⟨⟨(R u72 Z275 72),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2097,Z3114⟩,⟨Z546,Z1381,Z2252,Z3637⟩,⟨Z716,Z1502,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4045⟩,⟨(R u18 Z983 18),(R Z1824 u164 164),Z2795,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1048 u17 17),Z1898,Z2920⟩,⟨(R (R u72 Z400 72) u88 88),(R Z1260 u17 17),(R u98 Z2151 98),(R u127 Z3299 127)⟩,⟨Z606,Z1418,Z2317,Z3793⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z1552 u126 126),(R Z2670 u50 50),(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),(R u98 Z1938 98),Z2965⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3447⟩,⟨(R u15 Z630 15),Z1439,Z2362,(R (R Z3928 u39 39) u103 103)⟩,⟨Z922,(R (R Z1656 u88 88) u95 95),Z2700,Z4130⟩⟩,⟨⟨(R u1 Z212 1),Z1130,Z2067,Z3086⟩,⟨(R u15 Z513 15),Z1341,Z2223,Z3546⟩,⟨(R Z668 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3957⟩,⟨Z961,Z1781,Z2753,Z961⟩⟩,⟨⟨(R u72 Z287 72),Z1187,Z2106,(R Z3118 u123 123)⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),Z2259,Z3651⟩,⟨Z720,(R u62 Z1509 62),Z2624,(R (R Z4053 u39 39) u103 103)⟩,⟨(R u82 Z999 82),(R u98 Z1829 98),Z2859,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1057,Z1905,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R (R u72 Z404 72) u88 88),Z1267,(R u98 Z2158 98),Z3319⟩,⟨Z612,Z1424,(R Z2326 u125 125),Z3813⟩,⟨(R u72 Z814 72),Z1620,Z2679,(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨(R u72 Z172 72),(R u18 Z1088 18),(R u98 Z1948 98),(R u62 Z2971 62)⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),Z2201,Z3491⟩,⟨(R u15 Z634 15),Z1443,(R (R Z2379 u112 112) u126 126),Z3935⟩,⟨Z935,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2719,Z4155⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z522,Z1355,(R u48 Z2230 48),Z3561⟩,⟨(R Z694 u142 142),Z1490,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4024⟩,⟨(R Z965 u81 81),(R (R Z1795 u97 97) u103 103),(R u62 Z2762 62),(R Z965 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1200,(R Z2115 u97 97),(R Z3122 u123 123)⟩,⟨Z565,Z1398,(R Z2271 u112 112),Z3692⟩,⟨(R u15 Z726 15),(R u62 Z1516 62),(R (R Z2642 u119 119) u123 123),Z4060⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2878,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1064,(R u34 Z1916 34),Z2947⟩,⟨(R u1 Z417 1),Z1274,Z2166,Z3325⟩,⟨Z616,Z1428,(R u48 Z2330 48),Z3849⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2690,Z4118⟩⟩,⟨⟨(R u72 Z185 72),(R u82 Z1107 82),Z2011,(R Z2989 u50 50)⟩,⟨Z455,(R u82 Z1323 82),Z2209,Z3498⟩,⟨Z652,Z1447,(R u48 Z2448 48),Z3944⟩,⟨(R Z941 u17 17),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4160⟩⟩,⟨⟨(R u65 Z237 65),Z1167,Z2091,Z3110⟩,⟨(R u15 Z530 15),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2240 48),Z3613⟩,⟨Z704,(R Z1498 u125 125),Z2597,(R (R Z4038 u39 39) u103 103)⟩,⟨Z970,(R u34 Z1810 34),(R Z2776 u50 50),Z970⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z1239,(R u34 Z2125 34),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z594,Z1403,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3703⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1532,Z2647,(R (R Z4067 u39 39) u103 103)⟩,⟨Z1027,Z1852,(R (R (R Z2884 u55 55) u64 64) u184 184),Z1027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
