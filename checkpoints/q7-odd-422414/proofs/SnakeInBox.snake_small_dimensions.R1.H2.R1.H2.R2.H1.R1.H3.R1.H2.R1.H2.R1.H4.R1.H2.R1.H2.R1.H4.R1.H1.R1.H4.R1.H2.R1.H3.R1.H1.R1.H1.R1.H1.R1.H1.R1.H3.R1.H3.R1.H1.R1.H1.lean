import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 977398781112287384) (lf 3309923)) (node (lf 3422773267) (lf 11584834534455803985946) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 14698111123) (lf 118211393151111) (lf 136905641320661) (lf 131956025983066)) (node (lf 7315267629) (lf 132505178579089) (lf 3449251) (lf 7315267629))) (node (node (lf 13745036271623) (lf 11437260579116744491030) (lf 68725718556701) (lf 3244397)) (node (lf 954848893111279762) (lf 68723570860061) (lf 139104396091597) (lf 126454307012636)) (node (lf 1253521) (lf 15638143177) (lf 136905641238745) (lf 136355683172466)) (node (lf 11812552846) (lf 981902380739747986) (lf 3162411) (lf 11812552846))) (node (node (lf 13624500363) (lf 31339772715033) (lf 1892455) (lf 3277173)) (node (lf 12282159251) (lf 9298023808194401697964) (lf 132507057856689) (lf 119859250413626)) (node (lf 15503532199) (lf 14832738507) (lf 138554707230906) (lf 15503532199)) (node (lf 16174686377) (lf 16443482325) (lf 3375425) (lf 16174686377))) (node (node (lf 13892706443) (lf 106115288703129) (lf 66527500755017) (lf 3539325)) (node (lf 14564139161) (lf 12953526449) (lf 16443662515) (lf 117661569302606)) (node (lf 15637749927) (lf 114363102478534) (lf 1056863) (lf 15637749927)) (node (lf 102816619602099) (lf 118211661586583) (lf 3490127) (lf 102816619602099)))) (node (node (node (lf 9799024774) (lf 12416622741) (lf 51133398278171) (lf 3457383)) (node (lf 14161191059) (lf 12685107371) (lf 199018853187658) (lf 105563317338136)) (node (lf 8043618171440365453450) (lf 1035945575462789254) (lf 139104933028021) (lf 1884262)) (node (lf 15906218155) (lf 1728595) (lf 3383707) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 100617327796375) (lf 139103053652125) (lf 3408241)) (node (lf 30238247673875) (lf 68723570745373) (lf 138554573168812) (lf 102266795671606)) (node (lf 12953297041) (lf 12175256455500821782538) (lf 136905574121688) (lf 12953297041)) (node (lf 35737416605713) (lf 1744981) (lf 3408183) (lf 35737416605713))) (node (node (lf 112711552868493) (lf 66524279119897) (lf 1612345848116068390) (lf 3375481)) (node (lf 14429642887) (lf 4362592315) (lf 132506990739632) (lf 133053390143546)) (node (lf 15503646887) (lf 15906513101) (lf 14020102025498824900700) (lf 15503646887)) (node (lf 132504104607917) (lf 52232775721043) (lf 3547567) (lf 132504104607917))) (node (node (lf 13892706439) (lf 7084382990303170461848) (lf 13282160193960348811304) (lf 3441023)) (node (lf 50029725442059) (lf 1679561) (lf 16309182643) (lf 131955220676686)) (node (lf 15637881001) (lf 1712209) (lf 8658067577) (lf 15637881001)) (node (lf 102816619585683) (lf 118211594469526) (lf 3408215) (lf 102816619585683)))) (node (node (node (lf 4765048839) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3342697)) (node (lf 12013756563) (lf 12550758555) (lf 1941613) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 1135041812513849524) (lf 2064508)) (node (lf 15906349229) (lf 63228026183699) (lf 3490073) (lf 15906349229))) (node (node (lf 5033517067) (lf 101167352037526) (lf 6376087639) (lf 3539313)) (node (lf 47832447000599) (lf 103916399665309) (lf 62129722695761) (lf 1490998)) (node (lf 1482921) (lf 113263389532298) (lf 136904768684216) (lf 1482921)) (node (lf 62126769446953) (lf 6241853525) (lf 3522871) (lf 62126769446953))) (node (node (lf 1171471) (lf 101717107974297) (lf 127558852821190) (lf 3473785)) (node (lf 31337759301641) (lf 11806208975238779568176) (lf 1990771) (lf 117660629778496)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 16980549869) (lf 3288670247)) (node (lf 8855301943827363070096) (lf 12617996333166656897094) (lf 3342661) (lf 8855301943827363070096))) (node (node (lf 10035389090457605750796) (lf 9150449853405299277976) (lf 132506789404873) (lf 100065222246416)) (node (lf 10537361555) (lf 1630279) (lf 66528306159701) (lf 119861129461846)) (node (lf 1342104577746755594) (lf 62127843434513) (lf 8658034753) (lf 1342104577746755594)) (node (lf 1089971177462849682) (lf 66526426882073) (lf 3539287) (lf 1089971177462849682)))) (node (node (node (lf 13355835527) (lf 30239992635415) (lf 14698504347) (lf 3457387)) (node (lf 29139004497941) (lf 35738222026797) (lf 8389500973) (lf 105563585773596)) (node (lf 10335993998) (lf 15638012103) (lf 13872528070710125199448) (lf 138553901154406)) (node (lf 11879637135) (lf 118211795902611) (lf 3260709) (lf 11879637135))) (node (node (lf 11476787339) (lf 31339772813337) (lf 7718363235) (lf 3473779)) (node (lf 12282175639) (lf 106115557073053) (lf 13577312604388730732592) (lf 138550679928886)) (node (lf 56628540153895) (lf 7315497035) (lf 2072763) (lf 56628540153895)) (node (lf 11879686289) (lf 16443416787) (lf 3473723) (lf 11879686289))) (node (node (lf 113809185431691) (lf 136902151184567) (lf 1908841) (lf 3375485)) (node (lf 101715094462613) (lf 11806492703664705568816) (lf 1666395641519816754) (lf 131954281152576)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 16980484285) (lf 7046832169)) (node (lf 32439284424723) (lf 12617996332616565440534) (lf 3359055) (lf 32439284424723))) (node (node (lf 14027202705) (lf 34638576115755) (lf 136905372803273) (lf 1179664)) (node (lf 102814874558611) (lf 118211393167559) (lf 68727597867061) (lf 136353804124246)) (node (lf 102266125508746) (lf 114912858316945) (lf 3293443) (lf 102266125508746)) (node (lf 4094074931) (lf 119311441666201) (lf 3473755) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 1117012018828214424) (lf 3359079)) (node (lf 5570256915) (lf 11584834533905444192282) (lf 7315677259) (lf 138548129792016)) (node (lf 12550627467) (lf 127007486173319) (lf 136905641320629) (lf 133055537627226)) (node (lf 11879686315) (lf 132505178546321) (lf 3482023) (lf 11879686315))) (node (node (lf 22541666230281) (lf 101717107957927) (lf 121510733455517) (lf 3342701)) (node (lf 954862087250813074) (lf 68723839311925) (lf 139104396091565) (lf 131951865233436)) (node (lf 1581209) (lf 1663051) (lf 136905641238713) (lf 138554706460786)) (node (lf 11812520078) (lf 1089988771796639890) (lf 3309867) (lf 11812520078))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 56631493189671) (lf 3309941)) (node (lf 14429642899) (lf 9298023808194401632412) (lf 132507057660081) (lf 1523770)) (node (lf 100616656707719) (lf 15906480331) (lf 2072701) (lf 100616656707719)) (node (lf 12953460881) (lf 14832803989) (lf 3408193) (lf 12953460881))) (node (node (lf 13892706443) (lf 136902151184565) (lf 66527500754985) (lf 3359103)) (node (lf 7969822186296669536392) (lf 106115490054320) (lf 134706483585203) (lf 119860592590926)) (node (lf 12416589993) (lf 114363102478478) (lf 1056831) (lf 12416589993)) (node (lf 100617462112403) (lf 118761685926086) (lf 3539279) (lf 100617462112403)))) (node (node (node (lf 1543626759) (lf 16443187381) (lf 12765570287955625001034) (lf 3506535)) (node (lf 10403111059) (lf 102816351084699) (lf 199018853187626) (lf 113259898847256)) (node (lf 33537051025429) (lf 5973286983) (lf 136905641074869) (lf 1966192)) (node (lf 12685025453) (lf 63227757764691) (lf 3490065) (lf 12685025453))) (node (node (lf 1138699) (lf 828762948696850582) (lf 1135028616763703500) (lf 3441009)) (node (lf 47830433718291) (lf 106115557187765) (lf 131957301805228) (lf 105565330604086)) (node (lf 105563586494608) (lf 120410416455883) (lf 136905574121656) (lf 105563586494608)) (node (lf 62126769446957) (lf 6241820755) (lf 3424567) (lf 62126769446957))) (node (node (lf 918820095555379338) (lf 66524816023577) (lf 1612345298024710182) (lf 3408249)) (node (lf 14429905047) (lf 4362592311) (lf 132506990543024) (lf 136351925076026)) (node (lf 15503515783) (lf 15906611405) (lf 14020102025498824900668) (lf 15503515783)) (node (lf 132503030833297) (lf 48934106587207) (lf 3178821) (lf 132503030833297))) (node (node (lf 1695887) (lf 9150449853405433594008) (lf 13282196222757367775272) (lf 3473791)) (node (lf 50031738724379) (lf 1745097) (lf 1099011914909499570) (lf 133054732320846)) (node (lf 1400875) (lf 62127843434573) (lf 8658067569) (lf 1400875)) (node (lf 133603213631667) (lf 1777753) (lf 3424599) (lf 133603213631667)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 14832853195) (lf 3359083)) (node (lf 14161240211) (lf 846779546229620890) (lf 8389533805) (lf 136349643374616)) (node (lf 1269911) (lf 99135754527527676485877768) (lf 1135043461982617780) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 12470404365078758055954) (lf 3178789) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 100617260679318) (lf 6376087631) (lf 3359091)) (node (lf 10268893331) (lf 103916399599773) (lf 62129454063665) (lf 126456051843126)) (node (lf 1482925) (lf 119860459298954) (lf 1121530463204868280) (lf 1482925)) (node (lf 62125695639569) (lf 7852499029) (lf 3359035) (lf 62125695639569))) (node (node (lf 43431850270731) (lf 136901614297269) (lf 127558852821158) (lf 3539321)) (node (lf 10330428896601853558792) (lf 96718788228421268288241712) (lf 64329148555347) (lf 119859653066816)) (node (lf 3825541159) (lf 12322785372643846045710) (lf 16980549853) (lf 3825541159)) (node (lf 1466419) (lf 103366625961301253300994070) (lf 3490121) (lf 1466419))) (node (node (lf 10035389090457605750792) (lf 1531963) (lf 132506789404841) (lf 102264245534736)) (node (lf 10537361547) (lf 56630151028807) (lf 68727329415253) (lf 1753174)) (node (lf 12550774955) (lf 62127843418129) (lf 8657969217) (lf 12550774955)) (node (lf 1089973376486105234) (lf 136903762043093) (lf 3359067) (lf 1089973376486105234)))) (node (node (node (lf 11208417415) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3506539)) (node (lf 117110136316053) (lf 35738222026781) (lf 68727060930637) (lf 113260167282716)) (node (lf 1286297) (lf 13490512009) (lf 13872528070710125199416) (lf 133057014022256)) (node (lf 11476983951) (lf 120410953375891) (lf 3309861) (lf 11476983951))) (node (node (lf 13624270987) (lf 35737953558569) (lf 194621209362531) (lf 3506547)) (node (lf 14429659287) (lf 139101174472877) (lf 13577380161132188794928) (lf 105565599039546)) (node (lf 56628540137479) (lf 6241787981) (lf 1990875) (lf 56628540137479)) (node (lf 16174686381) (lf 14832836821) (lf 3506491) (lf 16174686381))) (node (node (lf 1187983) (lf 101717107875993) (lf 66528037642343) (lf 3391869)) (node (lf 12416393367) (lf 11806492703664571351088) (lf 1666395641519685682) (lf 133053792796736)) (node (lf 7046897705) (lf 114912858300615) (lf 16980353213) (lf 7046897705)) (node (lf 63225878470707) (lf 119311441748167) (lf 3408207) (lf 63225878470707))) (node (node (lf 7674638247921714299016) (lf 32439015923739) (lf 136905372803241) (lf 126453501706256)) (node (lf 102814874558603) (lf 127007486189767) (lf 13724918087124272185396) (lf 138552827412566)) (node (lf 1417261) (lf 132505178595529) (lf 3326211) (lf 1417261)) (node (lf 7852171315) (lf 136903762043033) (lf 3490139) (lf 7852171315))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 1794139) (lf 3408231)) (node (lf 10134659219) (lf 103916399648939) (lf 7315480619) (lf 100065759117336)) (node (lf 14698111115) (lf 963883583378350214) (lf 134706483601589) (lf 136354072559706)) (node (lf 12684992683) (lf 941365585509941392) (lf 3514795) (lf 12684992683))) (node (node (lf 40133852274697) (lf 101717107957911) (lf 121510733389981) (lf 3285391)) (node (lf 954862087519273109) (lf 68723839311901) (lf 132507057627309) (lf 136349911810076)) (node (lf 1581201) (lf 6107553867) (lf 136905641107641) (lf 138555109113976)) (node (lf 11409866894) (lf 1089990970819895442) (lf 3162419) (lf 11409866894))) (node (node (lf 15944059559947) (lf 35737953542169) (lf 1612345848116297798) (lf 3342709)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 132506789224625) (lf 126456320278586)) (node (lf 127005875314855) (lf 13758980237) (lf 68727329366109) (lf 127005875314855)) (node (lf 16174817457) (lf 9003002018649834406036) (lf 3440961) (lf 16174817457))) (node (node (lf 1171591) (lf 136901614280857) (lf 66528037642313) (lf 3383707)) (node (lf 1269787) (lf 630857) (lf 16309313747) (lf 1687630)) (node (lf 15637815465) (lf 114363102445710) (lf 778303) (lf 15637815465)) (node (lf 133602945179827) (lf 118761685926038) (lf 3342675) (lf 133602945179827)))) (node (node (node (lf 2617434119) (lf 12685058197) (lf 12765570287955625000986) (lf 3539303)) (node (lf 12013723795) (lf 12550824107) (lf 199018852991018) (lf 119856968712216)) (node (lf 51129237069837) (lf 7047028807) (lf 1135043461982863572) (lf 1982578)) (node (lf 11879686285) (lf 63228026200147) (lf 3522833) (lf 11879686285))) (node (node (lf 5033287691) (lf 101167352135846) (lf 995415378645057692) (lf 3457393)) (node (lf 30238247673863) (lf 106115557187757) (lf 138554371571884) (lf 113261912113206)) (node (lf 160532187676712) (lf 113813212455051) (lf 136905573990584) (lf 160532187676712)) (node (lf 62125695672337) (lf 7852433491) (lf 3473719) (lf 62125695672337))) (node (node (lf 918828891648401546) (lf 66524279021593) (lf 128108608643239) (lf 3424633)) (node (lf 118209782145159) (lf 4228341815) (lf 132506722107568) (lf 138550948364346)) (node (lf 127005875298439) (lf 14832738445) (lf 14020102025498824769596) (lf 127005875298439)) (node (lf 132504104607913) (lf 52232775720983) (lf 3227973) (lf 132504104607913))) (node (node (lf 1187857) (lf 9150418326558640242840) (lf 13282196226605859799080) (lf 3506559)) (node (lf 50031738707987) (lf 1745101) (lf 2007157) (lf 136353267253326)) (node (lf 3959791659) (lf 62127843434569) (lf 8658067521) (lf 3959791659)) (node (lf 133602945163411) (lf 66526426882133) (lf 3473751) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 31339772796967) (lf 14698569931) (lf 3391851)) (node (lf 14161436819) (lf 1548349) (lf 7584194605) (lf 138548666662936)) (node (lf 1269903) (lf 14027399367) (lf 2039929) (lf 133056342933606)) (node (lf 11879669927) (lf 120410953392339) (lf 3195173) (lf 11879669927))) (node (node (lf 13624254603) (lf 1515577) (lf 6376054863) (lf 3391859)) (node (lf 118207768879251) (lf 106115557138589) (lf 13577380161132188991568) (lf 131953610063926)) (node (lf 12081004712) (lf 1679437) (lf 2072819) (lf 12081004712)) (node (lf 62126769446929) (lf 14564368595) (lf 3391803) (lf 62126769446929))) (node (node (lf 43431850270727) (lf 106115288719529) (lf 127558852591782) (lf 3187075)) (node (lf 10330573028832560988180) (lf 11806492703664705601592) (lf 64329148555315) (lf 1572928)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 16980549821) (lf 7046766631)) (node (lf 32439284441139) (lf 12617996333166656897046) (lf 3244363) (lf 32439284441139))) (node (node (lf 14026940559) (lf 33539064487979) (lf 136904835915977) (lf 105562780467216)) (node (lf 12550643867) (lf 56630687948871) (lf 68727329415221) (lf 131955757547606)) (node (lf 11611234443) (lf 62127843385361) (lf 3162371) (lf 11611234443)) (node (lf 1089973376620322962) (lf 119311441764505) (lf 3391835) (lf 1089973376620322962)))) (node (node (node (lf 13355901063) (lf 11437260579666835947542) (lf 1810525) (lf 3539307)) (node (lf 117110136348821) (lf 68723839311931) (lf 68727060930605) (lf 119857237147676)) (node (lf 1286289) (lf 14564335817) (lf 13872528070710125068344) (lf 136355548954736)) (node (lf 96768433111182) (lf 133605092909203) (lf 3326245) (lf 96768433111182))) (node (node (lf 11476885643) (lf 35737953558553) (lf 1884387) (lf 3539315)) (node (lf 118207768879239) (lf 139101174472861) (lf 13577380161131920359472) (lf 113262180548666)) (node (lf 1324114368224616454) (lf 7315628109) (lf 1990843) (lf 1324114368224616454)) (node (lf 12953460905) (lf 16443449557) (lf 3522875) (lf 12953460905))) (node (node (lf 13892722831) (lf 136901614297257) (lf 62129454243913) (lf 3416479)) (node (lf 14563877015) (lf 12953559225) (lf 1666395090623021106) (lf 136352327729216)) (node (lf 11879653543) (lf 114912858300559) (lf 139104664527037) (lf 11879653543)) (node (lf 63225878437907) (lf 119311441748119) (lf 3440975) (lf 63225878437907))) (node (node (lf 1204243) (lf 11584834534455804051498) (lf 1080992019110232232) (lf 131951059927056)) (node (lf 120407060603019) (lf 127008023060679) (lf 13724936103172250435636) (lf 1785946)) (node (lf 4094009387) (lf 114912858284177) (lf 3350935) (lf 4094009387)) (node (lf 4094107701) (lf 136903762026649) (lf 3318163) (lf 4094107701))))) (node (node (node (node (lf 1204363) (lf 12685090997) (lf 51133398278219) (lf 3424615)) (node (lf 10403094675) (lf 12685107379) (lf 6644391979) (lf 102264782405656)) (node (lf 14698373275) (lf 1035941177416278150) (lf 139104933028053) (lf 138553095848026)) (node (lf 11611234445) (lf 1080978823225868432) (lf 3547567) (lf 11611234445))) (node (node (lf 900812294115631238) (lf 101717107859607) (lf 139103053717661) (lf 3375473)) (node (lf 1237015) (lf 68723570810909) (lf 139104127393965) (lf 138548935098396)) (node (lf 12953297049) (lf 5302214667) (lf 136904835801273) (lf 12953297049)) (node (lf 1450033) (lf 1089990970954113170) (lf 3359031) (lf 1450033))) (node (node (lf 24740957921293) (lf 66524816023605) (lf 1612345848116297766) (lf 3252619)) (node (lf 12282159239) (lf 9298023808193998979228) (lf 132506990739664) (lf 131953878499386)) (node (lf 12282290311) (lf 14832771277) (lf 68726792364093) (lf 12282290311)) (node (lf 16174686353) (lf 1761367) (lf 3522881) (lf 16174686353))) (node (node (lf 13892706439) (lf 136902151184553) (lf 66528037642281) (lf 3408255)) (node (lf 32437539397651) (lf 178126521466952) (lf 16309313715) (lf 126457662455886)) (node (lf 12416524425) (lf 113813011087502) (lf 210015311609918) (lf 12416524425)) (node (lf 102816485367955) (lf 118761685827734) (lf 3359063) (lf 102816485367955)))) (node (node (node (lf 4764917767) (lf 16443220149) (lf 12765570287955624935450) (lf 3211625)) (node (lf 14161207443) (lf 12550824091) (lf 199018181902378) (lf 1245208)) (node (lf 12684861589) (lf 7047094345) (lf 1117027414004367540) (lf 2031736)) (node (lf 15906250925) (lf 63228026216531) (lf 3473689) (lf 15906250925))) (node (node (lf 2885902347) (lf 101167352135830) (lf 1135028616360984732) (lf 3482023)) (node (lf 47830433718279) (lf 139101174472891) (lf 1974385) (lf 119858981978166)) (node (lf 1417385) (lf 120410416439435) (lf 1121530463204868280) (lf 1417385)) (node (lf 35737416572945) (lf 5704933397) (lf 3506487) (lf 35737416572945))) (node (node (lf 918828892453732493) (lf 106115288719541) (lf 128108608413863) (lf 3449251)) (node (lf 7896026202252887867526) (lf 1581121) (lf 1085497268139327664) (lf 113262583201856)) (node (lf 1035927981128999046) (lf 1695823) (lf 14020102025498287898684) (lf 1035927981128999046)) (node (lf 132503030800529) (lf 52232641470487) (lf 3293509) (lf 132503030800529))) (node (node (lf 10035389073414974177288) (lf 9150449853405433495704) (lf 136905372803303) (lf 3539327)) (node (lf 50031738707979) (lf 14228750536) (lf 68727597867123) (lf 138552290541646)) (node (lf 3959775243) (lf 44535523123217) (lf 8658034801) (lf 3959775243)) (node (lf 1089973376620331187) (lf 66526426882121) (lf 3490135) (lf 1089973376620331187)))) (node (node (node (lf 11208351879) (lf 34638441930791) (lf 14698569883) (lf 3441003)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 8389501005) (lf 102265050841116)) (node (lf 1237135) (lf 14564270279) (lf 66528306077785) (lf 136354877866086)) (node (lf 11879669903) (lf 133605092925651) (lf 3227941) (lf 11879669903))) (node (node (lf 10403045515) (lf 35737953558581) (lf 1859683) (lf 3424627)) (node (lf 10268893319) (lf 139101174472885) (lf 13577380161132188991536) (lf 136351656640566)) (node (lf 1368103) (lf 6241755211) (lf 2072795) (lf 1368103)) (node (lf 12953460909) (lf 14832804051) (lf 3440955) (lf 12953460909))) (node (node (lf 9731956875) (lf 106115288719513) (lf 127008761233574) (lf 3219847)) (node (lf 10330573028832560988168) (lf 11806492703664705601584) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 16980484317) (lf 3825606697)) (node (lf 63225878454323) (lf 12617996333166656798742) (lf 3342667) (lf 63225878454323))) (node (node (lf 114910844559501) (lf 33539064422427) (lf 136904835915945) (lf 113259361976336)) (node (lf 14698127515) (lf 56630151012359) (lf 68727597867093) (lf 133055269191766)) (node (lf 12550758539) (lf 132505178595533) (lf 3187075) (lf 12550758539)) (node (lf 1482805) (lf 136903762043081) (lf 3440987) (lf 1482805)))) (node (node (node (lf 13356032135) (lf 11437260579666835849238) (lf 68725718605853) (lf 3178861)) (node (lf 810733705035423890) (lf 68723570860085) (lf 13429788193594314162220) (lf 1277980)) (node (lf 1581213) (lf 15638077641) (lf 13872528070709319761976) (lf 138554572243056)) (node (lf 11812552870) (lf 1089990970954121427) (lf 3162407) (lf 11812552870))) (node (node (lf 13624369291) (lf 66524816023607) (lf 1982691) (lf 3228021)) (node (lf 118209782161559) (lf 139100905906333) (lf 132507057856721) (lf 117660227125306)) (node (lf 12282306727) (lf 14027432139) (lf 1794235) (lf 12282306727)) (node (lf 11879653521) (lf 14564368533) (lf 3350935) (lf 11879653521))) (node (node (lf 1171595) (lf 136901614297241) (lf 62129454243881) (lf 3473789)) (node (lf 14563877013) (lf 12953559217) (lf 16443662563) (lf 138551351017536)) (node (lf 12416524455) (lf 114912858267791) (lf 1139544861982818492) (lf 12416524455)) (node (lf 11289668611578937106450) (lf 119311441649815) (lf 3457359) (lf 11289668611578937106450))) (node (node (lf 5570224147) (lf 11584834534455804051482) (lf 1117020816129196200) (lf 133050571571216)) (node (lf 12550627475) (lf 127008023109831) (lf 139104933028083) (lf 126458467762266)) (node (lf 7315234859) (lf 132505178595473) (lf 3416479) (lf 7315234859)) (node (lf 7852204085) (lf 136903761928345) (lf 3514795) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a393c31d05dd 0x180a394c367062a 0x116c387472b8cca 0x19942e0472d8e12) (w 0x1741bc83628e5f 0x171e2c385c68e63 0x1714399c64f0c99 0x1cd616c851b0b8b)) (q (w 0x1936326864f0c55 0xbba39bc31d0805 0x116c28c43f987f2 0x162433185668e73) (w 0x1cf633286488e77 0x192239fc6650cc5 0x19942d947418e56 0x173c2fe859a8b67))) (q (q (w 0x18223a1c2e7025a 0x1d1e22587458b06 0x159c39fc73f0c91 0x169a39cc7390e93) (w 0x8d4117473d8e7a 0x1d360b084808e97 0x1c9a3a7c01506c9 0x1d4e1b28751867e)) (q (w 0x198c3aac6650c4d 0xde41be82ee8eaf 0x1d6619682ee86fb 0x159a2c5c5ff0b15) (w 0x161c337475b8cda 0xb2c354475d8ace 0x10c437e475f8592 0x1d4c1b347618de6)))) (q (q (q (w 0x169632a85a48ea7 0x86a3b1c0cb0231 0x113c23f4765847e 0xa7416947678632) (w 0x144e10585128ed3 0x1dae26683490991 0x1db618a831d07cd 0xbba301c7550c05)) (q (w 0x1dbe18a830706ee 0x13223b8c5b30b81 0xed43a8477388de 0x1dde0a484528eeb) (w 0x1ab23bcc3fb0a61 0x17c004477b80d6 0x1dfe2c486588efb 0x177a3c0c2c905ad))) (q (q (w 0x17fc2f045df8c5e 0x16062c085aa8bc3 0x16ea2d5c6650be5 0x19742da45f38b0a) (w 0x17ce2f985fa8b6b 0x19623c1c56d0e21 0xbfc1b047858b56 0x19a633485668f0f)) (q (w 0xfe23aec75d0b61 0x18437243f987ea 0x10d437947898012 0x1e3603586e48f17) (w 0x1e3e08081050011 0x17043c8c6650b4d 0x16ba3cac21f0f27 0x193c2f545858b0a))))) (q (q (q (q (w 0x179e33285e68bd7 0x17ac2ee47978c92 0x1e6e0ba81a08f33 0x196a3cec1490465) (w 0xfec296479f8cba 0x1e8e0b081348f43 0x1ac436a823f0e1d 0x1e9e03581188f4b)) (q (w 0x6823d4c1b70269 0x6f43d447ab80d6 0x172e2e582e68f5b 0x15f6096857d0b39) (w 0x14b429885030f45 0x1e8e0bb80088b3b 0x1ebe08180ff0011 0x40c3d8c05f0231))) (q (q (w 0x1b5416586b08f67 0x1ede0e282e28f6b 0x9fc3dcc5b50b51 0x5240d147bb8442) (w 0x19942ec47bd838a 0x17d632e85f48f7f 0x13fc29447c18bd2 0x1f162b4870e8f87)) (q (w 0x1c3a3e3c56f0e1d 0x17b23e4c6d50ae2 0xf5c22487cb8e8a 0x1ac43ca82d08f9b) (w 0x193c2ee42d18daa 0x1f460a484548f9f 0x1043e9c1490349 0x18c1b283630612)))) (q (q (q (w 0x1c541c786fe8fab 0xa7414d86a68faf 0xb5c39786628d4f 0x1f6615286638ace) (w 0x1f6e362829b0d41 0x1b6a3eec1770349 0x14f43efc6d3071e 0x116c22447e18a7e)) (q (w 0x18c0bb81a08fc7 0x132418f847e8fcb 0x13840f947e78996 0x6f40d147e9840a) (w 0x17fc33647eb827e 0x1f1e3e3870a8cdb 0x13323f6c1e9045d 0xe1a3f7c31d0642))) (q (q (w 0xd941b3831d067e 0x18b62c1862c8fe3 0x1a7c388841f0df9 0xbac17683868fe7) (w 0x1fde33286128feb 0x12d4326c64d0a3d 0xc0c1b247f98e5a 0x9bc098826a8ff7)) (q (w 0x4bc099826c84d7 0x1ff6327863684df 0xd9c3ffc33f0665 0x1d54309480186ca) (w 0x199633286329007 0x133426483490959 0x184e3978612900b 0x16a2397c6650c4d)))))) (q (q (q (q (q (w 0x18ca403c6350cba 0x48c136477f8efe 0x12ec401848c9013 0x202e06180089007) (w 0x1e7c325480d8192 0x203e2e082d48c97 0x204637284330df9 0x42c986550ae9)) (q (w 0x197431a4813825a 0x13643328648902b 0x1364403821c8ccb 0xf3410e48078aca) (w 0x15fc32485a90a3a 0x158431986350b12 0x1cf428e43cd8aca 0x136c1e783c9043a))) (q (q (w 0xf262b28561079a 0x1a3a1e6c78b0f19 0x1c3c3d281230486 0x15d400043cf8426) (w 0xc5418445758aee 0x15fe3cf86288aef 0x136a314c4ed0a95 0x1cf428f463389de)) (q (w 0x15dc1b14635843e 0x1624407457786ce 0x5e22c4c21f0b4e 0x6940d185a78306) (w 0x8f411f86928e7b 0x73416282e28d27 0x20660978131102f 0xa7434f811f0da9)))) (q (q (q (w 0xdec177481b8542 0x15940ed8282903b 0x161e2c385bc903f 0x4622dec4ef0a99) (w 0x48c3694821814e 0x160c2d648238d1a 0xf2627783c88b07 0x1762412c45b0a3d)) (q (w 0x7c0d145d98eaa 0x193632684bc8eab 0x208a413c7b90435 0x1b92411c23f0486) (w 0xef4287478b8f16 0xb543c9821c9053 0x20ae3dc827c8f27 0x682416c62f0c31))) (q (q (w 0x682417c1850316 0xf40d2483182ba 0x160c30448338e7a 0x18260ed827e8b07) (w 0xe8a30ac65d0c29 0x95417148358772 0x20e626184aa906f 0x122431b864f0c2d)) (q (w 0x161c13e463789ae 0x20f607f86c29077 0x209241fc4ef0ddd 0x4dc10f48258ac2) (w 0x210e249854e9083 0x292422c2430db9 0x211e04b8209077e 0xf94424c317060d))))) (q (q (q (q (w 0x124c25d484b87d2 0x193e3278606909b 0x1a62427c2ff06cd 0x7c1f448518542) (w 0xeec17748538036 0xd1c3b683e510ab 0x216621c844a90af 0x1d1a42dc06b06c5)) (q (w 0xbe41b0485d8872 0x2186080811890bf 0xf9a431c13303a1 0x59423f47758eea) (w 0xfa2432c4c70996 0x1ac1b348678602 0x14c4105851090d3 0x6140ce486b8a52))) (q (q (w 0x1ee63dc821c90db 0x11f2437c4ed0a51 0x21c6294852d02d2 0x158425e86030891) (w 0x58c0b2853090e7 0x68c0d2817503a2 0x21de416848c90eb 0x159440f81db0f71)) (q (w 0x124c20f854e8f73 0xc5c18248798ac2 0x14a40b4852c90f7 0x21fe0f1822e90fb) (w 0x13bc2b3873f0a39 0x102c2fa86668e7f 0xd2c25648818ace 0x123c13d84dc9107)))) (q (q (q (w 0x221e0e684c8910b 0xa2444c4930911 0x59c009c0130636 0xc6e23784cc82cf) (w 0x1334263818f1105 0x186431785f89117 0x1866192848f0816 0x50400481750269)) (q (w 0x1294177462f8296 0xfa2446c7ef0992 0x20c40d2488f85fe 0xfc01b83629063) (w 0x135c2ff863a9123 0x1d7410e48938bf6 0x8742c285ee8ebb 0x19ae33585668b0b))) (q (q (w 0x22560a2847308a5 0x19b62b3866d0bdd 0x199a44bc6670acd 0x196e2b3865b0cba) (w 0x1744173465d8a92 0x199e03081188ba3 0x17ba44cc4bf0a51 0x161c33745ef8bfe)) (q (w 0x22762b382831137 0xf922d8c5c90b61 0xd8244fc3e3003a 0xf8a450c3630032) (w 0xc2244fc89f060e 0x8c2450c3611142 0x14c2451c01f003a 0x1d5c2b348a584ba))))))) (q (q (q (q (q (q (w 0x229e047822e8eaf 0xb9a454c14508a5 0x7c18245cd8b9a 0x115a455c45108a6) (w 0x1d3422b48ad8606 0x11bc294474d88a2 0x22c60b0847c915f 0x13b42a648b38a62)) (q (w 0xb9e2e782e6916b 0x17ea2e7c3fd0a59 0x226c2b345fb8bfe 0x1f3c303489b84fe) (w 0x1f3e14a82e28c0f 0xd4245bc16905c5 0xbfc1f148b985ea 0x22f623784c69177))) (q (q (w 0xd5a45fc137088d 0x96429648c185e2 0x1da616487689187 0x1eea3b2c2cb0ec9) (w 0x15b43ec47bb859a 0xb463da82d08fb3 0x243ac05f10e9 0x15ec00045798af2)) (q (w 0x15ee2c9812c8003 0x4b22c9c5950259 0x166409645958b2e 0x4b62cd812c8b2f) (w 0x159a189c5d30625 0x17fc2c845678cde 0xc4e2ff83128b23 0x167a2c6c5c90b19)))) (q (q (q (w 0x19542d045998caa 0x164e32b85928b37 0x16522cfc6470c7d 0x191c2e645958c8e) (w 0x165e31285968b43 0xb9a2bcc5fd0af1 0x16fc00042e78bfa 0x16fe0b087668003)) (q (w 0x1da22e4c3491071 0xc3ea45cd8ada 0xfbc1f682e68ba7 0xfbe19288b887db) (w 0xb522fec5f50bb5 0x17d444b45ff8536 0x18fe19288808c4b 0x2192323c34b0995))) (q (q (w 0x118c3a146558942 0x1cec2e0446188c2 0x195e3ab84ba88c7 0x19be28e879707a9) (w 0xcca3b3c79906b1 0x1da61b283610076 0x131c266818f0959 0x153c3c2840e8f2f)) (q (w 0x1f56150841f01d6 0xe823abc7570969 0x118c16c4839811e 0xb642e2851e88c7) (w 0x132c26381a708b2 0x219606583e68b8b 0x1d0a440c0050211 0x30411748b982da))))) (q (q (q (q (w 0x231e12c88c583da 0x1d2a445c46f1115 0x1854244474b83a6 0x195e24986569193) (w 0x232e26b87fd0bb9 0x233602a82f706ad 0x1812467c5fd0815 0x1e1420648d18f3e)) (q (w 0x10343e083d48f0b 0x19be058866e91a7 0x111420585fb0c15 0x153246ac32505ea) (w 0x1e1615080eb0f0a 0x102c26b84830a91 0x177c1ac48d78f3e 0x19842e382da91b3))) (q (q (w 0xc184836491b7 0x237645083330076 0x19ba46fc0170011 0x1e641e8466f8486) (w 0x164c307846891c3 0x122441685ec88d3 0xc9417a843907a2 0x107c3c24593871e)) (q (w 0x127424d87428c1f 0x127623788aa8937 0x17da3c2c29d0cc5 0x224c20545f78ffa) (w 0x238e17883e89127 0xf8a472c459098d 0xf92473c2f10712 0x10a417748e98176)))) (q (q (q (w 0x23c1d248eb884e 0xbf4476c3e707c6 0x23c6238845091df 0x131a479c2fd08a1) (w 0x132247ac319062a 0x247bc4cb063e 0xd5c1a8802d0016 0x23e61a18330805b)) (q (w 0x122247dc2f107cd 0x184219bc33d066e 0xc64229433d8afa 0x239422248fd88ae) (w 0x23fe048822e91cb 0x23b2480c2f507a1 0x23ba481c2eb062a 0x11c43cb48ef85d6))) (q (q (w 0x108c177490585d2 0x13b42954423884a 0x241e12c82e2884b 0x8cc118820103e5) (w 0x536063814d1213 0x242e11a83eb0a59 0x4641f380511181 0x243611a852a9183)) (q (w 0xbba487c47905dd 0x1142488c3f707e6 0x11d4479491388ea 0x114418b88aa91e7) (w 0xffc1fe82ee922b 0x245e1e0886a87ff 0x1c9e1dd83470e4d 0x1e0248cc29d05a9)))))) (q (q (q (q (q (w 0x94c2954781853a 0xc7c435491b8a12 0x166c0b8491d85d6 0x1ff426b459b8af6) (w 0x7a4119491f8cd2 0x248e129852c9243 0x24022a4c4d30a91 0x19b63368901871e)) (q (w 0x2412491c5031245 0x1d142224905863a 0x249e15182d4924b 0x1142494c2ad05c5) (w 0x142c296492b85fe 0xc043a783e6925b 0xbac28388708e9f 0x24be1dc82ee90e3))) (q (q (w 0x135c26e81fb09f9 0x13b411a852e9263 0xbac17c88ec9267 0x24de01c8362926b) (w 0x15f2216c2eb0859 0x13ea49cc1ab0362 0x215249dc2e70c86 0x3141f248558682)) (q (w 0xd0c263493d873a 0xddc2378787127f 0x20761bb881c9283 0x133242fc37b10bd) (w 0xbe43b4494382c6 0x251e05c822e928b 0x14ec3b483190f2d 0x147a4a4c37b05d2)))) (q (q (q (w 0x5bc247494b8e92 0x253e1da83a4929b 0xbfc1f3808f1175 0x1ffe01f87fe92a3) (w 0x254e22883210e99 0xbba17dc2fb1225 0xe3c1ea49138692 0x255e1c783d092ab)) (q (w 0x2566277838f0cdd 0x256e20587c107b1 0x8b24aec5f30501 0x1424296495f83a6) (w 0x258e2c3828092c3 0x11422c1c5830889 0x99c298496588de 0x25a62bc864292cf))) (q (q (w 0x14aa4b5c3bd0a21 0x3040f9496d841e 0x1324b7c22d0462 0x3ac206404d868a) (w 0x6c0478008881b 0x25ce12586b692e3 0x6824bac2a10a9d 0xed43a9497782d6)) (q (w 0x25e6433830107ce 0x119623284670935 0xb52123c247124d 0x682122c297048a) (w 0x13140d14467838e 0x6ec0d04927889a 0x114429d843e92f7 0x25fe031836692fb))))) (q (q (q (q (w 0x2606418814f0349 0x5e24c1c179033d 0x71c0d149858a72 0x26260a08452930f) (w 0xd924c5c7330a31 0xed441c498d80d6 0xbd43b389009073 0x10443e083d08ecf)) (q (w 0x147c3a084488f83 0x92c4c7c45b0e83 0x264e0b0814e9323 0x132a4cac141033d) (w 0xce425a49978316 0x182c2f0836b06a2 0x1a3a4ccc72b0c4e 0x266e11e87a507f6))) (q (q (w 0x21324cec1370349 0x1d14472499f8c5a 0x185c327844691cb 0x245e48b85289343) (w 0xf9a4d1c1db09b1 0x1b0a4d2c3e312e2 0x6ec3f349a78a7e 0x90c40349a9825e)) (q (w 0x13140d0480789de 0x268609b89a09357 0x204a4d6c8890e21 0x88410d80ad0472) (w 0x48c358868f03b6 0x114c36a81370292 0x11640d981b5035a 0xd4c25a884d064e)))) (q (q (q (w 0x197c2d887bf0c5a 0x124c42186610cb2 0x1442b2856106e2 0x1f402d86790f1a) (w 0x1c3420e830705e2 0x1b0c150853b087e 0x1a7c29b87110a7e 0xc5c080841b0846)) (q (w 0xe6c06183e507d2 0xf34032805f0012 0x1e9225ac06b1022 0x1b5407085c50462) (w 0x113c0e2870f0806 0x1c2c26384cb1116 0xeec177834b096a 0x15942b0841b10ae))) (q (q (w 0xc1c080853707d6 0x30c1f483e5062e 0x204402f80090736 0x12d603283cd00d6) (w 0x158416a829d134d 0x62425645c58aca 0x100c265819f05da 0x171436a8123038a)) (q (w 0x171c3df835306d2 0xf3c28f86530c92 0x1164227846f0e1e 0xbc43c680510ac2) (w 0x14dc388830707d6 0x30c1f283e9062e 0x19402f80090736 0xc8c0358811079a)))))))) (q (q (q (q (q (q (q (w 0x1dac1c245c5896a 0xe12329c1c5099a 0x384118488b867e 0x113c2e284030d62) (w 0x222c183893f117a 0xcc41a182ed00b6 0x30c1f283e9062e 0xf3403280090736)) (q (w 0x12d402f806b1022 0x344086806e8b8b 0x88410d827f0a9e 0x1a3c34f81db0542) (w 0x524091811f0d62 0x6d40cf86d5026e 0x1234426816b034e 0x161c30a879f0c4e))) (q (q (w 0x176c3df858d0b62 0xdc424983530bc6 0x1b0c38685c50e16 0x12d4191853f0a76) (w 0xc5c29b83070e22 0xe6c1f483e505e2 0x2433c88110186 0x16c032806b079a)) (q (w 0x1584028805f0f1a 0x30c430406f8aca 0x41c429873c821b 0x204408681050012) (w 0x204420b806f0f16 0xf3640d871086a7 0x15942b0823d0f25 0x1c2c1b8884c882f)))) (q (q (q (w 0x5ac0d081a7038a 0x16a431685b504fa 0x1bc2b285610b5a 0xdc44cf85b8896b) (w 0x7140b5870b04fa 0x4dc0d181a5034e 0x14dc38884b50442 0x1b9403785650ac2)) (q (w 0x32c35880a71022 0x1b5409286790f16 0x2ec34780a7082e 0x204429d870d03b6) (w 0xf343c580cb0d62 0xd4c08c88110a6e 0xd4e40889a700de 0x69c09b879505b1))) (q (q (w 0x1e8c11e87e5034a 0x30c358868f0012 0x29c06580c90176 0xd4c03785650ac2) (w 0x105e4a783e6879b 0x2425ac30110ce 0xf3408c883d0206 0x1bc29f853d0ec2)) (q (w 0xf3636a86c306a6 0x14f4477832d070d 0xbfc3f8886906ca 0x1e8c3f28981038a) (w 0x32c06480c30012 0xf3409286c306a6 0x12d21e6c76100de 0x20f408180090a7a))))) (q (q (q (q (w 0x1bc3b083cd0232 0x221e6c6c306a6 0x14fc1e644b5811a 0x1ef43fa43cd8d86) (w 0x16360918125019e 0x13240678121070d 0x5d42278149095a 0xc5418481a10346)) (q (w 0x5243d282d08b73 0x22bc2628453026e 0x16e40d380790fea 0xed42c686d5053a) (w 0xe8c184883505da 0x29c1e6806f07c2 0x1c4421f83150012 0x36c0fa821085a3))) (q (q (w 0x4ac09a82c30172 0x1fd40e081c50376 0x201c38742c380f2 0x264c0ed84390a52) (w 0xbfc34786b10e12 0x68c2dc80bb0196 0x10bc1e083c30586 0x106c1a387270846)) (q (w 0x14dc386871105a2 0x21a442d83150a76 0x1bc004832f020a 0x29c1e6827306a6) (w 0xc00d873c8587 0x1fd4262897c85a3 0xd942d380791302 0x884150882a8783)))) (q (q (q (w 0x1c3408881db0d3e 0x20bc2b2853b0826 0x6840b58179030e 0x29c29b87110782) (w 0x304358808b010a 0xb0c003873d026e 0xd4c1e6827305a2 0x4bc0bc43c180de)) (q (w 0xf0e39e8981029e 0xf04177831f12f9 0x3041e1832b06ca 0x9cc16882c3000e) (w 0xf060378353079a 0x4d415086290421 0xb7c17081b70d3e 0x69c3c086d5023e))) (q (q (w 0x124c246816b0342 0x1e7c2e087970e16 0x16b42d48791105a 0x1c4438681db0442) (w 0x113c1ad85370a76 0x4dc1e181410782 0x1584191832b0e7a 0x23400380a70aca)) (q (w 0xb0c06086b1010a 0xd4c1e6827305a2 0xf3c1e443c180de 0x113c0ed89170e1e) (w 0xc2439e870d0e22 0xc5429d85370e4e 0xf04434885b0836 0x23c06086f30d62)))))) (q (q (q (q (q (w 0xb0c00380c30116 0x9cc1a9806f05a2 0x9cc39e42c3879a 0x7c20c88688783) (w 0x41408080090782 0xd4c03782c30232 0xf41e142c3879a 0x96409543c19302)) (q (w 0xbb439884030793 0x62409a441381c2 0x93c0d084c90833 0x1c2c1bf812b038a) (w 0x112c3958649104a 0x16fc275870d0872 0xbbc48883bd0e1e 0x4dc037835b0826))) (q (q (w 0xbfc38482f905e2 0x4fc161876106a6 0x104e1f580e1046a 0x4ac09a81b900f5) (w 0xd14201825904a6 0x104c1b1833305da 0x8bc1f280e10026 0x3c40488093027e)) (q (w 0xbe4004843d0782 0xd4c400830105fe 0xb0c3b083cd04e6 0x4aa009c06f0232) (w 0x10be12f841385c2 0x10bc11787e90a55 0x1c2c23e88730e5a 0x944071442f834e)))) (q (q (q (w 0x4d41fa809b8136 0x1dbc0e281bb0256 0x53c3848027085e 0x20c417882ff00f2) (w 0xda43b688690342 0x3cc448803f007a 0x4dc0098003000e 0x1d841e6827306a6)) (q (w 0x20cc03781190586 0x1bc08c83cd04e6 0x38e3ba83648027 0x14d414082a10e21) (w 0x1ee4318870d0b0e 0x14c439683cf097a 0x714170847d0e16 0x1a7c09580eb037a))) (q (q (w 0x29c37e85650ac2 0x69c06586b10176 0xf7c17c82ff02d6 0x216c03c836910d2) (w 0x240d281a30082 0xb4416187610186 0xd4c1e682730026 0x12642a543f580de)) (q (w 0x14d427682990e22 0x1c342ba84eb0af6 0x74c0ed81d503b2 0x87c10e81390276) (w 0x17042e187910f3e 0x47c36a823d05b2 0xf84384843d07ea 0x69c020886905fe))))) (q (q (q (q (w 0x15942b081a3034a 0x1ac405d868f014e 0x30c004802b0196 0x4c16882c30ec2) (w 0x1bc1a983cd04e6 0x1c2442c870c8273 0x21a417882ff0a6a 0xa740d087110082)) (q (w 0x170416c82d5034e 0x87c2d687910e8a 0x158408f86d5047a 0x2ec34780a70aca) (w 0x30c00480cb0d62 0x4c16882c30ec2 0x1bc1a983cd04e6 0x16220ecc139026e))) (q (q (w 0x15942b0829b047a 0x14d443c871087eb 0x5ac0d081c50e16 0x15942da879f0502) (w 0x1a3c1fa86d500de 0x1eec0ed870d0176 0x3ac09c8137014e 0xf3437e81d90d3e)) (q (w 0x1d8400980cb0d62 0xbfc3f8442f8586 0x7140db89810b3a 0xf7c4344561832a) (w 0x6840ba80410b3a 0x87c11a83cf0ac2 0x76c386842f0b52 0x30c00485650f76)))) (q (q (q (w 0x1bc1a9827305a2 0x1b5409286fd01d6 0x4dc0ec869f07ea 0x1a3c06586b10272) (w 0x29c16187610176 0x23b2217c3cd0026 0xbfc1b287f10fea 0x5ac0d08981038a)) (q (w 0x8842d485b5103e 0x1c4429a870d03b6 0x1b54092842f0542 0xb44053856507ea) (w 0x1a3c037835304e6 0x4c06586b10176 0x3ac09c81370ec2 0xb0c37e81d90d3e))) (q (q (w 0xbfc4c04013879a 0x4e61cd884a80df 0x8c20ecc1470e79 0x3244bc42c38292) (w 0x1ec1e442d180d6 0xd1407081670806 0xccc2d3822f05da 0xd1617c835b0786)) (q (w 0x4aa1a9c0e10825 0x1044c043c3838a 0xf261b2836305fe 0x1ac21e6c4c50a51) (w 0x209c13f43f59336 0x10be17f84568827 0xfa22b0c47d0a55 0x76c26d4589882e))))))) (q (q (q (q (q (q (w 0x169e1a383868b1b 0x86a2dcc81509b5 0x38c44745c383b6 0x24a2071c2ff109e) (w 0xc8c24745c58392 0xc8418c83e68bc7 0xf9400c88488c53 0xfac47d463187d2)) (q (w 0x5c00c84568e63 0xba43b689448ec3 0x1e2e06080088eeb 0x1c0674791818e) (w 0x1e4408c47938006 0x8b406384b48f2b 0x192c2a547b98462 0x1eee09086788c97))) (q (q (w 0xc223dec46f08a5 0xa7c13e480786f6 0x1fea0eac2cd03aa 0xd04199429f80ce) (w 0x204618c83088ff7 0xc2240dc4930a95 0xa440d2481f862e 0x204a413c01f104b)) (q (w 0x1362022c045008e 0x11e426340478872 0x20f617a83569057 0x159a424c3710979) (w 0x168a41dc29d1076 0x5e20b8c1710af2 0x17c0d045a3830a 0xdc46f486182ee)))) (q (q (q (w 0x7c2433c1a1033e 0xd520f8c2930a7a 0xdc4192884d0bb2 0x107c46d88428bb3) (w 0x199428d4873854a 0x158c325851a8ccb 0x15942b185d88c97 0x124c22d864a8bb3)) (q (w 0x21e603280088c97 0x1b4a447c289033d 0x48c36a48db8a7e 0x23ee07f811891bf) (w 0x17c43c493f8166 0x253e0488232928b 0x67c0d1817510f1 0x51c004497d8376))) (q (q (w 0x267e08180089337 0x115c11981ed087d 0x26be16686ab128a 0x183a4d8c8fd0609) (w 0x57c0cf460f871e 0xbc422b49b382c6 0x1b5c4d889ae936b 0x26de3a385f8935f)) (q (w 0x1b0a4dcc3e70741 0x7a44ddc8df0592 0x23864708356937b 0x17624dec9bd0465) (w 0x13bc32549bf836a 0x19fc340867d0cf6 0x26fc385467d8d06 0x19f4388878d0dfa))))) (q (q (q (q (w 0xa5416381911352 0x484028819b0526 0x14fc29e81190236 0x128c4d442c78a72) (w 0x52416389ba8cfb 0x48c11a89bd0446 0xb1e12f825111be 0x1ac416389450231)) (q (w 0xb1e06d88df0596 0x19fe0b1815f0339 0x692341c1230f69 0x1b0a4ddc683028e) (w 0xb244dd89bd8f5e 0x1b1a4ddc2c711be 0x107c22d86cd0cfa 0x17d4327840f0892))) (q (q (w 0xbd41ac85db0bba 0x52436286310d7e 0x2e40728565026e 0x97c36582c700a2) (w 0xb2403586bd0d06 0x1b04192823311be 0x40404986bd0d2e 0x1ac07f80f10122)) (q (w 0xb1c4dd86830172 0x17c00488df0592 0x94409a89bb00ca 0x68a35fc68304b6) (w 0x60c0a389bb80ca 0x1a0c128825b026a 0xb2416389bd0d7e 0x1fd442d425b91be)))) (q (q (q (w 0x1f9c2018345058f 0xc1c0ca815f04b2 0xc5c06582330292 0x24421a2c12b0312) (w 0x49403d827106f2 0x57c0998187068a 0x524183819502ce 0x5e418b80cb0466)) (q (w 0xfa41f2810101e2 0x2404881150126 0xd4a0b3c0cb04b6 0x26443638187838e) (w 0x1b1409a82530d96 0x96c2b182c90d0e 0xfac0af813701e2 0x244119814905e2))) (q (q (w 0x32c04983e907ca 0x61e0c383e4868b 0x1b740c3898f0db1 0xd1436b813504a6) (w 0x4dc07882350ac6 0xbc41f283eb02be 0x8cc0a4809307d2 0x61e06582e10122)) (q (w 0xb840c381b90255 0x24078825b0342 0x524318416782ce 0x59e08a8166830f) (w 0xd1636a82c91379 0xd14170803d0341 0x212a0b3c167006e 0x18a423f434590b6)))))) (q (q (q (q (q (w 0xde621f845286a7 0xdc422486071181 0x1334387870b08b6 0x159438486d504b2) (w 0x8cc09b83e705e2 0x1e3406583e5012a 0x240c31486790ec6 0x8cc0a48199060e)) (q (w 0xf9c49e839b012a 0x24035805b07ca 0xb24065876300be 0x1a0e20d85408c53) (w 0x16c33c43318662 0x1afe0b387630d0f 0x1c2c24883710ff1 0x66c02584cd0326))) (q (q (w 0x100c39b823305d2 0x18c41a98399012a 0xfac12d82350ac6 0x4d412c870f0dca) (w 0x132a025c255049e 0x12040c9c2ed070a 0x10fc18b84530806 0x7b404a818907d2)) (q (w 0x12c0a48233033e 0x95417082dd026a 0x1b5408f8259049e 0x16c12d86290d7e) (w 0x1d8c02f800900d6 0x1b0c16480cb02ce 0x59e1af83e88097 0x9c40a382010465)))) (q (q (q (w 0x57c4dd462984b6 0x19439e46bf82c6 0x12e0258003028e 0x1d7c35d82cd0d55) (w 0x1ac416686c28ff3 0xb3616686b0931f 0x53a025c04b131d 0x6840cf806502be)) (q (w 0x68c02f8178931f 0x26ee19283509323 0xa4a4dfc39d1095 0xb841348201040e) (w 0x240bb867f0342 0x96c06480cb0226 0x105a33fc9450096 0x14f40d28853003e))) (q (q (w 0x241488119020e 0x251433f81190206 0xacc09a44178096 0xa4c16e82070256) (w 0x7a4119815f0336 0x211e42383e48cff 0x3fc06186870231 0x462429c04b082e)) (q (w 0x270e06489c180ca 0x30c12d828d108d 0x12c0bb89c30012 0x1fcc21c8618908f) (w 0x159437287090dfa 0x1ed41338134938b 0xbc446c85f8938f 0x271419284570816))))) (q (q (q (q (w 0x1bf42b286e50fe6 0x5ac29c870d00a2 0x66c035804b0a7e 0x10fc1c480c30232) (w 0x270c0048847073a 0x8ca423c04b02ee 0xa4442348d9828e 0x202c08c48478096)) (q (w 0x2449087b4938b 0x270c4e281170336 0x5dc42380f5023e 0x1e3408c49c58096) (w 0x105c02580ff0186 0x102c2a488889393 0x124c2fa86150f3e 0x22341ac870b0bb6))) (q (q (w 0x271c38687f3064a 0x14f42b285631392 0x46402885390e22 0x113c178853f023e) (w 0x9b41f9819f07d2 0x804170898f132a 0x2541f281e904b6 0xb7406180ff0526)) (q (w 0x1bf420b804b138a 0x24822a4c04b0a7e 0x46403587b5030e 0x105c061804b01fe) (w 0x19fc134498f8a92 0x25414982071366 0x30c08c8549131e 0x1b44e2841701fe)))) (q (q (q (w 0x12e025825b10a6 0x8ca20bc1110255 0x233c1ac4549851a 0x20fc375467f8aca) (w 0x162629e8588907f 0xfc42b2856312b1 0x233e2b288d290a7 0x7c6149808d03e1)) (q (w 0xa4a469c4390d65 0x1940d2495983ce 0xc941b88802931f 0xb2c36948038ac6) (w 0xb2c35c49958d5e 0x52c0d149c58dbe 0x14f41bc49c78ec2 0x5400d81a29393))) (q (q (w 0x22c24e6c4b51397 0x14ac29689cf8642 0xef417588b293a3 0xe12459c9d10a22) (w 0x65411649d385da 0x4bc4c889b293ab 0x12da4c8c16302be 0x1e641a849b388b6)) (q (w 0x11ec4a1479987a2 0x157c103852a9287 0xc9420749d78a12 0xe0e1c182ee93b3) (w 0xe944768005060d 0x15ac249875693b7 0x5a419084808eaf 0x11dc22949dd8a4e))))))))) (q (q (q (q (q (q (q (q (w 0x19be1f8866e93bf 0x1d0a2d2c5a50af5 0x24a2011c0250046 0xd043b4402584b2) (w 0x1c421a0c8a10612 0x1e0c36a47c58f8a 0x23ac15f855e8f07 0x278e12c822c93c3)) (q (w 0x1d1e21c87470cd5 0x26924f2c38f12b5 0x12024d2c003003e 0x96429849e7863e) (w 0x27ae1f8868e93d3 0x2540f949ed8e1e 0x11f2271c20509c6 0xfba4d5c31f1356))) (q (q (w 0x10e42b2838f1196 0x27be16486d49197 0x219c01e811f0211 0x27b437949f18126) (w 0x8bc4fac25913e7 0xf9401e81090122 0x47c08a81130342 0xc1a4f8c9f107d6)) (q (w 0xe9417587f510b6 0x1bcc1f283e709d2 0x1fa401f88c313da 0x5240a380910212) (w 0x47c0898231045e 0x27c417081c507d6 0x1b44f78273059a 0x1b40e1867880db)))) (q (q (q (w 0x27bc166827313e2 0x13a6102822c80db 0x8c44f8c04b13e9 0x1b4089878f028e) (w 0x152a036c9ef059a 0x178c20d477f8efe 0xf8c18c889e8bc7 0x17c1cd80088633)) (q (w 0x32c3b189c307ca 0x144423c81928737 0x64e46189e91166 0x178a468c8d1088d) (w 0x136426b82790712 0xa842a6841d0872 0x1e7c34f87110e1a 0x178e2b18615102a))) (q (q (w 0x178c21c8605088d 0x14dc29d870d0e12 0x27a422c88c309da 0x5241f582cd13e6) (w 0x1b41cd811f026e 0x178e4f783eb059a 0x8c411680c10fd1 0xe6c4f988c30bc6)) (q (w 0xb344f7827300da 0xe6c4f9825907d6 0x1b44f782cd07d6 0x17c04a80088737) (w 0x1d8c4e183e5045e 0x6440c945e38196 0xb8c09a855509c2 0x66409f8149040a))))) (q (q (q (q (w 0x464118822f00d6 0x21b416241939186 0x1eb417147e985be 0x8140f984ff0fd2) (w 0x20bc17147e98452 0x1c422cec59d036e 0x1c3437e869f0c1e 0x13b437985650ac6)) (q (w 0x47c3f4822d0b3a 0x64c060811704e6 0x178c4f988c3024a 0xe6c16689f100da) (w 0xb8a1cdc3eb13de 0xe6c28485550f52 0x45c3f4822d027e 0x47c13981930182))) (q (q (w 0x178c4f988c3024a 0xb344f7806d13e2 0xaec171406d87d6 0xe40cf439b836e) (w 0x178e1af83068b3b 0x1b603682c911bd 0x68a1e4c0630791 0xa1c116459d8b3a)) (q (w 0x5840d1428792de 0x1ebc3b1460f82ca 0x20444d583648f53 0xba419987289023) (w 0x237e23d880490db 0x4623f6c0c10fd9 0x23ee47d80090206 0x27c61f5853113e5)))) (q (q (q (w 0xc9421c89b70821 0xbb420049b78aca 0x17260c785c893eb 0x13241cc3dd1071) (w 0x27ac379404d806a 0x1e062b6878093d7 0x20aa426c56b1099 0x15a42de482b86f6)) (q (w 0x210e2b588428b7b 0xfba4aac43112a9 0xc7448143ef8866 0x240621989009207) (w 0x912123c569048d 0xb3c1fa42458592 0x536002814c87eb 0xf22336c4330cd9))) (q (q (w 0x4bc46f43c98006 0x1ce62b7873891bf 0x186239fc5690e7d 0x10c43e046198866) (w 0x256e218895a8f83 0x20ea3c2c2c90f09 0x15cc439483b8592 0x1e6621a879890e7)) (q (w 0x255a46ac43511a9 0xfdc49a49578862 0x162629f8588926b 0x1d9a31fc4330c7d) (w 0x1ac4004767886a 0x1e162b6878493ef 0x21ca41dc56d1075 0x10c44f24873836a)))))) (q (q (q (q (q (w 0x164e21a85928863 0x12aa408c8311021 0x51c48444ab8312 0x27e629384c893cb) (w 0x20822d1c5a30339 0x83c09a49fb80a2 0x27fe307813493fb 0x20bc2ac82b70992)) (q (w 0x280e21c84469403 0xb8a440c0031101 0x113c4c94a0584de 0x64409a4a07803e) (w 0x17c4c14a098996 0xb8a505c7eb027e 0x283e1278a0d856e 0x128c5058a11826a))) (q (q (w 0x284e0c481789417 0x216c0d08a158082 0x10044614a1780d6 0xbb401e847f0ec6) (w 0x624256817905d2 0x93c171820f1433 0x183c0a48189026a 0xb3413981a30342)) (q (w 0x1bcc02588c49437 0x112421c82f50e1a 0xe2420d4a1d888e 0x9e419184dd143f) (w 0x1c3421c848b0912 0x153c20e87f30a76 0x181430a88150f3e 0x4dc0a48709143a)))) (q (q (q (w 0x1a7c15082cd0ac6 0x284c0cf42798e22 0x19402f800904f2 0x285c3728a1b022a) (w 0x132c22c84911416 0x9cc091811f099a 0x284a13cc369059a 0xb8a505c19f0b3a)) (q (w 0x286e09a8a17849e 0x287612a824f0269 0x27ba510c2e90959 0x30443f427984f2) (w 0x14409b81a290ff 0x238617a88e09447 0x1ac36783250ecd 0x201c4344a2580a2))) (q (q (w 0xbd4379480790b6 0x14b44fa8384944f 0x28643f384cb11ee 0x4d4500820f100a) (w 0x89c05c82e3024a 0x5244f787eb04e6 0x6840ba82cd0346 0x2866101822e9403)) (q (w 0x28a650e813505c6 0xb343b18a010231 0x20bc48387e69403 0x5243f581a10312) (w 0x28043ca4a2b8346 0xf40bc4a01859a 0x2544254a2d84e6 0x28be025822f0012))))) (q (q (q (q (w 0xb340d08a2b1459 0x201a500ca0113de 0x21fc06580090082 0x28ac3f581a11452) (w 0xb140d181470292 0xadc16e811f1456 0x28ac50e813505c6 0xb341398a010fd6)) (q (w 0x45c50c4a0193de 0x2804166824f05c6 0x27d40c94a1993de 0x45408b8385145e) (w 0x52423f82590246 0x6440cf84c911ee 0x1ac1668a09030a 0x280402d805f00ca))) (q (q (w 0x27d64f78a19026a 0x8cc22b84e7087d 0x23dc4d483050292 0x194e23f86529413) (w 0x28a637782f50e31 0xe243c688e10e11 0xbac00480a5012e 0x282c0a482230ca6)) (q (w 0x12c12c8a090de6 0x48c08f8115022e 0x286409a89f505c6 0xb3403682730aca) (w 0x1ac4f7805104f2 0x280402d805f00ca 0x194e08b823084f3 0xb3413c8255027e)))) (q (q (q (w 0xf9a13cc9ef1402 0x4fc3f34307860e 0x288423f48e18292 0xb144a2882e93eb) (w 0x206a463c8c7023e 0x176c3cf86df0ac6 0x1b5c36882f506ae 0x23140a483710096)) (q (w 0x25140cf86cf0cea 0x614028806b00b6 0x231c36c82c1105e 0x159427684ff041e) (w 0x9e416682c904e6 0x97409a48c7852a 0x5244e84a0184a6 0x286632981a29413))) (q (q (w 0x27bc12c8a219412 0x231e1668279118e 0xb34463890713dd 0x28ae0f68232918f) (w 0x193c42c4a2d8182 0x1b4417a83570bba 0x4dc0a4804b0dae 0x1442b28233045e)) (q (w 0xdc416689450182 0x1ac367805b0cea 0x124c24548598592 0x176c29b86150dbe) (w 0x10e451283570da6 0x144036856505ea 0x1b3c02d867506e2 0x26bc512c2c900d6))))))) (q (q (q (q (q (q (w 0x1b440cf816b087e 0x1ac510804b0446 0x216416680c100ca 0x9e436c88c70db6) (w 0x1b4a4d7c2c9128a 0x61c29b86d11196 0x52411186d71166 0x16c33a83710182)) (q (w 0xb340f1806b0d9e 0x1b6436d8859012a 0x1b5a33ac2c9128a 0x1b4421f8453144a) (w 0x25bc0b5804b0a46 0x216416681e3033e 0x9e436c88c70db6 0x26bc1648273128a))) (q (q (w 0x9e44d784ed0cea 0xe3c4db4675918e 0x464072878f0da6 0x1b5c17a8147026e) (w 0x216616482cd0292 0x29c1eb885d0bd9 0x1b42b282f510b2 0x1b5c09b88c70db6)) (q (w 0xb3433a81a30292 0xf451748598592 0x216436880cb0ec6 0x5240d082c9069e) (w 0xb3433a81a3028e 0x2176436830890b3 0x8bc42388cb93ee 0x1e3c004809101e2)))) (q (q (q (w 0x51c0a48119007a 0x1042bb4847859a 0x3040658009135f 0xb2442c86cf108e) (w 0x68c0a381490342 0x288233ac2cd0cea 0x241c3f5882f13fa 0x19d4166827904b2)) (q (w 0x83c2aa896a908f 0x45408b8a210326 0x211c12c8907024a 0xb3413c88c70cea) (w 0x19d650482308327 0x31c3dc86bf0c51 0x4140808009028e 0xf40044629859a))) (q (q (w 0x8c4048814710ce 0x21a235fc04b045e 0x219a3ffc98d0ffe 0x15943e64847807a) (w 0x114c47e84808f9b 0x10fc0f688788903 0x8c411982550902 0xb344f7819304f2)) (q (w 0x1e2a42cc1a30b3a 0x68c2ce8859002a 0x289c1ab478b859a 0x159433c878d06e2) (w 0x19243df804b00a2 0x1b42b1845b0a3e 0x64c3878709046a 0x1e2c13c805b0e16))))) (q (q (q (q (w 0x68c16686530346 0x1e2e43f81348ca7 0x216638c845b0e49 0x1bf23a0c5630e81) (w 0x1afc08086f312ae 0x3042f7870d0f4e 0x2411a860b118a 0xbc402087410892)) (q (w 0x1e344c6885b0342 0x1c2433c83710dca 0x64c036870f0e5a 0x194c0a48147026e) (w 0xda44f78125059a 0x1afc080885c918f 0x1c2a42ec0c10f4e 0x1c2a463c279118e))) (q (q (w 0x1d8c184427984f2 0x10401e83670e52 0x26dc42e8008936f 0x51c0a4806b0342) (w 0x4044fb82cd0ca6 0x26dc00480c10232 0x5240a3806b0342 0x28ba42ec2cd0ca6)) (q (w 0x1742510c0c1000e 0x1c3401683d10716 0x23142f085ef0626 0x8d4305899901a2) (w 0xbd43a084490f9a 0x1c2434786e50de6 0x15942b1870f0e5a 0x288403e82cd00da)))) (q (q (q (w 0x5240a381370326 0x27bc09182cd0ca6 0xb642e8279118e 0x1afe06586bf0ec5) (w 0xf4428c83ad0b95 0x17bc32485750626 0x266405580af01a2 0x1f343a0860b0e56)) (q (w 0x2417a802b0fc6 0x1cb4384868f0dca 0x4dc03685650ac6 0x64c0168279118e) (w 0x21740a489ef0246 0x1c3c1668653028e 0x1afc16640af8326 0x2405786f300be))) (q (q (w 0xb343298147005a 0x1ce02a8072805b 0x25ba057c33d08d5 0x11bc29540d18a6a) (w 0x9e64cd87b88327 0x6f417083138f16 0x764004433d836e 0xb2419e86d483b3)) (q (w 0x1cb219ec02d059a 0x4dc18b87cd13d2 0x1bcc2e988110e12 0x1d8c3e981a5014e) (w 0x224417880410f4e 0xdc4372898d10b6 0x17c4f781c30cf2 0xb34036833d0006)))))) (q (q (q (q (q (w 0x1b9219ec369005a 0x8ba235c67906e2 0x10fa329c52b040a 0x79411646bf83ca) (w 0x140c504822c8e83 0x262c315478b83ca 0x69c0368563097a 0x8aa315c33d005a)) (q (w 0x19323dcc147018e 0xb40d3806d0ac6 0x93c3d6464d867a 0x231e4d8845690bb) (w 0xb4166885d13dd 0x23fe06088fe90bb 0x262e13c87910f4e 0x12ec1a884830895))) (q (q (w 0x17b431685df0e8a 0x46409b80a707ae 0x158c02f8105034a 0xb40d3806d0aca) (w 0x13a241c2f5067a 0xcbc021841b069a 0x282424188350dca 0x70c3e981a50e12)) (q (w 0x6dc09a878b000e 0x1bcc257885d037a 0x4143b189ef023e 0xd36016805f059a) (w 0x11f420082c7118d 0x1fa4461852b0642 0xd340ca8041045a 0xc0e18273087e)))) (q (q (q (w 0x46405c8763000e 0x6dc09a878b023e 0x17c082885d037a 0xb34257802d13de) (w 0x217416683130e1e 0xb44f781bd036e 0x1bf44aa86f2858f 0x116448d43138e1a)) (q (w 0x18b446784bd0fe6 0x1bcc2f680eb071e 0x1c3418986fd0d3e 0xcf40d3806d0ac6) (w 0x1e2c06580a7058e 0x4d408f82cd095e 0x217401681bd036e 0x4d2163c70f13de))) (q (q (w 0x8bc3878a09040a 0x6dc0de82c70462 0xb4166885d13de 0x1cac50142c7895e) (w 0x1cb438484bd0c4e 0xb40d385630e1a 0x7941638515067a 0xb0c118822f026e)) (q (w 0x6dc09a82cd049e 0x10421a6c02d037a 0xfa41c48483864a 0x21a436782f50da2) (w 0x23fc3698279007e 0xbc408c80e50c52 0x189c2d5872b0fc6 0x4dc0cc845b097a))))) (q (q (q (q (w 0x158c16182310dae 0x69c16682c90aca 0x14541a6833d005a 0x52436b4629858e) (w 0x1934100845b0466 0x8d412d816304e2 0xb34164834d0c52 0xb261638515005a)) (q (w 0x134c1a6c4eb0e19 0x8a409b8447086e 0xf541c4872b059a 0xb2405386270bce) (w 0x18ac276806d0aca 0xb340a48709058e 0x52416385150e5a 0x1cb425e4629859a))) (q (q (w 0xcf40d385630c52 0xb40a482c70a2a 0xb2406586f3059a 0x13bc37d4629859a) (w 0x26dc37546f78dee 0x1c5402f82f5034a 0x26dc0d2478b8012 0x13bc004877d1452)) (q (w 0x159437b83d70f16 0x31c06080a700da 0x18a416682c90196 0x189c2f382c70c56) (w 0xcf401681a7097a 0x14dc18945658ac6 0x29c03681e50aca 0x189c2f382c90196)))) (q (q (q (w 0xcf401681a7097a 0x193411a822d0ac6 0x4d431482cd058e 0xb44f781bd036e) (w 0x120435f813480db 0x6dc28a84af00da 0x8b401689ef037a 0xb34163864d046a)) (q (w 0x116c384406d8c52 0x10fa036c2c700da 0x120409a824f0e82 0x6dc0de862900da) (w 0x12bc163851513de 0x1002036c02d059a 0xc9424742c78fea 0xb3628284ea8593))) (q (q (w 0x1c2a19ec04b045d 0xb44f781c500da 0x1b61dc83e4805b 0x1ea282c2950f6d) (w 0x16fc1b2405d80ba 0xaac09a407b8346 0x20da156c2ad0acb 0x2fc1174629839a)) (q (w 0x10e4468854a8c57 0x126a326c5630926 0x524240449b86ea 0x1bde0f081348d7f) (w 0x14423a0c1b71251 0x13bc38d477d8772 0x4fc156478b8e3e 0x136439784b68fd3)))))))) (q (q (q (q (q (q (q (w 0x1cbe2b1843908b6 0xd9a41ac17d0b35 0x1ada3aac0690eaa 0x134c444483789de) (w 0x99c0de82e290bb 0x234622d851a919f 0x15fe421857f1099 0x24a615881e10525)) (q (w 0x8ba07cc0f90525 0x266600d81430dee 0x8c2332c5630cc9 0x14c24cdc017002a) (w 0x14424d8c31f063a 0x24a2288c1eb03c2 0x22c11740fb81f6 0x19324dbc1e90526))) (q (q (w 0x2352326c4ef08b6 0x27d440249ef871e 0x2886062822e93eb 0x1bda512c1490459) (w 0x1bde1178231028a 0x196e2b4865b0b79 0x14ac4b5c96b0a61 0x28a61338477144f)) (q (w 0x90c1f880b10c69 0x28be133852a8c6b 0x872518c0cb0585 0x1dfc26c4a3383b6) (w 0x28d613181348eff 0x1ea517c52b145e 0x78c116407b80d6 0x27be21c89ee946f)))) (q (q (q (w 0x4d2212c4590849 0x1edc51cc2bb056e 0x14ac2ae88869477 0x157651d87b708f6) (w 0x1bfa443c5590991 0xc9437e4a3b8872 0x128c09a4a3d8dca 0x15741338263147f)) (q (w 0x28d61338a349483 0x1ac1c24a438aba 0x140a781a300ea 0x291e0a7859c948b) (w 0x5ac0cf4a498012 0x4244e04a4b826e 0x292400189cb13c2 0x14dc1a38a4511ee))) (q (q (w 0x148c23785390abe 0x96426488f70996 0xaec0e4855d04ce 0x13222aeca411486) (w 0xb42e14a41838a 0x1b9451e83508b87 0x290e228892b05e2 0xfac4f989a5029e)) (q (w 0x4c52149a58026 0x5c0bc81a09487 0x255c3794a458006 0x53c2288a4305e2) (w 0x177c2f789a5148a 0x1ac42e185ad0b5e 0x984361870d0dfa 0x26445058135026e))))) (q (q (q (q (w 0x269611a843f143a 0x269250eca45029d 0x128c17084cd06d2 0x14dc29c855d1482) (w 0x221c17149a58a6a 0x19aa4d2c1c5134a 0x226a520c02d0ad6 0xef4289489b805a)) (q (w 0x1e0c28487c89487 0x16361c7858c949b 0x9e2231c23f08c5 0x119a527c8610fda) (w 0xdc432b4a5180b6 0x25742074a538ad6 0x29562d8876492bb 0x19123a4c7490a35))) (q (q (w 0x295e0ff84fb1272 0x22b252cc4d112dd 0x3409e48ad8296 0x114c3078480801b) (w 0x77e2d281de827b 0x6822d2c82d0915 0x1d844634a5b80c6 0x297e034873c94bb)) (q (w 0xd8a4b8c32f12e1 0x277a02cc059065e 0x62440249df8282 0x16945204a618ee6) (w 0x258c2b34a638926 0x29960dd813492c7 0x11842234a678382 0x29ae2d885c294d3)))) (q (q (q (w 0x216a536c0e50f4d 0x27da537c32306d2 0x6944c08003003e 0x21260da884894e3) (w 0xb4539c0130e75 0x29de53985c094eb 0xb42b68a7985aa 0x12142074a7b853a)) (q (w 0x1444bb44858a9e 0x29f609b819e92ef 0x29fe28182630a59 0x1eda45ac41d1169) (w 0x1cea540c2030402 0x5c4c94a83805a 0xeb61d684fc950b 0x170a2ccc5990af5))) (q (q (w 0x4c2b34a7d94fa 0x29de53b82d88acf 0x1cf2304c02d0c11 0x169c1b14a878082) (w 0xc3423645a78e52 0x104a236c4470896 0x12841774413805a 0x2a2e283881c9513)) (q (w 0xeb626c83ad09b9 0x132c26684a5121d 0xe061c08382951b 0xb0c116859d1399) (w 0x81445943838292 0x10e426e49cd93a2 0x260e2ce8982951f 0xa542af4a91827e)))))) (q (q (q (q (q (w 0x14d421f4a93883a 0x11f4190852c952b 0x22a254bc91b0a12 0xce424f416982d2) (w 0x2a6632283ac9153 0x2a6e10182070459 0x25ba54ec06b0e79 0xbc422a4a9f827e)) (q (w 0x2a8617a874688ab 0x442551c47b0999 0xa9434d4aa58066 0x6440c58772954f) (w 0x2aae03481a49553 0x1332556c56b0e15 0x73e1bf847b039e 0x1a1634989730d09))) (q (q (w 0x1a2634988450d11 0x23e222ac13708a9 0x2a8438b48458082 0xa9438f48f98e42) (w 0x15d430f46a38d46 0x1b8c075869a8c3f 0x2a860a2896e92e7 0x25ba557c46f0a61)) (q (w 0x7943154ab182c2 0xc3c49d4ab384a2 0x1446288852c9277 0x1a6a55ac1db1135) (w 0xac409a4ab7864a 0x1bb255dc69b1573 0x137255ec6ad047e 0x201255fc1db071e)))) (q (q (q (w 0x15e2560c4c90322 0x14aa561c0ed01de 0x60c09a4ac58a06 0x23e647c86ec958f) (w 0x1b1436388d10d95 0x2b260e482e291a3 0x25ba565c25312c1 0x12c428c4acd9536)) (q (w 0x2b3e33487330cba 0xf9a568c3bd07c9 0x3340044ad392a6 0x3f420d4ad5818a) (w 0x10fc217833081fb 0x15041ad841a8663 0xcc44258353099a 0xeec17681350392))) (q (q (w 0xfa41f283170806 0x140038091012a 0x1c6a0e4c9090466 0x2b4a198c71f0e7e) (w 0x25c43c343bb85fe 0x1d344f388bb11de 0x120417f892b12a6 0x254e0988aa091df)) (q (w 0xb8c0988145050d 0xf9a4b8c255039a 0xaec5644aa185fe 0xfa418b84029593) (w 0x116c4a5440387ca 0x2b5e17f875295a7 0x1b6414806d0a1d 0x73456cc4731009))))) (q (q (q (q (w 0xf7c43d4adb825e 0x22cc4b7487b803a 0x1c6c3c5804695bb 0x1c54277881a95bf) (w 0x197240dc7130e32 0x594229465d8926 0x4bc40b4145828a 0x252629a8948902f)) (q (w 0x9fa19ec0cb0679 0xb4140427f805a 0xa0e01682828503 0x20f213ec02d04f9) (w 0x10cc4dd4435886a 0x21262b98848907b 0x28a2329c2530ca5 0x15bc4d949bb8262))) (q (q (w 0x2576016895c9367 0x118a44ec02d1139 0xb44b144638596 0x28a60978a4892c7) (w 0x2762519c02d1465 0xc7448e44338866 0x118e2b88462923b 0x274a32bc56b0cad)) (q (w 0x2b7c38949d385d6 0x128c26549d98e3a 0x4c412a8ab095bf 0x11942a54ab186a6) (w 0x1ccc3cf84210a32 0x19a444b865b0492 0x13bc01682a10e7e 0x13dc126849a8843)))) (q (q (q (w 0x147c25b84bd09f2 0x28f43b344658a32 0x235a24dc6e50dfa 0x4b227cc5f5102a) (w 0x93427882e7092a 0x14641b983750492 0x1ccc25b84bd1296 0x926335862d0cd2)) (q (w 0x196a278c3b50835 0x1c3c38687110fe6 0x1d9e17a86fe8a33 0x10d246bc4931365) (w 0x1cb44a54ae186e2 0x3ac37f4ae393d6 0x4fc14346a18d42 0x6f417181310dff))) (q (q (w 0x257c3bf4ae584aa 0x13bc2498439026e 0x45c115464d8c9a 0x8a41494285850a) (w 0x8ac14581188eff 0x6540bb81970f22 0x23ec089877e832f 0x26dc4a281a5028e)) (q (w 0xb436182e1032e 0x195c2778ace832f 0x65c38687110e16 0x27cc08f87f3034e) (w 0x7a400441978246 0x45403282930457 0x1dfe0b981a100be 0xcc24afc02d0d85))))))) (q (q (q (q (q (q (w 0x4d43bf895f15c6 0x65c50b82e3046a 0x1c3c09189f315ca 0x1c2431388d6832f) (w 0x1cec388870b0663 0x69c0cb89a7005a 0x269a3bfc70f05c6 0x1c3439f88d7805a)) (q (w 0x95c4f982350e22 0x1afc0cb877f0e1e 0x1b0a0cbcae5087e 0x1c2c347869f0842) (w 0x27cc15687110e1a 0x108608f81230e1e 0xa1e0a48a9b050d 0x65e0cb8ae50841))) (q (q (w 0x68411181150525 0x1f9c09a8189033e 0x18a43db81c5049e 0x1c323bfc1970843) (w 0x1be24d3c7110e7e 0x1ac4af89a711f2 0x67c0d0813713e6 0x93c3f381350312)) (q (w 0x1dfc3db81c5046a 0x1be60cb81230c52 0x132c22b835f118d 0x4d40c4843f0ec2) (w 0x714127819f0346 0x18a437c87b70292 0xa140cf46f9832e 0xb74156813f0fd6)))) (q (q (q (w 0x1f9a142c6f905be 0x1f9c0c8877f93ea 0xa1440c82df11f3 0x47c0cb86f905ba) (w 0x65e37c82dd050e 0x189c324872d08c9 0x1c4438586790d1e 0x27cc0e1895f0e76)) (q (w 0x1c3c0d381970a7a 0x139c11642858246 0x6f414286bf0292 0x1c2a142c19705c2) (w 0x1b0c016870f15c6 0xb8c143c23504ae 0x1be60cb82850a7a 0x269e0cb853d12bd))) (q (q (w 0x4b419d837505cd 0x9344218757035a 0x49433c868f08ca 0x1cec32486590c4e) (w 0x1ce40ff871109ee 0x27cc14a845b15c6 0x269c38587090e1e 0x8ca0d6c1230df2)) (q (w 0x95435f84e70f22 0x6b40a4859d0706 0x23e20d6c197050a 0x7fe0e287b71032) (w 0x1c44126c9750d3d 0x1cec32c87f30d86 0x9543f3849112be 0x260a142c1c503fe))))) (q (q (q (q (w 0x20143bf82e782c2 0x14ec08f828486eb 0xa160cb81ad0a7a 0x11963c88a2b12f9) (w 0x5240cf859d02f2 0x6b4142853d038a 0xae41ba4197832e 0x14f40e287b703fe)) (q (w 0x7fe45f822c835b 0xa1631381d30e56 0x1c44277872d0e91 0x13de386870b0e1e) (w 0x9e40a3805f0f51 0xcf402581e90462 0x4fc09a433d8196 0x8bc11881e10df3))) (q (q (w 0x8d427b47398e82 0x65c19e80cb0e72 0x180e301844a8e93 0x26ca3a4c53d0e91) (w 0x116c249872f050a 0x1b1c36284ef0872 0xa1601686cd0d92 0x280a198c73b0661)) (q (w 0xcc4391871910b2 0x27640658909026e 0x69c0cb81d303c6 0x193c44b88150f5a) (w 0x8ba198c7490cd2 0xa14198872f8196 0xa163a48197034e 0x15042ea84050651)))) (q (q (q (w 0x5b40b7845f0b2a 0x20b425b848906e6 0x294c0fb8a630c4e 0xb452084930cae) (w 0x4d434084391506 0x1c9438e87170d96 0x70c0db82850e42 0xa163a481a7037a)) (q (w 0x1b24363864d0d89 0x238c2244331805a 0x7cc09b8229012a 0x1cbc1b9c20312de) (w 0xcc4334864f08b6 0x4dc5344449852a 0x75c48f822d0756 0x125c24c843903a6))) (q (q (w 0x2764363865b0a96 0x206c224871b0f16 0x19a432c88150c9e 0xa54198873b112e) (w 0x193c1b981fe83af 0x1b3421c802d0cd2 0x1c8c38f871910b2 0x117c22e874283ff)) (q (w 0x5b45668137088e 0x122c27a84f3066e 0x1d14416854b0a9e 0x290424984390cb2) (w 0x1c7438b86cb1506 0xa540ff81d70e42 0xa140cb874905c6 0xc6018859a83af)))))) (q (q (q (w 0x122424589b302a2 0x1cac3fb862d088e 0x1994324865103f2 0x10e4325817b11a2) (w 0x4d4277845b0926 0x1b3436486c70d8a 0xbc443241f9805a 0x9540fc84f683ff)) (q (w 0x75c11a8749049e 0x1d2436141d78e1e 0x47c3f9824c83f3 0x1cec32c853b0926) (w 0x1c440eb81f9005a 0x4c454f41d78e16 0xae40db82e283f3 0xeec0b088ee849b))) (q (w 0xe0a142c92b085e 0x10fc35f8255028a 0x6f4240414583ae 0x524116838309ce) (w 0xcc656a82328573 0xb8435f859d09ce 0x5140a482b904aa 0xa2c1d7032e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,1324114368224616471),(9,95),(17,25390246351217788077613065),(18,9187347846252058771629),(22,516155),(24,2767272848425075695656),(34,15717511525130361974661126),(35,1666395641519857714),(37,14429921343),(38,111611974123661),(44,986402681496150155),(46,7674777876552794341512),(54,9150688575523980214422),(55,64987400652649226709352582),(57,82209907568657337390530567),(61,1117020814652858544),(77,65289853396423623583121544),(87,36271648864101102147436584),(104,9334890271995076182182),(113,1040449725315334286),(124,6936818042713054355603),(125,6899906541816393212043),(126,8117553796212875042955),(134,120410952851598),(150,222104838832168),(156,69521315270132641979064454),(158,9150666051479267491982),(162,76171477301752223667060830),(166,1089998115900416135),(179,7933045822529712865423),(180,1040455771153162409),(184,2140020494574620327942),(195,64987511364639415912808591),(201,1121530463808970936),(203,76171477184658633355427934),(214,76171477315289413982888120),(228,23021416409799717293015005629641342224357706104982),(231,1121528812259319953),(234,11585118260682304167978),(236,837770145803911306),(239,17531416866987304787705874),(248,56826413423925238221193367),(252,1089973376754573481),(255,118761685704775),(277,842273747645841542),(290,11806492703664504217625),(291,11806479223652350410805),(292,174244678769713650450185757999984393003025),(294,106115221528733),(301,12416393279),(309,1116998273120780440),(311,1116994424628682904),(316,101167351873674),(318,1414163272303001642),(319,1414163272303001626),(320,1414163272302936090),(321,1414162721943142426),(322,74962330121229603585056975),(323,41210936217154371184825059023128625246),(335,127007553347719),(342,106115557187752),(353,127005942538390),(355,72543556027690973073178768),(356,1630356947285434410),(358,8966135550450710519986),(360,14430101639),(371,1049440979571277993),(381,1121523315976560841),(387,69521204589668203077222534),(393,12618662937388286410774),(396,8597218685024632193230),(397,1121528813870252208),(408,968374537145335946),(411,199018182058061),(414,118210050842687),(416,569519219266552935536223912070),(418,69521167673663157167112326),(422,1099002567986659442),(425,9150634525731381903510),(442,76171477306276164461265068),(444,133056478109862),(446,116562259992721),(448,132505379938449),(449,127005942538416),(461,139101174431917),(470,921139219441970303187357696050),(480,8486340043503045820550),(481,1085464827445575824),(484,968388282986971275),(486,9187577559522083479729),(487,16643465271),(502,1824024375511933004),(503,12322888962033217830991),(506,977399328853729337),(508,119311441690777),(511,136903761952921),(513,9150553451042148909206),(518,104575551798932480008347677),(521,18136064262251954405949466),(523,544751652661578232786224021644),(524,130304208887976),(528,74962293182684566620954807),(529,121510733349021),(530,136901546647657),(534,995415378108162204),(535,1040455773166624934),(536,34760011924705551143452694),(537,1558296054712623130),(538,12322888959833724805134),(554,127558851551271),(560,36573880323514957748928556),(561,544987236320862256),(562,8966203087949963509898),(563,132502560841870),(564,33853797224871843798024232),(565,113259362263121),(566,891425031574052344718489354278),(577,12765570287405265182746),(578,63145347830456799898220095703066435610),(589,65894057745526246259482638),(590,75264524642109967228846280),(597,131957301805227),(602,98416425255046),(625,134704335896755),(628,1103483076057931942),(632,8117553800061904306330),(636,8458081755156015649684280656486482),(642,132504104665149),(648,623997043402050974995499638963),(649,1135043461982617785),(652,623996742129853767720395849788),(676,842273747109200022),(686,139104932995265),(688,75264635363109004216041640),(690,869298644482097320),(691,28992077886),(698,213856219643910),(699,8486466158039661658246),(700,222652312666118),(701,213308745809960),(702,224853617901608),(703,4612194975768184848432),(704,3449143),(705,1400676665629884486),(706,12654745688531666354198),(707,3547451),(708,968382784086392978),(709,3514641),(710,111829918476942290041921591),(712,3514649),(713,34760602274561305340469327),(715,220455571390504),(716,162181455118376),(718,11812520075),(719,3252597),(720,218258695880776),(721,6973707026161065902218),(722,233653469462570),(723,8855432564711244300430),(725,3383643),(728,3547447),(729,3383611),(730,3416379),(732,1878064824006098994),(734,14020088512500852293692),(735,136355079839911),(737,11437499272096421175334),(738,1085473625619234989),(739,3547457),(740,15906513073),(741,213310893555784),(742,11806479192865622130736),(743,1121530461929537689),(744,224306009833544),(745,7896143326083057901707),(748,309519165333412422422504808462),(751,3481935),(752,3514703),(753,8486443636193032790150),(755,3383639),(757,3449175),(759,3514711),(761,2842939),(762,3416411),(763,3039579),(765,3514715),(766,2842959),(767,96718788228421268221132829),(769,1661884893925785638),(771,2941263),(772,11585073225236054728730),(775,15637749902),(777,2974017),(778,3416427),(780,3615976219646072840234),(783,200662080110598),(786,190773858123838),(788,1085473625686335657),(789,968375087236792473),(790,3481969),(791,1040430481446068370),(792,8486470663288824971407),(793,13651153631026661179442),(794,316949223900415307494430392345),(795,4280162598437968822346),(799,4722780864068645937214),(803,1085489020191482032),(807,3449191),(809,1121523862846480534),(810,76473708761179823231574216),(811,4612194976867696492592),(813,37783396492988639789695036),(814,38690238436166246469435454),(817,4722789856972907184176),(819,113809789468811),(820,230906032537662),(821,233105055793214),(822,316947410474810426097557692478),(823,316949224343168704206558650393),(826,9187577558970179969174),(830,1139547061341700269),(831,227808473316528056540720521230),(833,76171255850760693729411226),(834,1116992773347090489),(835,1171472),(836,1116998270905163831),(841,1116976274834137143),(848,8486484144393913065499),(849,9298239962829606625341),(851,1134992872366907451),(863,9150666051479267631272),(891,8523238036351483216022),(892,100617394946215),(895,8929075413172348158121),(915,14832836817),(916,113813011112078),(918,136354877808745),(920,118207567044679),(921,3449209),(922,316949224343213728106862280752),(923,1117012018828288152),(924,869297544769233046),(925,227057741840446),(926,102265722617994),(927,37783396492988639521259576),(928,106115422945453),(929,3099395317540793450536),(930,3481959),(931,38689869442727530151264294),(933,100615380738099),(934,9150666051479267770566),(935,972895730972352647),(936,119311240405195),(937,977397681265098894),(938,113813010907271),(939,4612194982366194303038),(940,954876934080757899),(941,235304079048766),(942,38689094494807957900247062),(943,102266795728959),(944,127008760782983),(945,118209782169742),(946,11437526296992653131814),(947,8486484108109022879815),(948,981899081869263046),(949,132506722082992),(950,118211527385238),(951,8892366588004559020166),(952,2629947),(953,1121528814205984944),(954,981902930159935638),(955,127558852821175),(956,1121523864993988761),(957,100065155334198),(958,1135041812513841332),(959,76171477306276163790143656),(960,1441220604597854256),(961,16913006721),(962,563001634830377008),(963,1040449725382910154),(964,80273946493006),(966,1171534),(967,14698111110),(968,12282159242),(969,963870386017198219),(970,100615649869962),(971,1135039612819472588),(972,26599578134329822517215302),(973,96768634241163),(974,127005875388566),(975,3416445),(976,1121530462063755417),(977,102815814008966),(978,136352328237113),(979,13892796566),(981,13892976810),(982,12953485489),(983,12550627462),(984,10335993995),(985,12550586507),(986,12886392895),(987,132504104698040),(988,101167352135815),(989,1253392),(990,1121528813870399654),(991,3383631),(992,27506309415048039130251290),(993,1139547611231748312),(994,16913465473),(995,16644964481),(996,16644571265),(997,2941271),(998,257522661258232982507863982102),(999,106115221553213),(1000,127558852591799),(1001,127005875323022),(1002,316950432973840415854866948125),(1003,8929260079443331440723),(1004,4612109392530649776157),(1005,8486340029205837258813),(1006,102815478431883),(1007,8929206021953145167936),(1008,864793938631483456),(1009,13208413754460270542886),(1010,113812004274315),(1011,9150670557827942449320),(1012,869298644482187431),(1013,106115154387086),(1014,102816686727315),(1015,132505715417264),(1016,8855414550312466382990),(1017,138553096110173),(1018,131955691233424),(1020,105565600006207),(1021,121510666264714),(1022,3449203),(1023,119860660584603),(1024,981898531508961418),(1025,279807093233288777538457649169),(1026,1135039612819210412),(1027,8892366589103936454790),(1028,9150454357005060964520),(1029,118207634555014),(1030,14429642890),(1031,15200693613227263098936),(1032,70428415458710186940809350),(1033,1918659564040838266886),(1034,3416435),(1035,623994624701744423106663227548),(1036,76171218835662161023672476),(1038,132505379938511),(1039,1035947225669755014),(1040,10335928343),(1041,981851245260513335),(1042,102815478538382),(1043,896319140586963079),(1044,1117027414004408500),(1045,1121528814205788361),(1046,3481963),(1047,12684992654),(1048,11409891470),(1049,102265722724494),(1050,2250764014361141116938),(1051,9150404784419448447030),(1052,119861331779735),(1053,4612109392530448465962),(1054,1504252308690165830),(1055,9298248997517256466510),(1056,11437733460926311882774),(1057,1711436585461579836),(1058,130305953980587),(1059,96767426314379),(1060,13577312602188029632529),(1061,8486470663288824971398),(1062,1657393389933035568),(1063,1040449725315760270),(1064,7084252354570109820987),(1065,309521584070549423609587621913),(1066,121510599155912),(1067,995413729243439254),(1069,13960339658),(1070,109412398888126753603739722),(1071,1085485721589465289),(1072,12550799499),(1073,8855301946026721869968),(1075,96768433021074),(1076,13893189830),(1077,9298280542513307254996),(1078,981898531710288010),(1079,136904768684149),(1080,9335174029561080512725),(1081,37783101236981124045185041),(1082,75264487681049130479779979),(1083,233653469265962),(1084,9799065738),(1085,119310837670039),(1086,136905573990569),(1087,101167352160403),(1088,981886983818403975),(1089,138554371711148),(1090,916185041101049062167285293083),(1091,1139543212446687408),(1092,1630371792168960074),(1093,941365585442832528),(1094,8892375597952793968813),(1095,103916399624358),(1096,114363102093451),(1097,287236849347507371761057022026),(1098,1085494518957400233),(1099,228707009282110),(1100,9187577559523492823249),(1101,4722789854223926706202),(1102,4722789853673566847002),(1103,8486475169637500305608),(1104,8486466158589753508040),(1105,109413756493959),(1106,1121523865061089449),(1107,950360688727310483),(1108,13429788193594314154028),(1109,8560329705974331457736),(1110,127008761307271),(1111,1121530463808970968),(1112,1080992019110232231),(1113,623997044361407791257462669479),(1114,14020628999432590827580),(1115,1049444828667314345),(1116,25390246441298028774383656),(1117,1040450275608510671),(1118,1121528814205984976),(1120,827009236169686802115452338255),(1121,1121530462130938039),(1122,133603012305043),(1123,8523413693231168536710),(1124,229255422951498),(1125,69521278372141444151459974),(1126,100949106390483070995275783),(1127,136902151209129),(1129,1035927977571672118),(1130,257522661627190393526674931791),(1131,1794111),(1132,100617260548231),(1133,105565666361408),(1134,69521278372141998269890760),(1135,1135044011469701289),(1136,9150670557824788332711),(1138,128457260727661745998151750),(1139,118761684885575),(1140,118761685926041),(1141,139103053611165),(1142,8929206035155875692742),(1144,1085494518957547718),(1145,1121523315976626377),(1146,132506990485703),(1147,132506990485680),(1149,102814404690054),(1150,127008761258150),(1151,101167351947411),(1152,103367400792108542938767439),(1153,1089990971021205705),(1154,1135039612752437449),(1155,1121502422705299632),(1156,8929061901822569136274),(1157,136905572950073),(1158,136905574121529),(1159,1121528814004502732),(1160,136903762043084),(1161,130306356682952),(1162,8560329705974532849870),(1163,9298280542513307295960),(1164,96718788498638895332155448),(1165,1139547610493149365),(1166,1135044011537080521),(1167,38689906390261073732845630),(1168,842273746773524627),(1169,1121529912375042229),(1170,1914087023150121030),(1171,8892380109250009637006),(1172,6899906541816393212058),(1173,1044962122311327951),(1174,1121515068766748853),(1175,134704336044232),(1176,921139219441970303187357958226),(1177,1121523865060548665),(1178,9187568539678377894089),(1179,936862535503929483),(1180,1842034374364004401),(1181,297140974715045566830726447156),(1182,1094493471136735379),(1183,102814606057614),(1184,9187564043225576104141),(1185,1121528812326559913),(1186,1196175),(1187,101167352135833),(1188,133606837706953),(1189,38690090808160015501213752),(1190,1630356946144419851),(1191,824250001677009043),(1192,1040450275608486035),(1193,8929264565456276480169),(1194,12618090910408166268950),(1195,12618090910408166268998),(1196,6936818044362321772691),(1197,27808651550416138681237526),(1198,232760536037143348928926007322),(1199,1523775),(1200,1139547609419415733),(1201,4722789854223926640666),(1202,1121528813870399686),(1203,1121523865061171369),(1204,205060126621702),(1205,76171514217785310546690228),(1206,1121523863249158325),(1207,8929061902373466046630),(1208,8929309626192165789865),(1209,8043708243427744768027),(1210,114852675792881974466011165),(1211,11811512335),(1212,968387729405624455),(1213,132502762373262),(1214,132502762340498),(1215,113813011087499),(1216,1035927981263011974),(1217,102266393952422),(1218,139099765039242),(1219,132502292406414),(1220,127558852821161),(1221,113811803005066),(1222,13960339654),(1223,11409866887),(1224,12483764393),(1225,1049465169229701254),(1226,981890284097585215),(1227,1085497266528559277),(1228,6899911046515666509959),(1229,101167351849095),(1230,11409670183),(1231,102814740267142),(1232,1634898480936575074),(1233,13651113095330338922551),(1234,139104396050625),(1236,1117025214578606253),(1237,8597218681173321253006),(1238,1630441611157323850),(1239,69521130766643865874161798),(1240,136903225057464),(1242,127008760971335),(1243,6936818046012461760659),(1244,65894427117316265315844242),(1245,9298280542513239957673),(1246,10402971706),(1247,73450730012249808406995078),(1248,10335993991),(1249,14429667463),(1250,1135012671428460607),(1251,127008761053319),(1252,127558852501670),(1253,11812397191),(1254,623997044361407791257462661287),(1255,1080992019110371495),(1256,9187577558973266985127),(1257,117112015798416),(1258,828762948696940715),(1259,9335174027362191507637),(1261,4908912642396202648349303235002568),(1262,131957033476281),(1263,136904701657257),(1264,9335151509361906786461),(1265,1121502422369714342),(1266,8929061901821495361671),(1267,1117024664621293736),(1268,1121523865061171383),(1269,117657945710681),(1270,136349643120727),(1271,34760454700609265621196879),(1272,1044952773643403353),(1273,136353804386393),(1275,119860660584586),(1276,9187564045974489211056),(1277,10334953487),(1278,134702859387048),(1279,128105185640590),(1280,136901614297260),(1281,1612351895497400358),(1282,74960522106096258035064984),(1283,128106460790951),(1284,9187577558970179969191),(1285,130304611582118),(1286,1139516820946329776),(1287,1139516820879220912),(1288,9334921796642242134184),(1289,130304611541130),(1290,130305752514731),(1291,869298094457921712),(1292,101167352119462),(1293,7121289989798959087784),(1294,69520097636388498247581863),(1295,990912328102002771),(1296,968375087236792467),(1297,11811479567),(1298,127005942538418),(1299,9298280542513306992820),(1300,8486322025807209447558),(1302,133602945056915),(1303,1121530463204679852),(1304,127008022921399),(1305,11437499272096421175318),(1306,136902151184556),(1307,828762948898177171),(1308,139101174472872),(1309,1035947768780972122),(1310,14631419979),(1311,1139543212782157992),(1312,1909594969065898043),(1313,1135043461982658745),(1314,837766299258249351),(1315,8486322025806873845894),(1316,8486322025806873903238),(1317,11811512359),(1318,134703060787329),(1319,102816686727344),(1320,16174629009),(1321,37783101250499619911499793),(1322,15975425339125202829350),(1323,297140974715081595626671513649),(1324,6863017558368784269427),(1325,113811266027659),(1326,8523413693231168536719),(1327,932347388588277895),(1328,76171514199765414411894955),(1329,4612194979067659247658),(1330,132503232192680),(1331,16174710961),(1333,15975398314228970872870),(1334,13892763675),(1335,13892198475),(1336,8486484172436829192334),(1337,27717009470),(1338,27717009467),(1339,576496490592534576),(1340,576496490592567352),(1341,68723839295544),(1342,93698245039722869333360695),(1343,1121529912375124149),(1344,132504104640691),(1346,1049465169229701263),(1347,914332990414569614),(1348,1139543212782420168),(1349,9335174032310597722319),(1350,9187564032779745624237),(1351,1666395090958565426),(1352,837770147817423017),(1353,1139544861981777981),(1354,2072803),(1355,626472924366146514227314466984),(1356,1010270902270517682980094640178),(1357,103916131229862),(1358,113811937083530),(1360,1040450275608486038),(1361,1121528812326486185),(1362,66497856824778177679360139),(1363,7600761188634916823101),(1364,1121528813870096557),(1365,113810863341703),(1366,16107184253),(1367,1121528813870317752),(1368,5030636815113043852398060555919510),(1369,1094492919233421465),(1370,38689869402176441069002778),(1371,927827291252809756),(1372,851283145454321821),(1373,62266653421680964301078556),(1374,9150512902143969075257),(1375,111829881506892948957519927),(1376,1135039612819316912),(1377,1824007880823758854),(1378,1121529913448792245),(1379,98967926169768),(1380,1139543209829400749),(1381,1139547609419407541),(1382,8929075414271926919334),(1384,1103500120501665942),(1385,316949224232528776009641082936),(1387,8523373161384681005198),(1388,9298244507665215881385),(1389,1135039612752240809),(1390,5111783787408652625982233968566452),(1391,1139543210835968173),(1392,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75e12a81bd0705 0xae60988255102d 0x293c12a82ad0841 0x284a1b9c145038a) (w 0x1e9c03581a1007a 0x13343b5876d070a 0x71406581251562 0x5140e282b90fce)) (q (w 0x59a15cc373032e 0x1db41778385072a 0x6841138ab1099a 0x9340c484a51416) (w 0x7142a083751352 0x93612a81f882cf 0xdcc15c812902cd 0x13aa0b3c145032e))) (q (q (w 0x1db4177839715a2 0x89c1118353099a 0x9544d484a51416 0x14f40d6843d06ea) (w 0x5140e2819702ce 0x119406581c882cf 0x93c12b813502e6 0x67c2ce81d70706)) (q (w 0x5140e281670292 0x59e29c8145832e 0x18a40e2867d1435 0x1c243968a02832f) (w 0x9220d6c70b0e1a 0xadc50b872d034e 0x1c34387868f0cf2 0x27cc4af81350e16)))) (q (q (q (w 0x5141cd81250246 0x9f20e4c167049a 0x722111c29502d6 0x59c14381450a6a) (w 0x9260de8a908393 0xe6a143c16712bd 0x1c2409a8ad3046a 0x8c409b81ac8573)) (q (w 0x19a432781c90196 0xa1c38782b9049e 0x1c2c0a28167049a 0x11120d6c1450a6a) (w 0x10e4334864f03fe 0x1c24396870d005a 0x7240d683eb0d86 0x1c2c0a2853502ce))) (q (q (w 0x65c12a86fe82cf 0x19f45078535026a 0x59e0a28167038a 0x14e421f824d0d7d) (w 0x65e0a281670a6a 0x8cc04a89d30805 0x1d41af8305018a 0x2b7c00c800904ae)) (q (w 0x115c2ce81a312de 0x7140a48a0f026a 0x26944b8843f08e2 0x59c0cb85350a72) (w 0x7a45104145828a 0x65e02081a082cf 0x28820d6c13f0b39 0x25448441c983da))))) (q (q (q (q (w 0x16c09541ff8466 0x1b4c24186ce84af 0xae602f8762850f 0xd4e27585351485) (w 0xc1a1b9c2f50dd5 0xc1e1d282eb076a 0x24da027c377009d 0xe3c54743a58082)) (q (w 0xf5c1b987148777 0xc1c425437392aa 0x100e05387b0860f 0x6b2210c65505dd) (w 0xddc21041ad8382 0x80c2af442185da 0x67a0f9c1f3040a 0x229a224c1c1027e))) (q (q (w 0x20741b04095812a 0xfc01b857686c3 0xd4e1a98a20806f 0x1b3c22fc4390591) (w 0x1661bf805888cb 0xf9213fc74b04fd 0x1dc4140448187d6 0x125e0a38a5e8907)) (q (w 0x199a252c43f08ad 0xec1b244e7820a 0x1eb43cd813489e7 0xb360f282cc89eb) (w 0x14a227bc0a30221 0x31409c45958aa6 0xd2c2ab87968b37 0x17564a880088697)))) (q (q (q (w 0x6920b4c16912a5 0x25cc140462980be 0x193604687a68c97 0x8a328c2a51085) (w 0x8e06a80d70132 0x1ab433888490d69 0x35e0ae88de8133 0x260232ac1370b85)) (q (w 0x19c08c466582ee 0x1a0634486aa8ce3 0x15a62b4856b0e39 0x1892364c02d1231) (w 0x1bfe21986258026 0x4c07582a112b9 0x9dc4214715864a 0x17ec32c848d0866))) (q (q (w 0x29043ad873b105a 0x4c249856b005a 0x4c3c24277864a 0x191e1a386468e3f) (w 0x18aa390c47b1149 0x124c385462b84be 0x1cae14d880e8e47 0xb62216c2e90859)) (q (w 0x2a9c377472f8d0a 0x1d260978ad88e77 0x9b23a5c7230e21 0x2ab43884127824e) (w 0x95e12b81188ee3 0x1bb23c2c839045d 0x4c1e8478b907e 0x103e009840e87a3)))))) (q (q (q (q (q (w 0xf5a205c0130815 0x4c1ec43d78026 0xf5600983d487b3 0xf4a208c0130821) (w 0x4c1aa43d38026 0xd5e009835686ab 0xd621a8c01306a1 0x4c3ec43598026)) (q (w 0x1cfe009873e8f37 0x19a23aec0130eb9 0x4c44b46698026 0x1d6e009875a8f53) (w 0x224a335c0130cd5 0x4c33747d98026 0x1fde009889c8cdf 0x23323eac0130fa9))) (q (q (w 0x4c460480f8026 0x206e009883a902f 0x1d5a206c0130819 0x4c3a347578026) (w 0x20e6009891e8e8f 0x226a32dc0130cb5 0x4c4ae483b8026 0x118e009846290b3)) (q (w 0x2902432c01314a5 0x4c53148938026 0x12160098484912f 0x198a32bc0130cad) (w 0x4c4b146638026 0x22760098ab49137 0x1972452c01315a5 0x4c28c465d8026)))) (q (q (q (w 0x229e009894a8a33 0x51227cc01309f1 0x4c14341458026 0x4e0098372850f) (w 0x64c23784a312d5 0x11ec4b343738ee6 0x2306131892c917f 0xf52466c5ef07ad)) (q (w 0x4d22c2c5630b0a 0x1e1427548d183ca 0x228400187fa8f0b 0x3ac42c43418682) (w 0x68400b814e8ff7 0xa042f9840c90b3 0x67c54281a08be7 0x230646084f491c7))) (q (q (w 0x2722477c20b04d1 0x14b206bc46f01ae 0x288247cc25309d2 0x11e449741e383c6) (w 0x74248cc5310a5a 0x7a407c407780ee 0x247e0b181f881f3 0x13a612984e90325)) (q (w 0x22ba496c4a3132d 0x63c18d492f8a0e 0x27a40a2418f917a 0x252e02f897a926f) (w 0x211a4a8c79f0f51 0xef42954847800e 0x114c17d815f05de 0x18c00442fb88ee))))) (q (q (q (q (w 0xd524aecaab12a7 0x17dc20845fd8bfa 0x13c02145f789ba 0xacc07c404f86c6) (w 0x179e2f383d681f3 0x137426b81fb03bd 0x97411741df805a 0x258e0a4845683f7)) (q (w 0x4624b3c14b11f5 0xc0c4fb496b904a 0x25ce00f880092e3 0x29404b4997904a) (w 0x26a603c8386934f 0x23524d9c38f0821 0x187c24f49c98872 0x20417b81708c3f))) (q (q (w 0x1114442802f02fe 0x1044164848909ba 0x17d430a88150c9e 0xc9421c85db0bba) (w 0x11ec5268a648103 0x4d20bfc5310a5a 0x176e2518529149a 0x17763c1882b08f2)) (q (w 0x20ae0a783c91539 0x1d3c09a853904a6 0x58c2ee82ef1282 0x1f240bf881d0f06) (w 0x11e4544417f8376 0x20740bf84cd0996 0x1b520bfc7830f92 0x5fc2b9c70b0ae6)))) (q (q (q (w 0x156e2ad878282ff 0xf1406c8085013d 0xd7c0d0409f87ca 0x9a405e8a2881b3) (w 0x89c0cf40bd826a 0xe6406c83e7017a 0x62c0c2855b013e 0x4d425189e1125a)) (q (w 0x14b443e82eb040e 0x15cc3e4892f0a0e 0x292204fc78302fe 0x12fc09a874f04a6) (w 0xedc2af84a30982 0x14b443e85290732 0x15cc3e4892f0a0e 0x160c51940bd8f06))) (q (q (w 0x1c2438686b10872 0x9a629c86c281b3 0x14a422c878301b2 0x32c053852d046a) (w 0x2f41f283e305e2 0x141c4978535013e 0x1e0c0bf85730f92 0x24b40f18134813f)) (q (w 0x7cc2b987830abe 0x11ec117812b0852 0x207426385210a4e 0x32c1fd83f31222) (w 0x3662b987830a6a 0x1ac1e083df0231 0x250406c82d1131a 0x1e0c488881d0942))))))) (q (q (q (q (q (q (w 0x27e04f857307e6 0x27c06cc5390f05 0x141c294409f8f92 0x26120bfc4c5103a) (w 0x60c3c181f3874a 0x15cc0bf87828307 0x17ca0bfc7c90306 0x1a7c1c7829b01d6)) (q (w 0x14d436186d50e1a 0x10743c1816b01b2 0xc03189ae8307 0x23ac0c142d182f2) (w 0x1bf404f86f306f6 0x157a0c1c5730f06 0x201a1e0c4a3030a 0xb443f283330eaa))) (q (q (w 0x141c49781830782 0x1e0c2b98377103a 0x60e0bf87c9013e 0x128423c83331141) (w 0xc6c26584cd074a 0x1e0c0bf81830ae6 0xf343d587c9013e 0x1e0c1bb82ef0a0e)) (q (w 0x67a0bfc7c906f6 0x11e446e418390b2 0x132c18d84cd0942 0x24b41038134879b) (w 0xd042af455b8f06 0x11e423784c10a46 0x176c2634341879a 0x1e0c04f855b0682)))) (q (q (q (w 0x160e3e4817f1286 0x14cc28481c10269 0x14ce3c184a30982 0x11ec296850914c9) (w 0xf342c18533098e 0x1f2404f878302fe 0x5fe3c185370ae6 0xc5c175806b0ea5)) (q (w 0x250c2ad431782fe 0x14dc3c145338f92 0x14d40cc83788b07 0x22841b183cd08de) (w 0x27c18b87c90b06 0x2a5422843798f06 0x14d43c145db88de 0x1b0c2e186b08be7))) (q (q (w 0x8d43c1853904a6 0x128c554855e8eab 0x17c42d88755026a 0xbec2298957026e) (w 0xbc42f9843f0e1a 0xfac23781930bb6 0x160c37e809f0de6 0xef43c183770e4e)) (q (w 0x1eaa17dc17f103a 0x128c1e0855f0316 0x176e0bf83bd0f06 0x1eaa007c00f12d1) (w 0x14ac26280d905a2 0x4d40b188868eab 0x53a403c783040e 0x68409a801704a6))))) (q (q (q (q (w 0x14e416889911416 0x149c403855f0986 0xef439385db0eaa 0x5fc1bc82fb103a) (w 0x15cc3e48783013e 0x1f0400e8a6c802f 0xfac4c682f1103e 0xde629a870d071e)) (q (w 0x27c36883230f06 0x5fc00b85830da6 0x1f0648d81348987 0x20c44d5894b1302) (w 0xd7419980030082 0x1e0c2b984c306ee 0xd763e480170b06 0x255c49880ab001d))) (q (q (w 0xe3c2f587fd12aa 0x1d542938806801f 0x185c24484910abe 0x1c342ed8439001e) (w 0xccc347802b0a6a 0xddc1d483bd07fa 0xfac3c185430ea2 0x15cc3e485710646)) (q (w 0x160c37e809f0de6 0x5fc00b88550e12 0x1bf41bc835d062e 0x5fc04f87830de6) (w 0x3e00b83230b06 0xefc0c98533082d 0xbbc1ff803f077a 0x2154250804d0666)))) (q (q (q (w 0x15cc17d88bd031e 0xc5c0bf87830f92 0x3e00780170b06 0x5e007837f0ae5) (w 0x155c01fc1c70995 0x15cc00b8783001e 0x14b4299855e809b 0x132c0e58135149a)) (q (w 0x1343e481cf0f06 0x27e2b9800f002e 0xd0410480bd0789 0x4d417785290a5a) (w 0x128c25085590aa2 0x1f240e785dd013e 0x1e0c29b800f009a 0xf32026c573002e))) (q (q (w 0x5c2508911038e 0x1f243c18537009a 0x3c01f8573001e 0x1b94007c573002e) (w 0x124447285ec802f 0x10e417a85931202 0x16841b78678807f 0x9ec21984110756)) (q (w 0x167c09a81f7075a 0x127c31081c70376 0x205441e82c902da 0x18142f085fb0c2a) (w 0x1e0c2a184450c16 0x15cc25787c90a2a 0x13621c8017064a 0x27e1c881dd0bed)))))) (q (q (q (q (q (w 0x2ae0b7816d0c3d 0x2f61408a930865 0x187430d85870bf6 0x150c04f80ab0592) (w 0xecc26b417f864a 0xe3430b86190ffa 0x15d405585cb0592 0xbdc0bf80ef01da)) (q (w 0x1e0c2a1804d05e6 0x10e400b8573095e 0x24c41d986368157 0x122430b87fd0812) (w 0x3bc0b780bc82ff 0x27e076809e817b 0xe34208817f0815 0x27c00086450ba2))) (q (q (w 0x111400882f3017a 0x161c32785fb088e 0x122430e86170c36 0x1164290847b0156) (w 0xcd425084cb098e 0x10e401f86f31222 0x15cc1f587830a86 0x5c19287c90a2a)) (q (w 0x4629a870c8003 0x14dc3c186fd0002 0x1e0c13487090f06 0x244454a89148003) (w 0x423788bd0942 0x15cc3e4800f0f06 0x157c290876a8003 0xbd44b28708807f)))) (q (q (q (w 0x1c341c7879905e2 0x1bcc1b483eb0a6a 0x1bf419287c907e6 0x1e0c00083810a6e) (w 0x10fa04fc0170ae6 0x299204fc09f0be6 0x11bc3b989df13ae 0x2ae2b987c90f06)) (q (w 0x6ec0e089d70269 0x15cc3e48783098a 0xd543038446817b 0x3b60cf8051026e) (w 0x682077c3c1105e 0x26842ce40ed81da 0x3b40b581790592 0x10e437e832501de))) (q (q (w 0x116429080d90a6e 0x1c2405e803f0992 0xd24386843f0156 0xc7404f83850a6a) (w 0x5c00083690e4e 0x3c3c187c90ae6 0x111c51183548003 0x185c30d864f0bc2)) (q (w 0xfe19284390592 0x10e401f816b01d9 0x1a14340403f864a 0x3661788358813f) (w 0x29c22387cb0025 0x80c54d822f026e 0x3b60ed85848027 0x14a20bfc1db0825))))) (q (q (q (q (w 0x72e45781c78632 0x154c47a80ab113d 0x3c3c181cb0aa2 0x10fc3e4800107c6) (w 0x13441c485730de6 0x154c3c140ab871e 0x73e000800f0396 0x2ac0eec0110f05)) (q (w 0x9a629b86fc8157 0x1322055c7830156 0x9ee26380bd817a 0x1e0c3e480010b29) (w 0xe7a13dc57304f6 0x131401f42f393b6 0x24642af855b06d2 0x3c17982ed0a0e))) (q (q (w 0x11642c186fd0002 0x11bc384847b08f2 0x14d4386857304f6 0xbca01fc7830f92) (w 0x11bc01f83b70a6a 0x3c3c1827b08f2 0x160c3e485730002 0x104417b8ac2807f)) (q (w 0x193c2fd8643088a 0x18dc30b861b09fa 0x17cc38684390912 0xea40fb85390d86) (w 0x11bc17781350e12 0x150c22c847908f6 0x1f2428a85730f06 0x21bc31b427b864a)))) (q (q (q (w 0x1f0c38683250872 0xbde3c187c90002 0x114417782fd073d 0x10fc17b8709125e) (w 0x128c250827b0f86 0x43c1803f0922 0x1bf43e480ab0ae6 0x1544457403f8b06)) (q (w 0x14c40b18a6484f7 0x1dcc457850908de 0x1e0c3e4827b84f6 0x181217dc5730002) (w 0xcec222804d1192 0x1bcc1f782f511aa 0x1b0c22c83190102 0x1e0c29c84c70996))) (q (q (w 0xc940558001001e 0xbec38484390dfa 0x15cc2c1803f03ba 0x2041f786f2809b) (w 0x400784590632 0xda42b980bd0e12 0xbec37e80ab009a 0x1362c1803f03ba)) (q (w 0x1e0c29c89910a61 0x13423d87c90002 0x14a2026c5730f92 0x1bcc27689c908b2) (w 0x13420e81cf0fb2 0x2ac00083250872 0x77417d87090dfa 0x15cc2c187c9007e)))))))) (q (q (q (q (q (q (q (w 0xbd40e586f2809b 0x13b430b864f088a 0xbdc31b848908b2 0x13424883250872) (w 0xfc0ee82fb0e12 0x3c3e485830dfa 0x5c05585730002 0x3e0dd87728003)) (q (w 0x5e26385510a51 0xfe00b847b147d 0x6ec00b847b0269 0x132a01fc03f0996) (w 0x1d3c415404d8376 0x14dc129847b0682 0xfc284852d040e 0xf6200bc539002e))) (q (q (w 0x9ec00b403f871e 0x1b0c2ff869e802f 0x2002040c0010daa 0x68c4c98a070006) (w 0x1ac5458529098a 0x278409540ab8a6e 0x1c841bd837f026a 0x14b412f82531132)) (q (w 0x9ec00b8a8b0156 0x1b8406583e4802f 0x1caa055c389071e 0x14e435e802d14ea) (w 0x11e411a89e10d36 0x4d425185290a5a 0x20e205ec7211596 0x1b8c01684390156)))) (q (q (q (w 0x1bac29c85370d7a 0x405e84ed09fe 0x9ec00b86e70d9e 0xe240e586e08157) (w 0x136426e8abf09da 0x76c21c86690ffa 0x14d435e86e30dd6 0xb2c37385390a6e)) (q (w 0x5c05586ad0d9e 0x1142055c00104f6 0x189a05ec8ab062a 0x1b3a0e5c4bd14e6) (w 0x17bc1ec41cf957a 0x9ee4a8854a83bb 0x1ea217bc32506a9 0x21dc33542fb8b72))) (q (q (w 0xc56034899685fb 0x2b1218bc20712d9 0x23bc298431984c6 0x20b433543418a52) (w 0x124c2b5827a86bb 0xdbe0a58aaa84f7 0x68a1bcc15908d1 0xdee03589f70b7e)) (q (w 0x1d6a10ac21508d9 0x237c0c1437f8bc2 0x69c22c87348703 0xbf21c6c4cb098e) (w 0x9843db42fd864a 0xe461598ab884c3 0xa1a04cc0990d55 0xc9420842878fbe))))) (q (q (q (q (w 0xea635786ad071e 0xfba1d5c9510a9d 0xdac2e843b786fe 0x23343ad436b86da) (w 0xeaa1e0c2f506db 0xaa42bd43ab853a 0xd7424742a7854e 0x1b2c11f86ba86bb)) (q (w 0x213c2628196878b 0x17c06583c91256 0x4bc25187e6832f 0x8d417187a4879b) (w 0x20414d848287fb 0x104e0ed87f68813 0x1ac448803d1355 0x20440bb82d0882f))) (q (q (w 0x262c00184170ec6 0x4cc098806b04a6 0xf43c987a6882f 0x11b6190847c88d3) (w 0x120e56e852b0262 0xeac2a583b309f5 0x127e5398659053a 0x144225ec23d043d)) (q (w 0x289c23e82eb0642 0x67a261c1e103d6 0x11260f0844914ca 0x1c2227dc28d0349) (w 0xbd401f44fd8872 0x8ae063822a807f 0x1c0a224c1770891 0x8a42244047808e)))) (q (q (q (w 0x1843ee44498456 0x8a40bb862889ff 0xe3c02345118456 0x594261404789b6) (w 0x289c02f87d3033a 0x8a411281e103d6 0x89611581770892 0x289a115c46b0e15)) (q (w 0x2732224c25d08f6 0x97422482310dee 0x14440f081eb026a 0x7ae1b8835683c3) (w 0x112612985030325 0x79428187851245 0x1d8439e447b84a6 0x130e0a488c70006))) (q (q (w 0x740bb806f0f25 0xb441389bc80df 0xb8a299c86900d6 0xab40b9855b946a) (w 0x213438545738342 0x18b42b981a7038a 0xf6438785ed1376 0x1c34388838f10a6)) (q (w 0x232c379853d0a72 0x7403780090186 0x1a3c29987a7014e 0x235c37e895f0246) (w 0x21a442d82f106d2 0x1ac16586d50426 0x1bf4178843080df 0x1c3429f87f313ee)))))) (q (q (q (q (q (w 0x29c08f853d0a72 0x14fc37e4533800e 0x160e29f88008af7 0x30c19185330de5) (w 0xe1a299c2cb0daa 0xf2429e81c51206 0x33c430832f065a 0x742c143878012)) (q (w 0x49403583870006 0x1b5410985330246 0x272c00443878596 0xa240d045338fca) (w 0x3fc18a80088b0b 0xe1c08c87b3020e 0x47c440431580d6 0x1bc18a895e870f))) (q (q (w 0x14f429c883e80df 0x1be03786e4862b 0x1656149882f03a1 0x8ca2cfc06f0d61) (w 0x8a42ca45a18516 0x40c0bb84ff1062 0x1c03587b30a66 0x16560a388248a67)) (q (w 0x20c409580fb0269 0x21840bb85330376 0x1ac2cf87910172 0x207c1de875281f7) (w 0x3ec36143bd8a56 0xc01b40fb805a 0x96c14587b8806f 0x2409581471556)))) (q (q (q (w 0x257c3d980ff01ea 0x3ee2cf80fb0f4e 0x96e32982c3082d 0x1ac20b83bd126d) (w 0x51412c898b0006 0x13a439482c68517 0x52402083a511f2 0x32c05c828b0fa6)) (q (w 0x9644c584f504b6 0x158c07d87eb028a 0x68a07dc06b0b3e 0x1f4c0a483a500f2) (w 0x1c2c39687cc84b7 0x14c44f986f30e12 0x89c4c682f1103e 0x20445288079026e))) (q (q (w 0x15dc02087ab034a 0x32c05c879104b6 0x96e03580a7018e 0xef642380791121) (w 0x14ce01681471379 0xb422dcc94f0011 0x1e9c29981a50b42 0x14cc2dc830100d6)) (q (w 0x24400443018f4e 0x2634180829f0f3a 0x1e9c1de81b900f2 0x14cc0d1429f84b6) (w 0x3ec12d87a7053e 0x2207dc59f00d6 0xb435e80ff0b2a 0x96e08c80fb0b3e))))) (q (q (q (q (w 0x205416d81af03bd 0x111c30686050b8e 0xe3c37484c908b2 0x1b8c0bd819110e6) (w 0x1a6c36a81350dde 0x81c29c853f0872 0x1bac14a8391055a 0x6640cd853d0526)) (q (w 0x1bc2b18137027e 0x19dc2cf833d0dc2 0xb435e823500b6 0x1e74373823301f6) (w 0x1f407f81e90fda 0x1af412d80650012 0x1ecc2cf802d01f6 0x1be01680fb0d7a))) (q (q (w 0x17c01687dd0d79 0x1bc06380c10012 0x1bb203ec0fb0b3e 0x6be1f583f10a5a) (w 0x116427c83170f15 0x6bc4aa80130bd2 0x2aec1c7820f083e 0x20bc21c86e3026a)) (q (w 0x14e414986ef0a7e 0x1f409f8229044e 0x14f43e986eb0dce 0x1a2c02f810302ee) (w 0x31c06080b90012 0xcf4370806f014e 0xb42cf80fb0d7a 0xf7c40f40138ac6)))) (q (q (q (w 0xe6c27089cc80df 0xb0c09f8205026a 0x964118822f0cea 0x129423e407d828a) (w 0x6be548813481f7 0x6bc0efc1850f55 0xe0c29d843d08f6 0x96e0a2825905c6)) (q (w 0x28242aa820f15b9 0xe0c171825b159a 0xa2a12dc14504b2 0x9640a48add0196) (w 0xb1c1d2428b828a 0x1fc400e82ff0012 0x254a14fc0dd034a 0xc8400ac29f002a))) (q (q (w 0x23e4102852b0906 0xa2c4f1896f011a 0xa2e0e1814504b2 0xc8400ac01508f9) (w 0x25bc04688f91236 0xa7e0a2825913c6 0xa7c50485090f59 0x70c0a282590516)) (q (w 0x140c3d6428b837a 0xa2c46889e31412 0x1b9412d81bd036e 0x1f60a2825900fa) (w 0x96e1b3833f06c9 0x8441df80850141 0xa2e28482b712c2 0x954098813f01a1))))))) (q (q (q (q (q (q (w 0x3443b8807c81a3 0xb1e3e3807c853f 0x5216dc2590735 0x19d45048321146e) (w 0x964284891b12c2 0xc8443d80fa802b 0x258433a8a090a6a 0x3ee09a85091236)) (q (w 0x25ba180c2590736 0x14d412c8149002a 0x5454b8134802b 0xa7c092839b0602) (w 0x278a00ac2c704b2 0x79453f8319139e 0x1f400a8770853f 0x1f63e28144802b))) (q (q (w 0x115a163c117045d 0x52421f81a306be 0x1f1429a83cd15be 0x96412a8145026a) (w 0x2842127c1c5049e 0x105c18b42558736 0x71412783830f6e 0x77c09a430180fa)) (q (w 0x93c3db82550602 0x4bc0d741df838a 0x1b940e281df0262 0x77e29c8015802a) (w 0x285c0ca81130525 0x8b409f81350556 0x9643a0873903c2 0x5600a81df00fa)))) (q (q (q (w 0x278c0efc5110461 0x3141f441e184b2 0x1b4a062c2ff073a 0x1b5c36886db0776) (w 0x77e0ef822c849f 0x8b603280c70231 0x50e0a1825d03bd 0x2aa00bc911002d)) (q (w 0x142cd40ab8aba 0xc662b686c88603 0x4a19fc1751295 0x4bc12443cd8cfe) (w 0x105e20f87148493 0x17fa06bc53901ad 0x200c0094483805a 0x14ce2ec801289f3))) (q (q (w 0x232a1d5c02d0755 0x15ac32e459580d6 0xa2e131828a8b37 0xb5a1c6c5710719) (w 0x1ba16bc2cf0002 0x15bc452406f803a 0xdce09983728adf 0x2a5a1d5c56d0755)) (q (w 0x11bc402456d84a6 0x167e05b89c08ae3 0x168616c81a70f55 0x16e6394891306c5) (w 0x1b22dfc0eb0d3d 0x130c2af859d0f22 0xb7433e84a30292 0x7145078255035e))))) (q (q (q (q (w 0x14e43e3843f0492 0xd3c0a2807d0a6a 0x1d41c2406d802a 0x191c47b84cb0346) (w 0x541a781c511c2 0x1f42ab81450f8e 0x28f43fd406d80da 0x1d9c378407d8dfa)) (q (w 0x12e20a2c2f706ae 0x17f420742498922 0xb6e16d806c84ab 0x11aa16ec56d0269) (w 0x52416e44b9869e 0x32c118815d05b6 0x1be20aec06d04b2 0x5744838a0f0576))) (q (q (w 0x1b412c80cb0462 0x5762b587110de6 0x14d421f80c7118d 0x34416e81490586) (w 0x541a7871105b6 0x5741e3806d04b2 0x14e4388415d8ad6 0x5762b5815d05b7)) (q (w 0xd3c1cd80d101f5 0x3460368259002a 0x129207dc15d0e15 0x1594483415d90f6) (w 0x342012c06d004a 0x266c39e40d18a72 0x289416181e1096a 0xb7603682590292)))) (q (q (q (w 0x81447c846d0a55 0x34412c8add049a 0x1b40f089e305ba 0x1eb42d18906840b) (w 0xa7c0f082591336 0x2403682dd040a 0x9644f18231011a 0x138416341e180da)) (q (w 0x664483820f1166 0x9640f089d101a2 0x241a102c06d05ba 0xa7c09a81b7105e) (w 0xb740f0813f00da 0x21fc0044205840a 0x96406882051166 0x7840a3806d05ba))) (q (q (w 0x212c27189d083c3 0xd3c065822f0462 0xc0368259002a 0x9dc37e420583c2) (w 0x1fcc38587110d86 0x54068811f049b 0x230c45a841a84ef 0xf041ec83eb0712)) (q (w 0x1441918119014e 0x19642f5843506a2 0x19ac53986690bbe 0x1bcc150802d05ea) (w 0x1b0c384846b0d3e 0x3ec036870b0e22 0x41400a834f01a2 0x47c13b820503c2)))))) (q (q (q (q (q (w 0x8161bf8ae081f7 0x4fc14982df0049 0x3443d98177044a 0x40c036825903be) (w 0x9207dc0fb03c2 0x9640ef813f0386 0x13d2012c0fb00da 0x15c4e8813f041e)) (q (w 0x9640e1890703c2 0xb12112c0fb00da 0x89454d819d02ea 0x70c02b89070252) (w 0x3ec0f080d100da 0x57447c4025804a 0x75c0db87ad11a2 0xd3c4f182310706))) (q (q (w 0x940368259002a 0x1eda012c0250292 0x9640ef80250fd2 0x2aa42b8405780da) (w 0x2540f6868281a3 0x12b426540fb8012 0x32c20082ed13a6 0x83c11784791186)) (q (w 0x20bc09a8a81062e 0x4943db8015069e 0x71408f88190246 0x1b412c855d00ae) (w 0x191c07d4129804a 0x132c47b888b070a 0x8bc54081350322 0x266c08b811500be)))) (q (q (q (w 0x49408f88190252 0xd3c02b81c50f6e 0x942ae8259002a 0x11c3eb401580da) (w 0x1c1a012c2fb102a 0x1d2c17e4047864a 0x15e3b886fd0dca 0x1c72036c3c50d51)) (q (w 0x3ee35a86d9047e 0x1b32094c46b06a9 0x5763538697054a 0x6920ebc2f507a1) (w 0x3743d341e192ba 0x70c1318a0c844b 0x7060e08aa28387 0xbe440e84f310bd))) (q (q (w 0x23604681f484b3 0x13aa13bc34b098d 0x24f40f681c90a4a 0xe74062843d06a6) (w 0x19ba0e4c93d03da 0x189414341ed871e 0x8f436942878002 0xeec389429f8d1a)) (q (w 0xa9637a871b0e02 0x1752163c487157d 0x1d3c3c383650076 0xb7600289be8077) (w 0x54e0ad8153088d 0x56e3b983490635 0x29c217cc4390d89 0x31c338434b80d6))))) (q (q (q (q (w 0x13f44d64353820e 0x1e6c34e43558e16 0x1ea21e2c9b30e0e 0x13ec1194025804a) (w 0x1a40a38801003a 0x1cf41a9c3530006 0x10d603481470006 0x125a223c00513c9)) (q (w 0x18c332446d8006 0x264c2ce44978006 0x6140bc88050006 0x1edc0e288df0306) (w 0x131e09888628987 0x279a076c38f01d9 0x24ac1e4860f032e 0x96e12d82ee832f))) (q (q (w 0x1d84270c7b10011 0x1ac56b44eb822a 0x96e17f825a89e7 0x1400e85491211) (w 0x129621f84a5118e 0x6400e896b0299 0x5360a48963118e 0xd3c0a6804b1461)) (q (w 0x228c46344f58026 0x13ee009834f08ae 0x740bb880b118d 0x13d22a4c457034a) (w 0x1ed4361853d087e 0x20c409a44f5805a 0x1ec428882930566 0x3d402f81771252)))) (q (q (q (w 0x66c07c81348567 0x24844f981fb04a6 0x1c3424d81e90fda 0x19402880090de6) (w 0x101429e87910232 0x46c19e8013069e 0x1c244af82b301ea 0x1c220fdc4f50f6a)) (q (w 0x27ec4ad42b389ea 0xcf437943cd879a 0xf341c7870c8937 0x150c3f9853d064a) (w 0x126c17a840503f6 0x23620fdc0130566 0xa3c08187af0f22 0x7ee4af87b503f6))) (q (q (w 0xa3e06483870231 0x238a159c04b0f25 0x103a1c3c1851552 0x16ac0b8840b0106) (w 0x5f4313805500a6 0x15fc426853309f2 0xb43918679064a 0x8ac202811f0fe6)) (q (w 0x4c1a78125095e 0x69c02ac1fb0a86 0xbdc4bb848c82e3 0x12bc11585df105a) (w 0xc940b8834f024a 0x5f60fd80130926 0x15d4056802101a5 0x20c074810b054e))))))))) (q (q (q (q (q (q (q (q (w 0x197c219840b0a9e 0x6cc0be858f0bf2 0x19e434f86b100aa 0x4c2b183250926) (w 0x5408f87f3024a 0x15620281fb0a86 0x5f432f87cf0a9d 0x158c02a82350926)) (q (w 0x7ec2a1811f0fe6 0x1a3a02ac171080a 0x15602a81fb0246 0x2592010c02100e5) (w 0x10c4384870f05e2 0x10fc38689ef10a6 0x47c3f980b10a7a 0x4c19286b1080a))) (q (q (w 0x150c00a895f0e16 0x223a039c1fb00aa 0x1edc40282ad02c2 0x1cc379804b0b8a) (w 0x150c4af870b038a 0x48c347805503f6 0x21ac136407383f6 0x4cc0978741111a)) (q (w 0x1334402853d13a6 0x1cc22c870b038a 0x257c092812300aa 0x4c1a781fb002a) (w 0xd7c1c240558a86 0x14f421f891d12ca 0x4bc0b9818312f6 0x1cc091826e80e7)))) (q (q (q (w 0x5cc3a0897b00ea 0x132426688050692 0x98409a4073802a 0x14f438640ad855a) (w 0x1ccc28d84ef01a7 0x1ac438783cf0cd2 0x116400a80550f8a 0x28d2074c54300e6)) (q (w 0xab40c187b702e6 0x5407488df08de 0x1672039c54300e6 0x6140bc877f02c2) (w 0x18d438740e991c6 0xf9c37986b10d1e 0xdec08b89d30e6e 0xcfc09b84590246))) (q (q (w 0x67c503840500ea 0x20bc0c281910996 0x1edc56087c5002a 0x199a03ac0550a86) (w 0x249c4238469032e 0x42e03587ab06f6 0x1ea0b0c6ff0dc9 0x3ac0b0407b8216)) (q (w 0x48c03d86c30d3e 0x1d409a82b50fe6 0x10143e280e915b6 0x2b04039801500aa) (w 0x291a03ac5430f6e 0xe1c0c181790006 0x2b0403a88df08de 0x1cc00a85430f6e))))) (q (q (q (q (w 0x1a7c150807c80eb 0x47c4fb87f30d86 0x1cc50384050a86 0x11bc471816b02ea) (w 0x1f603a8a35002a 0x1b0c37284170d3d 0x1f439e811f00d6 0x28d4471817502d6)) (q (w 0x1d4039801508de 0x1f6322849e80eb 0x122c40d893909aa 0x224c416849303aa) (w 0xa7413d85670b0e 0x24e403e40e9805a 0x24ec25b407d805a 0x122c40d80e909aa))) (q (q (w 0x224c416862d03aa 0x9ec1d985670b0e 0xeac19d802d053a 0xc3c45c410b8926) (w 0x12dc11d833b0216 0x224c31685cd0cae 0x9ec1d985670b8e 0x124c1d5802d053a)) (q (w 0x1bb414286f28217 0x121c269835107a2 0x58626885ef0bc2 0x15e41ab800b07ad) (w 0x101c04183290726 0x1c5c0b084dd1112 0x1744186831108ba 0x20b43ad85ef0bc2)))) (q (q (q (w 0x15a43d488151126 0xa7413d83b3095e 0x5bc24983ab005a 0x2e2f285d70d96) (w 0xb9419b8439015d 0x224c41684b30016 0x124c03e89390756 0x4b436584af0ad2)) (q (w 0x1bb2005c1b10356 0x2c3ab836b0f56 0x13440ed8609087e 0x3a449c807d02d6) (w 0x159c2c3810b034e 0x9ec1d984af0ad2 0x124c1d5802d053a 0x8dc18c400b8d96))) (q (q (w 0x15a42b385c70016 0x2e365802d095e 0x8e01183af01a9 0x87a03ec14b131d) (w 0x261c1e1408388aa 0x71403940af8346 0x3560ca880480e7 0xc62074c243043d)) (q (w 0x4bc173410b8496 0x5be12f822e82c3 0x5c60c7846f0179 0xb0a0bec2010f39) (w 0x10440041918172 0x10443641b386ce 0x29820eac3090aee 0x52449041fb88de)))))) (q (q (q (q (q (w 0x11bc1af8450845f 0x1ac463426f8636 0xb9600a86d4854f 0x28941c181e514cd) (w 0xc2629d870c85cf 0x7145608a051009 0xbac12c430d802a 0xee17f803a84b3)) (q (w 0x20ea187c37f1079 0x9f2194c56b0542 0x16c42c385c31496 0x76c40d433b83b6) (w 0xd5e131821086a3 0xe3c34683f10e09 0xc4a1b5c3d707b2 0x1bca189c68f0162))) (q (q (w 0x18c408c437b8162 0xe0e156800086ff 0xe4e00080150d61 0x2b221d7c4e307c9) (w 0x54099812f024e 0x90c07641278aba 0x1ac434789f30162 0x3b600080150de6)) (q (w 0x2121c1230001 0x22dc4d243c39472 0x9a20e6c001039a 0x16d414183cd81d6) (w 0x2c40ed8a330b52 0x47c34f801107a3 0x155429543d78002 0x101651a800087e3)))) (q (q (q (w 0xbbc092807b13a5 0x984105855f0c8e 0x11fc26587b7002a 0x14dc0e684c911ee) (w 0x1ee00087c7038a 0x73403d824304d9 0x43e387b7002a 0x1c3c1cc80ec80f7)) (q (w 0x45c08a8945012e 0xc94246816b0342 0x1da42d686e5105a 0x4dc50382ef0b86) (w 0x1c3423884bf0dfa 0x269429b86c31416 0x5435885390a6a 0x128424881c5046a))) (q (q (w 0x9843db82091502 0x403d84a3026a 0x287450540ed8f8e 0x3b429c8001002a) (w 0x1ec2518001038a 0x1ee3e381cd0f8e 0x2076c26312c1 0x205c3c641cd823e)) (q (w 0x4dc379819d022a 0x28cc2e180a70162 0x18f431c85b10bbe 0x48c34780150d62) (w 0x25c004419d8002 0x68402f8115022e 0x10e41c48709138e 0x2940ce84d909b6))))) (q (q (q (q (w 0x4cc27685070a4a 0x8ac1cd82350246 0x76c09281b70f56 0x400a855d0d62) (w 0x18f42d88a7c833b 0x541cd82350d62 0x269a105c001036e 0x45c27583f307b6)) (q (w 0x68448a8451022a 0x4cc0e685270306 0x233c3d581230736 0x40db807b002a) (w 0xf4416389b284db 0x16bc37986fd0bf6 0x45c2e183e70a6e 0x67c0d08137140e))) (q (q (w 0x73434f86b1079a 0x48c347839b046a 0x6dc00a85290416 0x674136807b0002) (w 0x734386843f03de 0x1ec00a81330d86 0x103a0cec5350002 0x16ec42d85fb147a)) (q (w 0x1bf4216828310aa 0x14dc1e6841d0e4e 0x73434f85250abe 0x1c340ed816b0736) (w 0x4cc46784190a6a 0x400a807b0d62 0x1ac51e841083df 0x4dc1f281a30712)))) (q (q (q (w 0x160451985c3014e 0x1bf42dd85b70bf6 0x1bcc1e685370506 0x6dc0e6869f07ae) (w 0x48c347839b046a 0x400a86b103b6 0x5ac29a870d03de 0x1c2a0cec6c3033a)) (q (w 0x1074313855f0492 0x20f40f7c2550f7e 0x14417886e5064a 0x224115811907d2) (w 0x100405084f3010e 0x7341ab828b077e 0x142400081c30aba 0x7bc17b408780f6))) (q (q (w 0x14411586e5064a 0x7d404881190f4e 0xc8423e8087011a 0xf3429586fd08b2) (w 0x3b40d381230a6e 0xb8c0e185090a6a 0x1b0c0ce8405026a 0x73434f88cf002a)) (q (w 0x14e4000807b0aba 0x21e00082df00f7 0xabc3e381611349 0x1ec1e180870002) (w 0xabc0b0852a811b 0x16dc3fe84d909da 0x277c384843903b6 0x14d43868609087e))))))) (q (q (q (q (q (q (w 0x23409a8405052a 0x403d82b70576 0xaf434f83cd010e 0x1b0c1c9800100f6) (w 0x1ee000807b055e 0x7143b840878f8a 0x24603d8001011b 0x5c2050c07b0ee1)) (q (w 0x1db4294840509be 0xe1448e87ef1362 0x1ec237815b0636 0x45c3d58381010e) (w 0x24405081a1024a 0x21c03d8001002a 0x14b445f89fc8123 0x714043840505c6))) (q (q (w 0xe0a0b8c0010142 0x40e2807b11be 0x6140b8419d810e 0xce401141718122) (w 0x123c24584dd0796 0x20b42c88815088a 0x16b42d785a90e8a 0x1a3c0b580b1043a)) (q (w 0x19e408f869f0486 0x11640bd8235024a 0x5cc36181db0992 0x1dcc38484390726) (w 0x71446782630832 0x40b887b7080a 0x21c05080910ac6 0x111447384dc8047)))) (q (q (q (w 0x16b42d48745102a 0x1b0c0ed84c908b2 0x1c2421c839302e6 0x233c13184190ee6) (w 0x5c43db8405038a 0x401186f30122 0x178a0bdc0870142 0x4dc1f381a30032)) (q (w 0x5ec519821b014e 0xe4c0ed80230de6 0x1dcc47b84cb046a 0x106420281730d86) (w 0x71404888cf04c6 0x158c05081710f6e 0x1c4200cc0870002 0x1c3429d86fd00ea))) (q (q (w 0x98c20c84c90032 0x7140b887b7119e 0x21c03d80010142 0x27e43db40198122) (w 0x21c00081850312 0x130a00cc0190122 0xb8c0ce801501a2 0x1ec0008019080a)) (q (w 0x404680a1010e 0x41c400400180f6 0x8e1b787ae8033 0x4c0d081a70cc5) (w 0xab436e8295069e 0x21a203ac06b0002 0x54c41a848f0646 0xac3a3843905e2))))) (q (q (q (q (w 0x1d1441689b70012 0x198c335823503fa 0x4dc0a3871714ee 0x6840d287d3034e) (w 0x1b741a7801304e6 0x1d429e870d002a 0x7a4149402b8002 0x18c034800901fe)) (q (w 0xa4a015c0750056 0x159a03dc0750c9a 0x78409b82210b62 0x1adc1a7801300f6) (w 0x1d414981d30056 0x25cc55540758002 0x66400c406980d2 0x7c00180ff10ce))) (q (q (w 0x664011898100ea 0x1d407f88670056 0x6603a80ff03c2 0x62011c06b1061) (w 0x8c0358119014e 0x1a4004402b81fe 0xd9426289e680d3 0x29c3d9407588a2)) (q (w 0xac03480230032 0x151441c40198a7e 0x19ac41684890c7e 0x8e000832500aa) (w 0x1d6a015c2dd0e19 0x40e540698002 0xcbc21180fc80f7 0x2360f2870c810f)))) (q (q (q (w 0x1432048c5030e19 0x134428740a189a2 0x51e268843e81fb 0xb620a9c4e50e19) (w 0x416941718002 0x676000851c82f7 0x146a0e5c0010a3d 0xe5c38641cd8002)) (q (w 0x796268839e83c3 0xe9a0f7c4d10745 0xe7438641fd89a2 0x90e00084ba8417) (w 0x12da124c0010a9d 0x42a542558002 0xa0e000854c84db 0x7d2157c4d10a81))) (q (q (w 0x140438641f589a2 0xb1e00082d4857b 0x21aa169c4d11051 0x43ae42d589a2) (w 0xb7626888ec85b3 0x159a19cc00114e5 0x433443578002 0xe0e00087a886df)) (q (w 0x18fa1c9c0010cd5 0x231438643978002 0xe7e00087d4873b 0x240a1d1c4d11239) (w 0x433643a789a2 0xf2e26889348787 0x1c32122c0010489 0x134448443cd9292)))))) (q (q (q (q (q (w 0xf5e268891687a3 0x22ca1edc0010e8d 0x441c43e989a2 0x101626889ba8803) (w 0x1212203c0011075 0x4331440f8002 0x108e559870c8823 0x2272216c0011135)) (q (w 0x134414244338002 0x10fe2688518850b 0x25d222ac001114d 0x13440fc445d8002) (w 0x7fe26881fe83f3 0x5a2183c4d1060d 0xb34386416989a2 0x11a6000872e859b))) (q (q (w 0xdca238c4d10f15 0x134448f437389a2 0x12160008a7688ff 0x1df2179c4d105e5) (w 0x4209448f89a2 0x120e00084828827 0xd721e0c0010781 0x417e435d8002)) (q (w 0xede00083b685fb 0x1c321b6c00106d9 0x134412744498892 0x126e00085a0849f) (w 0x81217dc00105f5 0x11ec38642058002 0x316062870c88f7 0xa1a152c4d10549)))) (q (q (q (w 0x453c428789a2 0x7b600081ec893f 0x920e4c1c90e19 0x111a012c4d10002) (w 0x13440a6444789a2 0x129626884a4829b 0x1c3225bca2d0e19 0x418742e785ce)) (q (w 0xc3e26883128003 0x18ac05f83fb075d 0x157a189c25f0f42 0x1164291864701de) (w 0x1c2427e8369070a 0x1dcc26588f70992 0x28f400881bb0946 0x1cb442440ef8a6e))) (q (q (w 0x1bcc17a83da875f 0x1b0c09b8187005a 0xe7411880950e12 0x1e3403582c30fda) (w 0x19402f80090182 0xb447d86c2830f 0x1b5225dc0c1000a 0x8d425d8015090a)) (q (w 0x1346060811911fe 0x5ac11a84090d3d 0x3fc47f89bd01e2 0x69c08c81a101ca) (w 0x1b54060800509a2 0x95a204c4bb002a 0x1b0c4de817301f2 0x3060608005002a))))) (q (q (q (q (w 0xa7438580ef0e21 0x1b54242849f036a 0x30401682350cf2 0x97c12e8253026a) (w 0x16c035878d030e 0x38a060c0150812 0x3443db40e380d6 0x1b0a068c55d038a)) (q (w 0xe4c016805505b6 0x1bf451e81290bbe 0x217406940ef8dca 0xe5c1c986c3105a) (w 0x1d2c51e839f0b36 0x1bf402a870b0dca 0x19414740f98e22 0xa3e2c0836e830f))) (q (q (w 0x76c19485370e21 0x1a7c072870b0612 0x1ac44e181070d86 0x104a16dc11f002a) (w 0x714433830902d6 0x1ac408386c305b6 0xb6e4e180e5002a 0x144b5801f0b11)) (q (w 0x1544e243298192 0x1543884409932a 0x19419444bb8dfa 0xb2e16586d48653) (w 0x119636b84650da5 0x1c4221fc4bb087d 0x14e429f86fd00e6 0x134e51e835489a3)))) (q (q (q (w 0x202a26dc393105a 0x137e19487a7092e 0x137c29f84bb09b5 0x34c29c84d1002a) (w 0x139629f84ba89b7 0x14fc3f980f90d3d 0x51c26d828501f3 0x14e4268811f01a6)) (q (w 0x14e408f80f8850b 0xce432c40f989a2 0x96c3f888c089b7 0x23cc20282ff0012) (w 0x137c0618147024a 0x3e403587a701a6 0xca42688539050a 0xca44cf40f9802a))) (q (q (w 0x3e607c825b81fe 0x292142c3290011 0x37c1df810f041a 0x1c0206fc3e5012e) (w 0x1c443ab86e905ee 0x8f424f410f8456 0x464028810e877f 0x1a42f085390a7e)) (q (w 0x13f4011410f8596 0xe24388878d0dfa 0x464087846f06fe 0x14e4069853f0186) (w 0x11c40e6402388b2 0xf9a087c6cf157a 0x13bc1f5804701b2 0xce432481cd08aa)))))))) (q (q (q (q (q (q (w 0x192206cc0690bc2 0x364087837f8672 0x1164011870f047e 0x16c02887a70596) (w 0x14e4069853f0232 0x96c10980c30daa 0xb2c1bf402381f2 0x10e41bc44d181f2)) (q (w 0x10040d481b50546 0xf941c48463093e 0x43c0ce83eb0622 0x19dc377847109a2) (w 0x46402d87a70596 0x30c36a853901a6 0x145407c825b0426 0x13341928700821f))) (q (q (w 0xbc41b484b306b2 0x46402883e7102e 0x1cfc388419d834e 0x118c2f0819d07d6) (w 0xb2c08780d900d2 0x34c29f811900a2 0x96c06186d50a72 0x1bf206cc02301f2)) (q (w 0x24443b5822b05ee 0x43e16580690bc2 0x6761f2839905a9 0x1dac33b81b50dd1) (w 0x244424281a7021e 0xb2c06c870f033a 0x46402d80510f4e 0x1b5429c80d30a7e)))) (q (q (q (w 0x8c07c825b0186 0x1c3c3bc868e81b3 0x36411a823f047a 0xa1407c86d50046) (w 0x36610580de8047 0x66c1498295093d 0xcf40f48921046a 0x464358816705ca)) (q (w 0xca401180090186 0x104436a402384b6 0x3e429c840901bf 0x69c29f825b0572) (w 0x1ac2087c02310c2 0x59e011825b0572 0x74c0b3828f0441 0x4dc08782950526))) (q (q (w 0x14fc29c81a50812 0x17c3d982b9014e 0x3e412d802302ee 0xa8420782808047) (w 0x4d2087c0eb083e 0x1ec20b3c1bf0372 0x28cc184419d81e6 0x43400481051042)) (q (w 0x6fe14785c28353 0x1eaa0f4c9c309c1 0x1ac42780090082 0xa160ed82d884b7) (w 0x1ab2147c03d1549 0x52425242a385fa 0xe4c21c85a485ef 0xca600986e70623))))) (q (q (q (q (w 0x20b417e8a3b0915 0x17ac01f433d8726 0x123438c86fb0c2e 0xcf437e832500aa) (w 0x82405240558922 0x25c08f81230f6e 0x19411980090812 0x29c08c80390336)) (q (w 0xbb401181e500aa 0xa2414684ad0952 0xcf44af85390522 0x1560c4816b0922) (w 0x130c40c81c50efd 0x12c15c87f9023e 0x16744c98804814b 0xae60018015038a))) (q (q (w 0x206c14e84d504d9 0xbe438c82b90dae 0x1964416848b0872 0x7bc05283390726) (w 0x1c01e841b05da 0x5e444184ad0952 0x124402a853f0a6e 0xca4422818902d6)) (q (w 0x227a02ac49102d6 0xbb40f740a585e6 0x14dc44184ad0836 0xbce01e80070312) (w 0x106426088f90d7d 0x5a40d183d107be 0x51c0a4877712c6 0xbda194c039000e)))) (q (q (q (w 0x141217bc1490662 0x170c13e8331846a 0x7ea19ec5b10b0e 0x1ada1acc7bd032a) (w 0x7321a8c6cb06a2 0x1964136437986fe 0xb3c036829d0672 0x354229437f8ebe)) (q (w 0x13bc1bf837881ab 0xd5a1a8c75f06a2 0x1ae439281db14aa 0xd463af83510d9a) (w 0xb40ed833d06ad 0xcf636686b90dbe 0x9f411a85050db9 0xde60ed85c30c66))) (q (q (w 0xcc60e6833104d9 0xde441b86b70d56 0x161c39987fd0cb2 0xd5c1b783390b62) (w 0x1ccc32c833086f3 0x1aec1b7833909de 0xcf44af83790d96 0x13042ce813706a2)) (q (w 0xe241ac80d508b2 0x12a4179841b0652 0x5ac24882af1106 0xf402a8147108a) (w 0xacc3d842f38312 0x1aec17e87b704c2 0x1ac2159c6bd0d82 0x15643db8235037e)))))) (q (q (q (q (q (w 0x1b3a198c02d05e6 0xb419886d305fa 0x124409b862f0566 0x14dc01e800702d6) (w 0x15417282f30ab2 0x282c26084528567 0x16c411f85c28663 0xbf41ab87050d5e)) (q (w 0x27604e8110867b 0xcf43568abd037d 0x1af417e86c0837f 0xacc3af81bf06a3) (w 0xbcc29b816b0922 0x51c1988149026e 0x244405e41bf80aa 0x6fc237831b115e))) (q (q (w 0x51c2508331032a 0x2f6179855100aa 0x8820dfc3df0f61 0x1aba159c1db0806) (w 0x16c4159831b8546 0x1fe2159c35106ae 0x5240ca82b30ab6 0x1540b58491026e)) (q (w 0x156429b8189007a 0x48c14542b385e6 0xa2e3fc87b1023e 0x231c22b81bf01d9) (w 0x277c20c80030566 0xf41798055028e 0xbf424286ce837f 0x14b411a84850da6)))) (q (q (q (w 0xa2c0df87b107be 0x231c0d3832903ea 0x10641598a0b08ae 0x51c0b5849113be) (w 0x154401e800300aa 0x6fe00382f30a6e 0x7d6371833d0da5 0xbf435681cf0b85)) (q (w 0x170c18d41f583ea 0x16c40fa82e3046a 0xb8a0fac35106ae 0xc140fa87f90096) (w 0x1d3409b8149032a 0x12ac17481bf027a 0x51c0b58491017a 0x14dc01c800300aa))) (q (q (w 0x2f60bb82f30ab2 0x1c3c46384810395 0x22404281190336 0xa34135809f0422) (w 0x2261488289138e 0x24fc0dfc19b118d 0xdbc39980890046 0xbdc1ac82ed0142)) (q (w 0x271c0048459051a 0x35423984190982 0x12b42548055028e 0x62405e81790a72) (w 0xc5427780468113 0x11e29f8539039a 0x7d637682fd0e09 0x1ccc416848d008e))))) (q (q (q (w 0xb8c11a836f0726 0x14fc0b584910112 0x354260845906b2 0x14e42548055028e) (w 0x62405e81790512 0x5e429c853f0976 0x1a62023c189017a 0x1a6a02ac6cf082e)) (q (w 0x2f620f808985fa 0x92433085c7058d 0xd4402a815d017a 0x81c4418209051e) (w 0x444af89910832 0x34c184818902f2 0x156248816b008e 0xa2e2068ab70815))) (q (q (w 0x16ac32c845d0111 0x11341a683890516 0x98418680bd0b3a 0xd4402a82b9038a) (w 0x257c254816b0922 0x12b417685130612 0x220c104828f0402 0x106410381790022)) (w 0x11c06981891322 0xab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,409871551857999934),(5,74960263567918360487796791),(6,1324114368224616471),(7,1121528814205984941),(8,2072690),(9,639039),(10,1581239),(11,76473745654659724246352064),(12,1117006519592108152),(16,82209907568657337927475207),(17,1761467),(18,69521277930738099442663474),(21,8486470661086043594866),(22,516155),(24,2767272848425075695656),(27,1035945575932190859),(29,1040450275608494287),(31,103367400792108542871592982),(34,15717511525130361974661126),(35,130305953718387),(37,14429921343),(38,132506990543021),(39,40047192331988312521137636160897663115),(42,614089895941252601444599291960),(43,9298239996920775295018),(44,1085487920612253835),(46,7674777876552794341512),(52,3506238),(54,9150449853955188408377),(55,126458401448087),(57,1085473625618751579),(58,614088083290492036487918715022),(59,72543260780689007853240461),(61,508963937866727472),(62,15503540359),(64,11806781000567619043384),(65,767592950577188970645565136918),(67,8080619774019407945867),(70,100617462112370),(72,136905640812658),(74,116010826260627),(76,911196412064140109638250856502),(77,65289853396423623583121544),(78,66498779238556251163148428),(79,1116998272919207993),(80,1135043461982617715),(82,569518312498405754068088193139),(85,1139547611097399374),(86,8892199941071967682713),(87,1085458780131623054),(96,16711606419),(98,8523364149785433104498),(104,1121528813870129336),(105,1532018),(106,76171219011327288321343659),(107,1121528813870080169),(108,64986736475271586485788786),(111,105557277507632),(113,127008023109782),(116,93696215411453014768295958),(118,1139547609419489461),(119,981897978129031182),(124,14429987003),(125,9150666030035837517881),(126,1117027411990839411),(133,11806479223652350386201),(134,120410952851598),(135,114860719424487787185266717),(147,1139543209829310621),(148,100952906644960378473758734),(150,222104838832168),(156,69521315270132641979064454),(158,9150666051479267491982),(161,1121499123834757255),(162,100953792421997814362005518),(163,1859699),(166,8523413693231168675955),(169,15235440754),(173,1121528813870227632),(174,1135009371148263485),(176,128105588326569),(179,12081045649),(180,8523413677836462268531),(183,1121496924475826326),(184,1441187619047669808),(189,11806208975238779568176),(190,1040433231030558870),(191,34758831188952601950732314),(193,1035927981665894568),(195,981902929220288647),(199,1121528813870252205),(200,127005942538393),(201,1121530463808970936),(203,5030609578316005951349353750839435),(206,10537320587),(212,767589020978299207898204930103),(214,132503433453707),(215,837770148085891244),(217,981898531509198990),(223,69823804974949732988346502),(224,136905372598441),(225,1139547607875887249),(227,75264635318065312367788238),(228,968387731620257906),(229,1693419987324829752),(230,1693419988130267192),(231,9150512907648506642489),(234,569518312424582741827056156806),(235,12618036865563303231567),(236,837770145803911306),(238,1932092074401251350),(239,102816686727334),(240,118211795902578),(241,968375087236817043),(242,981902380739747955),(244,118207835979922),(245,12322933991431280402446),(246,36574286205931623916429337),(247,963886882650996851),(248,56826413423925238221193367),(249,1139525068826968235),(250,74961444524330647380541482),(252,837770698042974323),(253,9298280541963484004523),(254,981902380672106611),(255,7785363769252576936051),(258,34155954825249060804501518),(261,118211661160562),(266,59822521210098784730594229708680224808),(273,1414234198319259698),(274,119310904410265),(277,131955220938833),(278,12282183815),(279,1040434330541932691),(289,1657386792527724592),(290,1441187618846318617),(291,11806479223652350410805),(292,1711436585126035516),(294,9298239996919433887823),(295,916145150349553536621353631794),(298,1657386792527921200),(299,864776900698112150),(300,1085485721589457035),(301,8523364149784963334278),(308,2072666),(309,1116998273120780440),(310,1711436585663037500),(311,75264524642109966758838415),(315,132506722214096),(316,101167351873674),(317,563013732679532604),(318,1414163272303001642),(319,94907429023652301324623898),(320,1414163272302936090),(321,1711436585662906428),(322,4243030392569445408790),(323,539804123892203639353182240794),(327,8117414163180929843339),(335,8043645190834743615543),(337,62266394811435024470425642),(338,916148173106842457456457416754),(339,8523413693228483993734),(342,106115557187752),(343,138553096355955),(348,9298244507116600918155),(350,136905641074802),(353,127005942538390),(355,1441187619047702584),(356,1630356947285434410),(357,12885418039),(358,8338887703498350567538),(360,8486466158038588162219),(361,1117027412326383731),(362,9298280537014675341427),(363,1441187619047702576),(364,279253966913945622),(365,986406528847331463),(366,8043753311868605218931),(370,1499200),(371,1085494516138827890),(380,1035930176594927674),(381,522480784197009458),(382,486438792837185578),(384,8486488680436113793171),(387,569518312461471699435135221875),(388,1794162),(391,846816881224260179239895752759),(392,517973337688227882),(393,1121514517198987417),(395,136904768463029),(396,1441220604597854264),(408,8892398123648451821734),(411,199018182058061),(412,3383358),(413,130872713745144500380434487),(415,16174653579),(416,75264192533143952200892568),(418,69521167673663157167112326),(421,1035947774955667626),(422,1099002567986659442),(424,65894058065284566836789290),(425,113812004331655),(426,13356577748428644048970),(427,3539006),(428,9298280541963484414123),(430,53881036324906),(432,1085484072322023622),(437,846825948315481241548315213846),(438,396364600662540310),(439,3440702),(441,75264524642086874934255731),(442,76171477306276164461265068),(445,117651435364375),(446,116562259992721),(448,76171514199764311611932842),(449,3407934),(451,75264524651096823370743981),(454,596758433233301089616807837752),(456,103916399558813),(457,3473470),(459,414381199000723518),(461,139101174431917),(462,101167351881842),(463,4612172457219889520669),(465,1135044009322422387),(466,114363102224523),(467,981902930294153331),(468,856720401243530424248489656346),(469,563009333223759931),(470,921139219441970303187357696050),(471,111230326025496486014885905),(475,3800439154584383512638),(477,13651108585133172252722),(478,113809856536715),(479,292768064666525721),(480,3800425643785434152982),(481,34760417753075723381891134),(482,470992670922397623931455498365760291864602),(484,968388282986971275),(485,9187460451637516640371),(486,132505044328562),(487,16643465271),(488,6863013045421294633075),(489,12617969311018801217558),(490,1540279456911474710),(491,9298280537015010918515),(492,1540278906820018198),(493,517970586694565926),(500,623997044287575753677314777203),(502,1824024375511933004),(503,12322888962033217830991),(504,1139547610493198520),(506,977399328853729337),(508,119311441690777),(510,1116996073896149049),(511,136903761952921),(512,522480785270915134),(514,9298280536463375671411),(515,32989308665882),(516,1135026965751185471),(520,35738289143856),(521,517946396431958042),(524,130304208887976),(528,76473708761179823164465352),(529,968374537346556018),(530,136901546647657),(534,32989308600346),(535,1040455773166624934),(536,34760011924705551143452694),(537,517946946456313882),(538,13893034119),(543,9298276025714439249980),(547,837770146072289395),(548,9187564043223428407410),(554,544992735422562360),(558,14020088505352482938909),(559,13355960679953819361322),(560,36573880323514957748928556),(561,66524816007216),(562,896338109720951423425948680234),(563,132502560841870),(564,96723215973969593341820976),(565,113259362263121),(566,113811937222791),(573,9187496482082192269426),(575,837770147884507251),(577,1441187618846343197),(578,35738289111088),(583,1135041810433212531),(587,1035941726299537547),(589,11806848545759829671992),(590,75264524642109967228846280),(591,35738289143864),(597,131957301805227),(602,98416425255046),(603,100616455217266),(604,79172421165135),(605,16913219647),(606,93694149376116759298514966),(611,1080969475833340048),(617,109417084915127458962456691),(621,3121214),(625,134704335896755),(626,16912965695),(627,120410416005259),(628,9187564043223428407462),(632,8117553800061904306330),(635,4462655056206179551408873255616652),(637,69823804974937639165935679),(638,15435980899),(639,113812004192395),(648,102816619585687),(676,69823804938910490273439886),(686,139104932995265),(688,75264635363109004216041640),(694,76473745650164369345388712),(695,4464621029226359275576),(697,9187347846251588944014),(699,8486466158039661658246),(700,222652312666118),(701,1531994),(702,224853617901608),(704,3449143),(705,932353987067363466),(706,103916399624334),(707,3547451),(709,3514641),(710,111829918476942290041921591),(713,34760602274561305340469327),(714,8486484176286797348998),(715,220455571390504),(716,162181455118376),(717,563013732679778366),(718,11812520075),(719,10336018567),(723,8855432564711244300430),(728,3547447),(729,3383611),(730,3416379),(732,1067469673812541582),(734,14020088512500852293692),(735,85768014356507),(737,11437499272096421175334),(738,1085473625619234989),(739,3547457),(740,15906513073),(742,11806479192865622130736),(743,1121530461929537689),(745,7896143326083057901707),(751,3481935),(752,3514703),(755,1860035030454681622),(757,3449175),(759,3514711),(762,3416411),(765,3514715),(769,1661884893925785638),(772,11585073225236054728730),(775,15637749902),(777,2974017),(778,3416427),(789,1121514516997619865),(790,3481969),(791,1040430481446068370),(793,13651153631026661179442),(805,777492238729148972721857060906),(807,3449191),(808,14020088508101262057501),(810,11437733490063571353655),(811,563012081197498416),(813,4612231017210392854588),(830,1139547061341700269),(834,1116992773347090489),(835,1171472),(836,1116998270905163831),(841,1116976274834137143),(848,8486484144393913065499),(849,9298239962829606625341),(863,9150666051479267631272),(911,68723839295536),(913,16107151469),(915,14832836817),(916,113813011112078),(918,136354877808745),(920,118207567044679),(921,3449209),(925,9298086840439994327101),(926,102265722617994),(928,106115422945453),(929,3099395317540793450536),(930,3481959),(932,1135039612752101545),(933,16913399917),(939,563012082808258622),(940,954876934080757899),(945,118209782169742),(946,11437526296992653131814),(948,981899081869263046),(949,132506722082992),(950,118211527385238),(951,8892366588004559020166),(954,981902930159935638),(955,127558852821175),(957,100065155334198),(959,76171477306276163790143656),(960,1441220604597854256),(964,80273946493006),(966,1171534),(967,14698111110),(968,12282159242),(969,963870386017198219),(970,100615649869962),(971,1135039612819472588),(972,26599578134329822517215302),(975,3416445),(976,1121530462063755417),(977,102815814008966),(978,136352328237113),(979,13892796566),(981,13892976810),(983,12550627462),(984,10335993995),(985,12550586507),(987,132504104698040),(989,1253392),(990,1121528813870399654),(992,9335174025159879524520),(1000,127558852591799),(1001,127005875323022),(1005,8486340029205837258813),(1008,864793938631483456),(1009,13208413754460270542886),(1014,102816686727315),(1016,8855414550312466382990),(1017,138553096110173),(1018,131955691233424),(1020,105565600006207),(1022,3449203),(1023,119860660584603),(1026,1135039612819210412),(1028,9150454357005060964520),(1030,14429642890),(1031,12322888955985366491143),(1032,70428415458710186940809350),(1033,1918659564040838266886),(1037,562985691509047338),(1038,132505379938511),(1040,10335928343),(1041,981851245260513335),(1042,102815478538382),(1046,3481963),(1047,12684992654),(1048,11409891470),(1049,102265722724494),(1056,11437733460926311882774),(1057,1711436585461579836),(1059,11812429963),(1060,13577312602188029632529),(1061,8486470663288824971398),(1063,1040449725315760270),(1064,7084252354570109820987),(1066,121510599155912),(1067,995413729243439254),(1069,13960339658),(1072,12550799499),(1074,4612194968620151210001),(1075,96768433021074),(1076,13893189830),(1080,9335174029561080512725),(1082,75264487681049130479779979),(1084,9799065738),(1085,119310837670039),(1089,138554371711148),(1090,916185041101049062167285293083),(1092,1630371792168960074),(1094,8892375597952793968813),(1095,103916399624358),(1098,1085494518957400233),(1099,563012082405433386),(1104,8486466158589753508040),(1108,13429788193594314154028),(1109,8560329705974331457736),(1110,127008761307271),(1111,1121530463808970968),(1112,1080992019110232231),(1117,1040450275608510671),(1123,8523413693231168536710),(1125,69521278372141444151459974),(1127,136902151209129),(1129,1035927977571672118),(1131,1794111),(1133,105565666361408),(1135,1135044011469701289),(1136,9150670557824788332711),(1140,118761685926041),(1141,139103053611165),(1144,1085494518957547718),(1146,132506990485703),(1150,127008761258150),(1152,103367400792108542938767439),(1154,1135039612752437449),(1157,136905572950073),(1158,136905574121529),(1159,1121528814004502732),(1160,136903762043084),(1170,1914087023150121030),(1173,1044962122311327951),(1177,1121523865060548665),(1180,1842034374364004401),(1183,102814606057614),(1186,1196175),(1187,101167352135833),(1190,1630356946144419851),(1194,12618090910408166268950),(1195,12618090910408166268998),(1196,6936818044362321772691),(1199,1523775),(1203,1040434329468190862),(1205,102815478497422),(1208,1040451374582677639),(1212,968387729405624455),(1213,132502762373262),(1214,132502762340498),(1215,113813011087499),(1216,1035927981263011974),(1217,102266393952422),(1220,127558852821161),(1221,113811803005066),(1222,13960339654),(1224,12483764393),(1228,6899911046515666509959),(1230,11409670183),(1233,13651113095330338922551),(1234,139104396050625),(1236,1080978823225868465),(1241,12765664862997775466522),(1242,127008760971335),(1244,65894427117316265315844242),(1253,11812397191),(1258,828762948696940715),(1262,131957033476281),(1263,136904701657257),(1264,9335151509361906786461),(1269,117657945710681),(1270,136349643120727),(1272,1044952773643403353),(1273,136353804386393),(1275,119860660584586),(1279,128105185640590),(1280,136901614297260),(1281,1612351895497400358),(1283,128106460790951),(1285,130304611582118),(1290,130305752514731),(1292,101167352119462),(1295,990912328102002771),(1298,127005942538418),(1303,1121530463204679852),(1304,127008022921399),(1305,11437499272096421175318),(1306,136902151184556),(1310,14631419979),(1314,837766299258249351),(1323,297140974715081595626671513649),(1324,6863017558368784269427),(1325,113811266027659),(1326,8523413693231168536719),(1331,16174710961),(1333,15975398314228970872870),(1335,13892198475),(1341,68723839295544),(1344,132504104640691),(1347,914332990414569614),(1350,9187564032779745624237),(1356,1010270902270517682980094640178),(1358,113811937083530),(1360,1040450275608486038),(1364,1121528813870096557),(1367,1121528813870317752),(1375,111829881506892948957519927),(1379,98967926169768),(1380,1139543209829400749),(1389,1135039612752240809),(1392,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124402a82fd0ddd 0x34c008895f02d6 0x1fcc1244055808e 0x1a7415083390cb2) (w 0xa3c02a87070d82 0x264420c82070412 0x6240bc88830922 0x34c184801112be)) (q (w 0x2344ea4055808e 0x6b417384190efe 0x4425480d302f2 0x69c1ba40898312) (w 0xae436985cd011b 0x1bca05ec6c10e0e 0xfb41f580a707ce 0x281c30081cb043e))) (q (q (w 0xcc421d8459026e 0x10dc05e844101aa 0x19242d8882d0916 0xce41ab83930b82) (w 0x5e40b584910d5e 0x62425683350952 0x34c184801112be 0x2f602380550112)) (q (w 0x74c05389b90699 0xfac151821b043e 0x7340e585b109da 0x34c184895f06ae) (w 0x4dc503844d000e 0x124422c84c10b3a 0x34c0bc84a902d6 0x62400884ad05da)))) (q (q (q (w 0x2f402380550112 0x173436740558c92 0x257c1a882fd0dde 0x20140d381c50493) (w 0x5ac24885c100aa 0x4425480d30612 0xce405e80470312 0x15602380d312be)) (q (w 0xd5c2e3808d0491 0x124405e80550572 0x624254817902d6 0x34c184801112be) (w 0xbf40e74055808e 0xd4417e864a811b 0x20140b08419056a 0x624254816b0922))) (q (q (w 0x257c1ab8587052a 0x11c06983090022 0x124404687b7038a 0x257c0c484a902d6) (w 0x8d404480d30022 0x1aba046c04700aa 0x8d4044808d1046 0x7d4023830900aa)) (q (w 0xc244af816b0922 0x11ea02ac04701a6 0x1702044c449087a 0x8d4124808d8672) (w 0x7ec0c98a2f034e 0x70420c809108de 0x12a402a84ad0692 0xc24008895f0312))))) (q (q (q (q (w 0x12440b5804701a6 0x13044868248817b 0xd5c50585c7034e 0x124405e82b9029e) (w 0x257c0bc800302d6 0x70420c80890122 0x154256834901a6 0xc240c480110952)) (q (w 0x24340bd40bd808e 0x282c14e81a70982 0xd6415c814f0da6 0x171c416848b086e) (w 0x1c1c36083570726 0x10640488089017a 0xd244af80550382 0x5e425684a90006))) (q (q (w 0x11c06983090022 0x11e0c4816b0922 0x12b41bb834310b5 0x5fa02ac0470312) (w 0x1b5435880eb0536 0x2f634f86c307fa 0x1ac42f88a6b0d85 0x64c1f5823512ae)) (q (w 0x27437e80bd0156 0x213c0a4862f0de6 0x156429b8011069e 0xf400385510aae) (w 0xd9c17885b90066 0x12fc4d28a150072 0xe942e4859d026e 0x15429c8179008e)))) (q (q (q (w 0xf6c384409d8312 0xbc42ce8137013a 0xe41d283670b92 0x14e40088179142a) (w 0xd3c009818900aa 0xd240f94055808e 0x11c02a84ab0952 0x116c50140478312)) (q (w 0x11f40b2816080ab 0x24e454c409d8642 0x2f60168171048a 0x157a075c1310ad9) (w 0x13ec03441618e4e 0x115c17889570bde 0x1bcc00883eb028e 0x70c339417b84d2))) (q (q (w 0x1e641cd8371026a 0x4c3fc86c7064a 0x17bc0bd8069005a 0x115c23b82f112ae) (w 0xe3c1f5814708a6 0x4413485390de6 0x27629c809c82f7 0x4c31d85ef1201)) (q (w 0x1b1417c840109ae 0x76c469417f871e 0x29640168401004a 0x14e4276850902fe) (w 0x5fe008838f0a6e 0x5fc0c4c09d0a55 0x1bcc1f5826902f6 0x1af43ff87a682f7)))))) (q (q (q (q (q (w 0x255c17886c50786 0x5fe1c783d5014e 0x170c22180e10d21 0x160411a8abf0162) (w 0xf544ab836f0ffa 0x441c780690bde 0xd2a0e1c6f307d6 0x1ab429b877b0366)) (q (w 0x255c17886b30786 0x70c00880690bde 0x9a403485ef02fe 0x4429c86f307d6) (w 0x6d40b8417f8a6e 0x1c39e805b0cf6 0x14e400880a707a2 0x8cc0e984dd0872))) (q (q (w 0x441c783d5014e 0x8cc0e982a5049e 0xf54053817f002a 0xd5c2f787fd0b8e) (w 0xfac29b806906de 0x8d413486f3071e 0x51c0bd89dd08a6 0x12c4492417f8022)) (q (w 0x75c17a87990bda 0x1b1417c8593064a 0x5fc01680130d8e 0xe3c0bd89dd08a6) (w 0x440a385390de6 0xd120bdc3eb04d2 0xe240c3885710aa 0x129c26e80a70abe)))) (q (q (q (w 0x4d40ed8a330576 0x5413382630d62 0x1b0c36a84fd05de 0xfcc1fb85370022) (w 0x1ff42c08525046a 0x14e40bd804b06de 0xd5c2e3808082ff 0x70e25389e0830f)) (q (w 0x2f20e7c5391321 0x4d42b686b103b6 0xbbc0c381c3039e 0x1b0c38584fd0d1e) (w 0x145400885390a86 0x171c1b787fd046a 0xfdc0bf82cf06ae 0x12c29283f307f6))) (q (q (w 0x3ac52c404b82f6 0x158205ec0110a72 0x1ac20bfc1310a12 0xdbc3fe84fd1346) (w 0x14e427687f90d86 0x624008804b017a 0x233c09a40bd8096 0x2f404e839b07e2)) (q (w 0x5ec1fb804b02fe 0x4092846a8097 0x9a44af870b0dca 0x474235409d8a72) (w 0xfd43728001030e 0x1fe4134870b0daa 0x21ec118809d0a72 0x115c21789dd05e2))))) (q (q (q (q (w 0x51c0bd804b08a6 0x17ac1b7404b8022 0xb0205ec955013b 0x11bc04c417b8316) (w 0x189c12a409988b2 0x5fe35c84930672 0x11e425181bb099d 0xc7413b855e8313)) (q (w 0x128c4f082bf0642 0x22320c5c13305a6 0x157c28385210376 0xe9c05241c38946) (w 0x1b041db86c4814b 0x294379802503b6 0x3c0268369069e 0x13b428381c30156))) (q (q (w 0x157416585390abe 0x14dc15f84a30022 0x940c488ea804b 0xbc416e86f2809b) (w 0x1bf4384800107de 0x109c00883930bbe 0x154c45740a58156 0x14dc0268369014a)) (q (w 0x136012855d0596 0x1bcc1b785eb061d 0x1341f5891107fe 0x4416580250852) (w 0x62c012c5370aba 0x23ac47a88f0809b 0x1a22052c4a3028e 0xb2c0c4c2d911d2)))) (q (q (q (w 0x20c5c0a703b6 0x1b435e838d06d2 0xb2c109818b0d76 0x8fc16c40019176) (w 0x436086d303b6 0x616583e5014e 0x13b40f6811b0d1d 0x128c15f80a50abe)) (q (w 0x2036c5370dfa 0x1b437983e305e2 0x13409385390a6e 0x4cc07e83b909da) (w 0xafc052855f004a 0x29c0c440018946 0xbea036c2cb07ca 0x1b43798189871e))) (q (q (w 0x438286cb03b6 0x157c27680fd0772 0x14e429b8133014a 0xafc09382cb0946) (w 0x9433e804d004a 0x202456440018022 0x4bc09982130aba 0x41658186804b)) (q (w 0x84c3d28539004a 0x5d452d404d804a 0xa6c164869c80db 0x1a8413e84650872) (w 0xe4c2098587105a 0x76c165834f06ae 0x2ac2908160814b 0x60c1c3816b014a))))))) (q (q (q (q (q (q (w 0x940008537025e 0x84c008804d001e 0x6ec25184c90996 0x184410a83ac8003) (w 0x8ec2cb857d0c82 0x4361400f846e 0x1e9404040018a72 0x2962df86fc809b)) (q (w 0x3610e800d0435 0x3f61c583b30801 0x1b92093c3b503c9 0x102402b4161849a) (w 0x62e25d8056830f 0xdbc2f5830f0d61 0x2dc00441c38de6 0x75e153813c839f))) (q (q (w 0x1eba0f2c23f058d 0x11a20f6c10712e2 0xf6449f85f10b8e 0xbc4181838f0f46) (w 0x46405389f70e0a 0xa7c0bf41ed83da 0x14fc3f984850862 0xc8c36a84110d46)) (q (w 0x74408e807910b6 0x5fe0d3834f0026 0x11bc36e853f03d9 0x24fc08c80a702fe) (w 0x11640b282f101fe 0x114c22b8009034e 0x1ac27f81a50346 0x51c456834f0026)))) (q (q (q (w 0x17bc29f836a82cb 0x29c04f821f0b5e 0x1ebc3d18119127e 0x4c03586b70032) (w 0xfac1b64019869e 0x1a20bfc1410682 0x29c0bf41dd83ba 0x1ac07f893f0232)) (q (w 0x113c178834f0026 0x89406d853082ff 0x243d981030f26 0xbc4227801902fe) (w 0x59409b8147115a 0x131403c84c68033 0x27fc2c1898d10c2 0x1ac0a3801908a2))) (q (q (w 0x1e4411787a28033 0x5241a987d309fe 0x2741b540db80d6 0x4c29f89f705e2) (w 0x145449f809d869e 0x3fc08c8007014e 0x36c379801900d6 0x5fe0a388ac82cb)) (q (w 0xcb41ad844f0f2d 0x51c0e8804f00ea 0x20c43c981210236 0x13fc43087b30206) (w 0x5940bf80090f46 0x1bcc03580190a2a 0x48c3c9401981b6 0x28d404e40758f66))))) (q (q (q (q (w 0x27603a86f305c6 0x13b4385859b0e21 0x71417081350422 0x4c144809d037a) (w 0x12d4053893f069e 0x1fcc07f8119010a 0x5fc004811f0a7e 0x1ac00c80db00ea)) (q (w 0x68416f8292813b 0x3fc08c84b5013a 0x6403a817f0012 0x25aa00cc06b01b6) (w 0x1d60a3814b0a92 0x259c0898959019d 0x544638135032a 0x1d40a38123037a))) (q (q (w 0x1d629c801905be 0x6840b5853f0315 0x70a06dc019013b 0x2b44f9853f0976) (w 0x6840a080db03f6 0x5429c80750346 0x2a040df829280eb 0x4540a38749026a)) (q (w 0x2b60e280650032 0x2b60568adb0559 0x10140a0814703ad 0xaac056813500ca) (w 0xb8a056c53900ea 0x4d408a82930402 0x231c0a0819b0332 0x1d40568065028e)))) (q (q (q (w 0x231a03ac5390032 0x19429c8019028e 0xa4c0f38008815b 0x17c03287af01b7) (w 0x2f414f41138336 0x25c05380b3043e 0x2641f581270012 0x160431683170a5a)) (q (w 0x4dc3d7836f0726 0x14fc204820d0de6 0x266103820f0406 0x1b4c34c841f0cb5) (w 0x1fcc32d40b38dbe 0x49c0f286b8824f 0x2cc20483570b8e 0x14fc20480990e1e))) (q (q (w 0x4d408982950722 0x16c05681410292 0x14e400c806500be 0x24fc004409980ea) (w 0x14fc20440ad813e 0x196c20f88da8167 0x104436f86dd0d32 0xa541588585034e)) (q (w 0x69c06f41138166 0x44c09a81410346 0x127a06fc0b3052a 0x68c430814b015a) (w 0x2cc36a8411034e 0x73410f86b68227 0x11641b787330b02 0x13b405082eb1156)))))) (q (q (q (q (q (w 0x79c042826b0422 0x2b40538009127e 0x4dc0a380b312ce 0x88435840858296) (w 0x29c0e9836f0b02 0x5dc3d981030526 0x2160598137010a 0xdb2050c93f039d)) (q (w 0x1bcc05089f3136a 0x6940bb81470166 0x1cec19287048143 0xa1c1d48463078a) (w 0x464072810701ea 0x282056c3830bea 0x2cc37980ad014e 0x21604281a3034e))) (q (q (w 0x21409a860f1311 0x6406f81470226 0x21629c80750132 0x7408c810700ad) (w 0x1ef4463845702d6 0x51c0598019034a 0xbf42a3839680af 0x1abc14f821e8143)) (q (w 0x1ae425e8694815b 0xe3c05086e481bf 0x160436a80ad01be 0x29c09b86f306de) (w 0x99406e8aae8143 0x259c29f80a1030e 0x5ac06d40a18166 0x2860a587af0142)))) (q (q (q (w 0x48406e8aaf03a1 0x36e430879304ca 0x6041d8830b0e85 0x2f4136828307b2) (w 0xcd405680df071e 0x160400482ef127e 0xe0c3cf836f0bd6 0x14b4276850b026e)) (q (w 0x104424f823502ae 0x2b206fc1f70daa 0x16041f580dd017a 0x282056c0a706de) (w 0x11d416a40a1852a 0x2b405080df05d6 0x259c05380db0a7e 0x4d402b81370296))) (q (q (w 0x2cc379814713be 0x1d429c80850032 0x51c0a640578132 0x14e400c8057010b) (w 0x57442886de8033 0x26626d884280af 0x222415480310621 0xe0c30a80990926)) (q (w 0x33422340318872 0x34c29f81fc8143 0x9643ac8360815b 0x15c0ae86ba8167) (w 0x3360d981a480af 0x1bca06dc1ef0611 0x52416840dd8196 0x1ac3d581a300da))))) (q (q (q (q (w 0x3d606d83a081bf 0xbac17689a90ba5 0x2405680df01ea 0x41e06580c7011e) (w 0x171c0b881a701bd 0x1c3c1e9824b0be2 0xed41dc88af13da 0x4c1b18577103a)) (q (w 0x41c06e8389014e 0x5436a834f0f12 0x2405680b90d1e 0x37e04780cb018e) (w 0xcbc1d082eb0ba5 0x23c00480cb06b6 0x37e17880df018e 0x44e45788110a51))) (q (q (w 0x92c2f885c70631 0x44c4f6870f07aa 0xee40fe80110e22 0x20741978041076a) (w 0x1b0c06f836506ce 0x1b543478009015a 0x32c06e81070f12 0xd3c00a80b9018e)) (q (w 0x2b60478389014e 0x10541d082ed0665 0x2b404783c70f26 0x4c046849a81bb) (w 0x1bcc4068041069e 0x1b54347823d01ba 0x96a046c0ad0d62 0x376495831f1352)))) (q (q (q (w 0x37e176832b0741 0x33c033801b015d 0xd9200dc08f015a 0x74033801b0fea) (w 0x36c04780ad019e 0x37c199811f024a 0x234056808f0f26 0x47c1cf869e8037)) (q (w 0x1b0c38880b30e46 0x34c00886fd101a 0xc8c1ee83e105ba 0x19e046801b082a) (w 0x24ac0cb846f01b9 0x324056808f0076 0x1044c0806107ba 0x784199814700c2))) (q (q (w 0x2b420a806705da 0x260200dc01b0192 0xee199804100c2 0x1fd4262815308a1) (w 0x77417887690f56 0xec1c4834f0026 0x1bcc05b80a70242 0x1041d081fd015a)) (q (w 0x6c05d80df0666 0xcbc004403b811e 0x23c00d80b70076 0xd3c00981dc8037) (w 0x1bcc1788389014e 0x6e00d886907c2 0xc2201dc43d0699 0x2c407440618676)))))))) (q (q (q (q (q (q (q (w 0x18408786fc80cf 0xd5c2fd86590b0e 0x1ac401680690672 0x1c44030c2a1002a) (w 0x8d400a86b1004a 0xe44108840804b 0x2360bc88470b3a 0x19c04b820b0de5)) (q (w 0x251408b81150b86 0x2340cf81a1026e 0x824387836f0b02 0x9409a8a351502) (w 0x8d44c881230d1e 0x1a7c00a86b1005a 0x960e286c3023e 0x2c40e980d90de5))) (q (q (w 0xb419d821f0436 0x11bc0c14067852a 0xf3c2ae88df100a 0xdbc1ab858100ce) (w 0x17c08b81150012 0x67c0d08137148a 0xb8c00a86b1005a 0x71401281230d1e)) (q (w 0x7ec0a740678d86 0x23e00a855d11be 0xa040ed83090149 0x87c2d485b504fa) (w 0x208409b808f079e 0xc423859d0072 0xb4033816b02f2 0x1b0c08f80150d62)))) (q (q (q (w 0x71401282e3052a 0x3441e780608073 0xaec0c281830e22 0x941718039025e) (w 0x1b0c0e2811f0d3e 0x3ba012c0150d62 0x4dc02885c30612 0x4940cf87ab0342)) (q (w 0x54358836f0b02 0x440b04039805a 0x87c2e188210202 0xb409b819b0c5e) (w 0x5435886c3023e 0x1c4421b889680c3 0x3bc178853708ae 0x1840d1805103d6))) (q (q (w 0x178409286790dca 0x1c2c1b7858100d2 0x1860b586c3005a 0x29c05880e30de5) (w 0x1ac0d18137043e 0x1604091868f00c2 0xb400a86b106de 0x25e41bd40618d86)) (q (w 0x4dc0a7821f1396 0x422033c06b0346 0x170c00288210612 0x4dc0cd814f043e) (w 0x4e43794005805a 0x45c0778ae10012 0x140d1805100ca 0x18438480670dca))))) (q (q (q (q (w 0x1a3c08f803902ea 0x178409286790246 0x1ac41b7858100d2 0xb4012870b002a) (w 0x1609781330d86 0x170c09483091479 0x68409b86e500a2 0x14046819f0f56)) (q (w 0x1a41b785e10b02 0x1ac4361802d024a 0x16012870b002a 0x1bf408682db0351) (w 0x1ac401186c3021e 0x123201cc06b002a 0x69c0b5865714de 0x87c09b81a3034a))) (q (q (w 0x185401c86f30162 0x17ec2c085870cb2 0xdbc1ab83390706 0x1ac4388874b00d2) (w 0x1a3c08f869f002a 0xd3c009806b0246 0xa1400840398e16 0x1bcc29c80b10d86)) (q (w 0x48c34780150d62 0x20ca030c34f0026 0xdbc41085810caa 0x8c36181db05b2) (w 0x5435880610022 0x1861a7801300d6 0x19601280730af5 0xe603087110072)))) (q (q (q (w 0x1c440d384e50cad 0x194115870b013a 0x18601c81250e22 0x1401681a710c9) (w 0x1c2c03080678d86 0x1b94092867900ca 0x19e2030c7110072 0xe4372812500ce)) (q (w 0x1c2404181ea80cf 0x8142f0858108b2 0x19e4034836f0eae 0x1bcc05884e50dca) (w 0x1c2c115806701f2 0x48c34780150d62 0x1443888039024a 0x186388806500c2))) (q (q (w 0x1142bc805300e1 0x2a424a8155025a 0x8451982430b86 0x160431381f70022) (w 0xce403d81350b16 0x6f40db806906de 0xb4385822b034e 0x14e43618025000a)) (q (w 0x19e401c86e500c2 0x48c092869f0d1e 0x1600a86b1023e 0x4d422c85090a55) (w 0xe6c0d381bd00f6 0xf3c361802d046a 0x12e400280150d62 0x14e4012870b024a)))))) (q (q (q (q (q (w 0x1c2440785788043 0x39c0b689df025a 0x10cc13e8135005e 0x841718295056e) (w 0x1a3c33c82410472 0x48c09283cf0972 0x8d408f869f0736 0x161c03485e1000a)) (q (w 0xb4012870b06ae 0x5435881db028e 0x20c2010c5390d86 0x14aa017c8cf0446) (w 0x142402587f1140e 0x1e34017813501da 0x440ed80210dca 0xd5c2c38125079e))) (q (q (w 0xe6c3618025005a 0x8d400a86b10a72 0x26741104021800a 0x39413e882102d6) (w 0xd5c21985810b0e 0x1b0c15081db06de 0x8438880150d62 0x1e34009811f0d3e)) (q (w 0xc429f87f2805f 0x1d40e287090e16 0x9cc07c87410ae6 0x843888235005e) (w 0x9041e7811f0d3e 0x1ac4091868f0472 0x1e340098005002a 0xa8404c870a805f)))) (q (q (q (w 0x34c3f986c3004a 0x1c44009802f0612 0xbe08f869f0042 0x8ac13d84250ead) (w 0x9401682a10e16 0x8d406980258d86 0x1a7c09280210e22 0x5435883cf023e)) (q (w 0xb6017834f000a 0x195c12182170c05 0x1c2c3a5822b034e 0xaac17a87b705c6) (w 0x1bcc09a870909fa 0x8d407c874100ea 0x1ac409280210e22 0xbc1a78005002a))) (q (q (w 0xbc1a78025005a 0xf3c0108711046a 0x1ac4092811f0d3e 0x223a012c005002a) (w 0xbd427283db026e 0x1d2c188402d8dca 0x1eac00988df02d6 0x1014384802d069e)) (q (w 0xb1407c86f3037a 0x47c00283cf119e 0x940988021025e 0x262009c0150d62) (w 0xc2438587f30976 0xa54009871111be 0xf3c01281bd119e 0x1400a86b1023e))))) (q (q (q (q (w 0xecc52b40058042 0x9ec04c849f0822 0x94c4cc81de8027 0x6c55040218266) (w 0x50c09a40259176 0x13b448540218042 0xb617d82d9017a 0x257a017c2870da1)) (q (w 0x235c25d40318a72 0xe603480318062 0xf62022c03106ad 0x12e01883db0432) (w 0xce2029c031077d 0x52425b40618062 0x19e018817080cb 0x882034c03105ad))) (q (q (w 0xc41b740718062 0x1d6018838280e7 0xf0a03dc0310725 0xc412340838062) (w 0x23e0188756811b 0x100204bc03107b5 0xc432d40998062 0x2a60188410813b)) (q (w 0x1152056c0310add 0xc424240af8062 0x20601880808163 0x9ea059c0310781) (w 0xc41ae40b78062 0x33e018849e8193 0x2f2068c03103c9 0xc400640bd8062)))) (q (q (q (w 0x36601880fc801b 0xb2009c0310025 0xc4017402d8062 0x136018804c805f) (w 0x5a018c0310311 0x11fc0e840178aba 0xc2bb40db802a 0x2a206ec763065e)) (q (w 0xb940a4859d034e 0x15c082806301ba 0x6c27340dd802a 0xcbc0318729010e) (w 0x37629b853f01ba 0x260206fc12f029d 0xcbc4278003007a 0x1c4201ec0dd00c6))) (q (q (w 0x1c9c1eb870f013a 0x21c20d8057083a 0x207426282b9072a 0x125c18483630e52) (w 0xf44c081750a6e 0xc197884f01ba 0x1e42d3409d80c6 0x38e031832f06c6)) (q (w 0x106c073c01b0f4d 0xf404e80e301d3 0xb8c026409d865e 0x1ca41ca8087058a) (w 0x53c098815f07d2 0x281c40280450b8e 0x5d429b897f0b3a 0xc2404e80031302))))))) (q (q (q (q (q (q (w 0x18c197884f092e 0xd1c074404d81ba 0x1ca401e804d05de 0xf6031832f06c6) (w 0x1fd42d380f50835 0xcbc0318363000e 0x494026c105007a 0x38e5038804813b)) (q (w 0x2740e2859d00da 0xcbc29b897f01ba 0x38e071859c813b 0x35402780e7010d) (w 0x3744bf80e3098a 0xd8c18481470a6e 0xc394803d0aee 0x18c197810500b2))) (q (q (w 0x13c0dd806c809f 0x5d40c68042809f 0x10c418807680b3 0x13c2021c06300b2) (w 0x1e40e840778e4e 0x654229813d08ee 0x15dc1b180590086 0xc240a3803d0006)) (q (w 0x2740318105065e 0x4843424003809e 0x1b5406782350a62 0xdf403b811d00ae) (w 0x27429f853706c6 0x16744bf80dd140e 0x18c19781050006 0x1b0a001c04f009a)))) (q (q (q (w 0x1d2c388869f08ba 0x2b439887e2807b 0x1360a484e88087 0x13e501874500f5) (w 0x3a02cc3271299 0x10e414c87450ffa 0x2a403d80730162 0x1cf203bc4630e3e)) (q (w 0x22ba043c17901be 0x201204ec15b1222 0xb0a056c46f06e6 0x58c56340d582fa) (w 0x10ca06ec1a3034a 0x2c39240df80ae 0xae05a802a8017 0x2d611a83f50a61))) (q (q (w 0x14a071c1bb1519 0x5a435f4053853a 0xf63f9803c81cf 0x4a074c0dd0585) (w 0x1c2c009c711053a 0x3be12f819081db 0x3a2006c5990019 0x120a074c14901aa)) (q (w 0x6cc3e940f58496 0x314236800900c6 0x6c4006406385fe 0x7fa062c299052e) (w 0x2a1c3e940f987c2 0x4160a380e681fb 0x9f2062c0c501a1 0x8fc005410782da))))) (q (q (q (q (w 0x8d4021400b81f6 0xc1c0ff8095026e 0x312021c0a11096 0x1acc0ed8463047e) (w 0x160403085c10e26 0x126424540c580e6 0x22a406440fb82da 0x19141d682750916)) (q (w 0xa5c14c857d0c46 0x122a064c0730ffa 0x13a084c16d0302 0x2c4064815902a2) (w 0x1dda027c439019e 0x6c4033410d828e 0x94c0f1410f8476 0xc6422c89328227))) (q (q (w 0x23e14e808f016e 0xf92023c0470995 0x56c04e8911091e 0x69c11a80ac813b) (w 0x9740fc40ad8632 0x2b6056871e816f 0x10e40278109001d 0x45627687a08213)) (q (w 0x173a03bc10900ed 0xe3c0164109857a 0x45e08d86a4805b 0xf2c488887105dd) (w 0x42448785308233 0x6d4058410987fe 0x544006411f8cf2 0x2c42e18299052e)))) (q (q (q (w 0x76c02285b1019e 0x40608087a6801b 0x2b2091c0e5080d 0x21d2056c0610b82) (w 0xf242ce809f00f2 0x75404381370176 0x1bc00e8a3300e2 0x104c07287a7014e)) (q (w 0x14dc1a5816b0366 0x16c4109800500d6 0x1c5a037c1db008a 0xa5c409409f818a) (w 0x33c09d807f0356 0x16c42e18a330162 0x1842e0810f008a 0x1c2c372805900ff))) (q (q (w 0x27c21c84dd0f4a 0x185403987fd0426 0x1c4a04fc1db00ea 0x1d430a864f00ee) (w 0x71a03bc0730ffa 0xe24276807f07ea 0x137426c80590de6 0x1b9437e84fd0776)) (q (w 0x27c28a80770e12 0x150c03785370daa 0x1cc3fe8213000a 0x1b0c0ed80750c2a) (w 0x39407b80de80b3 0x107450f406f800a 0xd541d584dd0646 0x1b543a5871109fa)))))) (q (q (q (q (q (w 0x1cc3fe800500de 0x1b0c0ed80750c2a 0x131c051406f80b2 0x68c3fa85a70222) (w 0x30c1e480410066 0x1c40ea8087026e 0x46c08e80a7003a 0x39414a80570f4e)) (q (w 0x5ac0d9841304fa 0x84c002806b0696 0x76c02285870b62 0x134c03780590d86) (w 0x1d430a805900de 0x1704068870e80b3 0x1436a406f80c2 0x1a4c14d811680e3))) (q (q (w 0x1104006823f00de 0x961fa802480ef 0x39420984871365 0x2afc01680a70f4e) (w 0x17ec10980250de6 0x1cc3fe81db0072 0x1a3a012c441001a 0x1b94016c8490f76)) (q (w 0x3411e80610c4e 0x84c05a870b08b2 0x1fe0128441001a 0x1164372802d0e15) (w 0x1bcc2c684ed0a56 0x189c134802500fe 0x8d403987fd00c2 0x1dc220800d047a)))) (q (q (q (w 0x9602c80710d86 0x6d40b586870341 0x1c4438f881b034e 0x1436a870b03b6) (w 0x44012c6c3004a 0x2c53d8710805b 0xb4361821300e2 0x94076400b800a)) (q (w 0x2c28a802d0d86 0x20cc3d3400b80e2 0x69c4c1402580d6 0x1d94231802d826e) (w 0x10e4007804e80b3 0x1bc14c80590e2e 0x1c40008543095e 0x185432780450b62))) (q (q (w 0x76c03987fd00ea 0x1c403b800b0d86 0x3a02cc0110d86 0xb4058400f820e) (w 0x1142d880010b86 0x324007402d8016 0x193c02285870872 0x1ff40ed80750c2a)) (q (w 0x1a82007c23b00e6 0x46c3ed86090a6e 0x150c257800f0d22 0x16402285870a2a) (w 0x1c4016823d0016 0x64a016c0110d86 0x4dc28485c3046a 0x51c4ef8453026a))))) (q (q (q (q (w 0xb4008846f0002 0x2c36180450b62 0xa74388400180b2 0x1436186d500de) (w 0x3c38c402d8002 0x69c0b58380801f 0x3e007871f1036 0x170418c804f0019)) (q (w 0x3c03a861500c2 0x84c36181db00e2 0x1454000800b095e 0x11c0c1400d805a) (w 0x454450400f8382 0x132c248834304da 0x11e08482e906ee 0x1b92027c0010e21))) (q (q (w 0x25f4028802b028a 0x167c0a789830346 0xc2401c85e1008e 0x170418c82350cb2) (w 0x34007836900c2 0x60c0b5842d01ca 0x69c005802d11be 0xa7400082130e3e)) (q (w 0x1a3c03886c3009e 0x1b0c038804f00a6 0x1b0c0568710801b 0x3400580710002) (w 0xc64388400f805a 0x403085c100e2 0x299c0ad402b8d86 0x241415e809105de)))) (q (q (q (w 0xac11a8aaf0326 0x34005802d0002 0x2e3588001801e 0x1e9c03580f103b1) (w 0x21a419780cc801b 0x4dc178800f8e7a 0x13f43968055088a 0x1ac38587090e1e)) (q (w 0x32015c0730c9e 0x27ac057400d833a 0x3434780cb0496 0xb600286d50236) (w 0xb400883090079 0x1c3c39680610cb2 0xae015800b0e16 0x40a380e70d61))) (q (q (w 0x9f4361402d8056 0xa5403485c10b66 0x28c512811103a6 0x169c26387f501ba) (w 0xe940d380790256 0x68c05c816b0066 0x1f4c39e883301fa 0x524172806501d2)) (q (w 0xac016806b0016 0x22144d9402b800a 0x1cc3fe80390bf6 0xb61c780750c2a) (w 0x6e41be804900b9 0x3417680290256 0x32c08c83130796 0x3ac09a8435000a))))))))) (q (q (q (q (q (q (q (w 0x2f2014c537016e 0x29c05c822713e2 0x1043d381a51022 0x1bcc2ca8577006e) (w 0x10d413485370052 0x404004402980d6 0xabc001c0030f22 0x2c21a8029007b)) (q (w 0x1b40d740298056 0x22c4271852e808f 0x2fc1fd823107ca 0xef4095862b04be) (w 0x1d8c004800d0eea 0x1ac00281c90196 0x13da006c4350006 0xec09582bd0856))) (q (q (w 0x69400d80b90452 0xcb43d3817b02ce 0xdc0238041006a 0x342bb8595000e) (w 0x44001843d08f6 0xa4035800b086a 0x36a003c02b000a 0x1cf40ba83a500f2)) (q (w 0x2c0a487d30346 0x442006c00700d6 0x169c09580a302f6 0xcc03c87f5098e) (w 0x68c39e80fd074a 0x3bc0328833034a 0x2c0a4801100d6 0x140158007001a)))) (q (q (q (w 0x25ec40887c0800f 0x11b42bb88cb0082 0x22006c0070a6e 0xd8c09a832d0226) (w 0x5c1f9837701c6 0x362368007001a 0x9c09583f90135 0x32c3b183bd01e6)) (q (w 0x4aa00bc2ef00d6 0x5e412880f108ce 0x4d400b898b0012 0x1d8c3ba8025027e) (w 0x1ac00380050196 0x1bf200bc46d0006 0xc8c36184fd005a 0x9e23686f30aee))) (q (q (w 0x32c3ba8421002d 0x1c33e806b004e 0x5e005846d0006 0x2c00b846d0079) (w 0xabc00680aa802f 0x5c21a80b70006 0x2c003834f00d6 0x4d40dd8046801b)) (q (w 0x2200bc007035a 0x4aa013c8cb0392 0x1d8c211819d077a 0xbba014c06b0196) (w 0xcb41e6801b059a 0xa401b85770f4e 0x10f40018027002e 0x1ac003800508da))))) (q (q (q (q (w 0x174a001c00b001a 0x23f454e859d098a 0x1c0a38777085e 0x3600580030292) (w 0x27cc03385e70b81 0x29c05c81a705e2 0x1ac01281a3001e 0xb9418480630de6)) (q (w 0x3417382350292 0x3e00580070006 0x1f4406e835f031d 0x3c237804d1402) (w 0xc0a4800d05ce 0x7a2001c0070016 0xc1c06583010f1e 0x28406583d10292))) (q (q (w 0xc0402140078006 0x435880030e12 0x8d402d811e801b 0x193c0068a3101d2) (w 0x1c060870f00e6 0x1b5400086b10196 0x92c0e5400d800a 0x19e409089ed0d1e)) (q (w 0x41438783af0e5a 0x1436a80010d62 0x18432486270dca 0xc385800d0de6) (w 0x1c7c259808e801f 0x1bf41f585370e22 0xf44053803f0166 0x13f404b8445026e)))) (q (q (q (w 0x1b54361870905ea 0x170400186e5000a 0x193c01c85ef00c2 0x21400086b100e6) (w 0x34379800f0182 0xc00086b10e16 0x3e4a280e8801b 0x48434f80f50d1d)) (q (w 0x171c1d78679023a 0x1c3c03d80450c5a 0x1b9400286d50d86 0x4400940178006) (w 0x145400286d50d86 0x4e385800d002e 0x1d2c3c086130915 0x69c0b580110e22))) (q (q (w 0x17c2ce84370fa6 0x31c0658009118e 0x1b0c0328149001e 0x1ac400180050daa) (w 0x36009800d0002 0x3e0018301000d 0x1ac2009c0c7088d 0x342378001021a)) (q (w 0x1c44085868e8003 0x170436186d50e1e 0xa6c13f4017800a 0x1b5434f8081014a) (w 0x2e408d85370d86 0x1842e0800b000a 0x238200dc0450b0e 0x12240d3819f0922)))))) (q (q (q (q (q (w 0x117c19280b102d6 0x13f434786fd0496 0x1b54372870f0e12 0x34002801b0a6e) (w 0xc03d882d0016 0x36423084448037 0xbd42de80fb066e 0x1c4427e829d011a)) (q (w 0x1b54372870f0e12 0x1400786f30d86 0x18432c85c10016 0xc03d882d0e8a) (w 0x46c02b843e804b 0x18400d8025002e 0x384138401b800a 0x28c407c83e501aa))) (q (q (w 0x225422b814d0196 0x140058149028e 0x6e006801b0006 0x4c012c0c10011) (w 0x260a014c01b004f 0xbd40d3844b026e 0x1c2427e87110e3e 0xa419f86c30dca)) (q (w 0x1bcc03d874500e2 0x40018537001e 0x3e00d800d0016 0xe141f385270ed5) (w 0x664071876f0eda 0xe640ff81350f2a 0x212c08980f1012a 0xc0658007033a)))) (q (q (q (w 0x2c00980b70002 0xa608e801b001a 0x9e00d80270015 0x1b94384803f0df9) (w 0x17bc013819d014e 0x3c01486f30072 0x3e00d80010006 0x2414d81230f61)) (q (w 0x1b5406086c30d3e 0x1405c816f03a6 0x6c007800b0026 0x212c0498256804f) (w 0xc00280cb000e 0x13f422540078026 0x69c11a8a19026e 0x1ec05480cf0e8a))) (q (q (w 0x1c24379829b05ea 0x1b5436186e50d3e 0x2c0018005000e 0x6c0008027001e) (w 0x5a001c3090003 0x400880610236 0x1a3c0e98946800f 0xa6c07a8235080e)) (q (w 0x1c34f8081014a 0x1704038870f0d86 0xc005800500c2 0xe7419f8278800f) (w 0xc640d38235035e 0xc04480710e3e 0x1704006800b0002 0x44388800700c2))))) (q (q (q (q (w 0x14fc000c6c30002 0x1e08180008007 0x2005c0ff0001 0xa4c000400d8a72) (w 0x460698000801f 0x2009c1730001 0x1ebc000401782ee 0x9e3f080008037)) (q (w 0x2014c8250001 0x2184000402b83e2 0xce2e28000805b 0x201ac7b30001) (w 0x35c00040378fda 0xee0ef80008073 0x201ec5110001 0x1e8c000403f892e))) (q (q (w 0x8e01180008083 0x200cc0190001 0x4fc01d40018042 0x94c01d402184ba) (w 0x84009819b026a 0x4c00080408043 0x7401487a68003 0xfc4fb88cb003e)) (q (w 0x76011800300d6 0xbd41dd838f0095 0x1ac438486fd0dca 0x7403985eb0ffa) (w 0x4401180030de6 0x2e44f980bc803b 0x1bcc00d87a7014e 0x8c21a80110dfa)))) (q (q (q (w 0x111428b80988037 0x10e43a2838f0106 0xbd437e807b0022 0x1c3c37286f30e12) (w 0x7401180030036 0x5c01087948037 0x7e01b8278802f 0x3c14a80a90da9)) (q (w 0xd4016803d034e 0x8b40124021802a 0x6c00e80170042 0x8c21a8594802f) (w 0x69c43c81a08043 0x8c010802f0162 0x2c00380e5002a 0x7c0008011046a))) (q (q (w 0xc00b80070016 0x33a000c01b003a 0x18ca00ac6d5047e 0x219a00bc6df004e) (w 0x127404e802b0116 0x6ec4bd83a304de 0xe409a818f1552 0x34008814706b2)) (q (w 0x20bc015401b8002 0x2200ec06b0f4e 0x1c000801300fa 0x1d2c12140078016) (w 0x8ac3858679036a 0x1b540308627023a 0x1c2c328869e8013 0x1b5400487f30e22))))))) (q (q (q (w 0x3403086590006 0x4cc0098007003a 0x40118019000a 0x202401940058022) (w 0x14099801b025e 0xa5400a86b08013 0xc43b286ae8017 0x2c00781d3002e)) (q (w 0x16c4006871109de 0x1bcc03987fd008a 0x67c09b870f0006 0x8c00c80130376) (w 0x4cc003801b0012 0x1401180010032 0x51c52e40038022 0x6400987d300d6))) (w 0x400181490046 0x22 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),(R Z2271 u112 112),Z3773⟩,⟨(R u1 Z423 1),(R Z1471 u61 61),(R Z2699 u114 114),Z3916⟩,⟨(R u79 Z657 79),Z1790,Z2994,Z4129⟩,⟨(R u18 Z1089 18),Z2053,Z3333,(R u18 Z1089 18)⟩⟩,⟨⟨Z146,(R Z1367 u59 59),Z2348,Z3813⟩,⟨(R Z507 u66 66),Z1510,Z2793,Z3955⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1839 98),Z3111,Z4165⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2112 u97 97),Z3517,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),Z1402,Z2594,Z3847⟩,⟨(R u79 Z550 79),Z1548,Z2898,Z4055⟩,⟨(R u87 Z950 87),(R u98 Z1936 98),(R u125 (R Z3175 u117 117) 125),(R u87 Z950 87)⟩,⟨(R u87 Z1215 87),(R u98 Z2160 98),Z3614,(R u87 Z1215 87)⟩⟩,⟨⟨(R u79 Z341 79),Z1432,Z2655,Z3879⟩,⟨(R u80 Z610 80),(R u80 Z1649 80),(R u125 Z2945 125),Z4103⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z1000 82)⟩,⟨Z1262,Z2211,Z3686,Z1262⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1328 82),Z2283,Z3789⟩,⟨(R u65 Z441 65),(R u125 Z1482 125),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3925⟩,⟨Z669,(R Z1796 u97 97),Z3004,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u82 Z1109 82),Z2064,Z3341,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1381,Z2375,Z3827⟩,⟨Z515,Z1520,(R (R Z2801 u114 114) u117 117),Z4034⟩,⟨(R u80 Z817 80),(R Z1874 u33 33),(R (R Z3118 u123 123) u128 128),(R u80 Z817 80)⟩,⟨Z1196,Z2117,Z3574,Z1196⟩⟩,⟨⟨Z289,Z1410,(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u79 Z556 79),(R u63 Z1557 63),(R (R Z2907 u119 119) u128 128),Z4062⟩,⟨(R u87 Z961 87),(R u98 Z1943 98),(R Z3198 u61 61),(R u87 Z961 87)⟩,⟨Z1223,Z2171,Z3620,Z1223⟩⟩,⟨⟨(R u87 Z345 87),Z1441,(R Z2670 u50 50),Z3883⟩,⟨Z627,(R u98 Z1735 98),(R u125 Z2957 125),Z4110⟩,⟨(R u82 Z1011 82),Z2011,(R u63 Z3265 63),(R u82 Z1011 82)⟩,⟨Z1273,(R (R Z2222 u111 111) u123 123),Z3718,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1337,(R Z2302 u61 61),Z3800⟩,⟨(R u65 Z449 65),(R u125 Z1493 125),Z2753,Z3934⟩,⟨Z722,(R u34 Z1813 34),(R Z3016 u114 114),(R (R Z4140 u48 48) u112 112)⟩,⟨(R u82 Z1120 82),Z2083,Z3437,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2394 63),Z3832⟩,⟨Z522,Z1532,Z2871,(R (R Z4041 u48 48) u112 112)⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u117 117),(R (R Z3122 u123 123) u128 128),(R u82 Z907 82)⟩,⟨Z1200,(R u34 Z2128 34),Z3579,Z1200⟩⟩,⟨⟨Z300,Z1423,(R (R Z2641 u119 119) u123 123),Z3862⟩,⟨Z573,(R Z1627 u16 16),Z2912,Z4068⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u125 Z3208 125),(R u18 Z971 18)⟩,⟨Z1234,(R Z2191 u59 59),Z3641,Z1234⟩⟩,⟨⟨(R Z377 u16 16),Z1446,Z2679,Z3901⟩,⟨(R u79 Z645 79),Z1746,Z2968,Z4114⟩,⟨(R (R Z1044 u17 17) u23 23),Z2021,(R u63 Z3271 63),(R (R Z1044 u17 17) u23 23)⟩,⟨(R Z1285 u81 81),Z2233,Z3724,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1355,(R u125 Z2322 125),Z3806⟩,⟨Z471,Z1502,(R u53 Z2762 53),Z3946⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1828 98),(R Z3092 u59 59),Z4157⟩,⟨(R u87 Z1161 87),Z2094,Z3493,(R u87 Z1161 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1397,(R u53 Z2499 53),Z3839⟩,⟨(R u79 Z544 79),Z1540,(R Z2882 u55 55),Z4049⟩,⟨Z926,(R u34 Z1911 34),(R u127 (R u125 Z3154 125) 127),Z926⟩,⟨(R u87 Z1211 87),(R u98 Z2151 98),Z3594,(R u87 Z1211 87)⟩⟩,⟨⟨Z330,Z1427,Z2647,Z3873⟩,⟨Z594,(R Z1631 u16 16),(R (R Z2934 u59 59) u61 61),Z4075⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),(R u125 Z3212 125),(R u18 Z983 18)⟩,⟨Z1247,(R Z2196 u59 59),Z3680,Z1247⟩⟩,⟨⟨(R u80 Z399 80),Z1458,Z2690,(R (R Z3909 u48 48) u112 112)⟩,⟨Z650,Z1777,Z2978,Z4122⟩,⟨(R (R Z1074 u81 81) u117 117),Z2041,Z3325,(R (R Z1074 u81 81) u117 117)⟩,⟨(R u18 Z1293 18),Z2258,Z3738,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R Z2275 u112 112),Z3784⟩,⟨(R u1 Z424 1),(R Z1473 u61 61),(R u53 Z2706 53),Z3917⟩,⟨(R u79 Z658 79),Z1791,Z2995,Z4130⟩,⟨(R u82 Z1103 82),Z2056,Z3335,(R u82 Z1103 82)⟩⟩,⟨⟨Z158,Z1369,Z2362,Z3817⟩,⟨(R Z509 u66 66),Z1513,Z2794,Z3957⟩,⟨(R u80 (R u79 Z809 79) 80),Z1852,Z3112,Z4166⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2114 u97 97),Z3524,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨Z244,Z1404,Z2610,Z3848⟩,⟨(R u79 Z551 79),Z1550,Z2901,(R (R Z4056 u48 48) u112 112)⟩,⟨Z951,(R u98 Z1937 98),Z3177,Z951⟩,⟨(R u87 Z1216 87),(R u98 Z2161 98),Z3615,(R u87 Z1216 87)⟩⟩,⟨⟨(R u87 Z342 87),Z1433,Z2656,Z3880⟩,⟨Z615,(R (R Z1654 u95 95) u128 128),Z2948,Z4104⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3236 63),(R u82 Z1007 82)⟩,⟨Z1264,(R (R Z2217 u111 111) u123 123),Z3688,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),(R Z2297 u61 61),Z3791⟩,⟨(R u65 Z443 65),Z1490,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3928⟩,⟨Z677,(R u34 Z1801 34),Z3007,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u82 Z1113 82),Z2067,Z3397,(R u82 Z1113 82)⟩⟩,⟨⟨Z194,(R Z1388 u95 95),(R Z2376 u112 112),Z3828⟩,⟨Z516,Z1527,(R (R Z2802 u114 114) u117 117),Z4035⟩,⟨(R (R u80 Z829 80) u112 112),Z1880,(R (R Z3119 u123 123) u128 128),(R (R u80 Z829 80) u112 112)⟩,⟨Z1197,(R u34 Z2122 34),Z3575,Z1197⟩⟩,⟨⟨(R Z295 u66 66),Z1413,(R (R Z2620 u55 55) u59 59),Z3859⟩,⟨(R u79 Z557 79),(R u63 Z1560 63),(R (R Z2909 u119 119) u128 128),Z4063⟩,⟨(R u87 Z962 87),(R u98 Z1948 98),(R Z3199 u61 61),(R u87 Z962 87)⟩,⟨Z1224,Z2172,Z3632,Z1224⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z1443,(R Z2671 u50 50),Z3884⟩,⟨Z628,(R u98 Z1736 98),(R Z2962 u123 123),Z4111⟩,⟨Z1023,Z2014,(R u63 Z3266 63),Z1023⟩,⟨Z1274,Z2223,Z3719,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,(R u125 Z2310 125),Z3801⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),(R u53 Z2755 53),Z3938⟩,⟨(R u80 (R u79 Z751 79) 80),Z1824,(R Z3017 u114 114),Z4154⟩,⟨Z1126,(R Z2086 u33 33),Z3488,Z1126⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3833⟩,⟨(R u79 Z539 79),Z1534,Z2878,Z4044⟩,⟨(R u82 Z910 82),(R (R Z1903 u97 97) u117 117),(R Z3123 u128 128),(R u82 Z910 82)⟩,⟨Z1201,(R u34 Z2134 34),Z3589,Z1201⟩⟩,⟨⟨Z304,Z1424,(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨(R Z586 u16 16),Z1628,Z2920,Z4069⟩,⟨(R u18 Z972 18),(R Z1981 u55 55),(R u125 Z3209 125),(R u18 Z972 18)⟩,⟨Z1235,Z2192,Z3658,Z1235⟩⟩,⟨⟨(R Z378 u16 16),Z1447,Z2680,Z3902⟩,⟨(R u79 Z646 79),Z1752,Z2971,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u87 Z1051 87),Z2027,(R u63 Z3273 63),(R u87 Z1051 87)⟩,⟨(R Z1286 u81 81),Z2252,Z3733,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1363 u59 59),(R Z2324 u111 111),Z3808⟩,⟨Z501,Z1503,Z2767,Z3949⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1829 98),(R Z3093 u59 59),Z4162⟩,⟨(R u87 Z1167 87),Z2103,Z3495,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1399,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3840⟩,⟨(R u79 Z545 79),Z1541,(R Z2883 u55 55),Z4050⟩,⟨Z937,(R u34 Z1916 34),(R u127 (R u125 Z3162 125) 127),Z937⟩,⟨(R u87 Z1212 87),(R u98 Z2154 98),Z3595,(R u87 Z1212 87)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1428,Z2652,Z3874⟩,⟨(R u80 Z597 80),(R Z1632 u16 16),(R (R Z2935 u59 59) u61 61),Z4076⟩,⟨(R u18 Z985 18),Z1985,(R u125 Z3213 125),(R u18 Z985 18)⟩,⟨Z1248,Z2198,Z3682,Z1248⟩⟩,⟨⟨Z402,Z1464,Z2691,Z3912⟩,⟨Z652,Z1778,(R Z2989 u50 50),Z4123⟩,⟨Z1076,Z2043,Z3327,Z1076⟩,⟨(R u18 Z1297 18),Z2259,Z3739,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),Z2276,Z3786⟩,⟨(R u65 Z434 65),Z1478,(R u53 Z2710 53),Z3923⟩,⟨(R u79 Z659 79),(R Z1794 u97 97),Z3001,Z4131⟩,⟨(R u82 Z1107 82),(R Z2059 u112 112),Z3337,(R u82 Z1107 82)⟩⟩,⟨⟨Z159,Z1370,Z2364,Z3823⟩,⟨(R Z511 u66 66),Z1516,Z2795,Z3959⟩,⟨(R u80 (R u79 Z811 79) 80),(R u53 Z1866 53),Z3113,Z4167⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2115 u97 97),Z3553,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1406,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨Z554,Z1551,Z2904,Z4059⟩,⟨Z952,(R u98 Z1938 98),Z3194,Z952⟩,⟨(R u87 Z1217 87),Z2166,Z3616,(R u87 Z1217 87)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1436,Z2664,Z3881⟩,⟨Z618,(R u34 Z1719 34),(R u125 Z2955 125),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3246 63),(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2219 u111 111) u123 123),Z3706,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1331 82),(R Z2299 u61 61),Z3792⟩,⟨(R u65 Z446 65),(R u125 Z1491 125),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3930⟩,⟨Z680,(R u34 Z1802 34),(R Z3012 u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u82 Z1114 82),Z2070,Z3399,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3829⟩,⟨Z520,Z1528,(R (R Z2804 u114 114) u117 117),Z4038⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1882,(R (R Z3120 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1198,(R u34 Z2125 34),Z3577,Z1198⟩⟩,⟨⟨(R Z296 u66 66),Z1414,Z2624,Z3860⟩,⟨Z558,(R u63 Z1566 63),(R (R Z2910 u119 119) u128 128),Z4064⟩,⟨Z963,(R u98 Z1949 98),(R Z3200 u61 61),Z963⟩,⟨Z1226,Z2177,Z3635,Z1226⟩⟩,⟨⟨Z353,Z1444,(R Z2673 u50 50),Z3885⟩,⟨Z637,(R u98 Z1739 98),Z2965,Z4112⟩,⟨(R u53 Z1032 53),Z2017,(R u63 Z3268 63),(R u53 Z1032 53)⟩,⟨Z1277,Z2226,Z3721,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1343,(R u125 Z2319 125),Z3803⟩,⟨(R u65 Z452 65),Z1500,(R u53 Z2757 53),Z3939⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1826 98),Z3071,Z4155⟩,⟨(R u87 Z1156 87),Z2091,Z3489,(R u87 Z1156 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R u63 Z2399 63),Z3835⟩,⟨Z542,Z1538,(R Z2880 u55 55),Z4046⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1905,(R u127 (R u125 Z3151 125) 127),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,(R u98 Z2145 98),Z3591,Z1202⟩⟩,⟨⟨Z307,Z1425,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨(R Z588 u16 16),(R Z1629 u16 16),Z2921,(R (R Z4070 u48 48) u112 112)⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),(R u125 Z3210 125),(R u18 Z974 18)⟩,⟨Z1236,(R Z2193 u59 59),Z3665,Z1236⟩⟩,⟨⟨(R u80 Z388 80),Z1452,Z2681,Z3903⟩,⟨(R u79 Z647 79),Z1763,Z2972,Z4120⟩,⟨(R u87 Z1052 87),Z2030,Z3317,(R u87 Z1052 87)⟩,⟨(R Z1287 u81 81),Z2253,Z3735,(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1364 u59 59),Z2329,Z3809⟩,⟨Z504,Z1504,Z2768,Z3951⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1836 98),(R Z3094 u59 59),Z4163⟩,⟨(R (R u87 Z1176 87) u95 95),Z2106,Z3496,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1400,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3841⟩,⟨Z547,Z1542,(R Z2884 u55 55),Z4053⟩,⟨(R (R Z940 u17 17) u23 23),(R u34 Z1922 34),(R u127 (R u125 Z3163 125) 127),(R (R Z940 u17 17) u23 23)⟩,⟨(R u87 Z1213 87),(R u98 Z2157 98),Z3596,(R u87 Z1213 87)⟩⟩,⟨⟨(R u87 Z336 87),Z1429,Z2653,Z3875⟩,⟨(R u80 Z598 80),(R u80 Z1644 80),(R (R Z2938 u59 59) u61 61),Z4077⟩,⟨(R u82 Z997 82),Z1988,Z3221,(R u82 Z997 82)⟩,⟨Z1254,Z2200,Z3683,Z1254⟩⟩,⟨⟨Z406,(R Z1469 u61 61),(R Z2696 u114 114),Z3914⟩,⟨Z653,Z1780,(R Z2991 u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u18 Z1081 18),Z2044,Z3328,(R u18 Z1081 18)⟩,⟨(R u18 Z1299 18),Z2265,Z3756,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),Z2281,Z3787⟩,⟨(R u65 Z437 65),(R u125 Z1480 125),(R u53 Z2719 53),Z3924⟩,⟨(R u79 Z660 79),(R Z1795 u97 97),Z3003,Z4132⟩,⟨(R u82 Z1108 82),(R Z2063 u112 112),Z3339,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1375,Z2374,Z3826⟩,⟨Z512,Z1519,Z2799,Z3960⟩,⟨(R u80 Z815 80),(R u53 Z1868 53),Z3117,(R u80 Z815 80)⟩,⟨Z1182,(R Z2116 u97 97),Z3572,Z1182⟩⟩,⟨⟨Z261,Z1407,(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R u79 Z555 79),Z1552,(R (R Z2906 u119 119) u128 128),Z4061⟩,⟨(R u87 Z960 87),(R u98 Z1942 98),Z3197,(R u87 Z960 87)⟩,⟨(R u87 Z1218 87),Z2170,Z3619,(R u87 Z1218 87)⟩⟩,⟨⟨(R u79 Z344 79),Z1438,Z2665,Z3882⟩,⟨Z624,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u125 Z2956 125),Z4108⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u82 Z1010 82)⟩,⟨Z1267,(R (R Z2221 u111 111) u123 123),Z3716,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1332 82),(R Z2300 u61 61),Z3794⟩,⟨(R u65 Z447 65),(R u125 Z1492 125),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u80 Z709 80),(R u34 Z1811 34),(R Z3015 u114 114),(R (R Z4139 u48 48) u112 112)⟩,⟨(R u82 Z1115 82),Z2076,Z3436,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),(R Z2381 u112 112),Z3830⟩,⟨Z521,Z1530,Z2859,Z4040⟩,⟨(R u82 Z906 82),Z1893,(R Z3121 u123 123),(R u82 Z906 82)⟩,⟨Z1199,(R u34 Z2126 34),Z3578,Z1199⟩⟩,⟨⟨(R Z299 u66 66),Z1421,Z2630,Z3861⟩,⟨Z562,Z1606,(R Z2911 u128 128),Z4067⟩,⟨(R Z967 u81 81),Z1958,(R Z3201 u61 61),(R Z967 u81 81)⟩,⟨Z1227,Z2183,Z3639,Z1227⟩⟩,⟨⟨(R Z375 u16 16),Z1445,Z2678,Z3886⟩,⟨Z638,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2966,Z4113⟩,⟨(R u53 Z1043 53),Z2018,(R u63 Z3269 63),(R u53 Z1043 53)⟩,⟨(R Z1283 u81 81),Z2231,Z3722,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1346,(R u125 Z2321 125),Z3805⟩,⟨Z455,Z1501,(R u53 Z2761 53),Z3945⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1827 98),Z3085,Z4156⟩,⟨(R u87 Z1158 87),Z2093,Z3491,(R u87 Z1158 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1395,Z2488,Z3837⟩,⟨(R u79 Z543 79),Z1539,(R Z2881 u55 55),Z4048⟩,⟨Z917,(R u34 Z1910 34),(R u127 (R u125 Z3153 125) 127),Z917⟩,⟨(R u87 Z1210 87),(R u98 Z2148 98),Z3593,(R u87 Z1210 87)⟩⟩,⟨⟨(R u87 Z329 87),Z1426,(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R Z590 u16 16),(R Z1630 u16 16),(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),(R u125 Z3211 125),(R u18 Z981 18)⟩,⟨Z1242,(R Z2195 u59 59),Z3670,Z1242⟩⟩,⟨⟨Z395,Z1455,Z2682,Z3906⟩,⟨(R u79 Z648 79),Z1765,Z2977,Z4121⟩,⟨(R u87 Z1063 87),Z2040,Z3318,(R u87 Z1063 87)⟩,⟨Z1288,Z2257,Z3737,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1366 u59 59),Z2339,Z3810⟩,⟨(R Z506 u66 66),Z1507,(R Z2779 u50 50),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1837 98),(R Z3096 u59 59),Z4164⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2111 u97 97),Z3498,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),Z1401,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3845⟩,⟨Z548,Z1546,Z2897,Z4054⟩,⟨(R u87 Z948 87),(R u98 Z1932 98),(R u127 (R u125 Z3166 125) 127),(R u87 Z948 87)⟩,⟨(R u87 Z1214 87),(R u98 Z2158 98),Z3613,(R u87 Z1214 87)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1430,Z2654,Z3877⟩,⟨(R u80 Z604 80),(R u80 Z1646 80),(R u125 Z2943 125),Z4078⟩,⟨(R u82 Z998 82),Z1991,(R Z3229 u128 128),(R u82 Z998 82)⟩,⟨(R Z1256 u17 17),Z2205,Z3684,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1470 u61 61),(R Z2697 u114 114),Z3915⟩,⟨(R u79 Z656 79),Z1789,Z2992,Z4127⟩,⟨(R u18 Z1083 18),Z2047,Z3331,(R u18 Z1083 18)⟩,⟨(R u18 Z1303 18),Z2269,Z3763,(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
