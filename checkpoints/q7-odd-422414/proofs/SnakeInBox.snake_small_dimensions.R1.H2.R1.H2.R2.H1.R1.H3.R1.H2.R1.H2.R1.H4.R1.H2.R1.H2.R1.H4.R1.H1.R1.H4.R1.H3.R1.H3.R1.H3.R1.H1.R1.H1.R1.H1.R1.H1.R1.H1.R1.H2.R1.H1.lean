import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2501440 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686285) (lf 14363025554) (lf 16779231454)) (node (lf 25839664226311) (lf 2007221) (lf 9150562459341049888920) (lf 3162443)) (node (lf 100615582834835) (lf 14228750536) (lf 128108608643271) (lf 3473791)) (node (lf 1417385) (lf 15906513101) (lf 131957301805228) (lf 131956831289446))) (node (node (lf 10134610055) (lf 97318524477583) (lf 48934106488855) (lf 3244303)) (node (lf 927837190414786694) (lf 16711606441) (lf 6510321693) (lf 3440993)) (node (lf 119307280490633) (lf 127008023109831) (lf 66528037642281) (lf 102264782405656)) (node (lf 127005875364007) (lf 114912858267791) (lf 132506722107568) (lf 127005875364007))) (node (node (lf 1138699) (lf 7583703081) (lf 9076798001593970114710) (lf 3309867)) (node (lf 1204243) (lf 138001394393259) (lf 1843297) (lf 3309933)) (node (lf 102264984453258) (lf 15638012103) (lf 59930565173323) (lf 1753174)) (node (lf 1384585) (lf 62127843434513) (lf 136905641074869) (lf 1384585))) (node (node (lf 13624500363) (lf 3691421747) (lf 123709622509781) (lf 3350935)) (node (lf 86321931657363) (lf 499765) (lf 1013431976714764496) (lf 3408249)) (node (lf 2214830097) (lf 113813212455051) (lf 1126029664986939562) (lf 131953878499386)) (node (lf 102816082649227) (lf 123709085556881) (lf 16712114409) (lf 102816082649227)))) (node (node (node (lf 9799024774) (lf 15906218125) (lf 7852499029) (lf 3227907)) (node (lf 43433863536647) (lf 170427993702422) (lf 1558297154291318810) (lf 3539279)) (node (lf 118209782161559) (lf 56630687948871) (lf 127008828350631) (lf 1179664)) (node (lf 1368103) (lf 15906480269) (lf 62129454063665) (lf 136355548954736))) (node (node (lf 13355901063) (lf 96768768688270) (lf 119311441748167) (lf 3293473)) (node (lf 88520417992841) (lf 100067639099544) (lf 121510263619740) (lf 3309923)) (node (lf 1269787) (lf 1035945575865450695) (lf 132506789404873) (lf 131951596797976)) (node (lf 1035923583082487942) (lf 999913480378728646) (lf 203417436569682) (lf 1035923583082487942))) (node (node (lf 2885902347) (lf 132503030849709) (lf 48934106603545) (lf 3522863)) (node (lf 3422773267) (lf 138001260044443) (lf 12986944728738600517712) (lf 3441009)) (node (lf 121506840682651) (lf 14027399305) (lf 1630362445917470762) (lf 1966192)) (node (lf 58827026571307) (lf 62128917192721) (lf 16712130775) (lf 58827026571307))) (node (node (lf 112709673787531) (lf 11289668611578937106450) (lf 136904298930391) (lf 3473729)) (node (lf 99516339658901) (lf 103916399599773) (lf 1013430876934635680) (lf 3539321)) (node (lf 6509830169) (lf 1053955576194228362) (lf 7315742797) (lf 128656685744206)) (node (lf 837765199746654346) (lf 132505178546321) (lf 16846241978) (lf 837765199746654346)))) (node (node (node (lf 4764852231) (lf 26941189349391) (lf 14295916693) (lf 3350935)) (node (lf 96216999387271) (lf 12282388631) (lf 6510321741) (lf 3424599)) (node (lf 963853893275631750) (lf 12027736546106405347334) (lf 1108013067185733798) (lf 113259361976336)) (node (lf 56628540203047) (lf 43435743043599) (lf 1657386792259289136) (lf 56628540203047))) (node (node (lf 110510650499207) (lf 3288719405) (lf 119311441649815) (lf 3227941)) (node (lf 114910844559497) (lf 32439015923739) (lf 6510338127) (lf 3457383)) (node (lf 3959644179) (lf 1646665) (lf 136905372803273) (lf 113260167282716)) (node (lf 7046766631) (lf 999912930287337614) (lf 2007157) (lf 7046766631))) (node (node (lf 10403029131) (lf 132503030833297) (lf 66526426882121) (lf 3359031)) (node (lf 12013707411) (lf 1126003273486385306) (lf 123710025212121) (lf 3539313)) (node (lf 8117288054694580748428) (lf 1663051) (lf 130307900137643) (lf 113261912113206)) (node (lf 10994736874783114616842) (lf 114912858316945) (lf 16577650871) (lf 10994736874783114616842))) (node (node (lf 95118293082253) (lf 100067639189650) (lf 136903762043033) (lf 3178821)) (node (lf 954862087519248530) (lf 21475328048) (lf 1884387) (lf 3391869)) (node (lf 123705863938201) (lf 6241787981) (lf 13429734148749316948012) (lf 128657222615126)) (node (lf 4094009387) (lf 8855378520966094717072) (lf 208914994790492) (lf 4094009387)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 16443416725) (lf 3514795)) (node (lf 113811198697607) (lf 1107986125593821334) (lf 761933) (lf 3490139)) (node (lf 1253401) (lf 113812943986823) (lf 62129454243881) (lf 128652524994576)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 132506789224625) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 62125695688721) (lf 8191327264458147414166) (lf 3211559)) (node (lf 7674638247921714299016) (lf 1414162721943142426) (lf 15101321431) (lf 3342697)) (node (lf 102814874558603) (lf 7047094345) (lf 1080992019110232232) (lf 1425454)) (node (lf 11342766217) (lf 53331750412361) (lf 958549) (lf 11342766217))) (node (node (lf 11476787339) (lf 1080961229026328720) (lf 66526963769417) (lf 3359035)) (node (lf 12013756563) (lf 4094124077) (lf 123709890961617) (lf 3473779)) (node (lf 8117414157133615890572) (lf 5302214667) (lf 138004481532075) (lf 117660227125306)) (node (lf 129204361732267) (lf 132506252353743) (lf 206716307144808) (lf 129204361732267))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 136904298930377) (lf 3342661)) (node (lf 47832447000599) (lf 178126521466952) (lf 1612345848116297798) (lf 3359103)) (node (lf 123156108116120) (lf 14832738507) (lf 132507057627309) (lf 128657893703776)) (node (lf 12684992683) (lf 679955) (lf 3129438) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 1744981) (lf 3162371)) (node (lf 43431850270727) (lf 12685058197) (lf 6241804315) (lf 3408207)) (node (lf 118207768879251) (lf 1630279) (lf 128108608643239) (lf 3506559)) (node (lf 1482921) (lf 14027432077) (lf 1974385) (lf 136354877866086))) (node (node (lf 11208351879) (lf 96218744414351) (lf 12617996333166656897094) (lf 3277079)) (node (lf 927837190347636870) (lf 16711606425) (lf 123709890928797) (lf 3490145)) (node (lf 10805780617) (lf 118211393151111) (lf 13282160193960348811304) (lf 117657945423896)) (node (lf 127005338427527) (lf 122609573945487) (lf 1085497268139327664) (lf 127005338427527))) (node (node (lf 1812062219) (lf 7583703057) (lf 1777753) (lf 3440943)) (node (lf 1812127763) (lf 138001394393243) (lf 53332555800609) (lf 3285391)) (node (lf 1286173) (lf 13490512009) (lf 59930564976683) (lf 1835104)) (node (lf 1908905) (lf 62128917192781) (lf 16645005492) (lf 1908905))) (node (node (lf 7453250302387237781643) (lf 3959857203) (lf 136903762043093) (lf 3375425)) (node (lf 117108257235091) (lf 499757) (lf 1013431976714764448) (lf 3424633)) (node (lf 6509830173) (lf 129206375243915) (lf 1126029114627145898) (lf 136351925076026)) (node (lf 129205167055019) (lf 132505178579089) (lf 16712016089) (lf 129205167055019)))) (node (node (node (lf 1105927) (lf 8707709976289488486540) (lf 14564368595) (lf 3260675)) (node (lf 9961593089371192508422) (lf 170427993604118) (lf 1558297153620230170) (lf 3244369)) (node (lf 118209782145171) (lf 47834057990151) (lf 1108013067185963206) (lf 95667175669776)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 1657386792527921232) (lf 30239724216359))) (node (node (lf 13356032135) (lf 96768768655502) (lf 119311441748119) (lf 3326241)) (node (lf 114908697059465) (lf 136351657132200) (lf 1826911) (lf 3342691)) (node (lf 32437539397651) (lf 963883583378350214) (lf 132506789404841) (lf 136349643374616)) (node (lf 1035927981128999046) (lf 936862535504150670) (lf 203417436569650) (lf 1035927981128999046))) (node (node (lf 5033385995) (lf 97318524493969) (lf 53332287348809) (lf 3211569)) (node (lf 5570256915) (lf 846779546229620890) (lf 12986944728738600517664) (lf 3457393)) (node (lf 121508719763613) (lf 15638143177) (lf 1630362445917274154) (lf 2031736)) (node (lf 58827831894059) (lf 101553310987325458780586000) (lf 16712130743) (lf 58827831894059))) (node (node (lf 95118293049483) (lf 102816619602099) (lf 123709622509721) (lf 3506497)) (node (lf 117108525703317) (lf 103916332548268) (lf 1859683) (lf 3187075)) (node (lf 6509830161) (lf 128656552321162) (lf 7315742765) (lf 136353267253326)) (node (lf 1053937981860438154) (lf 132506252353681) (lf 7852630109) (lf 1053937981860438154)))) (node (node (node (lf 2617434119) (lf 26941189316623) (lf 14832836821) (lf 3416479)) (node (lf 113809185431687) (lf 16577388723) (lf 794717) (lf 3490135)) (node (lf 963870386017198226) (lf 12027736550504451858438) (lf 1108012517094375590) (lf 117657408552976)) (node (lf 10847144907794660253702) (lf 12322848423588720623686) (lf 132507057856721) (lf 10847144907794660253702))) (node (node (lf 110511187370119) (lf 3288719401) (lf 118211661586583) (lf 3309861)) (node (lf 114910844690577) (lf 1414163272303001642) (lf 778327) (lf 3539303)) (node (lf 3959644171) (lf 5436416071) (lf 136905372803241) (lf 123155772080156)) (node (lf 7046832169) (lf 1712209) (lf 991349) (lf 7046832169))) (node (node (lf 11476770955) (lf 132503030800529) (lf 66526426882073) (lf 3424567)) (node (lf 10403111059) (lf 1126002723126591642) (lf 123710025212113) (lf 3359091)) (node (lf 8117414157133615939732) (lf 5302231115) (lf 138004481728715) (lf 123157516910646)) (node (lf 10994736881380184383498) (lf 123709085573321) (lf 1117028512710705334) (lf 10994736881380184383498))) (node (node (lf 112710479126669) (lf 102266662445202) (lf 136904298930389) (lf 3195205)) (node (lf 1237015) (lf 21475328032) (lf 1917155) (lf 3416479)) (node (lf 123705863938193) (lf 7315529805) (lf 132507057873101) (lf 131955757547606)) (node (lf 7315234859) (lf 1728595) (lf 208914994790460) (lf 7315234859)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3547567)) (node (lf 783705509597364358) (lf 12282405017) (lf 761885) (lf 3318163)) (node (lf 48930482233367) (lf 127008023060679) (lf 66527500755017) (lf 131951059927056)) (node (lf 100616656707719) (lf 114912858300615) (lf 132506990739664) (lf 100616656707719))) (node (node (lf 756688309946753158) (lf 3288702993) (lf 9076798002144061571222) (lf 3309863)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 15101321423) (lf 3359083)) (node (lf 85772310036618) (lf 7047159881) (lf 1117020816129196200) (lf 1490998)) (node (lf 15637749927) (lf 62127843434569) (lf 958517) (lf 15637749927))) (node (node (lf 13624270987) (lf 1080961229026295952) (lf 53332287234073) (lf 3391803)) (node (lf 14161240211) (lf 4094124061) (lf 123709890961569) (lf 3539315)) (node (lf 1318945) (lf 7181262859) (lf 1126029664987136202) (lf 123157785346106)) (node (lf 102815948431499) (lf 123709085573265) (lf 206716307144792) (lf 102815948431499))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 123709622395033) (lf 3162439)) (node (lf 47832446984211) (lf 1679561) (lf 1612345848116297766) (lf 3383707)) (node (lf 123156108083344) (lf 15906480331) (lf 131957302051020) (lf 131956428636256)) (node (lf 11611234445) (lf 118211795902611) (lf 2056439) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 6241853525) (lf 3187075)) (node (lf 43433863553039) (lf 1499191) (lf 1558297154291384394) (lf 3457359)) (node (lf 100615582834823) (lf 47834058006599) (lf 128108608413863) (lf 3539327)) (node (lf 1482925) (lf 15906611405) (lf 62129722695729) (lf 131957099724906))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 12617996333166656897046) (lf 3244315)) (node (lf 1187857) (lf 16711590041) (lf 123709890863261) (lf 3514795)) (node (lf 14563877001) (lf 127007486173319) (lf 13282196226605859799080) (lf 123155503644696)) (node (lf 127005875298439) (lf 113813078204559) (lf 7852548179) (lf 127005875298439))) (node (node (lf 2885804043) (lf 91882494582086001678942224) (lf 53332287348821) (lf 3457327)) (node (lf 3422740499) (lf 102816351084699) (lf 53332555735073) (lf 3375473)) (node (lf 33537319477275) (lf 14564335817) (lf 58830516477995) (lf 1884262)) (node (lf 15637749897) (lf 53331750395921) (lf 16443408564) (lf 15637749897))) (node (node (lf 86321394720907) (lf 3959873587) (lf 119311441764505) (lf 3408193)) (node (lf 99516339626131) (lf 499741) (lf 1013431976714698912) (lf 3449251)) (node (lf 2214797329) (lf 129206509461643) (lf 1941613) (lf 117661569302606)) (node (lf 129204361715851) (lf 132506252353737) (lf 1121531563521933528) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 14832804051) (lf 3293443)) (node (lf 96216999387275) (lf 1396146124410372118) (lf 1810525) (lf 3359063)) (node (lf 118209782145159) (lf 56630151012359) (lf 1108013067185963174) (lf 100065222246416)) (node (lf 56628540153895) (lf 1695823) (lf 1657386792527921200) (lf 56628540153895))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 122610110881991) (lf 3178789)) (node (lf 97317584773263) (lf 136351522816152) (lf 794719) (lf 3359079)) (node (lf 32437539397643) (lf 1035941177416278150) (lf 136904835915977) (lf 1277980)) (node (lf 1384489) (lf 999913480378728590) (lf 203417436438578) (lf 1384489))) (node (node (lf 5033517067) (lf 132503030849705) (lf 66526963769431) (lf 3162419)) (node (lf 5570453523) (lf 1126003273486450858) (lf 12986944728738600452128) (lf 3482023)) (node (lf 121506572181645) (lf 15638012041) (lf 1630361895557480490) (lf 131953073193006)) (node (lf 58827026554891) (lf 123709085573325) (lf 16577781975) (lf 58827026554891))) (node (node (lf 112710479093899) (lf 102816485367955) (lf 136903762043081) (lf 3522881)) (node (lf 810733705035423890) (lf 103915929829532) (lf 7181492323) (lf 3219847)) (node (lf 10625756950164750401552) (lf 5436448843) (lf 7584194637) (lf 123159664394326)) (node (lf 1053944578930204810) (lf 8855446076609906966728) (lf 7852630077) (lf 1053944578930204810)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 16443482325) (lf 3449251)) (node (lf 113811198713999) (lf 12282290327) (lf 6510321693) (lf 3359067)) (node (lf 963870386017198214) (lf 118211393167559) (lf 1908841) (lf 123154966773776)) (node (lf 100617059377319) (lf 12322848423588720623630) (lf 132507057856689) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 3288719377) (lf 135804116164759) (lf 3326245)) (node (lf 6493974569610265067656) (lf 1414163272303001626) (lf 778319) (lf 3178857)) (node (lf 10404224881745549475850) (lf 5973286983) (lf 132506789159081) (lf 128653330300956)) (node (lf 11879653543) (lf 53331750412365) (lf 8121131093) (lf 11879653543))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 66526963769429) (lf 3473719)) (node (lf 12013723795) (lf 1548349) (lf 123710025179345) (lf 3391859)) (node (lf 8117414157133615939724) (lf 7181279307) (lf 138004481728683) (lf 126456051843126)) (node (lf 102816082665643) (lf 132505178595529) (lf 2039929) (lf 102816082665643))) (node (node (lf 112711552868493) (lf 1482805) (lf 123709622493337) (lf 3227973)) (node (lf 47830433718291) (lf 175925887369248) (lf 1892455) (lf 3441021)) (node (lf 123705863905425) (lf 7315628109) (lf 132507057873069) (lf 136353804124246)) (node (lf 4094042157) (lf 696403) (lf 208914994659388) (lf 4094042157)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 1761367) (lf 3383707)) (node (lf 927820697673220230) (lf 16711606453) (lf 6510321749) (lf 3375457)) (node (lf 10805780631) (lf 118210990497927) (lf 66527500754985) (lf 136349106503696)) (node (lf 127005875314855) (lf 114912858300559) (lf 132506990739632) (lf 127005875314855))) (node (node (lf 900812294115631238) (lf 7583703085) (lf 9076770979996205891734) (lf 3162411)) (node (lf 7674638256168252850312) (lf 103916399648923) (lf 14967038159) (lf 3391851)) (node (lf 102265051635858) (lf 14027399367) (lf 1117024664621220008) (lf 1523770)) (node (lf 1450153) (lf 62128917192783) (lf 8121131093) (lf 1450153))) (node (node (lf 11476885643) (lf 1080961228892078224) (lf 66526963769369) (lf 3506491)) (node (lf 14161436819) (lf 499771) (lf 123709890896033) (lf 3252619)) (node (lf 18143888220177) (lf 12175328513094859710474) (lf 1126029664987136170) (lf 126456320278586)) (node (lf 129205167038635) (lf 132505178595473) (lf 206716307046488) (lf 129205167038635))) (node (node (lf 1171471) (lf 1548469) (lf 136904298930329) (lf 3211591)) (node (lf 47832446984199) (lf 1745097) (lf 1612345848116068390) (lf 3408255)) (node (lf 368681) (lf 13758980237) (lf 131957302050988) (lf 136354475212896)) (node (lf 15906218155) (lf 14363033811) (lf 2056415) (lf 15906218155))))) (node (node (node (node (lf 1204363) (lf 15906349229) (lf 7852466261) (lf 3195139)) (node (lf 43433863536651) (lf 170427993702438) (lf 1558297154291384346) (lf 3490127)) (node (lf 118207768879239) (lf 56630687899719) (lf 135805190037671) (lf 85771570872336)) (node (lf 12081004712) (lf 14832738445) (lf 62129722499121) (lf 136355146301546))) (node (node (lf 11208417415) (lf 96768768688294) (lf 12617996332616565440534) (lf 3244321)) (node (lf 114908697059469) (lf 16711491737) (lf 123160135106764) (lf 3162467)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 136905372803303) (lf 126454038577176)) (node (lf 819750800968704134) (lf 122609439694991) (lf 7852417075) (lf 819750800968704134))) (node (node (lf 5033287691) (lf 97318524526737) (lf 66526426882133) (lf 3506479)) (node (lf 5570224147) (lf 138001260109979) (lf 53332287299617) (lf 3408241)) (node (lf 51129505521691) (lf 15638077641) (lf 1630362445917470794) (lf 1917034)) (node (lf 1400875) (lf 62128917192777) (lf 16712130791) (lf 1400875))) (node (node (lf 95117487743115) (lf 3691405331) (lf 123709622509769) (lf 3440961)) (node (lf 117108525670547) (lf 103916399665309) (lf 1013431976446263456) (lf 3473785)) (node (lf 53328528744465) (lf 113263389532298) (lf 7584194667) (lf 123159127523406)) (node (lf 129205167022219) (lf 123709085524113) (lf 16846250171) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 26941189349415) (lf 16443416787) (lf 3326211)) (node (lf 113809185431691) (lf 12282388647) (lf 6510321749) (lf 3408215)) (node (lf 819738705199775878) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 30239724199943) (lf 44535523106831) (lf 1657386792527724592) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 1450033) (lf 135804250415303) (lf 3195173)) (node (lf 114910844559501) (lf 1531963) (lf 6510338135) (lf 3424615)) (node (lf 3959660571) (lf 1035945575462789254) (lf 136904835915945) (lf 102265050841116)) (node (lf 3288670247) (lf 999913480378695822) (lf 203416228479026) (lf 3288670247))) (node (node (lf 9597722763) (lf 132503030849681) (lf 53332287348761) (lf 3326259)) (node (lf 10403094675) (lf 1126003273486450842) (lf 12986944728738332016672) (lf 3506545)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 138004616011947) (lf 102266795671606)) (node (lf 10994520702001000833034) (lf 132505178595533) (lf 16577781943) (lf 10994520702001000833034))) (node (node (lf 112711552835723) (lf 102816619585683) (lf 119311441666201) (lf 3547567)) (node (lf 954862087250813074) (lf 4094042145) (lf 194620672491619) (lf 3375485)) (node (lf 88521223381137) (lf 6241755211) (lf 7584194605) (lf 126458199326806)) (node (lf 1417261) (lf 8265082710607389065360) (lf 7315628093) (lf 1417261)))) (node (node (node (lf 4765048839) (lf 1360113478899417102) (lf 14832803989) (lf 3482023)) (node (lf 113811198697611) (lf 100617327796375) (lf 761941) (lf 3391835)) (node (lf 963870385950048390) (lf 127007486189767) (lf 66528037642343) (lf 126453501706256)) (node (lf 96218610196615) (lf 12322848423588720590862) (lf 132507057660081) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 7583703087) (lf 9076798002144061571270) (lf 3162407)) (node (lf 7674566190327676371080) (lf 1414163272302936090) (lf 6376054863) (lf 3211625)) (node (lf 102814874558611) (lf 7047028807) (lf 1117024664621465768) (lf 131951865233436)) (node (lf 1384615) (lf 62127843434573) (lf 8121131061) (lf 1384615))) (node (node (lf 10403045515) (lf 1080961229026328744) (lf 53332287332377) (lf 3522871)) (node (lf 14161207443) (lf 4094124085) (lf 123710025113761) (lf 3424627)) (node (lf 8117414155484147122316) (lf 7181295691) (lf 129207851638955) (lf 131953610063926)) (node (lf 96218878664843) (lf 114912858284177) (lf 1693419988130267224) (lf 96218878664843))) (node (node (lf 112711552966797) (lf 1482931) (lf 136903762026649) (lf 3293509)) (node (lf 47830433718279) (lf 21475229728) (lf 57731273482279) (lf 3539325)) (node (lf 88521156264080) (lf 14027432139) (lf 130307900154029) (lf 126458870415456)) (node (lf 11879686315) (lf 712787) (lf 208914457788476) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 97318524510351) (lf 48934106587159) (lf 3211535)) (node (lf 927837190414786698) (lf 12282306713) (lf 6510321741) (lf 3408225)) (node (lf 10268893321) (lf 127007083520135) (lf 66528037642313) (lf 1245208)) (node (lf 100617059360903) (lf 122609573945543) (lf 132506990543024) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 3288670225) (lf 9076798002144061472918) (lf 3244331)) (node (lf 7674638256168252833928) (lf 138001394393267) (lf 123160269340878) (lf 3457387)) (node (lf 102265051635850) (lf 14564270279) (lf 1925227) (lf 1687630)) (node (lf 15637815465) (lf 53331750412305) (lf 8121131061) (lf 15637815465))) (node (node (lf 13624369291) (lf 1466419) (lf 66526426767385) (lf 3522875)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 123709622460577) (lf 3375481)) (node (lf 2214830105) (lf 129206509478091) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 129204227498123) (lf 132506252353741) (lf 136905775456473) (lf 129204227498123))) (node (node (lf 43431850270731) (lf 1482901) (lf 136903761928345) (lf 3342663)) (node (lf 10256777027746147745798) (lf 1745101) (lf 1612345298024710182) (lf 3441023)) (node (lf 160532187676712) (lf 14832771277) (lf 130307833036972) (lf 128658296356966)) (node (lf 12685025453) (lf 14228807826) (lf 2023647) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2e12182370e15 0xeb23c5c3450601 0x1ab23c6c3b1067a 0x1b94321478f8df6) (w 0x1ddc28b877c8c87 0x1c9e22e87268f23 0x1ca23c9c6fb0cc5 0x1e563c4877b08ba)) (q (w 0xeb23cbc0590135 0x1e6e04a879987a2 0xbdc336c61b0cd9 0x1e0c39387768f3b) (w 0x1e7e37286e28e4f 0xbdc2ec87a18cce 0x1e9612182f68f47 0x1a823d3c46f0601))) (q (q (w 0x175a350c6e30dca 0x1be42fc46e38a2e 0x1bec36f47a98c3a 0x1eb637d86f88f57) (w 0x133c3d7c5f90d3a 0x13e43c786de8f63 0x19623d9c5170dc6 0x185c35846598df6)) (q (w 0xa623dbc4ff0f6b 0x1eb436f47b9836e 0x17623ddc5f90f5b 0x1eac32847bd8dbe) (w 0x1efe0dd853c8f57 0x1e2a3e0c021075d 0x1b123e1c3af06ee 0x1f1e37c87c58df6)))) (q (q (q (w 0xc023e4c5f90b22 0x8b23e5c3d107ae 0x64410a47cd83c6 0x1f4611b82f68f9f) (w 0xeba3e9c7030bf1 0x78c39e47d58606 0x1f0c1d847d78e72 0x1f6625687428f87)) (q (w 0xbda3edc1cb042d 0x1bac32647dd8cc6 0xd04282853a8c9b 0x1f861b083a88fbf) (w 0x16723f1c2dd05e1 0xfa3f2c5a10702 0xd1421f47e7803a 0x1f1435647e9867a))) (q (q (w 0x1f162fe87e08d5b 0xcf419683cf0601 0x1fae32c86628fc3 0x14323f6c6dd0ce9) (w 0xf6427347ef8342 0x1fce2e686008fe3 0x1a8a3fac61d0ddd 0x19ae33587f78d4a)) (q (w 0x139a342c6cd0d09 0x1a9434347f987ca 0x194a323c6470d0f 0x1bcc33247fb8c2a) (w 0x1bec34a47fd8de2 0x1972400c69d0fff 0x1bcc32d46198c32 0x186630c86988cb7))))) (q (q (q (q (w 0x18d417c86110cf1 0x200e19083a88cbb 0x1e9a37fc6ff0bf1 0x68411347a788ca) (w 0x201e30b8644900b 0x4f609f80070279 0x1cfa09fc3cd0601 0x1bec3284809896a)) (q (w 0x202e3d085da8ca3 0x1a32348c6e50d21 0x34c08b468d8df6 0x19143668700901b) (w 0x203e10c86458bf2 0xa62324c61b0c91 0x11343a548118342 0x1bc240ac7431027))) (q (q (w 0x19c417c48178de6 0x5fc30886349033 0x184c36a85ac8c23 0x18d602b822c8c27) (w 0x2240dc4b90c01 0x78c113481d83c2 0x208613282b4903f 0x1a5a411c4bb0c01)) (q (w 0x121c34786978de6 0x20961fb84868d1f 0x194a413c097075d 0x16c04d46438c86) (w 0xc0204dc3af0752 0xf3427283a906f2 0x20ae25987409053 0x184416c1a10459)))) (q (q (q (w 0x25c1d783ad065e 0xbd43c986f8905f 0x1e4e17286f98bf2 0x9242cf81fd044d) (w 0x145c27e483187b2 0x78431a82d09067 0x13b43a346358bfa 0x20de2768778906b)) (q (w 0x25c41cc1e10451 0x20f63f085a09077 0x119441fc3fb0875 0x16741a3853a9083) (w 0x1a9438148438b3e 0xd141a585a08e07 0x211e30b86ca908b 0x212602f856109e5))) (q (q (w 0x1582399c49b0e65 0x1602425c1f9040e 0x1bec35d484d8702 0xeba427c6df0d77) (w 0x72c15b4851864a 0x8d417b485385be 0x1b5e37286d690ab 0xebc1d8837706d5)) (q (w 0x14c02c80b490af 0x1bee37d86d280a7 0xe042bf48598cc6 0x70c42dc5a10b3a) (w 0x217e2d985f490bb 0xbca430c1bd04a9 0x1b123fec5f50ffa 0x1fd436948638df6)))))) (q (q (q (q (q (w 0x1fd60e1834e8da7 0xb3a432c6df0bb9 0x1b82433c27704fa 0x17642f88869902e) (w 0x21b6375860290d7 0x21be0bf80010c5a 0x1762438c1c9039a 0x16d42ed48738a2a)) (q (w 0x21de2d9874a90eb 0x1b7a36ac6f30da9 0x8bc2cf48798df6 0x21f60e5821a90f7) (w 0x180e30286030001 0x1b1a302c33d065d 0xa41d7487f902e 0x220e2d985ac9103))) (q (q (w 0x18161d886050759 0xa22442c1f703d9 0x8b439c488784ca 0x222e1ea83009113) (w 0x197a446c1910435 0x64427f461b8c36 0x223e32c86ee8cbf 0x158a448c6170ca9)) (q (w 0x17ec449c05d00be 0x16402d8562912b 0x185e30b8668912f 0x1b2a44cc1e30451) (w 0x171c27846178c2e 0x226e2e784f08d97 0x8a235fc6cd0d7d 0x8a2366c1f903fe)))) (q (q (q (w 0x2244358489d836a 0x1af637986bc8d63 0xaca448c3d5075d 0x194c143489f8c36) (w 0x168230ac25f0c2a 0x145427c4653845e 0x1a0637586809143 0x1c6a451c3d909c1)) (q (w 0x8dc38dc74d046a 0x1c2c38d474d841a 0x22962b385f68e37 0x10ec18a84610601) (w 0xcfc19648a78882 0x10fa454c4410876 0xffa455c467062a 0x159c2c748ad800a))) (q (q (w 0x1abe37286ae915f 0x1102372c3210761 0xc02458c0270056 0x1fa421d88b38826) (w 0xc541d447e986fe 0x22de0c2825c916b 0x166c2cf81bf0a75 0x22ee02f836a9173)) (q (w 0x22f623084670601 0x85245fc3230881 0xc02321c28b0c86 0x21e42ed48c188f2) (w 0x230e12f829890f3 0x1712462c40d0601 0x176a463c5e50502 0x232e2d988c988a6))))) (q (q (q (q (w 0x96612d818104b1 0x96e27e86b10515 0x14e2466c40d07fd 0x4fa467c5e50386) (w 0xf641d4413f87a6 0x234e2f3855a91a3 0xa6446ac1b70351 0x187437785f691af)) (q (w 0x443686708c3b 0x1034271467185f2 0x36c1ff486d8876 0xf961f2830091b3) (w 0x10fc46dc40b07fd 0x237e01288dd8882 0x2386273837f09c5 0x238e17d82ff0902))) (q (q (w 0x138a32ec65d02fd 0xc02472c4e5068a 0x1a9436740398072 0x239e0e185e48d9f) (w 0x176a284c50909e1 0x16cc3d6c5f90f5a 0x23ae3d784ca91d3 0x1214476c6970df9)) (q (w 0x12b424988ef8bf2 0x23ce2e684f091e3 0xd4e1a983590ce1 0xbca47ac4690875) (w 0x202c17948f785ca 0x138c0b983f09017 0x23e617f82fd09c2 0x16ba47dc3850afd)))) (q (q (q (w 0x1a52158c54d0562 0x151a30ec4850c3a 0x12ec46846958ace 0x7c1a1803e91a3) (w 0x149c2d048fd8382 0xbe43f6868a91ff 0x11d418043cb8796 0x14542d0468b88f6)) (q (w 0xbdc2ee87ed845e 0x230623988c09203 0x23ea1f2c3df07c9 0x240e2d0859b0406) (w 0x2fc05d8019007d 0x12f41908440920b 0x24262498488920f 0x26a44ec89d0459))) (q (q (w 0xeb204dc3af0046 0x1a8a485c05f00ae 0xbbc2fb46a38d9e 0x674295850c8d9f) (w 0x243e1dc84ce921b 0x1c0e2fc87030d25 0x23aa488c6fd0bf1 0x1bcc37e49138926)) (q (w 0x17c4378c5f90de2 0x19e633c82f88de7 0x179237ec6ef0be5 0x1ab427c49158b26) (w 0x1a9434946ad8b16 0x245e30d87048d27 0x195a48cc5f90572 0xa2438286578cde))))))) (q (q (q (q (q (q (w 0xa421d466f8bf2 0x941d4491b886e 0xb7c15a491d875a 0x248601483b0923f) (w 0x10da491c3d91239 0x10da492c91b065a 0x247419749278886 0x11a446749298752)) (q (w 0x24b623484e09257 0x13823ddc7bb0dc5 0x17e2497c3850702 0x145c27c47c78f8e) (w 0x144c01482989263 0x24d60db850c9267 0x67428649378a5e 0x19d633a82f89273))) (q (q (w 0x21fe2c5887f0be1 0x142c286802b0655 0x24f619285129277 0x1efe28587bf0a25) (w 0x158249fc5270bc9 0x24a24a0c1c706a2 0xc0409f894386be 0x19de33b82f8928b)) (q (w 0x24924a3c3e30b3d 0x1a9434c494988d2 0x1a9648b85f88d33 0xd9a48bc0eb0835) (w 0x252e2ae855b00c2 0x121a352c6a50569 0x23b4243494d8252 0x104c27348ed8bf2)))) (q (q (q (w 0xc241c9494f89ca 0xaec0fc81e892a3 0x228e25d88a292a7 0x166a4aac321086d) (w 0x6e43f349578a4e 0x200e25e88028fcf 0x241a49fc5c7127d 0x12e449649078b9a)) (q (w 0x21060818840925b 0x22aa45fc4bd117d 0x12ec49148ab8972 0x242625689089247) (w 0x23e249bc5c7126d 0x12b448948f98946 0x20a617d882892b3 0x2306c60d0001))) (q (q (w 0x181c000460f8c1e 0x182630480008c0f 0x5fa000c60b0001 0x18bc0bf460b8c5a) (w 0x18be318817e8c5b 0xbe20bfc63302fd 0x1c142fc42f98ce6 0x17e638085f88c63)) (q (w 0x19ea319c6eb0d4d 0x1bac31b46738dd6 0x18f6375863c8c6f 0x18b2303c6ed0c0d) (w 0x1bb417c462d8dda 0x182636e860885f3 0x19d2317c6dd0c5d 0x1b0c00046758dba))))) (q (q (q (q (w 0x18a634d86288003 0x19da306c69b0c19 0x198431546778d36 0x193e330864e8c57) (w 0x1f7a307c6610c1d 0xc41746618376 0x1a6e02e88488cf7 0x19da353c4b9114d)) (q (w 0xea2361c451088e 0xd5c4a846dd8606 0x1a0e34b86828dd7 0x80c0c0853b0b41) (w 0x1c0645c86ed8afe 0x1ef2382c12f123d 0x740d447bd8f52 0x20be16d82f28fbf))) (q (q (w 0x1972424c3850b3d 0x235a453c51b0a3a 0x198a48fc00501ae 0x1f1c2c749518f52) (w 0x257602d836a92b7 0x15fa4afc3af0752 0x25862cd85a10406 0x19c24b1c2e30c21)) (q (w 0x19724b2c30b060a 0x254417b49678a3e 0x25ae0b984e892d3 0x13924b6c60f0d55) (w 0x25be25283e102e6 0x17724b8c05903d5 0x14544b9c2f70f42 0x25d62cf859b045e)))) (q (q (q (w 0x224adc56712b5 0xd4a4bbc10b021a 0x1bc42fa497987f2 0x159c1ab861c92f7) (w 0x24ae2e4892a92fb 0x1bca4bfc95105e5 0x15042f849818ace 0x150640b84850b52)) (q (w 0x16c001832f075d 0x169c243498386d6 0x16024c2c5f50e0a 0x8c004498783fa) (w 0x262e18283529313 0x173c300498d8616 0x15c433b86c0931f 0x18b435b85228ae3))) (q (q (w 0x25b64b684ee8d83 0x13b4371884f0d29 0x1f43ea484f8b66 0x264608281268fab) (w 0x15be2b7856d0cb9 0x1ab232ec2dd1015 0x1f1c2c546ad89da 0x265613e81869327)) (q (w 0x10ea4cbc5271275 0xb7437c499987e6 0x126c09789849337 0xbdc30b8590930b) (w 0x247e06e891e8c2f 0x5640aa80cf01dd 0x267e1ff8440933b 0xc4a477c35711dd)))))) (q (q (q (q (q (w 0x5a417943138022 0x268e29085d89343 0xffa4d2c5670be1 0x269e21f843701ae) (w 0x18024d4c5cd1171 0xcf42cd49ab8bce 0xc4c1c949ad8682 0x8bc17b4313872a)) (q (w 0x26c6084843e935f 0xdbe1b8836f0725 0x13ba1b4c37b06d1 0xdf405b49b38d52) (w 0x26de30886b8936b 0x14324d2c5b31349 0x10fa4dcc5130682 0x9c24ddc5cd064e))) (q (q (w 0x26f616982d104f2 0x79c4dfc13905a1 0x270e1f284e49383 0x108a4e2c2410fc5) (w 0x90417849c78612 0x17d42df85bd0ade 0x7742c049c98bee 0x138a4e5c56311a6)) (q (w 0x273625c89c308c2 0x273e17e833d134d 0xbf42e6831b134d 0xbec29489608637) (w 0x2666079899893a3 0x274e12f83f30b59 0x261a4eac5c70c01 0x261e2ad8563070a)))) (q (q (q (w 0x18be317863f03a1 0x69a3d7c7af0999 0x275e286850b0056 0x9ce14c827704e5) (w 0x15cc2ad49d9834a 0x2776298830093b7 0x277e23684630601 0x13224f0c52d0a15)) (q (w 0x24ea4f1c49d088a 0xc024f2c50b067e 0x231a23fc47f08ee 0x171c49f89e7882a) (w 0xdfc3c549e98a4e 0x14c4463478b8826 0x15cc2cd49eb85fa 0x27be29688c693db))) (q (q (w 0xbca4f8c2a7030d 0xb7417a49f385ba 0x27de03d80b893eb 0xb3416880d904e1) (w 0xbf41a388c693f3 0x182c31e81ce93f7 0x1bfc36b85a893fb 0xa62500c4ed13ff)) (q (w 0x13ac49b4a0384de 0x281e1508186940b 0x28261bb83791259 0x282e29c81830b89) (w 0x271a4bcc3f512f1 0xf944f649c787ee 0x1c0e38189c693db 0x1b72506c0710169))))) (q (q (q (q (w 0xb7c4c246dd86a2 0x108c36e8484930b 0x142a507c68d0ffe 0xcfc4944a118642) (w 0xd7c1804a138752 0x914316864a942b 0xc8c3e0843e848b 0x1f0604783b08c97)) (q (w 0x24c50bc08f0011 0x2064340835c9433 0x14cc29381a886bb 0x15d4128859e8353) (w 0x286e06a82ce8d03 0x28762dd82610b55 0x109421180150621 0xbf418a89a68623))) (q (q (w 0x288602c83ac943f 0x37a4edc35f13b5 0x1a842654a2381c6 0xbe617c867c8d43) (w 0x8f611e82410c21 0x63628e818d09f5 0x13e228ec3f7141d 0xde4459467d8606)) (q (w 0x1e661af8798941f 0x200c512c37b0b35 0xea2513c3cf0a4e 0xf3c4454a2986be) (w 0x22d61ea88b49117 0x16824a1c2fb1285 0x25741d74a2b837a 0x1bb24aec3211006)))) (q (q (q (w 0x28944b046ed86f6 0x1bb637688b8944b 0x234a462c3791189 0xce427c4a2d8aca) (w 0x28be19283b08673 0x1442518c1a51279 0x241a519c1a5064a 0x35c4aa4a3591b6)) (q (w 0xc842e684bd087e 0x36c0698906946f 0x142c1a587be9473 0x278618b89e09477) (w 0xbda51ec1b5034d 0x198c26785dd0b12 0x1bfc3d487f70f3e 0xfdc21245898fa6))) (q (q (w 0x29061fb8422947f 0x257a405c5b31015 0x172450f4a43867e 0xade30d82b6948b) (w 0x291e18083850b35 0x2302524c5270a15 0x172c3004a4b879a 0xd2c0df853c949b)) (q (w 0x29460978486949f 0x294e01380d70011 0x85a52ac323087d 0x11ac21f4a57838e) (w 0x296e0f182d294b3 0xdaa52ec9510fc5 0x1f0a52fc3b107a2 0x22fc191843f0816)))))))) (q (q (q (q (q (q (q (w 0x147c290856e94c3 0x299617082f294c7 0x299e11882330c15 0x29a625284a30601) (w 0xb5c1794a6b89c2 0x8c4119817e94db 0x29be1af879a82ff 0x29c6168827905a5)) (q (w 0x28f601182211479 0x8a2539c0910455 0x78c1684a75849e 0x165c1144a778bce) (w 0x29ee124822894f3 0x8b253ec0970761 0x1a3a53fc89d0356 0x8b2347ca4107ee))) (q (q (w 0x2302540c22b110a 0x8aa541c47313da 0x6642864a85849e 0x2a2616e880a950f) (w 0x2a2e26588010909 0x158c2ae837b06cd 0x1392547c5fb151b 0x25bc3454a9187b6)) (q (w 0x2a5609b81529527 0x2a5254bc0950455 0x145c4b94a9581ca 0x33c0ac4973846e) (w 0x6ec0d540cf82aa 0x2a6e0cc82269533 0x2a7616880d90599 0x8b254fc1ff0b3d)))) (q (q (q (w 0x13cc2894aa18312 0x214c44788a49547 0x12ac300485385be 0x2a9e172872c954b) (w 0x233a4f3c9e70bc9 0x162a505c8c71416 0xf541d4486390c6 0x2aae2b2858e9553)) (q (w 0x294e21b8a53087d 0x1ac614586b109fd 0x2ab60c082491085 0xbb2557c37707dd) (w 0x21ba13cc1ff04f2 0x7844de4ab183e2 0x27de0c289f69567 0x69a55ac1fd0b39))) (q (q (w 0x2ade28585130376 0x10fa55cc265050d 0x2aee19188bf0816 0x8d43bd83dd0e29) (w 0xc842894715846e 0x2afe1a18126957b 0x9ca560c321156d 0x13b42d448d591aa)) (q (w 0x16b613285ac9587 0x182a562c4f10abd 0xbe4187463d8c7a 0xc3e324821485f3) (w 0xaca563c36509e5 0x1762564c287041e 0x81c2c0486990d2 0x8c01285129597))))) (q (q (q (q (w 0x2b3e2d985d8959b 0x2242568c23513e9 0xd041d748918632 0x14324b0c3d512c2) (w 0x283c2724ad38a4e 0x2a8e1928aa295ab 0x12ac2718a4b09c9 0x6244614ad78fb2)) (q (w 0x2b661bc836a9187 0xcba450c8a10bc9 0x82c0c34adb8682 0x2b7e19f832e95bb) (w 0x166a570c4ed0b55 0xdec2b14ae38a62 0x2143844ae58aba 0xc241cb4ae78e7e))) (q (q (w 0x2bae1e0859095d3 0x132a576c1590275 0x15d42ae4aef8942 0xc1958ab695e3) (w 0x5242544af386ce 0xb4257ac4e109ce 0x2b2e572855d1596 0xb7444fc89f0c61)) (q (w 0x2be6306864095ef 0x15c4c44afb839e 0xb2a4c4c229044e 0x2a744c44afd84e2) (w 0x2c060ea8aff85a2 0x61a581c8770bb1 0x41414c4b0583aa 0xb041134b07833e)))) (q (q (q (w 0x1a8635085da9613 0x2c2e16981f9059d 0xcaa586c3250059 0x226c5474b0f9372) (w 0x2c4613e82cc951f 0x2c4e0de81b7044d 0x49a58ac3030a25 0x76454040338066)) (q (w 0x1b341684b17845a 0xbf41ff4b1983aa 0x2c4258dc43f065a 0x236c58d4b1184ee) (w 0x2c761f285a09637 0x143258fc19f04e5 0xd5c1c94b2189e6 0x17440cf82989647))) (q (q (w 0x2c9e2f38a8c964b 0x2372594c3fb0601 0x9c416948dd8bf6 0xb2c06a8afc9657) (w 0x1804164822c965b 0x2cc60db822a965f 0x2c9a599c38700f1 0x78c2b14b2783c6)) (q (w 0x2cde279850e966b 0x12a259ccb13030d 0x1cca59dc2fb05fa 0x2cec47247338926) (w 0x2cf62b3874691cb 0x2cfe11381e310b5 0x2d0656681a30455 0x61c0cbc19714e5)))))) (q (q (q (q (q (w 0x2d0e0ea81e10012 0x2d16048808d0011 0x8925a1cb430452 0x179c5904b478122) (w 0xf9c1804b218bf6 0x9c1154b4987c2 0x9240c34b4b8042 0x2bc25a7c24d169b)) (q (w 0x80c1134b5183b2 0x1640f64b5383fa 0x145c2c64b558456 0x94c0c34b57846e) (w 0xdc0934b5984a2 0xbf41f289d096b7 0x296625c8a5893a3 0xe525aec5270b39))) (q (q (w 0x12d41ab87d30d0e 0x2d7c03e822896bf 0x14cc5154b618e8e 0x2d8e11a87089457) (w 0x1d125b2c3f70b5d 0xd5c2444b67906a 0x2dae1f4830096d3 0x26aa4a4c4b91291)) (q (w 0x141964b6d8976 0x264a5b7c3ff134e 0x14bc28649938ace 0x191e323821896e3) (w 0x12ec1ed80950759 0xcbc1bc895e96e7 0x25a25bac5fd1252 0x1edc2fc4b7782d2)))) (q (q (q (w 0x114c39047b789da 0xd1c29e4b798ec6 0x2df6103884296f7 0x1c9622684530e49) (w 0x1c94395844f0ef9 0x1db422e87228e4b 0x2e0622e871e96ff 0xd1c29c85990451)) (q (w 0xbf417f83f09707 0x1c945bf8774970b 0x2dfe41a84fa8e4b 0x89a5c3c10b0011) (w 0x103c1ff4b8980b2 0x2e361a4803c9717 0x1d2c5c7c44d0e81 0x2e4e2e585d11723))) (q (q (w 0x1fe25c4cb890455 0x2b9a3fcc2fb0d16 0x8aa5cac3d907d6 0x25825cbc1bf0376) (w 0xdac3c6496185f6 0x14cc42d478d85f6 0x2e6e1a1803c9733 0x2e76384816b0e85)) (q (w 0x139a5cfc05500f5 0x36c4664ba1917a 0x28462e68a109747 0x1b924f0c5c713c1) (w 0x12f44aa46e5897a 0x27062f389c092ab 0x2a5245ac4bd1169 0xf545714a9585ce))))) (q (q (q (q (w 0x2aee25e8aba95c7 0x29ea51fc4b3147d 0x4345924ba583b2 0x1bae25a86ea964b) (w 0x273a257c4af13c5 0x12d44e349cf868a 0x192e25e864a938f 0x29124f1c4bd143d)) (q (w 0x17f446e4a1f897a 0x20a617f882891bb 0x26a24a4c5c91291 0x12f44ae49a98b92) (w 0x1c0e25a870292bb 0x272a522c5d111ad 0x6045cc49cb8bce 0x251625d89449733))) (q (q (w 0x27e04f80030141 0x28608980050229 0x2af2089c5cd12a9 0x12cc52041158b9a) (w 0x287e2368a1e92ab 0x2aca414c4bb1051 0x17345604a41800e 0x23be25a88ee9567)) (q (w 0x2982347c4b30d1d 0x12cc28e4a61897a 0x2af617287fc8a3b 0x1cc2560c4ed09f5) (w 0x7b25d3c707077e 0x2ea62a8806103fa 0x8aa5d5c2fb0afd 0x15641144bad8312)))) (q (q (q (w 0x2ec61bb8366975f 0x13ca5d9c51510b5 0xe842894bb583b2 0x2eae5d5853a976f) (w 0x18125dcc8171149 0x1744c44bbb80c2 0x15562aa84f2977b 0x2efe28689b90a79)) (q (w 0xbfc20683f109c1 0x7dc0f44bc185fa 0x1a3e399868e83d3 0x2645e1c0970011) (w 0x2f1e04c8880978b 0x16025e4c2df10bd 0x1e1a5e5c55d15ca 0x144a5e6c77f0a2e))) (q (q (w 0xd943024b0f961e 0x211c5554bcf8006 0x2f4651f876c9557 0x2bfa5e9c3570a99) (w 0x4ea5eac5e703c6 0x34c09d4bd7800a 0x2f6e0ec822697b3 0x1ea1a6c34d007d)) (q (w 0x15c04e4bdd8712 0x174425c89aa97bf 0x2f8e135818697c3 0x27f25f2c40f0b89) (w 0x17c09d49fd83e2 0x24c25f3ca9d05a2 0x10545054be989da 0x12ec26f8a1297d7))))))) (q (q (q (q (q (q (w 0x2fb628b85d889bf 0x28be2ff8099145d 0xb4c16882e917c5 0x2fc6048822c97df) (w 0x19e25f9c1a109e1 0xd5c3a34bf5847a 0x2fe6048800897ef 0x8406980570011)) (q (w 0x2ff61ab869497f7 0x22ca5ffc5e70ab9 0x22ce21d8441067e 0x22600c4e10e85) (w 0x28fa601c1370272 0x12042704c0588a6 0x30265928b86980f 0x16aa605cb1113f1))) (q (q (w 0xc641d54c0d96ce 0xb4c02b86cc981f 0x304e0cf822c9823 0x2e22608cc110599) (w 0x42438f4c1583fe 0x2f2c101855c982f 0x2eae5d5885a9833 0x217a0cec19d161d)) (q (w 0x1bc442f46d38da6 0x306e184873e8de3 0x15bc53184510bad 0x29262fd8a488adf) (w 0x281a59ccb111671 0x1a1c1cc4c1d853a 0x17fc5a04c1f8fa6 0x30860ea8a9c9683)))) (q (q (q (w 0x89a611c52713ad 0x96a612c189038e 0xa040c3425b8322 0x54c0288078984f) (w 0x4bc396407982b2 0x30ae0c88ab89853 0x18c215ccc290571 0xf742d0430f861e)) (q (w 0x8540228ab0985b 0x8dc17a4ab18432 0xad402481d0985f 0xe242c041d18566) (w 0x30c608380088b03 0x54c0a78073094d 0x2f463498bd09867 0xf22d6c3f70b59))) (q (q (w 0x2b7201ec3490156 0x1dfa027c059009e 0xe5c1ca830906ae 0x30d60de825695bb) (w 0x2ea61bc2a513e1 0x17ca61cc2090406 0xb844b14c3b8b66 0x30f602281d292c7)) (q (w 0x30fe123824b030d 0x127624f849d0cf1 0x30f610a8c3d0431 0x24f2487c459121d) (w 0x147c33c493d8346 0x310e00981929883 0x22608c1e11821 0x17b42c64c45826e))))) (q (q (q (q (w 0x24c4284c478bb2 0x312e0f282289893 0x152241cc08d1071 0x124c2664c4d8d7e) (w 0x314604b8228989f 0x8aa629cacd161d 0x315e04c8c55833e 0x2dc262cc657050d)) (q (w 0x7f442d4b718332 0xfac2cf4c5b96ba 0xade15b863098bb 0x317e25d83db09cd) (w 0x2d22549c4bb1526 0x1a2c27384e30946 0x12344514c6192de 0x31961218aea98c7))) (q (q (w 0x139a627c3c9189d 0xf343454c679692 0xf0e1e18bf498d3 0x13825fac0231531) (w 0x18dc3054c6b827e 0x18de2988b1c8c17 0x31b64e1847309c5 0x138c27284751691)) (q (w 0x1a9613286a498df 0x1492638c2371335 0x31ce27d84ff066e 0x167c42283850601) (w 0x1fc625d87f0908b 0x1bc263ac4590991 0x124c2fa4c778926 0x227e0e5889e98f3)))) (q (q (q (w 0x139a63dc0f30511 0x129409f8c7d9182 0x12944604c7f8946 0x1832640c4e509ce) (w 0x2112641c1330262 0x110c27048458826 0x321e1ec85a0990b 0x32260fb82030ac1)) (q (w 0x167c2d0857913b9 0x2dae1f18b6a93bb 0x1c405d4c8b93ba 0x323e27685ae991b) (w 0x24e2648c1010011 0x168249cc5cf0386 0x2432294c52907d2 0x8dc37c490d8b9e))) (q (q (w 0x32561a883aa9927 0x31ca3e4c5170f91 0x167264bc6110d72 0x23042714c998386) (w 0x31be0ba8c6e9937 0x327625183e51901 0x220a64fcb491901 0xba40c34ca187ee)) (q (w 0x7844df4ca385ce 0x2fba652c5fd137f 0x204c4ac4ca78272 0x32ae22689589953) (w 0x12fa656c52b1859 0x7f41684caf812a 0x8ac39c4cb1840e 0x1f40c482131967)))))) (q (q (q (q (q (w 0xc0c1d54213845e 0x20962498824996b 0xbca11fc23f05ed 0x8fc65bc67912c6) (w 0x198c2258445078a 0x124c3d489590f5e 0xf162bb8560847f 0x2fc22bbc2e50e61)) (q (w 0x7fc5ae473183c6 0x7741e24bf1840e 0x32ee04c822c9973 0x1c22297c52f0a21) (w 0x198c42a423f847e 0x6f411548558f52 0x124c4bd4cbd836e 0x14cc12985a092f7))) (q (q (w 0x91c1144cbf87ba 0x1c7a661c1d51983 0x6541154cc581f2 0x28544694cc78496) (w 0x203e0c8880e91a7 0x61a50ac30312a9 0x1eda664c29f0536 0xda2665c1910612)) (q (w 0x27e21b4c0610aa2 0x17f46584ccd8bfa 0x1cde17287369963 0x10f2667c0570275) (w 0x191c5744cd1865a 0x6fc12a46478322 0x334e151873a95d3 0x27e252bca5705a1)))) (q (q (q (w 0x33562fe818703ba 0x3352646c2511919 0x122266ac2a7054a 0x24443d7869706da) (w 0x76c1684cd78922 0x24c0d28b0c99b3 0x2da586c02f020a 0xc5eb4cdb80e2)) (q (w 0xbcc3e8873697af 0x33760ee855c8e6f 0x33662fe82e919b1 0x337e00180050281) (w 0x542670c3dd1919 0x2ba42cd4ce380e6 0x191410d4ae98b3e 0x32b61298cac8c8b))) (q (q (w 0x295a672ca630b21 0x295e2fe82d505de 0x82a673c065016d 0x33a603881dd0aea) (w 0x24d2675c3670ac1 0x1e4a49ac5ff0386 0x2e7411f4ced82c6 0x33be12f8286847f)) (q (w 0x17f418781c7059a 0x187a678c6310cae 0x3ec30fc08b0c0e 0xb3412f828d01fa) (w 0x17f418781c7008a 0x19ba679c6310cae 0x188412f860901f6 0x11c094808b059e))))) (q (q (q (q (w 0x3c1fb88f1090e 0x1a6411f80a519e6 0x124c39c85fd0fa6 0x1cf425f838d0e76) (w 0x189409a408b8e82 0x242406581358c12 0x1f4c67688ef0d32 0xb42304c3570926)) (q (w 0x85c0e383f7129a 0x1f4c31886990c92 0x1d0439c84930bfa 0x25e424346218116) (w 0x73430446258912 0x25362ff8c52839b 0x4d407d80c90cdd 0x8640c788250092))) (q (q (w 0x18c434c8649042e 0x1d043a78ced0fa6 0x22e39c808b0c42 0x1eb2064c5fd1519) (w 0x18863a5844d10ee 0x8623a7c2a30e82 0xc3c32481cd0112 0x10c10b48258c62)) (q (w 0x22e3a7808a98a7 0x7343048c531211 0x18c40c786990c92 0x1cfc1ab88250fa6) (w 0x7363a3873b097a 0x116426389790625 0x13bc2d988e90b52 0x62c4b186ab0cfe)))) (q (q (q (w 0xbc4678818f0322 0x1b5c66a874b12d2 0x18c437f86870cda 0x12f439f841d0fa6) (w 0x31d2189c53f0e76 0xc4c0e646098772 0x6c443741cd8e7a 0xb8417180870112)) (q (w 0x1bc417b8a570bb2 0x1d2c09480cb0b66 0x192436f82a30912 0x18c43d486990cda) (w 0x1cf441288ef0fa6 0x124c25e873f06ae 0x13ac66e41b18e8e 0x9ac14f85ab030e))) (q (q (w 0x17fc2fe829904be 0xb4409486248627 0xc3c10c81c70112 0x11642b283130312) (w 0x1bcc34c86490dae 0x1f4c31886ff0f5a 0x124c15188770e96 0x42425e873f0bfa)) (q (w 0x22c39e81cd0362 0x6445bf408b8e72 0x30b447f85150e8a 0x1d24117873f07ba) (w 0x1ed411a8709046e 0x308c3a241b18bf2 0x2e640d884f31996 0x8dc3a4822f0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x12fa0e6c73b0e8e 0x11342ee8515185a 0x1ea436f81cd0e96 0x1c2411b8749045e) (w 0x61a0e6c741046a 0x32fc3408313854a 0x15cc4a3462587ba 0x188431284be8cff)) (q (w 0x8d438481cd0e82 0x22c39c82370e92 0x159436787ae839b 0x8bc2d0859d0766) (w 0x1772355c7a90dde 0x124c35546cf889a 0xbbc1518ca88d57 0x15943d486ef0bee))) (q (q (w 0x12fc24983dd0b3e 0x8dc3a48741045e 0x22c3a7c2350e12 0x2d920e6c1cd0e72) (w 0x84c1434825906a 0x15942cf83b3072a 0xb4412f81c70a96 0x1afc4848129059e)) (q (w 0x17e434386990cae 0x8bc2fe87d30c62 0x12f439f874706ae 0x15d418949098e76) (w 0x64427d84eb1296 0x17f429385330e8a 0x251e2fc87b50a2a 0x1b7c4a38b030e95)))) (q (q (q (w 0x19fc35587a90a2a 0x8dc3a4822f1212 0x1cec25e82350e12 0x145436f8b028cff) (w 0xa8c3a586ab0f52 0x73439e87490cfe 0x22e39c808b046e 0x1d0425f8625047d)) (q (w 0x1cb40b1897e839b 0xb541538ca3047f 0x22c3a0873d0c42 0x8fc4738ca28c4b) (w 0x25ec2d885ff08e2 0x3264651423f85aa 0x2724396822f0e92 0x25fc304816305e2))) (q (q (w 0x17dc2b2823f0e96 0x1ea43fb866d0dde 0xb5424987d30c62 0x189439e84bd0e7e) (w 0x9945b2408b8116 0x7341c681b0847f 0x297411b8749097e 0x1ce43a086210e76)) (q (w 0x13ac11f41b18116 0x8bc03e80ba839b 0x18863a78a5c8c13 0x1ce2312c6ef10bd) (w 0x6c60d8808b0c42 0x5420dcc1b90fbd 0x167a310c2eb040a 0x194004467f87ba))))) (q (q (q (q (w 0x1f7e14f81868e9f 0x1532484c2651591 0x72c1ab88ef0b4a 0x1cea2d2c5f90d7e) (w 0x21dc25e82a3128e 0x1c24355859f07c6 0x8bc11b82350e92 0x1ea437785f70aca)) (q (w 0xb744bd85a50e8e 0x297425e873f0926 0x1d0c04587390362 0x6c603e83aa8117) (w 0x2c522d2c1f7030d 0x13c444b46ab8312 0x21ee43d8218928f 0x2b024bcc1bf0b49))) (q (q (w 0x13b45e94a578322 0x1e145f6878694bb 0x2fb43b1477f8efe 0x49a3aec75d0ec2) (w 0x6242884761804e 0x1c7a58ac5151593 0x11743b1416982d2 0x30b6181851096ff)) (q (w 0x1c7a5bfcb7f0e41 0x303a629c741089e 0x59c38f4c0f86d6 0x105c07741678e12) (w 0x26aa077c14f02aa 0xde40314c758b9e 0xa5421985129933 0x33b603380b899ab)))) (q (q (q (w 0x1efa3e0c3650f81 0x28ee1908a3b0636 0xc84089840f134d 0x33ce190843e99e3) (w 0x219267ac1e70ac5 0x33de28b88658f52 0x28b23e1c3210f85 0x14ac42d4a2d86a2)) (q (w 0x167c1bd895e8a57 0x45267cc3211006 0x33942c7409b8136 0x8e43e38aea99cb) (w 0x1e142d98ae08473 0x33ee5f385628f8f 0x30e2250c4a1174d 0x2e9e2be857b0702))) (q (q (w 0x2d405d8349007d 0x7160e2834c9873 0xf21a6c20917b9 0x8242c0403d8032) (w 0x22e255808a8b03 0x2c8a5eec13919b1 0x179c65c4b23896a 0x12c6258890e9973)) (q (w 0x33a2487c4ad189d 0x12f43e14c4f84a2 0x2f062058bc08f87 0x672611c5c71845) (w 0x5bc549419d8b9e 0x18de17e86369527 0x33c2630c16f18c1 0x179c5654cd9897a)))))) (q (q (q (q (q (w 0x12ce2598adc9597 0x332a56ec4bb18fd 0x12d460f44b7896e 0x28ee25e8a3a983f) (w 0x313a3f7c5cf0fdd 0x12d45b44c4f85d2 0xd161a289fa896b 0x322a4fdc5cd19b1)) (q (w 0x12b44bd4b6984a2 0x25ee2e68a3a895b 0x1f1e3c487c70f01 0x7aa51dc1fd030d) (w 0x7cc1594c7f83ee 0x1a5c36a85409917 0x332e229871e8a83 0x306c3a24cd98e82))) (q (q (w 0x17ec14982cc9837 0x139c4a7848099d3 0x2de65bc87588903 0x270a678c49b0e5d) (w 0x12024e1c4e308ea 0x238e47184e71486 0x214a521c3b30901 0x81c5e5412f825e)) (q (w 0x207e0ca881e90a7 0x2efa67ec26f0011 0x1d6a67fc5cf0342 0x1d123acc759089a) (w 0x210a680c74919ee 0x2df65be8bab9756 0x5e27d801705f1 0x176217ccbc107fd)))) (q (q (q (w 0xeb2364c6c90f3e 0x340e5628bc1843e 0x341628b86df159d 0x1d1c396849b025d) (w 0x22f4436412f8e7a 0x1d22436c3e11692 0xf6404d412f825e 0x126c5e4409b8642)) (q (w 0x1cb40ae87089793 0x2d54113415d8e3e 0x1dcc226877a96ab 0x33643a547898f12) (w 0x341e2db88a699b3 0xc0c2d788c309fd 0x174421d843f07e6 0x342641a84f89187))) (q (q (w 0x312a685c1951711 0x34143ca4c4b811a 0x1c9e47487a90e4e 0x1e5611481fb1871) (w 0x852682cbb5044d 0x13043934d0d846e 0x343e1038a9c8e4f 0x2912688c3b31969)) (q (w 0x2132689c26f0216 0x8a456283ad0406 0x34560f28365012e 0x2b2a68bc5b30959) (w 0x2244ac1e1112a 0x78c2ae8bcb1a1e 0x22562f389ab112a 0x42421d89d31489))))) (q (q (q (q (w 0x1ce411b87dc93a7 0x258c33c47dd8f52 0x163c290856d0de2 0x130c26382370b22) (w 0x1ce422c84550fba 0x274a3eec7a90d8a 0x1f742d987890ba2 0x1c9c26089110daa)) (q (w 0x1ef23eecd010886 0x12744d247bd8a2e 0x16cc17b877f047a 0x1b7c331845914ca) (w 0x274e4d587a90dde 0x17443b785b30f79 0x1dfa3b7c44d13a6 0x1ea436f85b31302))) (q (q (w 0x2e4c4d5477f8986 0x28023b7c76f0efe 0x42421d878507e6 0x16cc3c488950ba2) (w 0x110c3ee876f0f02 0x1c9c26084f11a02 0x1dbe16e84ac8e4f 0x1ea436f85b30eba)) (q (w 0xa6406e82728ebb 0x1c9e393875c8eff 0xb3a3aec08f179d 0x4e439647bd99fa) (w 0x23c1b283ac8fbb 0x274e1af838a912b 0x11343a085d10875 0x5bc0a74a018886)))) (q (q (q (w 0x78c13782d29727 0x2f3e0b1872c9797 0xb644534c45988a 0x198c4d08a6d10ca) (w 0x1c9c3a54a6d8f52 0x1d0422689128e4f 0x117460b88c29227 0x23ac35786d70886)) (q (w 0x17444d588350dfe 0x230e48984930e8a 0x29d2510c0611441 0xfdc6474d01811a) (w 0x179c5e58008991f 0xbdc117883c9797 0x271c39f483d92a2 0x271e655874092a3))) (q (q (w 0x29b638f8a6d0e79 0x23ac248848f0212 0x1d142e8800711aa 0x117460b88d49a1f) (w 0x1c4e385d11a1e 0x2c6c4544d0f9186 0x254418188269637 0x8b2413c7470f6e)) (q (w 0x25440c480971442 0xecc3e98693104e 0x1d0422687b10e8a 0x4245368744904f) (w 0x25464758491091e 0x25c51089af0451 0x1ec41d989511636 0x198c41385d1000e))))))) (q (q (q (q (q (q (w 0x20d427f49518f52 0x6243a286ff0d5e 0x305c21f82730606 0x1c4a8844308ba) (w 0x343c46188270ba2 0xeb453c855e904f 0x25460f28365012e 0x25645bf82dd18ed)) (q (w 0x17444a88b1b0212 0x13c468788271226 0x209e00388c30e4e 0x2402489c24d1a15) (w 0x1c9c480c6df0cc6 0x1ea434e84cf0766 0xbec1bd88b892a3 0x2542536c95f0752))) (q (q (w 0xbda53cc741089a 0x198441e46538ca6 0x280421f83fb0efe 0x2408589510886) (w 0x209c4618a790ba2 0x65411348278e4e 0xe41a7483d849a 0x222c1d440398a6a)) (q (w 0x17c02b86048a6b 0x25461ce83669187 0x29e63a384b50e7d 0x29b405b8343065d) (w 0x1cfa1a1c3dd011e 0xd0c5bfc7450e06 0x13045ce8bcf00ca 0x1134413872702b6)))) (q (q (q (w 0x27fa1a1c0090e82 0xcfc55f4c7790ee 0x2dfc1ee8a6d065e 0x1d0408080e1089a) (w 0xd0c0b48b9d179e 0x209c0ad87270982 0x1ef417387de8687 0x1dba55fc5e7189e)) (q (w 0x2afc3b7c73d10ee 0x1d042268b7f0eba 0x2e740b487270686 0xd0e4138bcf0982) (w 0xa6c2608b591739 0x1941ee808f0176 0x2e740ad80091636 0x5a40848bcf0982))) (q (q (w 0x344c3b7475d8ba2 0x209c39383430eba 0x2f3c09c8c448687 0x209c1a1876f0ebb) (w 0x2afe1ee88948687 0x1d1c41a8bd30e7d 0x2ec1ee89110d7a 0x1940468c4b038e)) (q (w 0x1d145e7815b1a02 0x31162608b9d049e 0x37c1f9883518ed 0x4043a28bcb04de) (w 0x2f3c0b4800901c2 0x209c1a18c450ede 0x2ef400441018e4e 0x49404a80bc8edf))))) (q (q (q (q (w 0x10ec45488410fc2 0x1f8612785d10882 0xebc05e8037065d 0x1d045bf809507ba) (w 0x2e74127816902b6 0x25453a4bcb8982 0x28043f08bca988b 0x93c3b780d301b6)) (q (w 0x13040808169173a 0x1c9c1a1882702b6 0x9721a1c74b0203 0x84139476f837a) (w 0x69455147e18046 0x67c04c8a80904f 0x8b40de8b049403 0xffc45f4aa38456))) (q (q (w 0x2024582cabb000a 0x2f2e41585d1021a 0xea246fc00511bd 0x12ac2308431027e) (w 0x17445524c4f8fb2 0x2ca43534aa59056 0xfcc4934b299156 0x24c456185d70606)) (q (w 0x1bd43c786fb0f3e 0x145c27684ab0dde 0x1d244278744924f 0x16cc49389a49263) (w 0x21ae28b886a924f 0x278a63bc2570171 0x159c3564d0188ce 0x1f145c384408d5b)))) (q (q (q (w 0x20ac2fd8bcb0956 0x28a43a347c59012 0x12ac1f984291586 0x1c3a5c3c8091056) (w 0x202e40587a505ba 0x202c5b989730e71 0x13b43a385e706be 0x2e1c3e283030f66)) (q (w 0x1ba436f866d0df6 0x13940ad85b30bae 0x110c23088bd027e 0x202441587d90956) (w 0x162a3e2c7450a2e 0x2b142b28b878d92 0xd9468a83b10f2e 0x1d1428b8bcb0bd2))) (q (q (w 0x1f1427083db0766 0x202455284ab0e92 0x2b0a685c5b30fb2 0x2352431c56710c6) (w 0x179c68a8d0b0866 0xfec00488630e8e 0x145c41585fb07e6 0x138409f83b30e8a)) (q (w 0x2a9425587490f8a 0x16cc5e587d91012 0x1d34364859090c7 0x145c2f48d150e72) (w 0x13841ed83b30e8a 0x242d987d91012 0x218c21d8bcb0216 0x17ec25587490f8a)))))) (q (q (q (q (q (w 0x1d1a364c82b154a 0xc0c36489ab0d5a 0x13841d98863086e 0x17ec3ec84ab0f8a) (w 0x1d2428b882b154a 0x57440546ad8e8a 0x2dcc0f480be8d93 0x19b402c88fd0d92)) (q (w 0xe1c1d686e9158a 0x175c41484a5070a 0x136426d88bd141e 0x1f64255844308d6) (w 0x2b120f4c5b30a2e 0x247c497877f0446 0xffc1d683010216 0x1f6425588c5081a))) (q (q (w 0x21aa1c3c5e70bf6 0x28841b28ac50aca 0xe1c21d810b0012 0x179c0f485b30956) (w 0x1ab424689270e8e 0x1d243ec8d011796 0x17ec41587451012 0xb7c39644db954a)) (q (w 0x1b1c40b873d10be 0x345439c874d0b22 0x128c21d810b0012 0xecc1ed813f081a) (w 0x1d1c2f381e909b6 0x145c356848d124e 0x34043a487450956 0x20ac55285fb1012)))) (q (q (q (w 0x2b120f4cbcb0fb2 0x77c33484db9556 0x1ce438581870fa2 0x1d242f48d150542) (w 0x56c1ed83b30b82 0x24b421b839b15ae 0x10ec0858009082a 0x34044958a0b081e)) (q (w 0x7a43a584691012 0x2a942fd84ab0fb2 0x18a0efcbcb1056 0x5dc0ed806b0272) (w 0x240ef82a1030e 0x42c084839b0742 0x2b5c21d843707b6 0x105420785c1125a))) (q (q (w 0x1d2c234892b1416 0x20ac4048d0103d2 0x1f642558aa50bf6 0xe14380406b9796) (w 0x77e53683151172 0x7a62cf80ad0f2d 0x97c2d9887915c1 0x6541108baa8d5b)) (q (w 0x313c3568a450532 0x15e41bd8747075a 0x22f43a588b90ae6 0x12ac221846908ce) (w 0x174403587d907b2 0x6565e587451056 0x23c0c3825119d9 0x23f414e81770012))))) (q (q (q (q (w 0x103421d810b0212 0x1fc42e8895f0952 0x240c2988a6b0a66 0xf642558bcb1146) (w 0xa8c0bb46ad8fb2 0xeb42cf80ad0d8f 0x29ac3568a09125e 0x12ac0ef89030a62)) (q (w 0x228c3f8882b07b2 0x1ab63ec806b032a 0x4240048abf02ed 0x29ac1c3843b0216) (w 0x1fc445186ad1a02 0x20ac2e88aa5032a 0x1f641ec8bcb0956 0x78c12a406b80d6))) (q (q (w 0x1ae0358808832b 0x26a1c3ca370011 0x4540d08cf9015a 0x28a427987bf139a) (w 0x11a423388bd141e 0xc841d7805b070e 0x2f2c3ec84ab1006 0x2024415806b0b9e)) (q (w 0x1f641ec88088137 0x173c66a40ad8136 0x2c542c846ad8226 0x1b6432488470432) (w 0xecc03585cf0db6 0x145430b46c98136 0x16a42d9874b0bca 0x1f439c874d0d92)))) (q (q (q (w 0x13cc2a986e514fa 0xfcc0ad86ad09d6 0x27ec1c384e3087e 0xc843a488bd0226) (w 0xecc2e78bcb0956 0xf341ed806b015a 0x20ac3ec809b1012 0x1ac2e784ab0c02)) (q (w 0x28dc4668112815b 0x26c3ec84d900d6 0x1ae05688091056 0x1f8a04dc8590b51) (w 0x28f42cf40ad8cda 0x4543e1895d06f6 0x1ac39d46179006 0x1340c889fc8d5b))) (q (q (w 0x98427f85f30a8e 0x15940c6854904ca 0x22e42768ae10606 0x205c30b874514da) (w 0x1b843c786bb0df6 0x118423385db0dbe 0x1f6425588a30886 0x1ab4404882b00d6)) (q (w 0x13cc3a3874b0b66 0x24c436e87b288c3 0x1d242d988090956 0x25ec642874509da) (w 0x20ac3ec84ab08c2 0x13cc3a3874b1012 0x1d1428b8b8688c3 0xf643a4897b0ace)))))))) (q (q (q (q (q (q (q (w 0x1d1c27984610766 0x16cc404882b0fb2 0xd7c45e44618e96 0x22e42b988bc89ff) (w 0x228c23384ff1006 0x13fc32583868c2f 0x1f642e6880306ca 0x19743d2870e8d77)) (q (w 0x1b8c374866d0bce 0x1f64272882302b6 0x64439c84ab14de 0x10bc3c788bd1066) (w 0x1b8c1d486df0606 0x1f64255844309fe 0x138440486ad1056 0x185c3a486bb0e8a))) (q (q (w 0x202441587d90956 0x13fe230874b0b66 0x197641588bd0fb1 0xe1c04b870b05ed) (w 0x2024190843f0042 0x56c41585cd0956 0x294c43985108d93 0x20ac2e688090642)) (q (w 0x138a36cc4ab0cba 0x1b641b286e50d92 0x1b6c37d866d0dbe 0x44c27583f30b52) (w 0x20ac3ec84ab12f6 0x19743a488090e96 0xa2c1d08bac8d93 0x2ca41fd80f3086e)))) (q (q (q (w 0x12ac2fd813f079a 0x2d2c55d46d98fb2 0x345409f86d90012 0xf64255855b0bf6) (w 0x2ae439e46d98fb2 0x8ac385c1890dbb 0xe745d7855d03c6 0x8bc3a687390db2)) (q (w 0x211c2c585910aca 0x176437486e70cae 0x13c432e86ad1056 0xf3436487450a2e) (w 0x16cc23083b307b6 0x13fc1ec87490e96 0x43a1cec8090fb2 0x45421f8027023a))) (q (q (w 0x1ac2558321146e 0x17243ec84691012 0x2a8c39c44619056 0x17a435681890322) (w 0xc0c1d086b10c02 0x1704353843701e6 0x1d1446784ed081e 0x1ab43a384f308c2)) (q (w 0x172409f83cd068a 0x1f64255882b08d2 0x154c41144ff9012 0x47408780210dca) (w 0xc8451b8461087e 0x1f64234806b0956 0x1186404882b0b92 0x190c32a81c709b5))))) (q (q (q (q (w 0x1ab40c8874d0516 0x61a26dc7450e92 0x1ce453f81d9197a 0xe841cd806b09b6) (w 0x1a9c21b891b01e6 0x1184467840f0b82 0xf6c1e6813f09fe 0xd1427188a30766)) (q (w 0xe74234892d0b92 0x202441587d90956 0x11866628740873b 0x200c4ae8361070d) (w 0x200c1b2838689b7 0xde44ae44ff8c96 0x12ac1ec81df1006 0x2024415839d0fb2))) (q (q (w 0x25ec493874483bf 0x1d1c27981df0e92 0x20ac404874b091a 0x200c45c4553873a) (w 0x1cf2321c379070a 0x195632b88871356 0x3cc2b285f10dee 0x103427f88b31172)) (q (w 0xf643218301117a 0x1ab4415848d0956 0x1d2c3ec839d0b66 0x186c15c46439012) (w 0x197622186e30dd2 0x1bec14489991105 0x176437486df0cae 0x1cf40e382650cba)))) (q (q (q (w 0xe1425288d3158a 0x20ac25582ff06f2 0x1f641ce85b30d5a 0x1d243a285171012) (w 0x176432a86e88cbb 0x22cc07986ad0956 0x145c32e8301081a 0x12ac35d874509e2)) (q (w 0x1d243a5839d0b66 0x202468085530c86 0x221a32ac7d91056 0x145c39e85d90f56) (w 0xe6c3a284f11396 0x1fa421b811301e6 0xf3426c813f081a 0x154c32187490caa))) (q (q (w 0x1f642558d010b66 0x1ab4404882b073a 0x21a44d245538e96 0x145c1ce848d0b66) (w 0x1d2c0ef87490e8e 0x20ac2a985cd0e8a 0x176428a865283bf 0x1bdc37a866d0f3e)) (q (w 0x26a42b285b30be2 0x56c1ec839d091a 0x17ec4ed88bd0fe2 0x1f64404882b11e6) (w 0x7740f18ae88c87 0xb7439e82d10aa2 0x16cc0a581730ffa 0x12342558af51676)))))) (q (q (q (q (q (w 0x1fc40ad83d9073a 0x22d417e87d9117a 0x276c32188091056 0x20ac47985fb1012) (w 0xae613282b88c87 0x64444687d51065 0xae439e81e30e72 0x17c42b2855d038e)) (q (w 0x192430d878f102e 0x176437486df0dc2 0x261c2d98a0f14d6 0xe7424687d90956) (w 0x1d2428b86ad1012 0x2b2c0f1871a8573 0xb74336873d05ee 0x5cc2ec86e90ffa))) (q (q (w 0x123459d8af50b66 0x56c17e82fb073a 0x12ac415846709ce 0x23cc2fd82b90fb2) (w 0x77c32187490a2e 0x20ac2a985cd0e8a 0x78c39c42b98e96 0xa2c39e81910ca7)) (q (w 0x17643748657110e 0x159421c855d01e6 0x261c2d9887f0736 0xecc26c813f081a) (w 0x190c3a485170572 0x23cc2e6874503be 0x1f6425585530bf6 0x2024415839d091a)))) (q (q (q (w 0x21ea0efc74b0d5a 0xeb4180807d070a 0x3cc21d88c5081a 0x1acc32486570516) (w 0xe74255819109f6 0x11a42e486ad1012 0xae641587d903be 0x61c12782a502ed)) (q (w 0x139c41888fb0b3e 0x20242558a6b073a 0x20ac3ec81df08d2 0x13b429982b90e72) (w 0x2a6428a87470e8a 0x192c26d839d13ce 0x77c2e487d908d2 0xae6035882b1012))) (q (q (w 0xae41cdcbeb119d 0x11a432584db073a 0x20240ef85c90fb2 0x7a42af42b99056) (w 0x7a61bc8385075a 0x10dc079830304b5 0x7a4180840d0876 0x192c27386ad0e72)) (q (w 0xae427f84f10e8a 0x279c28a84ab1012 0x20ac0ef84690b92 0x167a0f4c7d9073a) (w 0x96e1bc83851a06 0xaa404a824f13ed 0x43c0e2800702ee 0xc04206843b023a))))) (q (q (q (q (w 0x279c29981e904b6 0x29ac1ce84e700d6 0xae432584ab09fe 0x77c23485c91012) (w 0x13fc1cd882b0fb2 0x1724404839d0572 0x1f640ef882b08d2 0x11a42e4880913c6)) (q (w 0x1ae41587d903be 0x103420a8113119d 0x1ac1ec83d3027e 0x20240ef85c908d2) (w 0x1ae3ec839d1056 0x1ea0efc31d0871 0x1ee05b80bd0402 0x1d5a0f4c2e51149))) (q (q (w 0x96e3a8870d18ca 0x65215cc52713c9 0x15742cd81bf03ee 0x159c3af41958b3e) (w 0x10560da8b98873b 0x12ae61185270a1a 0x24fc49b85c10551 0x13ee53484e289b7)) (q (w 0x27e227fc1e114fd 0xcf421b45538bf6 0x195603587a88c87 0x960128021087d) (w 0x1d1a32ec6830969 0x1c7a341c73f11de 0x59c3a146a782ca 0x1ac0c8864482cf)))) (q (q (q (w 0x14cc2ba81868c8b 0x2122356c5a10b3e 0x35466846b186fe 0x1ac4be46b3800a) (w 0x1b2659e87488d77 0x139a36cc6ef18f1 0x1d0a373c3e702ea 0x93c29446e9979e)) (q (w 0x38408181268a53 0x1cfc1de87488e1f 0x1d5e11b82f08ea3 0x1d7e38f815f0e59) (w 0x29ca295c1810a55 0x11ac273477f8346 0x14be0cc852e8f1f 0x1e5e19381a30a25))) (q (q (w 0x61a3d2cbfd0e91 0xb5457f47a997ba 0x24923d5c2f3045e 0x85a3d9c40d0826) (w 0x58438447bf95ce 0x1eac17b41618e5a 0x1f0e03588ec8f57 0x1ece49287b316dd)) (q (w 0x1c123b5c5b30ed5 0x1a82382cbc9111e 0x302414c46a180d6 0x1ac21147c58ba2) (w 0x133e03584ce8847 0x1222265c06b0995 0x1ac243448980d6 0x12160358484890f))))))) (q (q (q (q (q (q (w 0x1322266c06b0999 0x1ac21344c980d6 0x10960358424884f 0xe52245c06b0915) (w 0x1ac1cb439580d6 0xe4e0358392872f 0x1e4a1ccc06b0731 0x1ac30e479380d6)) (q (w 0x1f5603588ea8c3b 0x19ba3ecc06b11d1 0x1ac3d6466f80d6 0x18c603586308f5b) (w 0x244237fc06b0dfd 0x1ac3e9480980d6 0x17e603585f88fa7 0x2612405c06b1231))) (q (q (w 0x1ac1b7482980d6 0xc46035831086df 0x1ec2415c06b1335 0x1ac57b47b180d6) (w 0x21260358a509063 0x1eda431c06b1325 0x1ac4ff47b780d6 0x21ae0358b7690d3)) (q (w 0x1eea3d7c06b0f5d 0x1ac37947bb80d6 0x1bc603586f08de7 0x227a439c06b12d1) (w 0x1ac4ad487980d6 0x21fe0358c7090f7 0xc3a37cc06b0df1 0x1ac4bf430f80d6)))) (q (q (q (w 0x203e035880e911b 0x335a323c06b0c8d 0x1ac15b488f80d6 0x227e0358c92856f) (w 0x33da352c06b0d49 0x1ac4c048b580d6 0x8e6035823891a7 0x219246ac06b15dd)) (q (w 0x1ac2a0486580d6 0x40603581008a83 0x1c9a42ac06b10a9 0x1ac2c4472780d6) (w 0x1f2603587c88b13 0xd0a474c06b1515 0x2c440c3406b80d6 0x2c4c475c5fd0687))) (q (q (w 0x23ce0108c1291db 0x1f4a31acc150c69 0xdec4c148fd8d32 0x24461ec859f1252) (w 0x1da2230c4610e75 0x126c32e49198612 0x1cf43968b231852 0x19763a3873f1836)) (q (w 0x2dd4494800315b1 0x249e01181aa923f 0x6ac5c4809d0455 0xf7c2c9894a9263) (w 0x256e1fb8426926f 0x25761138bf50451 0x12ce1ab84b30ee1 0x33ea4b4c30912b5))))) (q (q (q (q (w 0x8446f497d83c6 0x24fc1408be491bf 0x2606032815092ff 0x116e22b845b0cf1) (w 0x2c824c2c2810551 0x105629385e7082a 0x1dfc1138bb5161d 0x23c1d74993848e)) (q (w 0x266e42284e69333 0x5e2085c10b107d 0x295241fc0b900e2 0x13324d4c4bd021a) (w 0x10ea4e5c3b50922 0x442359c6b3097a 0x2f2088c003000e 0x80c47f483f907e))) (q (q (w 0x15d45ae49cd92ae 0x27de25e8cf293c7 0x11343e987f70991 0x49c3c580be93f7) (w 0x2826057815893ff 0x195433686ef1391 0x261a4e4c2dd0c62 0x23c6734a3786a2)) (q (w 0x295640b880894a3 0x2fa539c0071779 0x29f603981510242 0x13a2545c1cb1015) (w 0x30ba54cc1750d16 0xddc4a84aa585ca 0x2aae5f3856092a3 0x2f0a55dc19f0f99)))) (q (q (q (w 0x34c1694abf9976 0xa3c6084ac584de 0x18d62fe86351597 0xe5256bc5cf0a25) (w 0x13cc56b4ad986ae 0x2ba62f389d495c3 0xb4a52dc5e714b5 0x68456b4aef97c6)) (q (w 0x2bde1fb87c295af 0x24ce2ff81a51265 0x16742cf84f1126d 0x24de25d85fd16ba) (w 0x255258ac68715b1 0xfdc2454b298d26 0x7fc10280be9677 0x2dde1268738967b))) (q (q (w 0x26aa0cac5e70329 0xde41b34b878b96 0x2ed62f38cf4975b 0x29ea5d2cba5030d) (w 0xd3255ac249156a 0x2ef61d680b900aa 0x28841b58bc103d5 0x7e40c341f783ee)) (q (w 0x2eea5e0c27d11ce 0x25c60f589710006 0x250a5ddc3f70ee5 0x2b8c445830112ae) (w 0x255e11387389117 0x1f464a4ae38312 0x2f261a88b3a9787 0xae25e5c34112bd)))))) (q (q (q (q (q (w 0x1f3439c42b98b8e 0x1c0308b2a97d7 0x17245b783fc9657 0x171c4cb4b6f87fa) (w 0x2fd62e489a6932f 0x121a604cd090e89 0xfdc4344c1187ee 0x5960b288549827)) (q (w 0x30562ad83771295 0x1b12611c2491601 0x142a627c5910caa 0xc42632c93b067a) (w 0xbec4a5431187ee 0x31e6121858e98e3 0x322649c4bb0e7d 0x7646604c95838e))) (q (q (w 0x624275850c997b 0x331634984269983 0x21ca585c5fd1615 0x12cc1ca4cd1846e) (w 0x184e30988088967 0x13c45934cd587ee 0x339e34285f899af 0x2f2679ca551149)) (q (w 0x1a2a67ac091005e 0x338a67bc4d119c6 0x29a44e144a5894a 0x124c26549c38ff2) (w 0x1cc1f180be99f3 0x33ee070815087c7 0x1792078c41701e1 0x2fc46114417930a)))) (q (q (q (w 0x340635f85f8930b 0x159c37ec6550df9 0x8a449382269a13 0x342e06e8270924f) (w 0x1b9a687c3c90999 0x78c3d546e788f6 0x346e0d18cba9a33 0x8b268ec4610cdd)) (q (w 0xd5c2a54abf957e 0x168268fc5f90d7e 0x1b021cfc661073e 0x5c44e146618366) (w 0x270e24d87fc8d83 0x166c11785150f45 0x28f41d747a38b3e 0x316662c86309a43))) (q (q (w 0x1d1c1fb83570915 0x29542fb4d238e7e 0x17fc17d8bca94ab 0x349617286f09797) (w 0x17fc2e6842f14d9 0x24a41bc8982885f 0xde41d449838bfe 0x111422586789a4f)) (q (w 0x1bae67386ea9a53 0xede1dd83b70cf1 0x228a1ddc1bd0b49 0x21142724d2b917a) (w 0x34be16e8a549a5b 0x283a698c5b30de5 0xcfe1d683af067e 0x24b423485c90f65))))) (q (q (q (q (w 0x48c01d4d338972 0xebc0db80a90032 0xc5c273834f0a22 0x12ec2e384790a5a) (w 0xee2e788108033 0xa62054c5fd18c1 0x8bc439412399d2 0xd3e566882c862f)) (q (w 0xf6c04a833f18bd 0x12ec1ed84e50976 0x1cd624d87349023 0x221a674cd010a99) (w 0x2b52680c6630ca2 0x317c1ed84bb08f6 0x110c59487d295ab 0x28a4181846b0e82))) (q (q (w 0x12ec62f868b07b6 0x34d655386f89653 0x12143a585431a61 0x1a5c10b874107ee) (w 0x1d1c31888090c92 0x11ac1178b29091a 0x12ec6378c5f08fa 0xeb4408873900fa)) (q (w 0x85e56a83db0976 0x202a2a1c2490e71 0xc7c287480b84ca 0x20461268a9a863f) (w 0x158a445c5731115 0x26d256ac36503ca 0x34c50d49b586ee 0x2ca60b78b5a9437)))) (q (q (q (w 0x27da47cc8f907d9 0x4ec16849f78b9a 0x8a40da87cc96b7 0x41464841b583c6) (w 0x36606c8cce9923 0x53a4a8c05b12a1 0x2cc5044ccf826e 0x34de2a883aa9413)) (q (w 0x89a422c78b1089 0x2d36135883d169a 0x303640486d51819 0x30523dfc74d0f7d) (w 0x1c22426c5fd109a 0x211c575c74915d6 0x5a43a14d398bf2 0x20de41b87769a77))) (q (q (w 0x326a69ec237115d 0x326e534896f02e6 0x34fe3a486c90b19 0x7aa5cfc37d173d) (w 0x1d226a0c0b903f6 0x313c3a44d43846e 0x2d360f08b4c9a8b 0x2aaa578c5e715e1)) (q (w 0x76c10541e783ce 0x351e3a887ae9557 0x1d221b1c3630ac1 0x124c3a14d49913e) (w 0x2e7409c89809a97 0x2e726a6c15b0dd2 0x1eba6a7c15b016a 0x2b1c3724d519a96)))))))))) (q (q (q (q (q (q (w 0x1b1469f46e5822a 0x1d344394ac78caa 0x19e0338c389aa7 0x1ba46a94d558006) (w 0x23c0334d578976 0x1ba40bc83171aae 0xa840c387a90e72 0x12ec001826b0116)) (q (w 0x25c147822c80cf 0x61a033c06703c2 0x25c4898d5794f6 0x1c1a489c26b03c2) (w 0x198c6aa82f305ca 0x21cc32a8855045e 0x1ea437481790e0f 0x1ce4045826b030e))) (q (q (w 0x2a7c1684d598976 0x76c02b83a31962 0x244c15081871ab2 0x19e2fe826b00ce) (w 0xa8c3d4875f1119 0xb4416a826b0542 0x1662fe805900ae 0x1c1e12881770e0d)) (q (w 0x15d460649138ebe 0x16c42f0859d0a22 0x134c19584010836 0xf7c1f288c10972) (w 0xaf4555459d8006 0x2abc2bc806f00c6 0x16740bc8d5507de 0x16412f83451226)))) (q (q (q (w 0x1ea4076818703b6 0x172c033828f0e72 0x9ac15082a304de 0x2e45b1887280cf) (w 0x16842cf81c50412 0x1c1c151875f0006 0x61c3d4875f00ce 0xa84151873900b2)) (q (w 0xa3c5a6405984d6 0x18d4476405980b2 0x9ac503406783c2 0x1954331873680df) (w 0x1ce45ee875f01db 0x164033806f0546 0x19e0f18bfe80b3 0x1be1d9859f0ea1))) (q (q (w 0x16420bcc173193d 0x3b439c41c5846e 0x1f443a440ed8ebe 0x91c39c42bd8cda) (w 0x16460b980bc87df 0x16760db8867030d 0x2c3c0018acd162d 0xac42b46358342)) (q (w 0x17441688c28e0f 0x10c62188ade8e6f 0x1ea61d88377075d 0x286a461c3b3189d) (w 0x18c2476cac503f2 0x323c3c042bd857a 0x113426549138f0a 0x2a7e2e38b70940f))))) (q (q (q (q (w 0x27b2555c5330b41 0x171c29749ed85fe 0x1e5e2e687968a5f 0x624d4c5d11351) (w 0x179c59a401987a6 0x2b160ee8af0955f 0x42a56fc0051a25 0x173c1a7410b8ba2)) (q (w 0x12960b984a4869f 0x3372578c3471795 0x5d410b4b358bce 0x154e2e58552842f) (w 0x185a5a6c1811aa9 0x17c595461787b2 0x1ace06e86b29657 0x10ba5b1c4b91741))) (q (q (w 0x173c31a442f8b92 0x1cde02b87368c6b 0xe2436c4b910d9 0x171c255403985fa) (w 0x29f60b78a7c8957 0x1e5247cc2fd11f1 0x179c68c47958302 0x79e4e081e696e3)) (q (w 0x402218c0290861 0x35435941018baa 0x1cde00187368d67 0x25f201cc3e90071) (w 0xbfc47c43e98bce 0x1e56123879491f3 0x24424bec4b90f65 0x113435049118976)))) (q (q (q (w 0x2f2e11886609743 0x1d2a5ffca7b0e71 0x6241874c9f9942 0x32c614e81869943) (w 0x167a66ec1dd0191 0x15c5a64d1389ae 0x3556259873e9a33 0x124c2664d5995ce)) (q (w 0x357647381869ab7 0x225e44b8c190451 0x30542cf89790b35 0x1d7a4bccae50ae6) (w 0x5626afc15b02a6 0x1460a0813d00a2 0x2a6a09ec62102a5 0x1ce2310ca87037e))) (q (q (w 0x7644934a879986 0xdf42ad4d61830e 0x3226b1c5fd0712 0x50244bc5fd112e) (w 0x75c1164d6580ae 0x1c04e4d679502 0x23f453c4d69800a 0x5543744d6b9a96)) (q (w 0x90c4394d6d82b6 0x1df43c885d89adf 0x2fb43a547918ef6 0x30a415b4d718e8a) (w 0x35d62b2806e9ae7 0x35de3a482430e11 0x1c3a6bcc24b032d 0x35443a14d7b8f4e)))))) (q (q (q (q (q (w 0x35fe08180de9afb 0x1cbe16e82e50e5d 0x13a2028c05102a5 0x28ec2b14d8182e2) (w 0xf4c27d4d838ab6 0x156c1bc894a87a7 0x119c270455b89d2 0x97c01d44679172)) (q (w 0x361627584f10b5e 0x291e209878b148d 0x108a555c24d1555 0xee424e4d879836) (w 0x2c4a24ec4cb099e 0x2c3c60d42bb8576 0x33a434384eb0732 0x1cfc03e82230fa6))) (q (q (w 0x2192265c1c70e82 0x127c261823d1882 0x205c33188a505e2 0x202432a85bf0b7a) (w 0x8f63a487471a12 0x2cfc11e87d7044d 0xa9c0db81c30e96 0x8f61578181041a)) (q (w 0xb5411e449f8e86 0x21ea11ecc3f0e86 0xbbc2cf87490ea2 0x2543a38743093e) (w 0x133e1fb8682893f 0x53c47d80a7093d 0x1d7400480e102a6 0x1d0c0c08091011a)))) (q (q (q (w 0x127e5ea815b0dd2 0x127c2decc3f1661 0x49a11ecc3f047a 0x4dc0708a1b19ee) (w 0x1d0224fc0a918c2 0x133e25c849b099e 0x1bc4589c2a70e95 0x133c6378b31891a)) (q (w 0x25439682e50e5a 0xd45ea85bd093e 0x8aa24fcc3f1686 0x1d1c1ab81b70996) (w 0x17fc25c873f14b6 0x3184549813705a6 0x127c17682bb0152 0x30fc0cb8b430302))) (q (q (w 0x347211ec15b047a 0x12942518b4916c6 0x97c068873b1abe 0x4dc00382cf0f7a) (w 0xaee002815b0ebe 0x1d2c24fc4430fb1 0x5e65a4817909ce 0x5e425180e702a5)) (q (w 0x1d7c09b82bb0bfa 0x185437f44cb82b6 0x1cec601818914b6 0x1f5c40f8091044e) (w 0x133e157820d1132 0x1e922dec1b71945 0x1d1c54f8b9909d6 0x1b7c46587408c2b))))) (q (q (q (w 0x34223d2c74b0caa 0x12e43f9481f8b66 0x1af430a87a51133 0x20d45e946159012) (w 0x18543a281c70e8e 0x25439f88090d7a 0x16f458482270456 0xb9c6518c3f099e)) (q (w 0x133e38f8d3b0ebe 0x16f664083e71935 0x2bfc39f81c717a5 0x202435e85bd0976) (w 0x18563a28747106a 0xa2c3a4811b1169 0x67c05e873b07d6 0x2440ad8189003a))) (w 0x7637f87fb0456 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,59485062437019035034756677438475403335),(12,1121523315909451977),(14,37388107518863844169741684219461247001),(18,9076798002144061022343),(25,65289410570967669760229511),(28,72845750544066088493457553),(29,1040432131183337622),(30,114910240563337),(39,71333560143779537324466315),(40,66497856892333821558685842),(41,6494024117452704669832),(44,9187482954240879911051),(51,1062978719843836079),(53,9150621010532305518689),(55,1062962773569052753),(60,544755279439118145865691332752),(61,515044717463179285298995609736),(69,123160269013145),(77,176479401689170),(79,113261375783055),(80,117659959230615),(84,1130527212065464465),(86,29058621488),(100,8670987650768647307402),(103,8117414157133615882380),(108,98416760938639),(118,131953073553560),(119,465519862336850895076083253388),(120,995394484165582994),(128,8486502173637977514081),(133,8191327264458348617875),(136,117657945956491),(137,1040450275608510671),(138,1040455773166624934),(145,56826413428427738337034390),(151,1080992565912895535),(154,2139948428184489377798),(158,66497783078335928956305556),(159,123709286916303),(174,85772108693537),(176,10470162465),(178,3154321425),(179,123155504037921),(180,10201341985),(188,8302034748845545726097),(191,222104838873135),(198,13208413748962376736809),(202,72846488553454369890590864),(203,792729753027223687),(206,69823804974949733793865862),(212,9187564044322335940742),(216,936862535504150543),(218,1058448728514699406),(220,126455515504777),(226,1657386792259289135),(230,1666456662535790647),(232,777516413555760094553181634604),(239,67103352950441143818174599),(243,9224435015572069507211),(244,1711429987989159965),(251,70730351738687069399425195),(265,3288653839),(267,1013423727491358865),(284,508963937799495697),(286,56523923683073303147323425),(287,1666385744035799095),(290,33851841631294956146851856),(300,131953275027600),(301,111230030769542853118722102),(313,9076635854412245549202),(316,103915862761628),(344,916185040805901156987932467227),(347,32989308600346),(348,75264524642109967430238414),(349,619038028656861488758498926625),(350,16106512416),(380,72543851211626049359200400),(391,26391433527334),(392,103375185313602399407554632),(393,136900741759129),(395,1450016),(397,1040453574210543817),(399,8560329705973458714759),(412,13208332681419164295238),(415,8191349783555661750414),(417,1126002722723938472),(418,136905708150985),(422,130302598029450),(423,8523413676186657964167),(425,3099408829990284967942),(430,32039633624114613744893962),(433,9224435015573210218635),(436,130305953980587),(439,1504253408134668358),(451,8523368657784717525126),(457,1504246261309063238),(458,1504246261309063182),(459,1504246261309030414),(460,1504245711217672206),(461,75264709150085300463796424),(462,1053944574970273850),(463,74962293151167066548863143),(475,1837530776011939919),(477,12081045675),(481,34155733450810477590773809),(482,9224430495480707129514),(485,29017319088589939268976656),(489,68010268680584050488115357),(497,72845344589573134576918664),(498,132506252378321),(500,8670987631525918793884),(503,97318390079534),(522,9261387053816064991401),(523,75264709114048804245799064),(529,1540279456911474758),(530,1540279456911474710),(531,1540278906820018198),(535,74660061745808503788404943),(536,126458401448087),(557,1837521980254421017),(560,117659959230487),(563,5030634340139659691400424112971984),(575,136903761952921),(576,614086269754220192650973413528),(578,190221686292554),(579,190221686292506),(580,190221686226970),(581,190221015138330),(590,15054128484548048707616),(591,1777785),(592,7600761199081552584785),(594,8301958157414907936913),(597,75264524655623515695136942),(598,7785422908),(599,1585320400987529296),(600,12987052816778052313120),(601,100953940049993599566864398),(602,1558304301116940314),(603,3948067150369521066031),(612,1585320401323098192),(613,68009014171351308936814625),(614,1585320401323032608),(615,6973711529209997959201),(621,616566985868164852638689968280),(623,69521536640073127620591777),(637,8302034751047253360797),(639,69520134529876093897367686),(644,15235342503),(654,124829782166441717450604631),(660,1085494517279613073),(661,1085496168560328873),(663,1121523314097250473),(666,8892330559207405863110),(672,1878064823469310034),(673,132503030833198),(681,9187591041181961060522),(682,16846184619),(685,5071186779644191149586023313948832),(695,7626485627525553365355790273511464),(696,33853944816845430664527916),(699,113260167282749),(704,16108069005),(708,544997683829080096),(712,68009751991577410062631048),(718,1126002722723913882),(722,98967926169768),(726,1666395639640449079),(734,9187491980680044454033),(764,424),(769,213856219643910),(770,69521425946094037854437510),(771,216055242899462),(772,7674566190327541407759),(773,162181455118376),(774,222652312666118),(775,224851335921670),(776,224853617901608),(777,7785300018),(778,2787932109938365535449047563641936205994762385),(779,74962293205220159091564751),(780,2842939),(781,3547451),(782,486439342794424380),(783,2877773149089082458118),(784,9076838540035581362345),(786,226507516248124),(788,3318049),(789,3350817),(790,216057524879400),(791,32038452888361113923944458),(792,432),(793,3187043),(794,571996610354788220889556443309),(795,1121528813467541680),(798,164380478373928),(801,74357129233564152391934153),(802,463901001343385614),(803,255041945181199821217651351566),(804,3547439),(805,9076770979996071747719),(806,3186995),(807,3350835),(808,3383607),(809,129205167022126),(810,413),(811,3547447),(812,3383611),(813,3416379),(814,70730646877573501403455568),(815,13208332681418425950255),(816,33853797224871843798065196),(821,2892097),(822,3547457),(823,3691397142),(824,3099395317538511470598),(825,3187015),(826,218258695880776),(827,222656742391880),(828,224306009833544),(829,549710062648836114465542234251),(830,1612398074985767010),(831,1085497266461343889),(832,1085496716772614289),(833,128656685629522),(834,3481935),(835,3514703),(837,123709622419609),(838,3383639),(839,8264843954948099588122),(840,3449175),(841,3514711),(842,1630365194696540234),(843,3416411),(844,3514715),(845,1126029664449683595),(848,4464634536726975152160),(849,3023201),(850,32989308706842),(851,10200817681),(853,1108012517093335079),(854,9187564045424129376432),(855,3449191),(856,132505983885488),(857,74357424381469331073425555),(861,4169446096401525760060),(862,3416427),(863,3481963),(864,1085491220153868441),(865,1824024375511933004),(867,1121496923335000208),(868,16108044397),(869,16712130787),(870,103915594293390),(871,1693419987324903511),(873,203967527878716),(874,3416435),(875,3449203),(876,226507180744764),(878,170436785004582),(881,13872496542763753201752),(882,8523364149784292212875),(883,1013431975439179921),(884,15033663521),(885,481941790816600143),(886,74962293200719307437859016),(888,8120926268),(889,7785513052),(892,4026925088),(893,3383667),(894,7785513020),(895,420),(896,74962293200719307437867208),(897,56630755123279),(898,66524413313053),(899,70730351734161475378430087),(901,170436785922103),(903,65289927079803932852248712),(906,8265082711149895884847),(909,131953073455153),(914,1117015867252736089),(915,74962256289212361784475745),(919,12483526717),(920,8670811983992216232071),(921,15033663581),(922,128653330301021),(923,67103279127421206809239691),(934,131951059410991),(935,707145415577936006),(936,131955220553809),(939,175929444237359),(940,8265105217604838694970),(942,842258351462817825),(943,10470228001),(944,65288156192370657376403591),(949,136353267228750),(951,131953275011216),(959,1040428282691068039),(964,9150666047630171045977),(965,14832836817),(966,8634076139426289926282),(967,8302034750498034417817),(968,113648177709826071799431264),(969,3221487645),(970,52896887902249042893193350),(971,1040455773166362759),(972,8670969627573977489550),(973,8191286726563405881489),(974,29058531360),(975,3449209),(976,3088705),(977,8892393607397393727520),(979,119311441690777),(980,999912930488664206),(981,11807042209897038299168),(982,8121122904),(983,53332488618016),(984,53332220182560),(985,609136020754384719434290413768),(986,3481959),(987,58830784872486),(988,1107986125593845910),(989,544999334170386520),(990,75564800543959784178663558),(991,11142914397690499817514),(992,8670969627573507727499),(993,6174687258),(994,7932924208295196278922),(995,111834788980406327463247922),(996,544997684231667760),(997,116562259992721),(998,1058448728514674830),(999,11142297321521979711530),(1000,175929444130848),(1001,428),(1002,53332488683552),(1003,129204092354606),(1004,991320),(1005,11142315338119512449038),(1006,102814740209692),(1007,100617394946201),(1008,9076635854410903314567),(1009,21475319856),(1010,132506722082992),(1011,109962371203209),(1012,74357129256082150528786582),(1013,2629947),(1014,132505110650929),(1015,1044962122311065775),(1016,1085491219751624864),(1017,137454457438423),(1018,7969930299079226892424),(1019,3514721),(1020,8892344075503443116185),(1021,3449143),(1022,63777848918048),(1023,3383643),(1024,2892123),(1025,1040449725382910154),(1026,1040432131049119914),(1027,3481903),(1028,416),(1029,32439284351002),(1030,963870386218524806),(1031,463901001410535438),(1032,1085494515534741673),(1033,136345952133207),(1034,136354474958935),(1035,3416445),(1036,213310893555784),(1037,137455464095959),(1038,842269349062525062),(1039,66528037658684),(1040,1414163272303042586),(1041,137455464095951),(1042,1666460511900459058),(1043,9076852053585390133383),(1044,1711558094985060381),(1045,3959816224),(1046,1040432130981970062),(1047,175925820129309),(1048,3959832618),(1049,13208413754460270542886),(1050,15704318051),(1051,1053968771675086944),(1052,842269899086766219),(1053,932347939015483531),(1054,1085468127255675049),(1055,554660008236503444125805297800),(1056,9076798001594171072659),(1057,9150670557827942449320),(1058,132505983983792),(1059,3481969),(1060,1558296054108479517),(1061,1126029113016426669),(1062,72544220164528519331299500),(1063,4464621031426389377098),(1064,8523395675534191083655),(1065,75566719230552023475134634),(1066,3154378769),(1067,8634076139426088599690),(1068,3039553),(1069,1085496168627437740),(1070,1085496164869308585),(1071,208915330203708),(1072,97318457409680),(1073,62129588469840),(1074,8121024600),(1075,137451504312474),(1076,7785431122),(1077,6509953049),(1078,74357239909521693131063441),(1079,1918659564040838266886),(1080,32340684347767820887670790),(1081,393248),(1082,206716306915413),(1083,2031733),(1084,481918149437308975),(1085,62129588273200),(1086,11142315338119445266446),(1087,62126366777376),(1088,8191291231259122057351),(1089,203417771982898),(1090,1053944579265749130),(1091,170428262178838),(1092,93469629595694),(1093,616566986015720789730278367437),(1094,491552),(1095,53331481591834),(1096,8892330556458223648903),(1097,1126029114626760843),(1098,8670969628123867521163),(1099,72544220164528519129718954),(1100,137454457462999),(1101,16577749175),(1102,96218677321870),(1103,62126433886240),(1104,886440332837500368822245015622),(1105,1085491220020134095),(1106,1711429987989159996),(1107,36573880323514957748928556),(1108,609136020754357694537386868870),(1109,9076811512392650924182),(1110,14228807815),(1111,1657386792460615728),(1112,9076798001593969860743),(1113,74357129256082150528745622),(1114,66528037625944),(1115,1080963428250878096),(1116,9150670557827942711496),(1117,128656552321179),(1118,123709622509772),(1119,9076766473647597731975),(1120,136904298930380),(1121,114906549256240),(1122,121510196502728),(1123,1121531562716496084),(1124,1693419988130127897),(1125,206716306907161),(1126,14832787602),(1127,75264709168105197135397064),(1128,1085491219147604166),(1129,63779258589276),(1130,1585320401054203933),(1131,74357424232830200660017286),(1132,14228807835),(1133,14564352146),(1134,1130521717258764434),(1135,1108007568553402503),(1136,1013431976446238880),(1137,5030617005654268494683872586629272),(1138,1013431975439237276),(1139,1121531563521802409),(1140,3579082729849386254368),(1141,1004405532784935080),(1142,9224214310602019102867),(1143,58830046773327),(1144,6510231626),(1145,824254950485975175),(1146,75264709082526907604025494),(1147,21475098653),(1148,72543740504141109051113629),(1149,130307833176236),(1150,347),(1151,1121528813870252208),(1152,15201202598604197003296),(1153,1085496168627806416),(1154,515043509127709532471063355532),(1155,1040449725517127830),(1156,94912114091322507063074863),(1157,999913480378343563),(1158,1085494518957400233),(1159,1585329197751205905),(1160,596757829582516449792287637680),(1161,111834493805477343403892786),(1162,75264709168105747360973009),(1163,73752592536779443454320793),(1164,8634004026300337676359),(1165,9076798002144061571207),(1166,999913480378728583),(1167,5091464235976380812002496802840776),(1168,8191286724910715617415),(1169,1085491219147604103),(1170,609136020754362200886062203080),(1171,8486322025807343861928),(1172,69521425946094587946287304),(1173,75264635363109005894017224),(1174,1121520017039089872),(1175,1067476821644869837),(1176,569514684466392652439331405958),(1177,8523413698177427456135),(1178,127008761438377),(1179,75264524664632913906360496),(1180,127008761110697),(1181,74357498236005668575887560),(1182,9076838540037728886919),(1183,1121530463808970968),(1184,1126029664985899051),(1185,71032878404550149388493005),(1186,71032878418060948539039944),(1187,1126029114895097995),(1188,75264118786712700272099528),(1189,9224435015574619799756),(1190,69823805015486530030190735),(1191,1013431976244936864),(1192,14027415695),(1193,851278747542053002),(1194,188022394642502),(1195,96768433111086),(1196,6510280736),(1197,188022327394326),(1198,8597218666330316988586),(1199,8634076139976448901318),(1200,8892384607900492439694),(1201,27448025128),(1202,26297235985448724523532298),(1203,299615645535660739432410349608),(1204,1540287703248658454),(1205,8302025743848535466129),(1206,3911169165215450349574),(1207,1013431975707648145),(1208,579425459811504062688765771947),(1209,4464621029226359152672),(1210,8892393607397393498144),(1211,118209782145162),(1212,75566756115028022495125684),(1213,9150666051479267893455),(1214,609136020865065183876547723464),(1215,1121528813870317779),(1216,66496823744058005491163275),(1217,611613110053922998692634812616),(1218,75567051289957547115929773),(1219,9224453029973129404618),(1220,792729753094414482),(1221,26297235985448174767718406),(1222,3210111814629904146450),(1223,137454457438391),(1224,65288746488181016082055303),(1225,609136322690624141375013437585),(1226,12684984488),(1227,75264524642109967228846280),(1228,8191291231262276198539),(1229,72846082666535204345479328),(1230,544757697290793403921059741836),(1231,74357129229058902691332242),(1232,175928370495513),(1233,1693419988130340905),(1234,1711434386438447196),(1235,9076798002144061587654),(1236,972895730905047175),(1237,135255702618299),(1238,132506990485703),(1239,21476286496),(1240,74357129233564151586414745),(1241,222108463186019),(1242,7564079388915934544008),(1243,198465338834984),(1244,1108012517094400166),(1245,8523395679932774531207),(1246,9224214310052061986962),(1247,9224218816400803995787),(1248,1058449279075721355),(1249,63775701205021),(1250,175929444229161),(1251,117655865139232),(1252,544997683493404731),(1253,1585320400450592800),(1254,1121528813870252205),(1255,1108007568553943241),(1256,1085496168560730313),(1257,71335294317884045920936076),(1258,137455665471710),(1259,74357498236005666428141736),(1260,74357461139831894129655943),(1261,9224457533572756660429),(1262,9187564032779745624237),(1263,136903762043084),(1264,1121523315976560841),(1265,9187564045425672847533),(1266,74357498236005668777279694),(1267,1121531562716537048),(1268,1121528813870358744),(1269,1121531563320475849),(1270,1085496718383653069),(1271,9187586561223780106441),(1272,136901278662809),(1273,21475319840),(1274,175925820260384),(1275,1040450275608486038),(1276,9224218816401273946282),(1277,544988887400505424),(1278,18438258805648117498970122),(1279,4482848325663525781442146834940040),(1280,70729798237272470224715911),(1281,9076640358011872919699),(1282,136904701190243),(1283,12987052816778924843040),(1284,66498631664601462463430801),(1285,75264709150085300128219336),(1286,53199119357155448965939336),(1287,121510599155912),(1288,1044962122311327951),(1289,69521425959608685430431946),(1290,188029843734615),(1291,932325396946477190),(1292,113809252556943),(1293,1126003273486229651),(1294,203416228257845),(1295,136903627759817),(1296,999913480378474635),(1297,64383048328715367900954771),(1298,1085496168627699915),(1299,9187564043225576104141),(1300,8670969628123868012742),(1301,136905372598441),(1302,1058470169796255819),(1303,9113732017739451981959),(1304,9076838540037728952455),(1305,9076843046386135392391),(1306,8523373161384344993938),(1307,9224453029973129404491),(1308,1040449725315375251),(1309,130304208887976),(1310,100067437764751),(1311,188022394642454),(1312,9224214310052397531275),(1313,614086269754220188250242482257),(1314,69521167552049472674644102),(1315,1085495068377948360),(1316,9261387053816065310918),(1317,1121520016837714127),(1318,137455665397943),(1319,1117024664621359281),(1320,62871780292669494613074056),(1321,74357129233564151586283658),(1322,7248511036),(1323,13208350699117684908079),(1324,9076811512392046551190),(1325,1058448728716075162),(1326,1630361895893065770),(1327,579423041480217957366827696266),(1328,9076766471994505019527),(1329,4464621032526035189812),(1330,21475270688),(1331,213308745850927),(1332,123709890822301),(1333,8302034751047790559389),(1334,614091105900292574227858055366),(1335,8670969627573977735313),(1336,1126002723327918234),(1337,96768768565387),(1338,1085463728873414798),(1339,1058449279075868826),(1340,1558374127755821082),(1341,1085463729074946190),(1342,4462667441652123926058495919726737),(1343,8486322025257252274310),(1344,8633913992245169733770),(1345,9187564045425740357849),(1346,1085463728604979342),(1347,842268247806033966),(1348,66526359543840),(1349,481917599077490714),(1350,9224430507025847632010),(1351,9113750031586930540682),(1352,8302034753246746378385),(1354,8117409665079062012051),(1355,932341891634348177),(1356,8302025739450220486801),(1357,1040428282691272873),(1358,1126003273486385299),(1359,1121523315976298665),(1360,96218677100583),(1361,842272098110193806),(1362,1441214006319906845),(1363,1278013),(1364,8892330556458291241158),(1365,1121528812326477993),(1366,9150670557827942441133),(1367,1058470170803527855),(1368,6125438744705404038538038238920710),(1369,69823804979453883109982342),(1370,1085495065290580110),(1371,74357461319984127709397126),(1372,170428262178854),(1373,8670811988390866698375),(1374,63777848688669),(1375,932341341542989970),(1376,1612347497450889254),(1377,1666395640982986834),(1378,1085496717980688557),(1379,131957099659312),(1380,1108013067185733671),(1381,75564763632452841478873227),(1382,1108012517093924999),(1383,25233924200),(1384,1441184319505956881),(1385,9187586566722344992934),(1386,9224430507025914781835),(1387,1040455772025577647),(1388,1504261104783187982),(1389,1049465171377447046),(1390,9187491980133442781341),(1391,8486470650642897944723),(1392,1053969319686758566),(1393,96768432128039),(1394,1126029114627170474),(1395,113259361722383),(1396,1121525515335483579),(1397,13577884581332616077360),(1398,544750442702745451429784289418),(1399,75564763632451192010113178),(1400,1112517766459023561),(1401,40878446666618189516978670140090925230),(1402,68010268680585699823026331),(1403,6174728218),(1404,164378196393990),(1405,17531121683048928624328710),(1406,56826413423925238221193362),(1408,9224218816400871252141),(1409,206724830011496),(1410,1108003719725891719),(1411,9076622340865188372615),(1413,1004405533187612826),(1414,8523328107792261324935),(1415,74357461319992925412966534),(1416,137451504312490),(1417,11342651512),(1418,1932103069383385102),(1419,6862977020473640075402),(1420,9224214306203972616334),(1421,609136020754357692334605484166),(1422,1085495068646342832),(1423,74355800919350063341387911),(1424,1130531065322496166),(1425,1504261104783188038),(1426,968374537145409671),(1427,8670987641421523443850),(1428,65289410557456870878118033),(1429,9224286370395684503691),(1430,56826413423925238221193367),(1431,74357129102937770012401806),(1432,121507377520700),(1433,995390085313699978),(1434,1062978719843836077),(1435,1053969871657287846),(1436,1126002722925281450),(1437,190221350682650),(1438,7674696810111240904840),(1439,72846340763301508094984358),(1440,8523413698176957669511),(1441,6899893028269067485329),(1442,96217066512527),(1443,6494042137350181625991),(1444,123709286916241),(1445,96768768532615),(1446,53199119357152700186869899),(1447,132503232192687),(1448,9224457533572756398253),(1449,130303873360038),(1450,8633913992795529773222),(1451,13577348635934797389871),(1452,132503232192657),(1453,75564800543952637487366282),(1454,1121528814205984944),(1455,58829241442318),(1456,8633868956249163956303),(1457,1013428127618662560),(1458,203416228519986),(1459,15705358435),(1460,1121528812594897041),(1461,132505379938449),(1462,1108014716050596027),(1463,616563660990074480886256615624),(1464,1441281085925613600),(1465,1013423729169260689),(1466,5091464235976343886985853390094470),(1467,132503030800430),(1468,9150548933144977547322),(1469,1117024664621293736),(1470,74962293200719306162569384),(1471,126457662341207),(1472,83571004678233),(1473,70428415436174596618125454),(1474,1080981022584717456),(1475,1121525514731217079),(1476,96768768655499),(1477,16443400338),(1478,941344690761965702),(1479,117655865139289),(1480,136353803935833),(1481,56825306493165181198278796),(1482,1085491219280551951),(1483,128104850071694),(1484,1121528814071316649),(1485,896308694488260742),(1486,15033565217),(1487,111611974221965),(1488,4464634536726975143968),(1489,14832787611),(1490,8892389088408227872910),(1491,8855504637145870639246),(1492,130305752514731),(1493,74962293200719305290121384),(1494,121509860958346),(1495,9261323982526869790862),(1496,114912791191690),(1497,1085496164869308521),(1498,1058470170803527819),(1499,74357461319990176701005967),(1500,1878063174201868348),(1501,131955757547603),(1502,4807480784314668964044092661153928),(1503,74962477695182193261084838),(1504,9187586568370605498539),(1505,936862535234707471),(1506,113811198722191),(1507,8191291231260732743815),(1508,190229135417370),(1509,33853797224871843798065199),(1510,9150639029324163661929),(1511,10469777441),(1512,15828315339213513621526),(1513,1630361895557521450),(1514,1058449279075877039),(1515,10470252679),(1516,85772310077578),(1517,1058442681200779430),(1518,1004405532851937419),(1519,927826745054322822),(1520,1058469621920129207),(1521,842273747646120104),(1522,16443400372),(1523,9224286370945775779996),(1524,13208413754460539248710),(1525,1058448727910498350),(1526,1693419988130340967),(1527,75564763632450092364177562),(1528,1121528813870096557),(1529,124806852108455),(1530,9187478466586318897350),(1531,15704121419),(1532,788210208870621322),(1533,10403111055),(1534,1630365194696540239),(1535,1085462629361762350),(1536,999920078052524128),(1537,102814874558598),(1538,1540297598852866070),(1539,5030594721826793206153856773849240),(1540,1612417324894978118),(1541,1126003273486483626),(1542,128658296438834),(1543,579418810166048820720061988999),(1544,190221686333466),(1545,7785431127),(1546,9224435015574619824334),(1547,118209782145048),(1548,9224453029973129044138),(1549,126457662332999),(1550,16711606444),(1551,43435675926542),(1552,9224218816400804126867),(1553,9224457507731615899821),(1554,96768767647783),(1555,16443080872),(1556,10469466139),(1557,1396172513293557807),(1558,1108013067185471559),(1559,1441214007192444960),(1560,968358042658816138),(1561,554661217604986372478236524689),(1562,131953275027628),(1563,16711516313),(1564,435805674616520401644369838214),(1565,208915330334780),(1566,747805852612901954708832616486),(1567,98967926202513),(1569,10847144907794660253719),(1570,1085481321395208337),(1571,113652604392411076950990896),(1572,8523395675534191108231),(1573,1058442681200550027),(1574,1914089222441812010),(1575,62129386946608),(1576,932341891634380939),(1577,117657945514073),(1578,824255500577259655),(1579,932345739992227975),(1580,3691397158),(1581,75264524655624065786445995),(1582,1085497267669303441),(1583,1013428677307007121),(1585,1085491219751624797),(1586,74357498236005668575912142),(1587,8302034751048058667153),(1588,1013429227197423769),(1589,8302034753247350784207),(1590,9187564039927511089312),(1591,1013431976714248337),(1592,9224435015574619799753),(1593,891425031574052344718489354278),(1594,1058472920924774583),(1595,4868293340527363209823885051658376),(1596,1657386792527724561),(1597,170434436194354),(1598,9187491980683266064544),(1599,1053939631262097546),(1600,9187491980683265704093),(1601,222655064268806),(1602,1013431976714698841),(1603,1085495068646301872),(1604,1126029113016328365),(1605,11585046203638290464813),(1606,72845455256526777952116878),(1607,1666390692912095282),(1608,100615582834826),(1609,15101321294),(1610,8670987650768647045163),(1611,7261399777570449922909246547361830),(1612,66800715464475091397607563),(1614,75264524615086170910752925),(1615,203426294849586),(1616,91812442529834),(1617,103916399558813),(1618,8228094636420488208523),(1619,75564763632450092364177547),(1620,136345952116768),(1621,66526963752992),(1622,1085494517682217105),(1623,8265145765398272155791),(1624,136901479989416),(1625,96768164479022),(1626,936862535503691847),(1627,11806294551329086177312),(1628,1058458625931436205),(1629,932341341542989959),(1630,1058442131310518414),(1631,1121528812259319953),(1632,1108013067184922663),(1633,842269349196734606),(1634,1932092074401251350),(1635,824254950418817166),(1636,12282331289),(1637,83571004612695),(1638,8228094636420958159018),(1639,56826413324833400558870668),(1640,7583686688),(1641,16711360566),(1642,7785340978),(1643,8671005655820032925834),(1644,136353804386393),(1645,62870525914072482363588744),(1646,71032730835096759883374730),(1647,12483518599),(1648,72845418363038630533013646),(1649,66498483964537087903039633),(1650,111225640025564664534827056),(1651,335),(1652,58830449360938),(1653,75566571647576290148827274),(1654,62870636653077122505597064),(1655,170436315242534),(1656,102265051127866),(1657,62129588371516),(1658,62870636662092568835793031),(1660,193520556769312),(1661,66496823744058005826723980),(1662,842273747645841542),(1663,74962256293718160435437736),(1664,176475576131606),(1665,4787230567801684267853193982386351),(1666,1022413884181815462),(1667,36574323054390371930439724),(1669,116010692018355),(1670,1360149213027319846),(1671,12987016787981905428497),(1672,932356183070220359),(1673,8892393616750088159393),(1674,72544220182542367950495883),(1675,8120967228),(1676,53199119357154349924098187),(1677,1040445325121503367),(1678,963870386016411698),(1679,59380809195562),(1680,67103057766500569101770919),(1681,1558374127755780122),(1682,8120926237),(1683,8191349778607792300230),(1684,1837521980254511180),(1685,8892344074404871397580),(1686,72846082666533005322223776),(1687,7248511035),(1688,8121057372),(1689,75264118786712700137881800),(1690,10469376032),(1691,71637525718743957326094478),(1692,1080943082386087984),(1693,15033630753),(1694,1657386792460615727),(1695,1657456619972001840),(1696,4746598883509989897574609851596936),(1697,16106528815),(1698,131948375310384),(1699,1080977166776893472),(1700,131945422250016),(1701,1835101),(1702,8265132239754171080737),(1703,8264934056631018258465),(1704,123151812526112),(1705,131951059394592),(1706,100953940049993608022589454),(1707,8892141387679607881870),(1708,827014676889547636925348315183),(1709,193520556703776),(1710,9187586568370605424812),(1712,71032878224387470448255144),(1713,1058470172212961421),(1714,102264984453263),(1715,8633913992245639692430),(1716,113259563843727),(1717,128657894522906),(1718,8265132240304329556001),(1719,7583563793),(1720,1693489814769139825),(1721,85765933981738),(1722,927838287577227345),(1723,16107307057),(1724,96218610016391),(1725,64987289796530653948436616),(1726,15033040928),(1727,64987511238522682488291475),(1728,8302025743848535466137),(1729,9224430507025579278504),(1730,13651613032277540520018),(1731,12618608887587232473170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501440,get4 s2501440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a3d2c8b50e95 0x2430a8091003a 0x56c4df8d3b0576 0x763a284cf0e3e) (w 0x128c3a5849f09c5 0x17f469d81790b7a 0x34ea00ec15b003a 0x1dfc41c80090996)) (q (w 0x132a00ec4cf003a 0x53a15dcd3b099e 0x78403282cb04f6 0x1e943a2427b8272) (w 0x46c25c87970b7a 0x1cec279866f08c2 0x1d2438f825f04d6 0x9ec0048d3b049e))) (q (q (w 0x56c267801d187e 0x110c47c44cb8576 0x5e43d68b73129e 0x25bc43b874b06d6) (w 0x5e616685fd0b7a 0xc7c2ff85c71485 0x1d14286858f0f2e 0x15242c688350a2a)) (q (w 0x20242fc86bd108e 0x874364874709e6 0x242658179038e 0x1d2469d82bb04f6) (w 0x74117824f187e 0x316200ec4cf02b6 0x9ac398873b0312 0x4dc166800904be)))) (q (q (q (w 0x29dc2f389c1187e 0x740bcc7d717aa 0x1d7c26782af041a 0x20245dc8746803b) (w 0x13a424d8bad1096 0xaee16a8b3d024a 0x40c40680d505a5 0x11d407181271922)) (q (w 0x1d2415d8b490156 0x330c002809518ba 0x81c0ea88391686 0x21043a042bb830e) (w 0x1d2c1fb847d18ce 0x1d1c24686f10d76 0x17ec2f3873f18de 0xaec04a87490bfa))) (q (q (w 0x81c5a18cc318ba 0x74374872d030e 0x283a15dc2d502b6 0x2dcc62f8c6f0dce) (w 0x9f415d431f8976 0x31742b28a548577 0xb9424d8cf30e92 0x1cb415d8bd50e8e)) (q (w 0x60c11e42bb8dd2 0x126c679423d803a 0x11d617287490e8e 0x11d43eb85e71621) (w 0x2c4223ac2af041a 0x132e157820d0fae 0xaec61f824f08e9 0x5e215dc23d0e5a))))) (q (q (q (q (w 0x24f20bcc2af041a 0x20d41a88745145e 0x1af439f85490a96 0x1d1c27988091a3e) (w 0xb3c0e381370012 0x5e43648277059a 0xaec11e8ca3137e 0xfac1ee8d6a88eb)) (q (w 0x93c0948c0319ea 0x740ad847510ce 0x8f415d8ca302f2 0x308c5fc8ba688eb) (w 0x754038820b1842 0x26fc23a8c3f030e 0x8f4651817902b6 0x38466744758576))) (q (q (w 0x61c5a18071099f 0x1d222a4cca3187e 0x1a0c43b867f11a6 0x21043a083f7054a) (w 0x4dc54a8c3311f6 0x352c2fd85fd0e8e 0x163607481850152 0x49c164878b02a5)) (q (w 0xbc67a8b4b0452 0x5e42c680090122 0x234a13dc27b01d2 0xa943a5458d8b62) (w 0x9ec12786c91a62 0x11d40548d4b0a92 0x328c0ad801d02f2 0x283200ec23d0576)))) (q (q (q (w 0x23e2054c091005e 0x22f41ed8b4907d6 0x1be20bcc96f16c6 0x1d7c47b423d9aee) (w 0x291c4f4427b8e5a 0xa8c3af42bb8a4e 0x195433182f308eb 0x1526534872d05ca)) (q (w 0x15243a58d250e59 0x7a22a4ca69091a 0x12343a386550dde 0x18563a48a690e5a) (w 0x231409f880307f9 0x11a408946bb881a 0x212430c88208f4b 0x317a16fc2df1852))) (q (q (w 0x56c0b0875f08fa 0xfdc16f873c8c33 0x171c3d2874116da 0x99438247a58e5a) (w 0xb3c0948af68e0b 0x1cf42f386f105aa 0x203612f86128faf 0x17343a083f70fae)) (q (w 0x21dc382873d1356 0x12ec35d87a50e96 0x1cec534872d091a 0x22643a046bb8a92) (w 0x261c27585a907ee 0xb542b281e7175a 0x1d2c43b86f11a62 0x1cf42f386d5091a)))))) (q (q (q (q (q (w 0x1bbc40486971052 0x1aec318861b0caa 0x79e30a8a690e5a 0x2f0235dca69154d) (w 0x179c57482cf09a2 0x13ac2d7825f0b8e 0x4a41a889870ac2 0x179c36a87c3090a)) (q (w 0x202434b88290e7a 0x29a439686310c36 0x17dc2b285f50b62 0x195437781e70d76) (w 0x10ea2b0c48d0c2a 0x1d0425c846918f6 0x15841f983f70b4e 0x79c2e386bb0bea))) (q (q (w 0x195431886ef0cae 0x79e2a4873b091a 0xaec3a5848d0de1 0x29a439682e503ce) (w 0x1cb42468d2483cf 0x1cfa2b0c74b14d2 0x283c3a087031426 0x110c26884690f16)) (q (w 0x13462b081e70e8a 0x8dc3e789410909 0x19c3a0873907ee 0x16c42b285e71256) (w 0x7a42fa85f70e8e 0x1cf432484f105ca 0x1bbc3e986991052 0x1d24318861b0caa)))) (q (q (q (w 0x15842a4873b0e8a 0x29a439681e7091a 0x17243f8897c83d3 0x28b424245f588d2) (w 0x1bbc34b873d0bee 0x195440482df0d06 0x17d43f8874107ee 0x15840f384f1091a)) (q (w 0x7a426885490e76 0x79e534872d05ca 0x205c2fb85650b3d 0xb944048793045e) (w 0x7a40f3815b09ba 0x79e534872d091a 0x1d120f4c15b062d 0x23f425a42df8f92))) (q (q (w 0xc261848be889a3 0xb3226ec27f024d 0x240206cc2d101b2 0x13bc434454988a6) (w 0x17d656b87388ac3 0x19ba30ac5ff0f71 0x35c20046bb84ca 0x1c165cb87388e07)) (q (w 0x16a23d2cc1b12b5 0x1a4c3d283f7140a 0x1ee640487d30daa 0x22323e1c2370b1d) (w 0x6f405f47d785aa 0x348c3a04849806a 0x23161e08c789133 0x962469c9130ee5))))) (q (q (q (q (w 0x1d2a12cc201016e 0x27b445e49139996 0xebc02d83869283 0x16e2e6864b1006) (w 0x1ec200bc01709f1 0x25121c3c7d50942 0x11e623984790b8e 0xdb61b683730a8d)) (q (w 0x12865ae838111fd 0x1f8a325c2ff1115 0x22a445c6550cc6 0x72c3e7496f924e) (w 0x124186867092fb 0xccc1fc83f517a6 0x13b425a839906da 0x1a141ab8ad911de))) (q (q (w 0x1f4c34c85f90d7e 0x2194210828a8733 0xf6c1ec874c896b 0x26fe51b8484930f) (w 0x13a24f6cbe30531 0x191c39d48c39186 0x1c32323c3c10e8a 0x230a386c717101e)) (q (w 0x11f428a815b14d2 0x2b9c323870c9187 0xa8c25d8c930e82 0xd1c2968c8116c6) (w 0x5840ad88c305f6 0x191e3a4874d173a 0x1d82386c5b30b59 0xa0c0aa4761805e)))) (q (q (q (w 0x19f628a867c8507 0x2aea413c5cf104d 0x173c51848c38132 0x70413582ac940b) (w 0xab60168299005e 0x1e263bd87890f61 0x13ca507cc7f1a81 0x28b62e78a051356)) (q (w 0x14dc29d834b0fe1 0x178c56e84e2945f 0x56c5ce8161145e 0xd1c4af4a318386) (w 0x14e629c82fb0632 0xf64298891f1145 0x178c4d58539149a 0x14c651681c30b96))) (q (q (w 0x179c4d58293059d 0xdac57a84a90296 0xbec17e834b09c2 0x14ec517892307b2) (w 0x28b400185310a6e 0x1544588414b8386 0x179c5628195030e 0xc641ea8aa906d6)) (q (w 0xdaa0cac00305f6 0xc48e859f0af2 0x1fdc6ad87148527 0xc661d987d310e6) (w 0xa4c18c8c570e71 0xa745c38187062e 0x70c27881950a76 0x52e0a58a2d1462))))))) (q (q (q (q (q (q (w 0x52c29b8b870a71 0x303a0a5ca2d0386 0x65600182fb068e 0x35c21a5c44d12a9) (w 0x292c27144a990ee 0x56c298cc8115ba 0x2e743a481610952 0x1d3432a88730dbe)) (q (w 0x7543b74537945a 0x2640cf8cbb0456 0x1c6229bc5370e72 0x16ba29cc717191e) (w 0x1d042bcc3f716ce 0xd440948b3a8e2b 0x1c5e2f3856305a2 0x1c943e987b117a1))) (q (q (w 0xf645ce83188edf 0x1a9c38443198a6e 0x166c10188608d4f 0x52c39c83190b42) (w 0xf6451243198a6e 0x8aa430cb9d1246 0x247e04c819f062e 0x14dc18c88c310c2)) (q (w 0x14e4389414b8296 0x14de42a87388633 0x12ec5ce85398e12 0x12ec5ce891f0296) (w 0x70c5f1414b8296 0x25cc3bd47138532 0x25cc3be48618efa 0x1c943d887890eee)))) (q (q (q (w 0xecc1ee83db1a76 0x341a3bec7390296 0x21cc2ed81f50812 0x18c433685dd1342) (w 0x1f541b886550dbe 0x1ca2204c74b0f62 0x2184204872b0b12 0x1dda204c7251a76)) (q (w 0x10243c187810b12 0xf2a204cd3b0e4a 0x1b8c18383730b6a 0x255411b87c916ae) (w 0x2d5c1b983ca860f 0x114422382370f92 0x1d221b9c7230e52 0xc1a1e5c453116a))) (q (q (w 0x1d2c1e5872906e6 0x102426087410e8a 0x195434986c50dbe 0x1ce40a580a50fa6) (w 0x19544804307871a 0x2bba1b9cd3b0e4a 0x179c562855104a6 0x5cc1b58bd7177a)) (q (w 0x22e4240801f06f6 0x12ec4918891075e 0xf2e0a580930006 0xc1c1e583730e95) (w 0x1d0a183c4f10efa 0x1d2c3e986930696 0x24c1ee83af0606 0x124c698434b8296))))) (q (q (q (q (w 0xd2c3b688b90aca 0x24c04588910e96 0xd2e0a583dd060e 0x248c36089b500f5) (w 0xf741a584bb02ea 0xc1c01780930006 0x85c05e407b8296 0x95a1a5c3db02ea)) (q (w 0xbc05e8259053e 0x1ec0f483738126 0x24720f4c3070296 0xbc1a5808b173e) (w 0xdac48e43cb8126 0xd341e58075166a 0xdcc0b781e90172 0xd2c04584f10006))) (q (q (w 0x52c049802f00f6 0x8dc16f4075860e 0xecc0f4c7490e96 0x1d639c807b00ea) (w 0xecc1ed8d3b0edd 0x69415680f3161a 0x1d419285cf0126 0x1a041a1407b8296)) (q (w 0x34ec6688749195a 0x17f425d88270aae 0x281403d88510756 0x1ce403a8325161a) (w 0x14f203ac14b0126 0x173c519407b832a 0x8bc69d8872832b 0x1d40cf822b055b)))) (q (q (q (w 0x27b216fc14b0126 0x331c1ed84bb178e 0xc1e0498cc3033e 0xd0e03a814b05be) (w 0x7dc4c182ff180d 0x17fc3c682df07b6 0x8ac65d80030686 0x331c542807b032a)) (q (w 0x24c03a819f0e62 0xa6c2d2407b8296 0x331c115807b032b 0x24c03a819f1976) (w 0x1ee15180758296 0x1c5a0fbc4bb107d 0x234c3b982d503ba 0x13c412f87d1111a))) (q (q (w 0x18c433687d30d32 0x16f216fc8090daa 0x56c69d875f0976 0xb7e16f87388687) (w 0xdac0fb801f0755 0x2b145ac82ff0526 0x13c416f83dd16d2 0x1ec1a180930006)) (q (w 0xa8414e81870296 0x17f4149401f80ea 0x7f41038575059a 0xaf41ee82510cfe) (w 0xa8414e8187003e 0x1d403d83430e72 0x149c15e401f8296 0x52c1a1801f1466)))))) (q (q (q (q (q (w 0x1ce403d80750b96 0x8ac18382ac803f 0x172c03d801f033e 0x7e0a5809300ea) (w 0xc00f8b17030d 0x8ac0de8099033e 0x53a03ac099033e 0x1d203dc0b3015e)) (q (w 0xde448e4075853a 0xaf439c40b386fe 0x172c2938a328297 0x19b44f9873c83ef) (w 0xab600f82938c62 0x2c1216fc6930849 0x313a183c00312ee 0xd0e39c8749046e))) (q (q (w 0x28cc28a83b300ea 0xd2e2e581f7060e 0x34ec03a8cd10e71 0x1d242e583070546) (w 0x29ac363407583ee 0x312418088c1129e 0xd2c03a84bb1452 0x28cc502852d09e6)) (q (w 0x2c7a03ac5cb064a 0x156449041f7800a 0x32ec41181f71502 0x12ec0018099033e) (w 0x11cc6318d2e860f 0x24442cf89450aca 0x352411789870c6e 0x18c433682dd13ea)))) (q (q (q (w 0x172c183873900ea 0x14c43af40758e7a 0xa8c25d807502b6 0xc1e23489a880eb) (w 0x1d6183801f00ea 0xab2183c0211101 0x1d603a82a31a76 0x26a408688db117d)) (q (w 0x1d62e5800500ea 0x3ac09384131411 0x1c40ff80b70f96 0x1ba414d87df141a) (w 0x56c5ce8093005e 0xc50042ad820a 0xab61568d3a8697 0xd36001809709fd))) (q (q (w 0x2b9c25988550e21 0x89a1b9c5f90d0a 0xeae0cf81d50492 0x179c0ee869b19d5) (w 0xa8c43b43cb8aea 0x56c43684e68813 0x1d7c23584b902c2 0x174408484138dd2)) (q (w 0x288403144ff8ebe 0x23c485836100d2 0x1ebc2c38d2e80c7 0x60c45b40699056) (w 0x14b6397888c86c3 0x14c617885850be5 0x138a2acc8530ab9 0x1d222c2c4e518d2))))) (q (q (q (q (w 0x19ac4f9458790c6 0x90e12187188b6b 0x284408a85991a41 0x1ea418045db8642) (w 0x18de23484e68bbb 0x1772321c6431249 0x200424245dd8642 0x1aa42dc85608cd7)) (q (w 0xd641ab860d06a6 0xfdc43b854086b3 0x88c42b45618e8e 0x1d9a2dcc1150642) (w 0x5e2342c77909a2 0x30645ea417982e6 0x1a6e2f381e30ab2 0x2b22371c44d11a9))) (q (q (w 0xee433c47118606 0x116c3ea87b1091e 0x116e3e987f71396 0x1fc238bc23310e5) (w 0x266c27247239a5a 0x317c10b88448e4b 0x85e25d817518de 0x1f3222ec45d0b11)) (q (w 0x132a394c0270042 0x179c4fc44cb8bfa 0x12ec19f84e68e57 0x6040dd8b54867f) (w 0x8a41d385628377 0x9dc01d47678bfa 0xec403088568edb 0x1dce4b1888c8edf)))) (q (q (q (w 0x280a3bec52718b5 0x4023c0c1a10b9e 0x142a3c1c19f0342 0x171c47f85270742) (w 0xf361e68a288f13 0x3192398c1a30e61 0x171c29388ff190e 0x1f462ca895c8f93)) (q (w 0x5160a3814510bd 0x2c8a0a3c1bb0b41 0x13b45fe41bb99ce 0x12e44e783f09003) (w 0x184a413c37f0b92 0x99437886a50906 0x3094159483f8b66 0x107c24348459572))) (q (q (w 0x131424448538986 0x124440c44c58726 0x1a241cb4491891e 0x20662e3850c8d13) (w 0x1c8e25d83d90e45 0xeb231bc4b90c6d 0xf54536486187b2 0x24da1eac53b0682)) (q (w 0x17fc21c453b8aea 0x306c1c9443d887a 0x21b65fb873e90c7 0x21a2383c7071975) (w 0x1afc2a388ef0bd6 0x6ea2f5c3570bf2 0x18fc18686750672 0xd5c67481cf15f6)))))))) (q (q (q (q (q (q (q (w 0x61a0e7c6ff0d5e 0x179c53881b51632 0x2ccc54a430d83c6 0x4dc17380e5029e) (w 0xce60ad8161030a 0x319231fcd7710e5 0x147c432488196f6 0x1fe40f38c6e8a3f)) (q (w 0x22466618cc88ff3 0x22a44bc1d9112d 0x34f43a348b7995e 0xecc32a87490d8a) (w 0x8a40eb8c36917f 0x230e1f588bf0e72 0x30fc39c83eb117d 0x23439c48d3854a))) (q (q (w 0xfac46988c3117e 0x2c0432e87409187 0x2e540c387390d9a 0x17f439f84b300fa) (w 0x1f4c34383b30972 0x7ec0ac48d58976 0x45a488c2290d9a 0xf409380210546)) (q (w 0x24440c3403d9ad2 0x45c6ac8738822f 0x1a1c46a80eb007a 0x12e427989970fa6) (w 0xa9417e84d30766 0x135425d8b85054e 0x14ec0c3491189ae 0x2e1415382a51222)))) (q (q (q (w 0x30541b9453b8976 0x12e425d85fd09e2 0x69c28843738766 0x32241b380030656) (w 0x5841b9899709e6 0x95410081ff02b2 0x134c25d85fd0e72 0x17fc2cc859709ae)) (q (w 0x106401e8d570972 0x16642d282a30bca 0xa945c282a70a76 0x12ec2ff82fd05fe) (w 0xf626a84d70972 0x198c1b3c7e30e79 0x17fc463453b8caa 0x359a2cbc03d09aa))) (q (q (w 0x333429d49118312 0xa942d2825d03fe 0xf942cb81bf045e 0x354a0dfc2a3007a) (w 0x341212ec7390c8e 0x61c12e8b410346 0xf9415382a5037e 0xf42ff84d5118e)) (q (w 0x75c1b18b6084bb 0x1cf22cbcc930bfa 0x96c143826503aa 0x195437f86c50ff6) (w 0x27411582290312 0x96e25d81870b2e 0x96c39c874d1a71 0x324c1f8838104ba))))) (q (q (q (q (w 0xd14463851507ca 0x13541d984bb0bfe 0xa9415181bf007a 0xf9450541bf854e) (w 0x17fc01e81bf068a 0x1d840d5403d89aa 0x8ac03e84b28357 0x12ca0dfc4b91ac2)) (q (w 0x17f403e89511b06 0x218a12dc3b30972 0xecc2fe8d8306a2 0x1f0a12ec4bb1926) (w 0x1ce22cbc7490d92 0x9742cb88d3037e 0x135c1d982a70356 0x106415284f11926))) (q (q (w 0x13541f38a0b119e 0x1a1c32a86c50bfe 0x1d0401e83eb0fa6 0x304a0d5c2a30972) (w 0x97663281bf89d6 0x12ec2ff85b10bc2 0x165e25c87410356 0x162a1a1c5150685)) (q (w 0x1cbc3a48d73073a 0x8a40e386550d8a 0x2c40558343197a 0x61c5858127027a) (w 0x100468580db01ae 0x165c2f2841b0a2a 0x135c26983b30bfe 0x1354153803d07d6)))) (q (q (q (w 0x2ae25c82a3054a 0x22fc39c8b410011 0x38c27988c311a6 0xfac0d583010156) (w 0x2c601e83e707c2 0x2ec457982031895 0x17fc2fe8d83182a 0x61c1f083e70972)) (q (w 0x264c1a140e38976 0x2c40c380e30a06 0xc0405584190bca 0x12ec2ff82a3054a) (w 0xf841f383b30972 0x6ac153803d07d6 0x19b43ab403d89aa 0x552055c1c50da2))) (q (q (w 0x32241008bb100be 0x135c26984bb0bfa 0x1f4c5738b148163 0x305431a87470e72) (w 0x12e41d984bb0bfa 0x7641a140e39926 0x61c07184f3078a 0xaa41f8838106ee)) (q (w 0x17140e183e5119e 0xecc25d85fd118e 0x17fc1a2803d09aa 0x554073814081c7) (w 0x1b3408b81d703f6 0x12cc5ca87391706 0x134c1d984b904b6 0x1cfc2cc818109ae)))))) (q (q (q (q (q (w 0x24dc3e988d50d0e 0x24fc48a859909e2 0x2e1426a85ff0bca 0x45e0c084bb01c6) (w 0x12cc55a8b950e71 0x1f4c343873f04b6 0x60425c83b30976 0x15d460a413d89e2)) (q (w 0x12ec2fe84f1027a 0x45c2d885e104ba 0x2e1425c87410bfe 0x14b208bc4bb01c6) (w 0x239c20c807902ba 0xbfc08b82eb030e 0x135426b84d301c6 0x2ed2071c5ff007a))) (q (q (w 0xca401680091656 0x12ec2fe81bf09b6 0x1d042ff88e70b62 0x1e9208bc4b90142) (w 0x45c002832b0a22 0x2e6404f86ff0d22 0x1d042308b85167e 0x6f40e082a1118e)) (q (w 0x12ec0c081c3036e 0xd1401e84d50972 0x13ca04fc0e30bfe 0x235c0d48c650796) (w 0x9bc4768b0b1406 0x12e425d85fd000a 0x13ca08bc3df0bfe 0x4f64cb8b5d0aea)))) (q (q (q (w 0x1f4c56286871aa9 0x4f6573813d09e2 0xe0c07682e91339 0x134c25d8b8507e2) (w 0x17fc1a2803d09ae 0x16420c8aec8353 0x166416882cd0bca 0xf942d2820103fe)) (q (w 0x1ce40d48117027a 0xecc25c84bb0bfa 0xd1426a84d709a6 0x2b2c04e41178bfe) (w 0xeac1248a7b044e 0x4f60ea84bb0bfa 0x20b40d4c4f31299 0x282c1bb8cb90342))) (q (q (w 0x75409e8b8507e2 0xd1426a84b90976 0xaa40c381170bfe 0x27e01e80e3013e) (w 0x38e5d889511699 0x1ce428a80ab0e91 0x1a1c12d880518ca 0x324c1d984b90bfe)) (q (w 0xfac25d81810552 0x2ae0fc81ff05aa 0x6c13982e901d9 0x2d436680050fce) (w 0x7fc3e980ab1872 0xaa426b85ff040a 0x2ae1f584f30302 0x4ba08bcc550f29))))) (q (q (q (q (w 0x2d450681fb059a 0xfac2fe87e7051e 0x2d626b81170e72 0x6c14c82c519bd) (w 0x28340aa820b1872 0x135c26985ff00e2 0x45c05a80ed0302 0xfac1f0857b09ae)) (q (w 0x1d0431a865c816b 0x13cc25c80ed03aa 0x24cc46741178976 0x359416284190012) (w 0x2674067815502b2 0x29c027820b022e 0x135c26983b3016a 0x13cc0c082a909aa))) (q (q (w 0x2ac1f583e10af6 0xf42ff8345013e 0x179428a8d44809f 0x17fc4ce81590832) (w 0x135c26a84d30766 0x2bc12380ed007a 0xd14055804f045e 0xf404f83eb0bfe)) (q (w 0x7fc05880ec809f 0x29e1f5803d048e 0x1b142d7858b1775 0x97c40486550daa) (w 0x145410582cd0aca 0x10640a085e503ba 0x33c0aa81591a32 0x12e42ff80ed00e2)))) (q (q (q (w 0x212c1f584d30766 0x38c6c18b4909d6 0x12ec26b803d014e 0x13540c085fd009e) (w 0x76440240ab813e 0x38c6c184f10156 0x604154804f014e 0xf426b84bb0bfa)) (q (w 0x11843dc404f813e 0x239c15085b10e82 0x12ec2ff804f030e 0x13e01e84d50972) (w 0x54c32a866304f5 0x2d2420d840101b6 0x9f413f84d709a6 0x13c140803d0972))) (q (q (w 0x35dc627409f89aa 0x179428a83b30e92 0x13542ff804f0502 0x24c439c40a7813e) (w 0x10041b980050157 0x166403c841b02ba 0xf7c49f891507ca 0xa742f2809f014e)) (q (w 0x614140827f04fa 0x12ec2ff804f0306 0x135c26a84d30972 0x159460a403d807a) (w 0x1dc03883f0809f 0x205c02785f280ef 0x202416e84eb0e8e 0x1d246bb886910f6))))))) (q (q (q (q (q (q (w 0x17f41fb88770e7a 0xf43a083b30976 0x17d2027c3e50972 0x6ec3a28b950606) (w 0x30543a3883516be 0x13ac16e85f30aca 0x21dc2d68c130e76 0x12ec39f83b30bfa)) (q (w 0x1bfc36b86550dde 0x13c5c28741007a 0x13e25c873d0976 0x212c03cc1dd0e55) (w 0x4d204fc5fd030a 0x1214041807f0936 0x1a6413383951676 0xfdc3e986130d0e))) (q (q (w 0xf415783b310ee 0x2e54322874480ff 0x164c39c81c718ca 0x30545578563109a) (w 0x27c43b8c1309d6 0x1d0425d85ff0bfa 0xd4439d803d0972 0x12e43a0804f00fe)) (q (w 0x12d203fc73b0e12 0x319428985150312 0x1fec3a084bb0bfe 0x13cc18184b90dfe) (w 0x1d1c37581bb0e8a 0xecc3a5873b00fe 0x1cfc01e84b90e82 0xd244c8407f8976)))) (q (q (q (w 0x56409b80770012 0x328203bc2e902a6 0xa6439c871b038e 0x17fc2fe8b07059a) (w 0x384004880d020a 0x135426984bb00ee 0x2f74174807f09ae 0x36c2004077809e)) (q (w 0x20e075891702a6 0x1d2c38f84530fb1 0x29e25c8741013f 0x2dc42ec88350cc1) (w 0x35bc11d82e10e72 0x21cc446885508a2 0x195436f86630fb2 0x2be25c87411826))) (q (q (w 0x61c04183e500ed 0xa6c14f85c31946 0x21dc1fb80af02c2 0x1d2c3848741014e) (w 0x134c25c804f00fe 0x13e01e84d709aa 0x17fc14f88810951 0x13ac32a86df0e92)) (q (w 0xfac01e88771826 0x12e43a084bb009e 0x12640fa896680ef 0x34c42f9858f0b16) (w 0x1dc39d82610ade 0xecc43b8c9f1346 0x100c3a487410e96 0x1bbc36f86c51692))))) (q (q (q (q (w 0xfac37f86d70caa 0x13e25c803d009e 0x13c43b88c90e3d 0x195436f87410e96) (w 0x1e1201ec4b9007a 0x16cc434404f979a 0x15b4379407787ee 0x26341ca40838932)) (q (w 0x2be1248bda814f 0x13a2058cb810e95 0x1bfa03fc4e300fe 0x60442e40b58ff6) (w 0x38e24987ae819f 0x176208bc49b09a1 0xfec463412f9766 0x2d4146413d8876))) (q (q (w 0x506094880a816b 0x31320a9c3b30999 0x24920aec5f909da 0x6ae2fd85fd16de) (w 0x55a0dbc54f0e8d 0x8743be41bb81ca 0x152a0dfc5fb15a6 0x15942fc86bf10da)) (q (w 0x6de2a781b7038e 0xc0c2fc87b51811 0xeb410f885b0a2a 0x14d41e78a2103d6) (w 0x15fc2fe82ff06f6 0x70e2a781b703fa 0x175c37184431801 0x126c2b086e10d3e)))) (q (q (q (w 0x17f443b872d0e82 0x1d2c51d81bb0672 0x70c2dc81bf0a56 0xb0442d84f30a2a) (w 0x25410f80090592 0xeb448e81ed03d6 0xf3c1bd83891442 0x153c2fe88fb0afe)) (q (w 0x7f42be81b703fa 0x145c56041b78a9e 0x70e34987d28377 0x2a2a0e2c3c70785) (w 0x195434e41d784ca 0x82e0e18a3e83f7 0x1f6a090c121016d 0xf46374229845e))) (q (q (w 0x7fc175423b9532 0x976230820a84b7 0xa3e33288170be5 0x1aea154c9ad134d) (w 0x29743a242eb81e6 0xd0e0c8830e8653 0x249a1b9c233192d 0xa1a1bbc18103aa)) (q (w 0x2a12144c2891886 0x22d21c0c08b116e 0x1b9c0f34389889a 0x33d43a780ba873b) (w 0xa1a1e2c24f0787 0x1fec40581c71542 0xff21e3c2650dfe 0x1b4c38643cb8816)))))) (q (q (q (q (q (w 0xf86132884487bf 0x13ca1f2c40d07f9 0x6f449a8a9b03c6 0x8ac0f181a887cf) (w 0x309c49f41a9844e 0x220f1c24d0492 0x33143e943fd8e62 0x265c15c89ea8803)) (q (w 0xbf44f742b98b8e 0x102e24d8c108807 0x175a20cc56702b9 0xd2c080441b8886) (w 0x114e1e48c788697 0x14da25aca171739 0x1c240b580d7178a 0x11340e1842489a3))) (q (q (w 0x269a0e1c7410e96 0x10ac2198435097a 0x12f427044258e06 0xf6c353863e89a7) (w 0x109420688a309a6 0x1096381842b0212 0x134e46782950dc9 0x11743a544d5811e)) (q (w 0x135426884d288bb 0x1d0c60b874908ba 0xbf420781091a76 0x35c4d48009084a) (w 0x1176381842b086a 0x1254269c66b0999 0x17c1d981510e5a 0xec41d7835100aa)))) (q (q (q (w 0x12f41f984d102f6 0x10ac4d480090866 0x109469d874301ae 0x1c0c20684110212) (w 0x1541ee899880ab 0x26a40048433097a 0x117406b87030856 0x34ea02ac0d707fe)) (q (w 0x5bc4c0405f89ce 0xecc1a884d282df 0x8401483070762 0x43c0b387430926) (w 0x1c0c25e80d700aa 0xecc071416787e6 0x1d0c00483650752 0x59c0838b9d097a))) (q (q (w 0x59e381843301ae 0xc1e38180d71861 0x841d8835111e1 0x15406b8307021e) (w 0xfcc38184bd0866 0x12f40b387c10e86 0xa2a0b3c7030866 0xec45e287390322)) (q (w 0x12f41f988f106a2 0x3cc3a286310cae 0x1cec381843301ae 0x1d1a183c74300aa) (w 0x31421b2c3b30b0e 0x2f143b783650bb6 0x294c01385151566 0x16c27981150a16))))) (q (q (q (q (w 0x12f402a80d7060e 0x1c0c21984350856 0x1dbc116405b82ce 0xc1e46684e082cf) (w 0x56c1ec83db0c7d 0xf6c09f840d00fe 0x16c06b8055060e 0x15638184bd0856)) (q (w 0xf2445786a3121d 0x1b464c815480b7 0x1cec407874480db 0x35e4ed897880ff) (w 0x2eaa09fc0e9029d 0x198c65b40cf819e 0x29c1cb43078466 0x1c7c2308c04814f))) (q (q (w 0xd963e98693050a 0xbd21e4c47b03cd 0xd943a044119aee 0x109600e8b9c86cb) (w 0x1b22215c01d02c1 0x2f141a8815d10c2 0x171c6918b3b0e8a 0x348a219c7470c02)) (q (w 0x71c16484330976 0x23f469144338252 0x1c1a21ac1290976 0x242198d23178a) (w 0x126c39687dd026e 0x2bdc34c8d4b086a 0x27da219c1290fa6 0x277c089c11300aa)))) (q (q (q (w 0x1ed42fc4435944e 0xf361e688bc88bb 0x1256089878b1005 0x13ca268c9c10f79) (w 0x7fc12b44d38bce 0x91c5a34257920a 0x1d7c0bc86a6848f 0xfec51144d59a76)) (q (w 0x129c20688b289af 0x140e01e8a2a881b 0x20ba295cd7715d5 0x21c301415f82be) (w 0x1c5c308452d8112 0x179c268445b88b6 0x13e419a85d689a3 0xdbc33843358a36))) (q (q (w 0x307c242848b0086 0xfdc228844706a6 0x2d445f980ae86df 0x224c520451b8bfa) (w 0x25ea29ac5fd164e 0x1c3a29bc11308e2 0x152e23581710382 0x148a03cc2e900f1)) (q (w 0x17fc201454f8d72 0x1586680882e8807 0x11ee2c2847b14d1 0x11ec1e9c3d309cd) (w 0x12ec548447b82e2 0x5e625c81788acf 0x15ee2e484b911e9 0x2ce22bec5c715a5))))))))) (q (q (q (q (q (q (q (q (w 0x172423c458589a6 0x161e25d8c6a88f3 0x1e22c5cc9d18d9 0x12e42334079830a) (w 0xce6003833888cf 0x27622c9ca350225 0xc7c3af45978b9e 0xc7e0ad86e902c2)) (q (w 0x2b022dccaa50e59 0x169c16f445d88ba 0x3e43d6866f0fa6 0x68404a8a8481f3) (w 0x5cc59e80ee85bf 0x143f045a780e2 0x244c45a45c38bfe 0x8dc62a87388bb7))) (q (q (w 0x17863a4853b045e 0x1782301cd7706cd 0x4142cb45e18b86 0x1fb43f14613800a) (w 0x184c31ac91310ca 0xf43a586550cc6 0x1cf42f084b90e82 0x198c31a874a8c27)) (q (w 0x159461d46358caa 0x191e32a86ef1086 0xa7c323822f06cd 0xb7432a86630c6a) (w 0x12e43a0803d0e96 0x178639e86130bc2 0x325415b46138546 0x1cbc61484f11a46)))) (q (q (q (w 0x1f4c39e86990006 0xade25d84b90e82 0x1d240ad8c8d0d4d 0x61c16e875713e6) (w 0x1cf415b82a1053a 0xf439c86550cc6 0xade30985e10b86 0xada0fbc5ff03ed)) (q (w 0x7de00281f70b2e 0x1d2415bc23706cd 0x149c39c86550cc6 0x9c2ff80290a22) (w 0x30722cbc5e103ee 0x170c0018597162e 0x9e0fb80270bc2 0x9c3e986930f49))) (q (q (w 0x1d0425d81f701e6 0x95c07740278972 0x5cc2d380710062 0x3352018c185000a) (w 0x95e12f81f790ee 0x17fc15181050532 0x5cc66d4105834a 0x9ec3a58709183a)) (q (w 0x6c01088cb02ca 0x69401e85ff0532 0x1c7c32a86df0cc6 0x178c4b587088037) (w 0x20640b2827b14d2 0x7dc2d784eb1372 0x1b5c38f801b04be 0x17fc32a86ff0cc6))))) (q (q (q (q (w 0x4141fb81a5007a 0x2b8200dc4b90e82 0x4160d280290e52 0x322434c8bc90e81) (w 0xb4427981290fa6 0x2a8c2d281ff129a 0x41414c826b17c6 0x6c39c81a907ce)) (q (w 0x12e425d85ff0bfa 0x1d0200dc1a5004e 0x1f4c34981058f4a 0x12ec00d84b901e6) (w 0x66c0118c7682cb 0x5cc076419b8372 0x2f8c0e0829f017e 0x1efc0cd8299186a))) (q (q (w 0x252c17d8d631172 0x9c01e85ff0bfa 0x18c43248165041a 0x6c27880c9038e) (w 0x3ba0cdc4bb0006 0x3b43df858102e6 0xb140de829f0b42 0x1c4c1358be312a6)) (q (w 0x17fc00280030532 0x5941068027007a 0x71c25d86310c92 0x8bc2c88ae6834b) (w 0x167410a821b0276 0x6940c481b90046 0xc06481c70336 0x9c01e85fd000a)))) (q (q (q (w 0x18c432484f1041a 0x1f1a064c4bb0036 0x185412f80cf0952 0x3240f588eb037a) (w 0x59410680270006 0x1bfc36b86550dbe 0x97c38a40c98036 0x1b5c0b285ff0532)) (q (w 0x6c0cdc4b90dfe 0x4ec0b980b6834b 0x80410c82d115ce 0xc1178c7f03fe) (w 0x9c01e85fd000a 0x12ec3188649041a 0x16441028b5a8353 0x71c57381c18172))) (q (q (w 0x1400182150432 0x1924013803d0bfa 0x344a0f5c4bb0c62 0x2e405e8d430412) (w 0x2e625d803d15ce 0x17f400280030381 0x1d1a0e0c027007a 0x1d342d0851508ba)) (q (w 0x2e410d81c70382 0x6e401181a903d6 0xf43a281a50312 0x6c3188649041a) (w 0xc0648cdd0192 0x6c27880270976 0x6e40118a0e8173 0xc407640c98006)))))) (q (q (q (q (q (w 0x32414c82a3058a 0x31fc0fe859f0f7e 0x83401e85ff038e 0xa84318864902ca) (w 0x13c405c8c1d19ba 0xc25d80270036 0x307466e819a8063 0x9c00d84f10172)) (q (w 0x1d02064c0030976 0x145422e84fd1232 0x7ac0e0874d0b42 0x6240dc80230352) (w 0x33743a280310192 0x17e43da80b9183a 0xf4001820d09e2 0x6c01384b90976))) (q (q (w 0x97c1e083188047 0x91c03e82990966 0x324c3a4822d11e6 0x67c2ff83ab03aa) (w 0x1f4c34380230e72 0x12e401386ff0dae 0x97c41240318036 0x17fc4b480f30532)) (q (w 0x20043b840b9833e 0x1ce464987490172 0x1f4c34987450046 0x1bfc36b85f90d7e) (w 0x41205cc01b0972 0x9345f1829901e6 0x1f4c34985ff0456 0x9ac5a740c9833e)))) (q (q (q (w 0x3240108299019e 0x17fc0188c1d0172 0x6c01384b90976 0x335c0118739033e) (w 0x9c00d80230e72 0x26aa00dc0030976 0x6c0018b271136 0xa6c35340238132)) (q (w 0xa7c3538292804f 0x61c01382928063 0x9cc54781d90062 0x2440cf80050006) (w 0x8601080230132 0x1f34115822f0a75 0x2982010c19f0042 0x12415a4023821a))) (q (q (w 0xf2c06f40278566 0x1a94669874a8063 0x1cf424981690de2 0xf0a05cc73d05ba) (w 0x2d145e7816902b6 0x1f62064c4c1173a 0x130c57b40cf889a 0x22c435871e81db)) (q (w 0xefc3a88709049e 0x12f439f81fb099a 0x352c11784b90e86 0x13dc2d541058972) (w 0x13b44028744821b 0x1afc68f8547038e 0x9dc3e241658bf2 0x20140d081e502d3))))) (q (q (q (q (w 0x34bc593873c8337 0x1bc38485651896 0x66c27880e3077e 0x1d0c24984bd0e7e) (w 0xe620cdc1050972 0x5a20d2c45d0426 0x6943a281a11712 0x66c3a3885b0a2a)) (q (w 0x124c08284bd0e7e 0x1a820b4c4b90e86 0xa7c3a588770162 0x12e43a184930542) (w 0x38c6ba81648163 0x146c3a38bf70e7e 0x5a40c341658e7e 0x1d0c25e80b102ca))) (q (q (w 0x116a058c1050972 0x8c438f888d05c2 0x1cfc05887390116 0x351c25c8743097a) (w 0x12e43a18493097a 0x1d1c557873c8163 0x6bc0d283691572 0x9143a284f112ba)) (q (w 0x1d2c2dd81f511fe 0x145469886f30bee 0x1bbc32b85a10aca 0xef41df875100de) (w 0x38c32a86310766 0x1be39c873b0e7e 0x59625089df127d 0x124c08284bd00dd)))) (q (q (q (w 0x1be05884b90e86 0xee41da8457060d 0x38c3ea86550e3e 0x1cfc037820d0116) (w 0x12e43a18493097a 0xa040b2406f90e6 0x20843f582f28163 0x5a60c48286820b)) (q (w 0x2fba0cdc1291615 0x7543d541a5838e 0x6e625c87428353 0xb3a0e0c24b1739) (w 0x142fe826d0eba 0x333c0398d7a83cb 0x1ba45ce803501c2 0x17f461081e5030e))) (q (q (w 0x22c0dc806f02b6 0x2a40c341e58972 0x2e740048c3f1af2 0x7ae045815b0dd2) (w 0xb4039821d1a9d 0x1374605842d0f4e 0x24083802f0536 0x7ac5ce8b450dd2)) (q (w 0x22c037815b0bfa 0x1ba2016c1e50972 0x22c037802d194a 0xbc26e402d8972) (w 0xb429d41e5820e 0xbbc1b341f5845e 0x198c32b861b07c2 0xb439e86550c62))))))) (q (q (q (q (q (q (w 0xa6c037873b03ea 0x35ea0fbc4b90116 0x1c40398187006a 0x7ac5ce86e902b6) (w 0x7ee25c806f03ee 0x3845c981290171 0x7ac01681fb173a 0x1bc0dc86e903ee)) (q (w 0x3ac180402d8972 0x53c6b6837f006e 0x23453980c91a9e 0x7d4016800700ca) (w 0x1bc0ad86e9173a 0xb625c808b0372 0x2e74045827d187d 0x2e603784b9005a))) (q (q (w 0x345a064c83f0e95 0x6e60dc802d05aa 0x994113865702d1 0x61c39e81f90c62) (w 0xa8c153873b1946 0x2e413e81b90e96 0x12e4045802d0dd2 0x12e40378d3b00de)) (q (w 0xb42e688de805b 0x2e66a586f080df 0xce23781070065 0x5a621d80eb07fd) (w 0xb42e484710049 0x7ae01688de8373 0x6000862301fd 0x129207fca810e71)))) (q (q (q (w 0x1fd20fac0730506 0x1c41808187063a 0x174415541f780e6 0x2fc0dc8025037a) (w 0xb401781e5016e 0x139c5ce402582b6 0x17c0ad802d004a 0x17a012c15b005a)) (q (w 0xca02fc15b005a 0xce2748a69029a 0x79409380eb03ed 0x41c0198b9d005e) (w 0x960ad802500be 0xb401284e70dd1 0x7ac05b402582b6 0x1e9c039815b005e))) (q (q (w 0x942358b9d0dd2 0x17342e8807e8067 0x24411787390066 0x1cc05b80bf00fa) (w 0x1e9c3748b9d005e 0x96012815b08d6 0xce3af81790d4d 0x96012805f9a76)) (q (w 0x2e740b0846b09f5 0xd240ad802d0d4e 0x5e43af407f804a 0x1fc01780bf9a76) (w 0x536254874880ff 0x6e611583bb0459 0x138c53483ff03bd 0x49c002802d01d6))))) (q (q (q (q (w 0x56c019846b020e 0x3c427141df80fe 0x11ac26e812703be 0x56c0168033020e) (w 0x1ce2078c07f000a 0xaac0de819703d2 0x7941d985d10b92 0x3ac5b5802d1376)) (q (w 0x1fc0ad8107024e 0x3c45ce86e91a76 0x22b448d4197804a 0x41c09380eb032e) (w 0xb43748d3b00fe 0x267a03fc0f102b6 0x22d43a285cd064e 0x1d2c2218107000a))) (q (q (w 0xb45b5874908e2 0x1fc0128b9d08ca 0x96a012c0f11a76 0x1940b7815501d2) (w 0x138c4e78a6880ff 0x139a078c02d117a 0x1a92083c15b005a 0x1cec39e81279852)) (q (w 0x65e0bc872f09fe 0x56c387854b1719 0x1d2a0efc46b004a 0x123441383311392) (w 0x1cf447084e307e2 0x1b043a4846b02b6 0x65c01686a702c2 0xe0c67d83fe832f)))) (q (q (q (w 0x220f2c2ff06fe 0x103408580eb02de 0x56c01681e50602 0x4245ce86e9004a) (w 0x2e43a541f79a76 0xffc17f83ed12fe 0x1cf416e81f701b6 0xcf4012832d0b9a)) (q (w 0x1d2a05cc429032e 0x110c23881f78fb2 0x42405c843b03f7 0x17340cb8d3b005a) (w 0x2e619e8025065a 0x32669d84710191 0x1cec39e82dd107d 0x2e4175873a840b))) (q (q (w 0x23640f242098e7a 0x25fc1f682ff03cb 0x8143a582090876 0x1ba469d815b005a) (w 0xcf4012832d0b9a 0x2e439d82dd0192 0x34ea05cc1970e7a 0x7ee0cb80c983f6)) (q (w 0x81601685d11361 0x82601682eb087d 0x64439c808d1509 0x17343a282870312) (w 0x99431886570412 0x2e7469d82050e76 0xffc175843c811b 0x1cec374802d11f2)))))) (q (q (q (q (q (w 0x240468d3b040a 0x1cf405c81fb004a 0x89439c408d832e 0xfec0f28300840b) (w 0x40c3878439006e 0xb405c81fb011a 0x2e743748d3b02b6 0x11644e4408d832e)) (q (w 0x1d2c28b88650986 0x233a05cc7450e92 0x172416e84ad0b62 0x1e9c3a181130172) (w 0x1cf41e883dd07ae 0x2e60468d3b173a 0xf6c353847b02c1 0x236016808d0172))) (q (q (w 0x22ac18a8055086d 0x1a9c3c78b9c80ab 0x15205cc15b005a 0x2340834055805a) (w 0x65e6228738820f 0x29d20f2c0950e71 0x7ee04a88b91752 0x1cec13b81411afd)) (q (w 0x3a4180810b07f6 0x22142d2800914de 0x8b412581c71442 0x1cf437480250456) (w 0x23401680b9012a 0x7ec3a488330312 0x2541d683af0606 0x23405c86ff0d5e)))) (q (q (q (w 0x41c3a2874b005a 0x17443598a448283 0x7ec615873a83f7 0x9425a81fb8206) (w 0x1ce43a286310cae 0x1ce401281fa8413 0x84e080874283f7 0x1d1c117897d0e76)) (q (w 0x2403288950176 0x50439c820903f6 0xb431886490cae 0x23405c802502b6) (w 0x1d143a5873d0dd2 0x35ec0044141820e 0x50417d803714a2 0x940ad81070dd2))) (q (q (w 0x84a0a0c08d0172 0x11ac3a58025005a 0x1f943a441fb8282 0x20cc27e822f0a2a) (w 0x28a403e8303101e 0x64437f86af0f32 0x25f4304887c8413 0x1cec0c882090e8e)) (q (w 0x1ce4318864903f6 0x1d1439e815b005a 0x11bc232830100e6 0x1d2c374808d0172) (w 0x1d220fdc14108d6 0x1d1c1a8824f109e 0x254537879b0176 0x110c0ad802d03f6))))) (q (q (q (q (w 0xc04039874b0e8a 0x23405c846f08ca 0x2fc0a0846b0dd2 0x2fb205cc08d0172) (w 0x16cc3a286550dbe 0x31c445c40bf8e96 0x16cc16e85f28283 0x2fc0a0874883f7)) (q (w 0x7ec2b284f1011a 0x1d2c05c86550dde 0xbf415440bf8e7a 0x5062fd802d1172) (w 0x2340a08bed0e91 0x7ec2b285b30dbe 0x1d2c3a286550dde 0x229c2ec41418e7a))) (q (q (w 0x17ac2d583f504c6 0x1d1c27685690ad6 0x1d2c2d988090daa 0x1d2c37781fb017e) (w 0x1cfc3a286550dbe 0x1d2205cc73d0172 0x110c23787bb1172 0x7ec2b280b90282)) (q (w 0x1cf402f808d0b66 0x1d1432a86ef0e96 0x233c2c687488173 0xd401b818719c2) (w 0x23c44a8a510e8e 0x2e743748d3b02b6 0x2da4189408f891a 0x2fe2e4802d1082)))) (q (q (q (w 0x2fc00482a5011d 0xb450f839b197e 0x11c45ce85c9004a 0x23e0ad86371a76) (w 0x3cc08486bb0e75 0xdc6bd80bf9636 0xb404787b305f6 0x2e7437485c9004a)) (q (w 0x56c31b8d3b08e2 0x9401680be806f 0x2ca45b7408f8b92 0x40c07088411152) (w 0x1724012802d011e 0x34ec2388b9d0dd2 0xc0406d8ce2811f 0x40c07088410876))) (q (q (w 0xc0c45040bf805a 0xb421d843f1716 0x1bfc357811f0b92 0x2254528874709da) (w 0x23c50f80bf0012 0x1ba42e48025005a 0x34ec2388745173a 0x56c31b873d006e)) (q (w 0x2ea01bc08d0172 0x1440b7825b1aca 0x140409e408f80ca 0xaac47787470abe) (w 0x7e405d80a30076 0x53c13e818704b6 0xd41f980db01ba 0xb4387843b087e)))))))) (q (q (q (q (q (w 0x1734046802502b6 0x3840818007006e 0xb74378403b8e7e 0xec238874b0147) (w 0x1cc1c28379092a 0x173442083010e7a 0xee246802d006e 0x7ea05cc46f1651)) (q (w 0x2ee2b28809102e 0x1a1c34c84c50e85 0x2ec1c583510fa6 0x1d2c220873f0606) (w 0x4a406d8a390e7a 0x2fc0a8846b08e2 0x2e4180803b00e6 0x2104081808d02b6))) (q (q (w 0x38401680370b9a 0x29645cd870e8077 0xec5ce846b0a96 0xdc2e6802502b6) (w 0x173408184130206 0x904317403b806e 0x20c40f985bb046e 0x34bc2568cf3189e)) (q (w 0x1454151873b04ca 0xb7424685cd13ce 0x1d2c15d87490ea2 0x1cf416e87430de2) (w 0x9401d80090082 0xb4089831b091a 0x56205cc107006e 0x1aec16a80f302d2)))) (q (q (q (w 0x2ee0ad802d0d4a 0x221c09880130001 0x1cec13280bb050e 0x1cf408c85cd083a) (w 0xec00480650082 0x2e45ce86e9004a 0xdc08386310cae 0x14413e808e8003)) (q (w 0x42421d83ff01d6 0x1734046815b005a 0x245ce86e9006e 0x2e4012803b020e) (w 0x93c39c40018002 0x5646b28120806f 0x2e74374815b1ada 0x10424680a28083))) (q (q (w 0x11c43a5873d011a 0x9401d800900ca 0x42358b9d0dd2 0x146246885e8083) (w 0x205c028807f14f9 0x2e74374815b1012 0x11bc180808d1aca 0x24238874b08ca)) (q (w 0x423580250076 0x2da020c04105aa 0x240328041024a 0x423586e9173a) (w 0x234012815b0076 0xb9c0a7400180be 0xd5c60f403b81d2 0x1b4181873f00fa))))) (q (q (q (q (w 0x23743a387e900c6 0x42426883ff094e 0x3ac57e85d1194e 0x4e40ed8155029e) (w 0x1c417484cf0012 0x56c01681850302 0x1ba469d8001004a 0xa7c57e4041973a)) (q (w 0x1460ad80010076 0x1bf202fc25307c5 0x1d1c2f383630aca 0x239a031c5b3103e) (w 0x1d24031874b0b92 0x61c69d803500be 0x56c3748b9d0082 0x17e17f85c50002))) (q (q (w 0x18e69d8b311a99 0x3ac180833d1091 0xb54064805f00c6 0x1c020818700a2) (w 0x1ba409c803b173a 0x1b60ad80011a76 0x1bc418d84930f21 0x2c4c01685d50b66)) (q (w 0x1b401c86550dbe 0x17c03180eb0602 0x2e7402882d50192 0x4e401d8187000e) (w 0x56c0008d3b0dd2 0x6f402940398082 0xec0c380350072 0x34ec000815b0272)))) (q (q (q (w 0xe60208b9d0dd2 0x61c01a81bd13fd 0x40c070803b02a2 0x56c01c8009026e) (w 0x1ba469d8001004a 0x135a01cc041173a 0xd4180818704da 0x4dc08180e11652)) (q (w 0x1cc00487a71af6 0x2e74020803900ca 0x940ad8d3b0dd2 0x79c27140358002) (w 0x11ac0ad802d0dce 0x77c2734039806a 0x11ac01c81610012 0xd4012815b005a))) (q (q (w 0xe629885d8804b 0x9601a80250065 0x11ec2358c5f02c1 0xd40ad802d09aa) (w 0x138c1ce81608067 0x56c01684d508d6 0x1efc39c403b806a 0x26f45208649038e)) (q (w 0x3c42fd85d10c62 0xec09c86c102f2 0x135423584e711c2 0xd4000815b005a) (w 0x60198025000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(11,7261360160768925175141195976376392),(12,1121523315909451977),(13,123710024900743),(14,102816082436129),(15,963884132261617799),(16,1058469619772547207),(17,9076766471996719612039),(19,1414163272303001611),(22,1827031),(24,65592121722282586550730899),(27,132503030603822),(28,114861826256151610177495100),(30,15101321425),(39,9150666053128802877545),(42,9076811512942943658185),(44,9187482954240879911051),(45,4169446099148022743057),(51,1062978719843836079),(52,508960090381312032),(53,9150621010532305518689),(55,127008022585479),(58,136903090692231),(59,8120975447),(60,1058448728984494237),(61,63173310847859545213141137),(65,7785553997),(69,123160269013145),(77,176479401689170),(79,16644243543),(80,117659959230615),(83,100948516049636716015927310),(84,435807790716356108556700885127),(85,569514684466392648589430013998),(86,29058621488),(87,1085496714558021798),(88,9187564043225575891120),(89,999920627204333703),(90,30239925518358),(103,8120967255),(107,9224457533572756644020),(108,9224218816400468443279),(113,6510215200),(118,436898097961115674),(119,465519862336850895076083253388),(124,544983939262373913),(127,8633913987295756763182),(128,8486502173637977514081),(130,270248416926498842),(133,8191327264458348617875),(134,13651113089833116254247),(136,117657945956491),(137,127008090284239),(138,1040455773166624934),(139,58829173923866),(145,56826413428427738337034390),(147,85765933981751),(151,113647919428357751797915764),(154,2139948428184489377798),(159,56826191963904516446953612),(162,1711434381069099035),(163,72846414644858892733243561),(165,16107552800),(166,206724830986470),(169,1585381974309830688),(174,59380809392170),(175,175925820104729),(176,10470162465),(178,9187577559523090161840),(179,70730351734178520023482510),(188,123709487816849),(191,222104838873135),(198,13208413748962376736809),(202,824256050064851097),(203,1085481321059459118),(205,1004405533187612699),(206,69823804974949733793865862),(210,75564763632448992114327595),(212,11807042209897038323744),(213,621521163840007078303120343240),(216,936862535504150543),(218,1058448728514699406),(219,16846266539),(220,98967791911054),(221,13208413754460539248678),(223,621521164245916521515055440043),(224,1008903635055484961),(225,1117010361842286614),(226,4169401056007138213937),(230,1666456662535790647),(231,145657968840491532117740717651911742996490),(232,777516413555760094553181634604),(235,481917599413035034),(241,9187564043225642967215),(242,113809185431598),(243,15101305032),(244,1117024664418910255),(245,135254359793799),(250,557139516162480238034152538257),(251,2031704),(258,792727004046802990),(261,5906292758),(267,1085491219147202705),(276,11142630616482445647886),(284,508963937799495697),(285,1013430876128878737),(286,131951059501088),(287,1666385744035799095),(289,1053921485226065969),(299,16644464727),(300,594274089530533616215502471304),(301,103916332548273),(302,963870386016682071),(316,103915862761628),(324,93702598165046504173453352),(327,176479401771068),(329,1523744),(342,1008920128266493985),(344,916185040805901156987932467227),(347,175934343618607),(348,9187564043226314358990),(349,1121528813870358728),(350,16106512416),(367,8892371088853662294161),(380,72543851211626049359200400),(388,108203325476540737525571663),(390,1058448728514576526),(391,26391433527334),(392,103375185313602399407554632),(395,1450016),(399,113811198804001),(404,1630429516126609450),(410,113652235457531251960594505),(412,842272645986779169),(415,8302030243050049241230),(417,463901001410535466),(418,136905708150985),(421,4746653366775582932558693098528865),(422,8486434621845811880075),(423,8523413676186657964167),(425,3099408829990284967942),(428,30830634022026739401768966),(430,32039633624114613744893962),(432,131953543487632),(434,117657945710647),(438,1630361895557537869),(439,7018540703383010556353637383290886),(441,59485386977857125768472550465236992038),(443,8486344547104082747565),(448,72846045777546805444288657),(451,7600761199081552543776),(452,544997684231807063),(457,1504246261309063238),(458,1504246261309063182),(459,1504246261309030414),(460,481941791152136206),(461,75264709150085300463796424),(463,74962293151167066548863143),(469,8892172917275381571719),(475,1837530776011939919),(482,4888575750432803563758522981294222),(483,788208004075282458),(484,123709890961561),(486,71032693937111062030180550),(489,8302034751047723122845),(490,614091105900306089425726202024),(495,4464526444836212400183),(498,14832812243),(500,8670987631525918793884),(503,97318390079534),(510,71032915140390865211629706),(512,47834259308566),(513,1121523315775307977),(516,12282175605),(517,190221350314010),(520,1441283831818059808),(522,9261387053816064991401),(523,75264709114048804245799064),(524,62129588461610),(525,1693472765024043112),(529,1540279456911474758),(530,123157853102113),(531,1540278906820018198),(533,102816082526241),(535,74660061745808503788404943),(536,126458401448087),(537,9187532493836243918935),(538,1121528813870309583),(542,972895731106496662),(553,1657386792527863825),(558,58830852251686),(560,117659959230487),(563,614091105974079552172769075408),(570,136901479858209),(572,9187591067023034753231),(573,1013431975841865881),(575,136903761952921),(576,614086269754220192650973413528),(578,190221686292554),(579,190221686292506),(580,190221686226970),(581,190221015138330),(584,213311766110280),(590,15054128484548048707616),(591,1777785),(592,1121528813870227632),(597,75264524655623515695136942),(599,1585320400987529296),(600,12987052816778052313120),(603,3948067150369521066031),(612,1585320401323098192),(613,1058468520529404079),(614,1585320401323032608),(617,16846184635),(621,616566985868164852638689968280),(623,69521536640073127620591777),(641,1121528813467721897),(644,15235342503),(654,124829782166441717450604631),(655,66528037503049),(660,1085494517279613073),(661,1657456613932204111),(662,1751943688910684175),(663,1121523314097250473),(666,71032730835096759883448495),(667,8855477611153751400601),(668,11678122016),(672,1878064823469310034),(673,132503030833198),(676,124528251687765581783891993),(679,15053047625036465766440),(681,9187591041181961060522),(682,16846184619),(684,9224453029973129142442),(685,5071186779644191149586023313948832),(688,265742616732344342),(691,1013430876330262673),(695,7626485627525553365355790273511464),(696,33853944816845430664527916),(699,113260167282749),(700,1666460520423284786),(701,1121520016703504534),(702,1121528813870399654),(706,1022419931495760042),(707,1013430876934668495),(708,544997683829080096),(709,9187564039927510597789),(713,1040449725315334290),(726,1666395639640449079),(730,23689912352),(732,1441237650249211936),(734,9187491980680044454033),(749,9150269674231335542871),(750,69823657405504043890573454),(757,58830449426511),(762,1040455772025577518),(764,424),(769,175937968095376),(770,69521425946094037854437510),(771,216055242899462),(773,162181455118376),(774,222652312666118),(775,224851335921670),(776,224853617901608),(778,1004403334164324502),(779,74962293205220159091564751),(780,1121520016166191137),(781,3547451),(782,486439342794424380),(783,2877773149089082458118),(784,9076838540035581362345),(786,226507516248124),(788,3318049),(789,3350817),(790,216057524879400),(792,432),(793,3187043),(794,9150670542429544439867),(798,164380478373928),(799,16107307040),(801,609136020754362200886062227662),(802,463901001343385614),(804,3547439),(805,75264524660122166715080909),(806,3186995),(807,3350835),(808,3383607),(809,129205167022126),(810,413),(811,3547447),(812,3383611),(813,3416379),(815,13208332681418425950255),(822,3547457),(823,3691397142),(825,3187015),(826,218258695880776),(827,222656742391880),(828,224306009833544),(829,549710062648836114465542234251),(830,1612416773058781282),(831,1085497266461343889),(832,1085496716772614289),(833,128656685629522),(834,8634085146068742012954),(835,3514703),(836,1945599024791339022),(837,123709622419609),(838,3383639),(839,8264843954948099588122),(840,3449175),(841,3514711),(842,1630365194696540234),(843,3416411),(844,3514715),(845,1080993118353318063),(851,10201727009),(853,1108012517093335079),(854,9187564045424129376432),(855,3449191),(856,132505983885488),(861,3959873558),(862,3416427),(863,3481963),(864,1085491220153868441),(865,1824024375511933004),(867,1121496923335000208),(868,16108044397),(869,16712130787),(870,103915594293390),(871,1693419987324903511),(874,3416435),(875,3449203),(876,226507180744764),(878,170436785004582),(883,1013431975439179921),(884,15033663521),(886,74962293200719307437859016),(888,8120926268),(892,4026925088),(893,3383667),(895,420),(896,74962293200719307437867208),(898,128104447197230),(901,170436785922103),(904,1108013067184693287),(905,74357534931311790071791766),(913,1085491219147391136),(914,8892344075503913009312),(915,74962256289212361784475745),(919,12483526717),(920,8671010148973494280327),(921,15033663581),(922,128653330301021),(923,67103279127421206809239691),(934,131951059410991),(936,131955220553809),(939,175929444237359),(940,8265105217604838694970),(942,842258351462817825),(943,10470228001),(947,71032730835097308901007530),(949,136353267228750),(950,1040432131384664214),(951,8634076139426088837262),(953,27447853088),(959,1040428282691068039),(960,8523238035801190350995),(961,8191178623677325320289),(964,75264524642109966758838415),(966,8634076139426289926282),(969,3221487645),(971,1040455773166362759),(974,29058531360),(975,3449209),(976,3088705),(977,8892393607397393727520),(978,1540357530223042582),(980,999912930488664206),(982,8121122904),(984,53332220182560),(986,3481959),(987,58830784872486),(994,7932924208295196278922),(995,111834788980406327463247922),(996,75264524642109967967109296),(997,116562259992721),(999,11142297321521979711530),(1000,72846525437937515333279914),(1001,428),(1002,53332488683552),(1003,1548320),(1004,991320),(1005,11142315338119512449038),(1007,100617394946201),(1009,21475319856),(1014,132505110650929),(1015,1044962122311065775),(1016,1085491219751624864),(1017,137454457438423),(1019,3514721),(1020,8892344075500691595409),(1021,3449143),(1022,63777848918048),(1023,3383643),(1027,3481903),(1028,416),(1029,32439284351002),(1031,463901001410535438),(1032,1085494515534741673),(1033,136345952133207),(1034,136354474958935),(1035,3416445),(1036,1121523866068074662),(1037,137455464095959),(1038,842269349062525062),(1041,137455464095951),(1044,1711558094985060381),(1045,3959816224),(1046,1040432130981970062),(1047,175925820129309),(1048,3959832618),(1050,15704318051),(1051,1053968771675086944),(1052,842269899086766219),(1053,932347939015483531),(1054,1085468127255675049),(1059,3481969),(1064,8523395675534191083655),(1065,104575662465883921071685655),(1066,3154378769),(1067,8634076139426088599690),(1068,3039553),(1069,1085496168627437740),(1072,8892344075503846113422),(1074,8121024600),(1075,137451504312474),(1076,7785431122),(1079,1918659564040838266886),(1080,32340684347767820887670790),(1081,393248),(1082,206716306915413),(1083,2031733),(1084,481918149437308975),(1085,62129588273200),(1087,62126366777376),(1089,203417771982898),(1092,93469629595694),(1093,483376),(1094,491552),(1095,53331481591834),(1096,6899906538516717379726),(1097,1126029114626760843),(1099,72544220164528519129718957),(1100,1558374128293625882),(1102,96218677321870),(1103,62126433886240),(1105,1085491220020134095),(1106,1711429987989159996),(1108,609136020754357694537386868870),(1112,9076798001593969860743),(1115,8265145765396795760783),(1117,128656552321179),(1120,136904298930380),(1122,1657386792527716369),(1128,1085491219147604166),(1131,74357424232830200660017286),(1133,14564352146),(1134,1130521717258764434),(1137,5030617005654268494683872586629272),(1138,1013431975439237276),(1139,1121531563521802409),(1140,3579082729849386254368),(1143,58830046773327),(1144,6510231626),(1147,21475098653),(1151,1121528813870252208),(1152,15201202598604197003296),(1153,1085496168627806416),(1155,1040449725517127830),(1156,94912114091322507063074863),(1157,999913480378343563),(1158,1085494518957400233),(1159,1585329197751205905),(1160,8633913992245639495719),(1171,8486322025807343861928),(1172,69521425946094587946287304),(1173,75264635363109005894017224),(1174,1121520017039089872),(1175,1067476821644869837),(1180,127008761110697),(1181,74357498236005668575887560),(1182,9076838540037728886919),(1183,1121530463808970968),(1184,8892389116998886039767),(1185,71032878404550149388493005),(1187,1126029114895097995),(1188,75264118786712700272099528),(1189,9224435015574619799756),(1194,188022394642502),(1195,96768433111086),(1196,6510280736),(1197,188022327394326),(1198,8597218666330316988586),(1199,8634076139976448901318),(1200,8892384607900492439694),(1201,27448025128),(1202,26297235985448724523532298),(1206,3911169165215450349574),(1207,569520126145240954462455267481),(1208,579425459811504062688765771947),(1210,8892393607397393498144),(1213,9150666051479267893455),(1217,611613110053922998692634812616),(1218,75567051289957547115929773),(1220,792729753094414482),(1221,26297235985448174767718406),(1223,137454457438391),(1226,12684984488),(1227,75264524642109967228846280),(1234,1711434386438447196),(1236,972895730905047175),(1237,135255702618299),(1239,21476286496),(1241,222108463186019),(1243,198465338834984),(1244,1108012517094400166),(1246,9224214310052061986962),(1247,856730073904704690106275692626),(1248,1058449279075721355),(1249,63775701205021),(1250,175929444229161),(1251,117655865139232),(1253,1585320400450592800),(1254,1121528813870252205),(1255,1108007568553943241),(1256,1085496168560730313),(1257,71335294317884045920936076),(1258,137455665471710),(1259,74357498236005666428141736),(1261,9224457533572756660429),(1262,9187564032779745624237),(1263,136903762043084),(1264,1121523315976560841),(1265,9187564045425672847533),(1266,74357498236005668777279694),(1267,1121531562716537048),(1268,1121528813870358744),(1269,1121531563320475849),(1272,136901278662809),(1273,21475319840),(1274,175925820260384),(1276,9224218816401273946282),(1277,544988887400505424),(1278,18438258805648117498970122),(1283,12987052816778924843040),(1285,75264709150085300128219336),(1288,1044962122311327951),(1289,69521425959608685430431946),(1290,188029843734615),(1292,113809252556943),(1293,1126003273486229651),(1294,203416228257845),(1295,136903627759817),(1298,1085496168627699915),(1308,1040449725315375251),(1310,100067437764751),(1311,188022394642454),(1312,9224214310052397531275),(1316,9261387053816065310918),(1317,1121520016837714127),(1318,137455665397943),(1319,1117024664621359281),(1321,74357129233564151586283658),(1323,13208350699117684908079),(1325,1058448728716075162),(1326,1630361895893065770),(1327,579423041480217957366827696266),(1329,4464621032526035189812),(1330,21475270688),(1331,213308745850927),(1332,123709890822301),(1333,8302034751047790559389),(1334,614091105900292574227858055366),(1336,1126002723327918234),(1338,1085463728873414798),(1339,1058449279075868826),(1340,1558374127755821082),(1341,1085463729074946190),(1342,4462667441652123926058495919726737),(1343,8486322025257252274310),(1344,8633913992245169733770),(1345,9187564045425740357849),(1347,842268247806033966),(1348,66526359543840),(1350,9224430507025847632010),(1355,932341891634348177),(1357,1040428282691272873),(1358,1126003273486385299),(1359,1121523315976298665),(1363,1278013),(1365,1121528812326477993),(1366,9150670557827942441133),(1367,1058470170803527855),(1368,6125438744705404038538038238920710),(1371,74357461319984127709397126),(1372,170428262178854),(1374,63777848688669),(1375,932341341542989970),(1376,1612347497450889254),(1377,1666395640982986834),(1378,1085496717980688557),(1379,131957099659312),(1382,1108012517093924999),(1383,25233924200),(1384,1441184319505956881),(1386,9224430507025914781835),(1389,1049465171377447046),(1390,9187491980133442781341),(1391,8486470650642897944723),(1393,96768432128039),(1394,1126029114627170474),(1395,113259361722383),(1396,1121525515335483579),(1397,13577884581332616077360),(1400,1112517766459023561),(1402,68010268680585699823026331),(1403,6174728218),(1404,164378196393990),(1405,17531121683048928624328710),(1406,56826413423925238221193362),(1409,206724830011496),(1413,1004405533187612826),(1415,74357461319992925412966534),(1416,137451504312490),(1420,9224214306203972616334),(1421,609136020754357692334605484166),(1422,1085495068646342832),(1424,1130531065322496166),(1426,968374537145409671),(1427,8670987641421523443850),(1430,56826413423925238221193367),(1431,74357129102937770012401806),(1435,1053969871657287846),(1437,190221350682650),(1439,72846340763301508094984358),(1442,96217066512527),(1444,123709286916241),(1447,132503232192687),(1448,9224457533572756398253),(1449,130303873360038),(1452,132503232192657),(1455,58829241442318),(1457,1013428127618662560),(1458,203416228519986),(1463,616563660990074480886256615624),(1464,1441281085925613600),(1465,1013423729169260689),(1466,5091464235976343886985853390094470),(1467,132503030800430),(1468,9150548933144977547322),(1469,1117024664621293736),(1470,74962293200719306162569384),(1471,126457662341207),(1476,96768768655499),(1477,16443400338),(1479,117655865139289),(1480,136353803935833),(1482,1085491219280551951),(1484,1121528814071316649),(1486,15033565217),(1488,4464634536726975143968),(1489,14832787611),(1490,8892389088408227872910),(1495,9261323982526869790862),(1499,74357461319990176701005967),(1503,74962477695182193261084838),(1505,936862535234707471),(1506,113811198722191),(1509,33853797224871843798065199),(1515,10470252679),(1516,85772310077578),(1519,927826745054322822),(1520,1058469621920129207),(1521,842273747646120104),(1522,16443400372),(1523,9224286370945775779996),(1525,1058448727910498350),(1527,75564763632450092364177562),(1528,1121528813870096557),(1530,9187478466586318897350),(1531,15704121419),(1533,10403111055),(1535,1085462629361762350),(1537,102814874558598),(1542,128658296438834),(1544,190221686333466),(1548,9224453029973129044138),(1549,126457662332999),(1551,43435675926542),(1558,1108013067185471559),(1559,1441214007192444960),(1563,16711516313),(1566,747805852612901954708832616486),(1567,98967926202513),(1571,113652604392411076950990896),(1572,8523395675534191108231),(1575,62129386946608),(1577,117657945514073),(1586,74357498236005668575912142),(1590,9187564039927511089312),(1591,1013431976714248337),(1593,891425031574052344718489354278),(1594,1058472920924774583),(1598,9187491980683266064544),(1600,9187491980683265704093),(1601,222655064268806),(1602,1013431976714698841),(1603,1085495068646301872),(1605,11585046203638290464813),(1607,1666390692912095282),(1609,15101321294),(1611,7261399777570449922909246547361830),(1615,203426294849586),(1617,103916399558813),(1620,136345952116768),(1621,66526963752992),(1624,136901479989416),(1625,96768164479022),(1626,936862535503691847),(1629,932341341542989959),(1630,1058442131310518414),(1631,1121528812259319953),(1632,1108013067184922663),(1635,824254950418817166),(1636,12282331289),(1640,7583686688),(1644,136353804386393),(1648,72845418363038630533013646),(1650,111225640025564664534827056),(1652,58830449360938),(1654,62870636653077122505597064),(1655,170436315242534),(1656,102265051127866),(1657,62129588371516),(1660,193520556769312),(1662,842273747645841542),(1663,74962256293718160435437736),(1665,4787230567801684267853193982386351),(1669,116010692018355),(1670,1360149213027319846),(1671,12987016787981905428497),(1672,932356183070220359),(1674,72544220182542367950495883),(1677,1040445325121503367),(1678,963870386016411698),(1679,59380809195562),(1681,1558374127755780122),(1683,8191349778607792300230),(1684,1837521980254511180),(1685,8892344074404871397580),(1687,7248511035),(1688,8121057372),(1689,75264118786712700137881800),(1690,10469376032),(1691,71637525718743957326094478),(1693,15033630753),(1694,1657386792460615727),(1695,1657456619972001840),(1697,16106528815),(1701,1835101),(1704,123151812526112),(1710,9187586568370605424812),(1716,113259563843727),(1723,16107307057),(1726,15033040928),(1728,8302025743848535466137),(1730,13651613032277540520018),(1731,12618608887587232473170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc624832514bd 0x3c00887b6804b 0x4602c8cfc801f 0x1d02019c1d50e71) (w 0xb46294035805a 0x1061d587388077 0x1d0a028c02d097d 0x2c6439c403b8076)) (q (w 0x1660168cd880a7 0x328c166405f853a 0x348c20581dd0e5a 0x61c0088b0b0252) (w 0x17f402f82930542 0x1a6400d80590976 0x17e01d80350fa6 0x262a031c5fd10cd))) (q (q (w 0x1004337830b04ce 0x1cec39f83f71676 0x1d043e986990976 0x14bc39c406d805a) (w 0x97c3eb82ce80e3 0x1b4094873b0cde 0x11842fe84490526 0xec016805f0e82)) (q (w 0x100c0f3405f8e3e 0x13a425d811b0f4a 0x1a4c221803d02b6 0xb402f87410fa6) (w 0xee38f80590076 0x1ce202cc5b519f1 0x2dc439e405f861a 0x1ce01d81f680db)))) (q (q (q (w 0x2abc1d381b5030d 0x82c14e846080ff 0xb43a080730076 0x195433189f2811b) (w 0x61c0cd8b3a811f 0x6c15083590022 0x3d423080f7060a 0x82c34986990846)) (q (w 0xec25f87d307ee 0xb43a084f500e6 0x23414980118e7e 0xc443398490811b) (w 0x1ec434989550666 0x1d0c051c7d30faa 0x2341c684bb016f 0xec01684f50e82))) (q (q (w 0x2e65bf8740811b 0x236016803b011a 0x12ec3a1803b12b1 0x4439e408d811a) (w 0x2594460813303ea 0x123424c849709d2 0xd6459d84850252 0x1a4439f8955060a)) (q (w 0x3dc01e84bb0d2e 0x1a9c40486ff01ea 0xfdc1058d3b0ebe 0x1d040ad80730076) (w 0x4604684f5005a 0x2e2039cd3b0119 0xb401d80730976 0x2aac39c40118022))))) (q (q (q (q (w 0x46008871e8077 0x2da039c8150069 0x13d401a8051071a 0xd54242407380e6) (w 0x2de1518010811b 0x296c094849315ed 0x2ee39e802d0e82 0x13cc28981890515)) (q (w 0xc0c12f82650176 0x195c2ff84010cde 0xb43a083f70c62 0x19dc641888e8177) (w 0x1b5411f84ef0d52 0x13d429f806d1012 0xb432a86630e82 0x61c04a8910817f))) (q (q (w 0x24fc152863f0dba 0x1d0439e85ad0b62 0x18c432b88090daa 0x32600882a7005a) (w 0x149c0f1898510b5 0x10cc03140dd8bfa 0x2292031c02d0e82 0x7544fc82d51a96)) (q (w 0x3743a48063030e 0x3f405f87470192 0xa9c05b873b0176 0x28c22184450896) (w 0x19543778051071a 0xb42fe87430e82 0x1cc27a80110116 0x331c0ca822a80e7)))) (q (q (q (w 0x25400881a1105a 0x2ae428a8cc08177 0x2ec39d86cf047e 0xb43a085ff0e96) (w 0x109439e8743173a 0x34a205dc0110116 0x144a046c4c3011a 0x2344aa83030e16)) (q (w 0x320c30786a909de 0x4cc275866f01fa 0xf1c11f82650262 0x1cf405d80b70e76) (w 0x2541fb8743084a 0x1a6436a865700a2 0x202431886df0d26 0x22c2ff86550fa6))) (q (q (w 0x1d045ce84f50022 0x42039c02d00e6 0x24e467f408d8fbe 0x2fe60c87668177) (w 0x19fc53a839f1a6d 0xb412783dd0702 0x326008808b012a 0x4206eccc90021)) (q (w 0xa6c04640e1986e 0x3846548034811b 0x22c03984f116a2 0x3a63a185fd0022) (w 0x2fe2fe81d9017d 0x3ae3a585890e91 0x3c607480351026 0x14407480bf186d)))))) (q (q (q (q (q (w 0x44045807309e2 0x1a66a5806881d3 0x3a63a180e901e1 0x42078c02d1721) (w 0x1cc3a240f58536 0x1174655878681ef 0x29ec1d185a10a2a 0x2ab45a981fd0312)) (q (w 0x4404582490e82 0x2dc074802d00e6 0x1d0c07b805101ba 0x3de1268146816f) (w 0x3c60088c3701e1 0x3c43d88d1112a9 0xc04b8a7f00c2 0x2dc3a080110116))) (q (q (w 0xb403987d30d26 0xc5c493406180a2 0x3c43d883b301ee 0x1840f68073016e) (w 0x186008808b01d2 0x7f42cf83b31aa1 0x1840c0824912de 0x2dc03980110116)) (q (w 0x202436a823e80c3 0x1843ad8753106e 0x2dc3a080e900e6 0x9241bb4061805a) (w 0x1d2c03189f081e3 0x1d04008808b089a 0x352c3ea40f7805a 0x4404580f101ee)))) (q (q (q (w 0x3a40398061016e 0xa8c5c840618e86 0x1d0c4ac802d0022 0x20d411f873c816f) (w 0x1d1401687410e76 0x3a403988090daa 0x6a40c340f7816e 0x18c43485b111ce)) (q (w 0x113441a874b07ee 0x22c2ff85fd0886 0x3dc32a86630022 0x3a401687410e8a) (w 0x71417b406380e6 0x1d242bc848f04c2 0x18c3ea87b10e76 0x202436a86550cc6))) (q (q (w 0x1d04074807300c2 0x1863a1802d016e 0x14406e8b51017d 0x13c4008808b0bfa) (w 0x1c0f6406380e6 0x29d41ee8ce1078a 0xe2444887490022 0x2e7445b82a30e96)) (q (w 0x18c02887450dd2 0x56c03980110116 0x1e01680610e82 0x6e43a581890375) (w 0x22c3bd829b0546 0x1de403987770022 0x372003c00700c6 0x14404a800719c2))))) (q (q (q (q (w 0x4404586e9173a 0x1bfc357806102b6 0x32f407080c8800f 0x18e008808b012a) (w 0x357205bc3890e95 0x2fe00885ff054a 0x25543e5835f1969 0x326221847708fe)) (q (w 0x2fe2d685b1017d 0x2fc39e84cb00fd 0x18c3a480b70192 0x2e740288095197a) (w 0x13c4008808b0e8a 0x184003873b0e82 0x202436a87d30d26 0x1cf2028c02d00e6))) (q (q (w 0x2e74276823f003a 0x1d04008808b0e8a 0x1443a380070e76 0x1cc40486d500c2) (w 0x21a2003c743005a 0x2c3c27580110812 0x12ec00d85ff0342 0x1c01a83f7005a)) (q (w 0x21ca028c539006b 0x13bc319806194ce 0x18e43b83f710d2 0x4402886811991) (w 0x1ce415e8007007a 0x101c1a94035806a 0x185412f8c9e80a3 0x252c2ba81870a06)))) (q (q (q (w 0x1e9407980f501ae 0x13c425d85fd0e82 0x202436a87d30d26 0x1ce003802d006a) (w 0x12ec00888970119 0x235c4e08cfc80ff 0x3cc2dc82d50e7a 0x1e943a4889f10fe)) (q (w 0x1cc03f87390e82 0x19543e986630d26 0xb42ff803509e2 0xd6003801b0976) (w 0x126c2218d810e59 0x1d2c1fb88ef0bae 0x1d043a381e710ee 0x145432a86df1926))) (q (q (w 0x17fc4e882b91276 0x12ec01e8011005a 0x1ce01a84f3000e 0x13b42d482a30ed5) (w 0xb43b2876907ee 0x17aa03fc4bb0022 0x1d0441a874707ee 0x202436a807f0117)) (q (w 0x1c01680730e8a 0x69439e4073806a 0x21fc68681290b72 0x19243a08d230e92) (w 0x1f4c31886630d32 0x6240d087390caa 0x17fc2fe8b0f033a 0x13cc00d84bb005a))))))) (q (q (q (q (q (q (w 0x1ce0038073006a 0x324c039808b0e89 0xd6003802d006a 0x198c036c08f00d9) (w 0x23fc03140738caa 0xbcc17b82e1045e 0xf429f80730e72 0x1d0400386550cc6)) (q (w 0x2c0a031c4f5005a 0xae449d874b0a2a 0x17fc03184f313a2 0xb432a86df0976) (w 0x23dc3964063800e 0x79c274817100e7 0x110c1b7874b13d6 0x2e439f80fb01fa))) (q (q (w 0x18c39d8c1b0f4a 0x12ec01e80110bfe 0x1a4c34386550cc6 0x1d0400387d30d32) (w 0x52a01ac02d006a 0x198c047873d16e2 0x2792031c0350caa 0x13a453e847d149e)) (q (w 0x1cb438481710476 0x126c0948745118a 0x348c04586c9091a 0xfdc03184f30d06) (w 0x1a6401a8c930e92 0x1d0432a87d30d8a 0xf4008802d0bfe 0x13a201ac0070976)))) (q (q (q (w 0x102a031c47d13d2 0x8d410c407f828a 0x6240d08739010a 0xb42ff801b161e) (w 0x6b412a401b8976 0x148c03c85350b42 0x176439e84510a2a 0x6c39d85ad0fb2)) (q (w 0x1fc396816d014a 0x1aa431986290d6a 0x21dc03b84eb09de 0x46427a80630e96) (w 0x56c01e84c10022 0x1a6432a86ef0dbe 0x192440486d50fa6 0xb401a87410c62))) (q (q (w 0x14fc00384bb0e7e 0x34c43a5401b8b06 0x12340f3856513d6 0x2e422184e90ab6) (w 0x17fc2fe801b09e2 0x56c25d803d005a 0x13a200dc007006a 0x4423e840303ce)) (q (w 0x1b0c3ec4011807a 0x1dc04184ef0d52 0x13d4008874b10ee 0xb401a874102b6) (w 0x1c00d87490a7e 0x13a424689be80c7 0x18c27880b90886 0x12ec01e85fd0036))))) (q (q (q (q (w 0xfdc3e9869902b6 0xb401a8741000e 0x21dc28a85d68037 0x4422189e50e96) (w 0x22c246874509d2 0xfdc00d84f30d06 0x1d0432a86df0e7e 0xb42ff803502b6)) (q (w 0x1e00384bb007a 0x466a582dd19e5 0xa2200dcd771055 0x1db40dc402d8c16) (w 0x5e43a040358342 0x18e3ec8762807b 0x1e60038d2712bd 0x228c1bd844312e9))) (q (q (w 0xf6403c88d112be 0x1e842eb4079800e 0x166c117851513ea 0x175a03fc5b30b3e) (w 0x19b43cf89f50fda 0x15942f986f70dea 0x1fe2d982dd00fe 0x25427985571059)) (q (w 0x1d02042cb730176 0x236221844d0226 0xf32047c007131d 0x29600381130642) (w 0x194088827d027d 0x20b401a8c3f00ba 0x2540d0822b1502 0x19605d873880bb)))) (q (q (q (w 0x12c433c84550939 0x159c35340959396 0x2de003815b08f6 0x8a05dc4431201) (w 0x1c08080238ba2 0x326003834a817f 0x35e39c800702cd 0x572064c0c90e71)) (q (w 0x14542b2845d041e 0x3761178c870cfe 0x1fa070c28f05e5 0x1b0203fc007190a) (w 0x145420d40e9800e 0x1c4d4810081eb 0x3dc221895881ef 0x246048873881ef))) (q (q (w 0x258400386ed10c1 0x2fa081c00707b2 0x41e00381010132 0x43a084510a3d) (w 0xe62df80388213 0x46e14e81a10371 0x61a08fc24105ed 0x10ea090ccbd198e)) (q (w 0x12840b289df17ca 0x1c3004125800e 0x4ce00387f28263 0x293209ec46d13d5) (w 0xdf40ab413f800e 0x44c23185dc8283 0x1c23d4145800e 0x3e607c8720828f)))))) (q (q (q (q (q (w 0x52e0c485151859 0x53e07e896d047d 0x54611f8c831365 0x556384890f0e91) (w 0x5120acc7511aa1 0x1c21b4145943e 0x59e00384e682cb 0xea20b4c00709c1)) (q (w 0x1c1d7416f800e 0x5e600384e282e3 0xec20c0c00709c9 0x1c1d64195800e) (w 0x676003843a8337 0x22c20d2c0070cf5 0x1c48541a9800e 0x6f60038928836b))) (q (q (w 0x14720e2c00713a9 0x1c4e741d5800e 0x776003894283b7 0x284a0efc007125d) (w 0x1c53541f5800e 0x7e600389aa83ef 0x294a0fdc00715e9 0x1c42841fd800e)) (q (w 0x84e00388a88413 0x239210ac007165d 0x1c4b0421b800e 0x896003878c843b) (w 0x31ba113c0070c09 0x1c640422b800e 0x8ee0038480845b 0x340a120c00711c5)))) (q (q (q (w 0x1c63a4245800e 0x4060038100848f 0x29b2124c0070e4d 0x1c68a424d800e) (w 0x94e0038b1a849f 0x1b9a035c00700d5 0x1c4b84255800e 0x9ce003885684c7)) (q (w 0x42a13dc00716dd 0x1c574410b800e 0xa0e00387368503 0x2fd2147c0070f51) (w 0x1c2de429f800e 0xaae003864a8553 0x190a059c0070165 0x1c63642b3800e))) (q (q (w 0xb1600383d4856b 0x1fe2175c0070edd 0x1c39242fb800e 0xc160038c7c85ff) (w 0x1e0a183c0070b15 0x1c17c430b800e 0xc3600383d285f3 0x1762003c0070049)) (q (w 0x9942d98ab9021a 0x4362218864804b 0xc463a68ae7101d 0xc4e32a86df0299) (w 0xc1c15a821b03cd 0xf6415583048437 0x2de407c87628557 0x8340d340f98e82))))) (q (q (q (q (w 0x7660ec8738834f 0x1ce20cfc19f0e71 0x68c39c40998132 0x7860f087388347) (w 0x1ce20d0c1a10e71 0x88439c42238446 0x25e04b87388443 0x1ce210fc21f0e71)) (q (w 0x92c39c41998332 0xc6641d87388497 0x1ce20d2c1a50e71 0x227439c431b8d9a) (w 0xc9e10689d6863b 0x1ce2199ca7f0e71 0x290439c433d952e 0xd2e1068ab68693))) (q (q (w 0x1ce21a9ca9b0e71 0x2cfc39c4215842a 0xd665a7873886ab 0x1ce21b1c9890e71) (w 0x2c9439c4367964e 0xdbe5c4873886d3 0x1ce21bbcbc50e71 0x161439c43798fde)) (q (w 0xdf665d873886f7 0x2b7a122c2450e71 0x20f439c437f841a 0x93e12787388703) (w 0x12aa1c1cbaf0e71 0x2a7c39c4385841a 0xe2e3cb87388713 0x1ce21cec77f0e71)))) (q (q (q (w 0x1f1439c439f8a52 0xe9e5d287388747 0x98a1d4c95d0e71 0xfa439c4263841a) (w 0xeb653b87388757 0x1ce21d7ca5b0e71 0x2b5439c406780ce 0xd3e1a787388763)) (q (w 0x1ce21dac9270e71 0x346c39c43b99022 0xa0e14187388777 0x1ce21dec8390e71) (w 0x2afc39c401d803a 0xf066c28738877f 0x1ce21e1cb450e71 0x83412c40a98152))) (q (q (w 0x96661f8738841b 0x1ce21e2c6210e71 0x1a6c39c434d869a 0xf2e3e88738878f) (w 0x1ce21e6c7310e71 0x2bc39c43d18f02 0xc2e1858738815f 0x1ce21e9c81d0e71)) (q (w 0x24f439c41e383c6 0x3c6078873887ab 0x1ce21ebc3fd0e71 0x109439c41bf837e) (w 0xf8e215873887c3 0x1ce218fc31f0e71 0x1b439c42df85be 0x6e60dc873880db)))))))) (q (q (q (q (q (q (q (w 0x1ce20e0c1c10e71 0x48439c40218042 0x46e08d87388243 0x1ce201ac0350e71) (w 0x41c39c4085810a 0x17602e8738820f 0x33c1f3c0010e81 0xfb62f4813087d3)) (q (w 0x352c3fe83df07cd 0x195c01243df85ba 0x195431886d50dbe 0x9639e87451012) (w 0x1d2a19fc33f0301 0x31457c4025804a 0x11400681f103a6 0x1f3c55c82870516))) (q (q (w 0x8dc3ab8191101e 0xd442b2855e801b 0x20c44788d2f038e 0xf9c1fb87431a96) (w 0x13c439e80c584ca 0x5cc15441d38526 0x56c56e80b682e7 0x198c154860283e3)) (q (w 0xfc616e81270caa 0x56c01281d30e7a 0x5643a143f38526 0xd7c122859e87f7) (w 0x322a122c573079e 0x18721afc5710cb2 0x158c2ae83510aca 0xd76225835c87fb)))) (q (q (q (w 0xaae0ad80010555 0x49a1ffc0e90e3d 0x56c183873d0e5e 0xfcc01281d30526) (w 0x1d0c22680ea804b 0x113405140eb8e96 0x3ae07587408147 0xb6416b81af0059)) (q (w 0x195c44688731572 0x9a016c2650c62 0x18e4303862d05b2 0x14842db86dd0326) (w 0x196c32b80fd01f6 0x18c433788650f5a 0xf7a013c2651012 0x220a093c74b10ee))) (q (q (w 0x19bc01386d5083e 0x1cf413283e71012 0x9e27a874b0e92 0xd7a0c9c293004a) (w 0x198c202845f06ea 0xb7454480e10ffa 0x3a438f887713e6 0x9943a585830a7e)) (q (w 0xa240be81d081c3 0x4c306863b0c82 0x4ac3288659050e 0x15840828663025a) (w 0x38439682db105e 0x4e13284f50a7e 0x1a9c1f5839f0475 0x582070c00102b6))))) (q (q (q (q (w 0x41607080e905f6 0x1cf4093801302b6 0x1f8a009c193004a 0x19b432b861b1212) (w 0x63c146412785ba 0x49c318412b81fa 0x4e39e8013024f 0x1b5c1f381cd0189)) (q (w 0x316149873d0dfe 0xe5a096c1f1063d 0xfc20a5c2190296 0x4c062873d02b6) (w 0x279c15a417d8526 0x56c0be85271506 0x4c2e380c50526 0xd440cd4013804a))) (q (q (w 0x1a540f283b3004b 0x1cf4276823e818b 0x5f61f387470e8a 0x10420c7c2e113f9) (w 0x1b5c0be419385ba 0x5f614980130dfe 0x5f427a802d0e79 0x3ec2a2814e805b)) (q (w 0x202c35d8b3b009a 0xf9c11f87d30d32 0x712026c6ff0dae 0x443a4414f8bd2) (w 0x4639e80130e8e 0x9e016802702f9 0x11f42398b490d4d 0x229424681790302)))) (q (q (q (w 0x9c3a3874905ba 0xb40ad873d0022 0x4600986550dde 0x62c4374027857a) (w 0x343416b82d901f6 0x132016c0430d76 0xf9c37f86d702a2 0x21e401687da8087)) (q (w 0x8dc02181cb03ae 0x195c132812b0c92 0x1cf43a483e70c62 0x9c008817d09ea) (w 0x9e4db85248023 0xb60e482310f9d 0x15942f781530b3d 0x2e641da81c702ba))) (q (q (w 0x198c1798873045e 0x2772021c6550d3a 0xdc17f404d8a86 0x3a40b0412b87d6) (w 0x1d0a070c0e102a3 0x5f43a583e9020a 0x416149815b0022 0x18a0a9c9630a9d)) (q (w 0x49c14980010eb2 0x1bc2031c74b020a 0x3e4074872f19e2 0x18c14980010022) (w 0x1c7207cc105024e 0x8bc11a82ff07d6 0x18c07c87631116 0x44149815b020a)))))) (q (q (q (q (q (w 0x5f4009814e8023 0x47409240118022 0x2c7423480b109b6 0x4e29385c70f92) (w 0x23fc5128a3d0335 0x78c00940638a4e 0xaec15c82b508d2 0x1d0a009c9d109e6)) (q (w 0x1a63a4873d00d2 0x1cec3a580c90e85 0x4439d40b18022 0x1a641588b3a8193) (w 0x1af437f86d70fa6 0x18fa07cc3f71012 0x172c1f6410583ca 0x3fc1518110823b))) (q (q (w 0x6842798115006a 0x79414d8120806b 0x1cec088cb9d1a76 0x3e2093c01100d2) (w 0x794276822706a2 0xab40008b9d0e8a 0x49c07cc74707ce 0x44034873b0e7a)) (q (w 0x2e7402e86e8824f 0x1cec088800102b6 0x1a4093805d8022 0x287c0858a0a80d3) (w 0xe0a093c5cb08d2 0x240938227062e 0x1a4098824f0042 0x53e06483130b96)))) (q (q (q (w 0x53c0f2801b0e79 0x6c09683128037 0x41406b401b80d2 0x2b0427c81890606) (w 0x1bfc28b84ed0d5e 0x1d2c3a387450e92 0x6c2f440d78036 0x35c2e580691046)) (q (w 0x89419740d78192 0x35dc69f410584e6 0xcfa0a7c7490a2e 0x1b140a783db03ca) (w 0x4b43a587450caa 0x6c06b814f82b6 0xfdc04d401b80d2 0x1cf404284eb0326))) (q (q (w 0x2943a0806510ee 0x26e00d80c900d2 0x144c0ab8bfb0781 0x7dc2c383a101ce) (w 0x35e1bb85cf0342 0x35c4608a4b13a5 0x255c12d82010406 0xfdc41481d90e5a)) (q (w 0x1bec40b81e7030e 0x198c33286590ffe 0x79414e873d0326 0x26c00c811b0542) (w 0x68403480a50e82 0x19204dc01b0192 0x26c00d80c909e6 0x7dc0bb8166814b))))) (q (q (q (q (w 0x7941d082a30bc6 0x13cc01a85f506f2 0x29400c80c90136 0x1b6a00cc01b00d2) (w 0x35dc27585a9015a 0x214032887707ee 0xf9c034873d025a 0x6c00880190e76)) (q (w 0x32408389c68033 0x12343fe401b8e96 0xf6443b82dd00fe 0x1d2c39e801b0e86) (w 0x42c180401b8032 0xd62e5813d13be 0xdda034c29d074d 0x1fe0648019006a))) (q (q (w 0xa8c38f844f00b1 0x1a4122807f0e82 0x64064801b0542 0x1b1a02cc7430e7a) (w 0x230418289eb03ee 0x1a40f2805907b2 0x6c2e582450542 0x32c202cc0c90032)) (q (w 0x47400d406997fe 0x352a00dc0c900b2 0x1ff4221848d1146 0x1cf443b82dd1512) (w 0x1fe00c80598e96 0x2161b785990349 0x61c279854313c5 0xa74150809b8afa)))) (q (q (q (w 0x6c0d0801900fe 0xf6419f401b8192 0xab4080874280ff 0x77434586a6814b) (w 0x2941ec812b0fe2 0x2b6000815b0e96 0x1fc40c083c90d4d 0x2b405883d90256)) (q (w 0x6c39d815b0032 0x38408840ad8022 0x79c0c040b185be 0x21407f83a100ba) (w 0x13cc2fa83791372 0x2b42e781a10162 0x1cec000815b0032 0x44202ec0110036))) (q (q (w 0x4b407c40858556 0x17400c80850e7a 0x6e008801b0e76 0x6c0d0829d0135) (w 0x1cec00c805d0542 0xf438440198022 0x3a438f88550a92 0x1c2200dc6550e96)) (q (w 0xbd438f8235042e 0x6c39682db02be 0x198c39e801907b2 0x124c503401b8caa) (w 0x1fdc3a580bf0e82 0x1d0c008873b0fa6 0x1c2201ec3130036 0x1cf401e809315a2))))))) (q (q (q (q (q (q (w 0x1d0c08086550cc6 0x1d2c18980190036 0x18d200dc0110e76 0xf643f881dd0d16) (w 0xc4c3a5873d014a 0x1cec00083e702b6 0x8a201ec0110036 0x29403f872300fa)) (q (w 0xc4c3a5873d0e8e 0xf4318864902b6 0x4400d873b0032 0x6402c82bc8037) (w 0x1bc424b856e8033 0xb7401c89c50be6 0x198c36f86ef10ee 0xf9c39e874b0caa))) (q (q (w 0x75436c40398032 0x234249887705ba 0x1d2c5ce874307ba 0x6c00c83e70e7a) (w 0x189200dc0390e92 0x110c24682dd03aa 0x6c1ec87f10302 0x1cf43a580390e92)) (q (w 0x6600c83e702b6 0x32400dc2a31a75 0xf60f886188073 0x79a02cca250335) (w 0x156234892d00aa 0xf414980390031 0xe5a00cc0190526 0x1c7a01cc2190e22)))) (q (q (q (w 0x1e74344405d8546 0x2362ed874a810b 0x26e12a81e70455 0x2a409081ed0409) (w 0xc1e182590616 0x4439d829b000a 0x1d4412481e902b6 0x1d0c69d86e9173a)) (q (w 0x6414980110e76 0x26c04640a58e96 0x294149874507ce 0x294362852a814b) (w 0x145c00c873f0caa 0x4c200cc74b0e8a 0x173c11789570aaa 0x1f8c008873b0342))) (q (q (w 0x198c008873b00ca 0xadc00c873d0caa 0x663a486550cc6 0x1a9a052c2a908e9) (w 0x1cec00c80a98546 0x1cea056c0110526 0x2c600882930036 0x56c05680a50032)) (q (w 0x44149873b0032 0x660ba82fa8023 0x1d2a052c0e902c2 0x2fe1f380ad819e) (w 0xa4c00880a50e86 0x1a9c1f58634814b 0xa4c1f380a51a76 0x2c4052c0110e7a))))) (q (q (q (q (w 0x56c05280110436 0x29615780118526 0x1b7c3c3804f159d 0x17bc229404f8caa) (w 0x90c38c86f91a1e 0x2c632a86c50d3a 0x42064c26b0021 0xb9c00840cf84da)) (q (w 0x3862f3801081af 0x42073c6530021 0xb0c00840f9858e 0x41e09c801081ff) (w 0x42088c2c90021 0xb34008411b826e 0x4861688010823b 0x4209bc2cf0021))) (q (q (w 0xb2c008413985a6 0x5d6052826882bf 0x420bbc2c10021 0x78400840338066) (w 0x606137801082fb 0x420c5c2bf0021 0xc64008419385d2 0x72e0fc8010835f)) (q (w 0x420e6ca9d0021 0x29457d41d18692 0x75610a801083a7 0x420ebc3550021) (w 0x2bf400841d9965a 0x7861b3801083bb 0x420f6cbeb0021 0x219c008405380a6)))) (q (q (q (w 0x7de590801083e3 0x420fccb110021 0x2fbc008420397c6 0x8565f08010840b) (w 0x30f2112cbe70021 0xdec0084227814a 0x8ae54380108453 0x4209ac0a50269)) (q (w 0x328c008423b9806 0x90e1238010847f 0x42122c37f0021 0x27e400842478eba) (w 0x9561d58010849f 0x4212cc3ad0021 0x1054008425b875e 0x48e091801084cb))) (q (q (w 0x42033c0670021 0x154c00842699436 0x9b6140801084d7 0x42137c9bd0021) (w 0xef40084281958a 0x7600e80108513 0x4206cc0d90021 0xd3400842938e26)) (q (w 0xaa61e380108537 0x4200fc01f0021 0xf3400840418082 0xabe1e880108557) (w 0x73a158ca710021 0xce400841cf814a 0xaf61e98010856f 0x42078c0f10021)))))) (q (q (q (q (q (w 0xf8400842bf87ae 0xb0e1f180108583 0x42163ccfd0021 0x17c00842c989a6) (w 0x17e052818e8023 0x8a052c31d030d 0x18fa011c01f0132 0x204c6c340918122)) (q (w 0x2b0c3a3418f8e82 0xb3616a82f28597 0x6a2139c02b04e5 0x32cc01581fd11b6) (w 0x1cfa015c00503d6 0x1d520d4c7470652 0x63a0ddc1bb050e 0x224c0f0418f87ee))) (q (q (w 0x1a4c0c741eb81c2 0x13c40f5418f8fa6 0xb3e0f2823c83fb 0xb460f581d103c1) (w 0xecc2a381e50049 0x1d1c3648155106a 0x195434e87451afa 0x13c415485f90d7e)) (q (w 0x963a182c102b2 0x1bdc036c66d00d9 0x157443b85650be2 0x124c07380e109e2) (w 0x9ac152871e85a7 0xff447482d5089e 0x1d041a8849307ee 0x4c436585c90ac6)))) (q (q (q (w 0x1d0c07380e105a6 0x9ac0cb8b9c84d7 0xb420cbc0e7004a 0x65c135c0e109e2) (w 0x3c41d4885a832f 0x11543b9867885a3 0x17c42b4818d066a 0x124c43b883519f2)) (q (w 0x1ed43a2874b0e8e 0x17e434e86df0dde 0xb4e39d81970caa 0xb4c3a280430e8d) (w 0x4da012c025032e 0x943a1404384be 0x8c03540258582 0x784001806a832f))) (q (q (w 0x942788743032e 0x940cb874280d7 0x1cfc184874a832f 0x5641f387470e8a) (w 0x5662fc87b50e92 0xda40158b770405 0xe02080030ba2 0x4040018b8f0171)) (q (w 0x1ac01281590e96 0x4fa001c743032e 0x8ac658404181c2 0x1d2415080b103ca) (w 0x9f40af406b8082 0x80c0be82830163 0x7941158187020a 0x8aa0acc0750542))))) (q (q (q (q (w 0x314266419783ca 0x1d1441a81550926 0x17e4035869d0d7e 0x1ae02087490caa) (w 0x31600081591739 0xa74085804d030d 0xa84034404d8542 0xcc6584069812e)) (q (w 0x1043a3410b8542 0x5c20aac0250006 0x2202cc0590cfa 0xd4034c2bd00d2) (w 0x16201ac075079e 0x134034405989da 0x1d401a89590886 0x193c0ba403580d6))) (q (q (w 0x1f545328c8f1a52 0x2406084930e82 0xecc1b68059012e 0x10414284ed01c6) (w 0x18c4336806b00ea 0x1b5c2fc86bf0f6a 0x5543a280350dfe 0x940018041018a)) (q (w 0xfd40e740358e86 0x23bc0f980cb0092 0x29744e5854714f2 0x1cfc41a8bf70926) (w 0x195434e87450e8e 0x17e435f87d30d32 0xd401280030082 0x292001c2c10e86)))) (q (q (q (w 0x321a012c2b100a6 0xaa41ac80358752 0x384073826b0562 0x10643a3404189e2) (w 0x71c026c7490e8a 0x1a6001804100a7 0x1ae3a0846112b5 0x15fc40d842f03bd)) (q (w 0x75c2cf8adb036e 0x93404c8223043e 0x10403483d90206 0x6a2034c0330006) (w 0x1a4062c5f90d7e 0x1a60018041038e 0x255a065c27306f9 0x1f1c0dd8189135e))) (q (q (w 0xbcc16a815f04be 0xb54167404f809e 0x13a012c121004a 0x198c32b87b50dae) (w 0x195431885f90dfe 0x1a43a580030082 0x38e18b82d0809f 0xc0208069009e)) (q (w 0x1cfc3648d1e809f 0x39c02940698e8e 0x264191817080a7 0x87c358870082ab) (w 0x10bc08183151146 0x4c41ec85d3049a 0x444073800300a6 0x71c07380c5009e))))))))) (q (q (q (q (q (q (q (q (w 0x75e27882a88377 0x5241d28bd90879 0x250430b83331746 0xf2c2e98b6302aa) (w 0x19c0eb813107b2 0xc070856315ca 0xcca0a4c29b09e2 0x5a065c29b0196)) (q (w 0x20c19a8077092e 0x1d2441a8517134a 0x1ed43a2874710ee 0x19542fc86df0dde) (w 0x524071874b071a 0x67200bc1bb009e 0xecc5af408385f2 0x73c022808b08ce))) (q (q (w 0xfd41fc856503e6 0x122c2a3848d06ea 0x2fdc0d48a79106a 0xc4c3a287470e7e) (w 0x1f4c2fc86990d7e 0x4a4001801704d6 0xd841764017809e 0x9ac0a48040809f)) (q (w 0x8a2020c0e70006 0xfdc16540e38326 0x1bfc36b874510ee 0x5e00b804107ce) (w 0xc340a384d90481 0x106000815b016e 0x56c09581510d4d 0x4ae0948d22816f)))) (q (q (q (w 0x22e3a2808b0e7d 0x1a520a4caa70479 0x20d408f805f06b6 0x1d1c0268749047a) (w 0x14c06581e50e8a 0x18c433688090d7a 0x9ec159404d83ae 0x24aa02fc5c903b6)) (q (w 0x76c159805f081e 0xa7a02fc5c908d2 0x24b417e89e70682 0x11a42e4805f1a66) (w 0xc026805f8116 0x152026c1d7002e 0x15600183d90b92 0xd62065c04d002e))) (q (q (w 0x38407380350562 0x260c5788902806b 0x137c2ef8a2482a3 0xf640a882b51146) (w 0x6f4059836a82a3 0xf644f588a316ea 0x11f412e40b382a2 0x208c05981558886)) (q (w 0xc00b829b02a2 0x32e0658741009a 0x228c25189950449 0x4c423c803503f6) (w 0x384073856315ca 0x5c1ec803b0196 0x13407884f10006 0x2ac0be802a806b))))) (q (q (q (q (w 0x179447385990752 0x25240d583eb081e 0x17244f5881b1a66 0xd4135808b08d2) (w 0xae00b8003009a 0xd60018017025a 0x1d1c43d82ef19e5 0x12340b383b30e92)) (q (w 0x9ac05b815b02f2 0x554001802b006a 0x41f38003002e 0x15dc44640178056) (w 0x2cec1ab87348057 0x1a64015803595ee 0x7e40c3402b8fa6 0x47410382a90702))) (q (q (w 0x13c403383b1058e 0x5c001802101c2 0x251c163403b81ce 0x84070801104b6) (w 0x7f2010c0170006 0x6ba010c0210076 0x57a01dc2c7135e 0x14c01d804d8fae)) (q (w 0x5c01186310cda 0x19e08580168077 0x59414a83a10371 0x2e2c49685c10af6) (w 0x287c495839b1416 0x2ae2e58469024e 0x84001814f0075 0xe8c11181028077)))) (q (q (q (w 0x8c0be82c70006 0x87c2d040cb802e 0x5f4065810515b6 0xf6412680170046) (w 0x10c414c40238006 0x240c08188a30442 0x150c10181390bf6 0x8c1c082c50b42)) (q (w 0xc1ec8017049a 0x7d42f18a248197 0xc09f83d90166 0x8740d240b3802e) (w 0x32c02a80b3012e 0x5c001803b07b2 0x84062803b8042 0xa5c12940cb838e))) (q (q (w 0x21cc1178957033e 0x42e8804d0302 0x92c1f7820281e3 0x255c0cf82c68207) (w 0x22a081c1030512 0x8401d80cb01e2 0x8bc5be403b802e 0x312065c2d50df2)) (q (w 0x14c0e380210046 0x48c5fd81d48047 0xd8a029c11d0bf6 0x316011803b062e) (w 0x31406980db0425 0x21dc60640c58076 0x32e1c080ca81e3 0x1d0418180790189)))))) (q (q (q (q (q (w 0x1d1c41a80770f6e 0x6240cf87450e96 0x32c08e80530bf6 0x8c18980b70076) (w 0x1de00180170042 0x3240c0835906c5 0x5c011831300ee 0x56431f40238076)) (q (w 0x8401180030156 0x17c0114077802e 0x17e03b80210006 0x17c000812d0115) (w 0x17e01180210006 0xf6402a81b50165 0x8c01d80210006 0xa5446e405580be))) (q (q (w 0x4f44a4832d01b6 0x14c0cf808b0b96 0x15409f80ff01f2 0xec011805f00ce) (w 0xe00b80030042 0x5e279897b01d5 0x8600182c104b6 0x118403586ab0515)) (q (w 0x17ec039873b028e 0x19b432b87d7026e 0x25ec3e986310d26 0x8412d84f30006) (w 0xee020831e8047 0x8612d80210046 0x143c1a387050a79 0x68c192809902e2)))) (q (q (q (w 0x1060e380688047 0xb0a010c25b0042 0xb541e2888d047e 0x4e40af85fb0592) (w 0x2cda010c0030042 0x264104818316f6 0xaf413881a3064a 0x5a029c0e70006)) (q (w 0x51c68e401781ce 0x13cc4bd80730e76 0x5c07386310cda 0x1a4001802104be) (w 0xcf200bc1c701ce 0x66401d8b9d0382 0xc02980cf030e 0x10201dc0e70066))) (q (q (w 0x5c01d805381ce 0x126c55e40178042 0x327a01dc72d10ee 0x241c3a082f310b2) (w 0x342c12c82d504be 0x38413780d50562 0x17e283813080ab 0x61c0ff806792ae)) (q (w 0xaa407082b104b2 0xd4a035c003002e 0x15404e806b0496 0x440e8826f000a) (w 0x5c010800301c2 0x2418b81ae800b 0x61c0cb863e8023 0x17ec1e28011019e))))) (q (q (q (q (w 0x8400183bb004a 0x4600284f3002e 0x1cea012c2cd0241 0x17ec5df8189050e) (w 0x8412f8003004a 0x195c336801709e6 0x35a2002c0050c62 0xd4c13888890496)) (q (w 0x4400281830332 0x1600b80210006 0x84002825707cd 0x45411182ea800b) (w 0xbaa008c0e70642 0x5e0738cb30a0a 0x167c00b8223176d 0x8601980e710b6))) (q (q (w 0x195418b86df025d 0x142d980e70066 0x2dc16040258e96 0x96002802500ab) (w 0x1ae43b89c30e59 0xee40af82d5047e 0x1ce0128003000a 0x195c1178ae3050d)) (q (w 0x97c39d863110e6 0x1402a802500e6 0x9624d8af6800b 0xaf408d80558e5a) (w 0xc4bd87410046 0x1409480e709e6 0x44409980028047 0x1a6444c8073800a)))) (q (q (q (w 0x1409480230fa6 0x4ac1f3402381ce 0x352c5d0874280ef 0xd9203cc74b0b66) (w 0x1e401d873b01d2 0x8c03987410e96 0xdc1ce82bc80e7 0x2dc3748b9d0236)) (q (w 0x14001802300e6 0xefc28481948047 0x9540e680d9044a 0x7fc027407381c2) (w 0x141c444895703ca 0x1cc09880e10ab2 0x1400183bb0476 0x7b2027c0e10046))) (q (q (w 0x1e606c805f80be 0x8ec035c2d500d5 0xc11d8079000a 0x13c0f580e10046) (w 0xaac31f404f800a 0x22027c003009e 0x1e608d81070776 0xc4bd874100aa)) (q (w 0x13cc01180050252 0x8ec3964099809e 0x348c3a081170716 0x1f4c34c87470e7e) (w 0xc02784f30132 0xa027c0050252 0x1ac039407980f2 0x1ae011800500f2))))))) (q (q (q (q (q (q (w 0x1ac0f580e100cd 0x19e00180050046 0x19c01b8bdf00bd 0x1403581eb01c2) (w 0x1b6a02fc04f0006 0x47412f8b6500da 0x1bc0c3874101ae 0x68c5eb8889015e)) (q (w 0x1ac0f584eb00be 0x13c1dc800501c2 0xea027c0030046 0x8c00183bb0476) (w 0x127c0ce403b800a 0xd8c06d80d30b9a 0xac3a0405f8006 0xd8c3a5811b00be))) (q (q (w 0x13c01180050252 0x152015c3170076 0xeec1f381290476 0x1401580230006) (w 0xd84071824e8077 0x41c0f58363057e 0xb0c07080030236 0xec0158023000a)) (q (w 0x1f4c34c8076809f 0x14027802b0076 0x13e05b8b9c8077 0x1ba401b811b06c5) (w 0xac01d80b7009e 0x23a002c023000a 0xc00280650592 0x256c56787748047)))) (q (q (q (w 0x198c333868d0f3e 0x13c010822f05ee 0x2c3c13482df036e 0x9f400483a301e6) (w 0x145414983030052 0x14342fa81870406 0xcc0be84f3121a 0x173c01181a101ce)) (q (w 0x1e8a010c003000a 0x143443b85990b2a 0xdc2a1804f0452 0x68401089570e96) (w 0xc00285cf0046 0x2840188416800b 0x33c00b8c3704fe 0x440198389030e))) (q (q (w 0x13cc00180050b8e 0x35dc563401181ce 0x88c0f288190a2a 0xc07384f30022) (w 0xaf40738041000a 0xf940a0836a8023 0x28403d80df0336 0x33c0728c3706c2)) (q (w 0x5f40988d3502ee 0xcc1c48187057a 0x39c27985c7045e 0x4410f8005028a) (w 0x1a2008c0530006 0xc00285c707aa 0x5e07384f3038e 0xaf4008801d056d))))) (q (q (q (q (w 0x13cc1c48187002e 0xcc001800501ce 0x5e01287408023 0xc00881110389) (w 0x14dc0874011800a 0x25c004401d8b26 0xf140ee81870636 0x9bc16480050b8e)) (q (w 0x57a010c0030022 0xf1411f802384ee 0x34d413782c90b8e 0x8400481af045e) (w 0x860088003000a 0x57c0ec8d0b120d 0xc8403881870326 0x1d1c02d8708804b))) (q (q (w 0x65c3a48d770e86 0x62405a402984da 0x11840ab820112ae 0xa40a3873b14d2) (w 0x8fc0af825f01a2 0x13cc1e289e1030e 0x142e3802504da 0x9601080110006)) (q (w 0xa6001826d0009 0xf140c381970291 0x171c012802909e6 0x960088003000a) (w 0x8401280cf0161 0x961fd80218022 0x57c0ec8d0b0af5 0x4400280250fae)))) (q (q (q (w 0xae008804c804b 0x1a4691804903a5 0x9c414680c101fa 0x61c0f7802b04be) (w 0x195c3a08b0f0312 0x1f4c31880250d32 0xa427983c50e76 0x4400180050b8e)) (q (w 0x35c01140218042 0x8413e8022804b 0x8e11d80218022 0x1cb200eca390039) (w 0x13cc011801d002e 0x8409480030052 0x1cb424d8a78802f 0x8ec3e98699003b))) (q (q (w 0x8400b81290052 0x2b341648130802f 0x862e381a31112 0x8e0cb81e50149) (w 0x14011812d1739 0x8fc677815e8047 0x18c432b81890e76 0xf140118b0f0586)) (q (w 0x42e3826d09e6 0x140088021002e 0xd439f402b8006 0x8c3e986990476) (w 0xf9c01581290052 0x140088021002e 0x9416140238006 0x4401080170046)))))) (q (q (q (q (q (w 0x1d7a012c0050006 0x8c012823b054a 0x140088021002e 0x34c1b140118006) (w 0x1e244cb812503b2 0x2fc42a18bff068a 0x6fc1328187139a 0x9b42e3813109e6)) (q (w 0x1a3c3a040178006 0x8621a806307b2 0x2e7439983870d09 0x4a411d80210026) (w 0xdc221827702be 0x61413e885b03c6 0x6fc18181a3002e 0x4c42798a4903ee))) (q (q (w 0x171c008852704da 0x9e2008c003000a 0x38412d8259040a 0xcac041817a8027) (w 0x62c1df820101de 0xabc14c82930206 0x26e42fa834f0546 0x13cc1bc81310bc6)) (q (w 0x42c15089570026 0x142e381a1053a 0x57a00bc0110006 0xa8400b8291047e) (w 0x5e00880050216 0xbdc33488471a7d 0xde428a80170ebe 0xa8c150801309e6)))) (q (q (q (w 0x140858957045e 0x4e00880030342 0x1a9a00bc0910011 0x46c00b8d3b02e6) (w 0x6e400980570546 0x440d08005053a 0xabc09d40178006 0x4c02b801717f6)) (q (w 0x684002829d0372 0x61a009c0030022 0x42c4ab80130a86 0x440d082a1053a) (w 0x89a001c003000a 0x334400140058c7a 0x772009c7490023 0x5e55881c70182))) (q (q (w 0xa1a010c1b10e7d 0x14fc006402384c2 0x201c32a86630e92 0x1d1437f87fb0bf2) (w 0x2f0a006c0030e76 0x8641818c1b0766 0x1edc69e82370d2a 0x1d143a388350322)) (q (w 0x1af43628807001a 0xc40486550bf2 0x4c3a4873b07ce 0x176419d8152801b) (w 0x198c36f82f30fb2 0x1fec0218286804b 0x64444686ff05aa 0x1cec07080030e8a))))) (q (q (q (q (w 0x15ac023886e8053 0x19140ae8ce9001e 0x5600a828a8057 0x8c133802b10e2) (w 0x6440c6865f0b56 0x21dc3a58747106a 0x1fec2fc87b50e8a 0xae00186ff0dae)) (q (w 0x35f2014c0290e76 0xd441ca873f190e 0x71c35685630766 0x3844078645045e) (w 0xa040c385330e8a 0xc3c16a80168063 0x198c011823505ea 0x1fec2fc88070caa))) (q (q (w 0x6b465f87090dfe 0xce5ca8d7c802f 0x2d6435680358766 0x204384403795ce) (w 0xc401b8cbf002e 0x61c0c887d30d0e 0x13c400182810e8a 0x9a00bc00d0052)) (q (w 0x203c32281b30392 0x1ed401a8058804f 0x1d143a380030bf2 0xcc2d1403180fa) (w 0xe441c785470aca 0xc4573873f16b2 0x145419b8a1d004e 0x1d1c41a8a570cbe)))) (q (q (q (w 0x1ed435f86d70e8a 0xc00b85f90dfe 0x3401485d50b06 0x174c0e540178e76) (w 0xa9c69d40298002 0xa040c380290436 0x1f62014c15b09e2 0x1bfc3fd828b0842)) (q (w 0x2e72018c1910f6e 0x1f403f817107ba 0xc0c0188023004e 0x12dc3db83370e7e) (w 0x1fec014874714ae 0x6442fc86ff0f6a 0x56c1f3873b0e8a 0x342c18003002e))) (q (q (w 0x5e07081f1001b 0x16ba014c1c70561 0x21c4133828d018e 0x8dc686880f001e) (w 0x20d40c88a570a32 0x9d43a287490e8e 0x1fec2fc87b5100e 0x5c39d86ff0dae)) (q (w 0xd0a007c00d0006 0x15440cd40298052 0x325a019c67f07ba 0x21cc41a82330462) (w 0x3413a802b0baa 0x17e43da800f0b06 0xc3a28191002e 0xa43a2400f8e76)))))))) (q (q (q (q (q (q (w 0x34070873b0006 0x98c12f80b08053 0x1bfc36b808b0af2 0x340c280030052) (w 0xa600783e70002 0x644016803106e5 0x1ed43a28747106a 0xa400b85f9100e)) (q (w 0xf9c00682750006 0x362c1800f0e76 0xc0068d430051 0x5e2d98024801f) (w 0x1d042468d2b1a95 0x158c1a88b3b0912 0x13c44ed800f0252 0xcc384402581c2))) (q (q (w 0x1914117823500fa 0xc01281c70686 0x71c54640258e8a 0x3c07088930c8a) (w 0x1f4c34c802509e2 0x1832014c0030e8a 0x21cc0bf828704ce 0x1cfc01480870112)) (q (w 0x1a643fd8023004a 0x1d140c887d30dfe 0x12014c73b0006 0x30bc11b811f05c6) (w 0x1d143a481910046 0x201c32a86630a7e 0xa437f87fb0bf2 0x21c2002c73b0006)))) (q (q (q (w 0x16cc0c685ab04ce 0x1b5c50e8645004e 0x6443db83370dfe 0x542fc87b514ae) (w 0x6443db86ff0ff6 0x65414788ba802b 0x153410888728047 0x1f4011873f0722)) (q (w 0x20d435f8583002a 0x1d1c3db83030bf2 0x8200ac7450322 0x203c1a883910766) (w 0x1d2411b86951a7a 0x6443db8303002a 0x3c3a28747106a 0x17e435f86550d8a))) (q (q (w 0x1639d8003000a 0x1200ac233002d 0x54439401784da 0x5c00ac74b0caa) (w 0x13d400180130b06 0xe1400a4017800a 0x1427a80130b06 0x1600b800309e6)) (q (w 0x2f2c2ec40158486 0x1b7c3e987f70962 0x18c43368a650caa 0x2b9c04240178b66) (w 0x4941d9822f04a2 0xa740c38295139a 0x292428682b90606 0x23c29382a10592))))) (q (q (q (q (w 0x4c2e780030e7e 0x5c4394021800a 0x5a407a850a802f 0x2d7c60f83b30606) (w 0x2e5405d81688047 0x1d1c0f38bf70046 0x1d0c0e589d109e6 0x21dc32a86df002e)) (q (w 0x13d42e780210e96 0x1cfc00280130b06 0x120c1cc40178006 0x352a010c7470e7e) (w 0x8400e839902e6 0x1f4c34c874710d2 0x20d443982350e12 0x72c39f80170e8a))) (q (q (w 0x7600280030b96 0x83c0ae85ed1119 0x16ec31686b718e6 0x8c437f86af0baa) (w 0x6a2010c8730466 0x21cc010801d0422 0x1d1c41a88090d7a 0x4c2c185cb0396)) (q (w 0x5c3a28003000a 0x1d042a4871e803b 0x1d0c10a801907d6 0x8cc3848611012a) (w 0x29944398231046a 0x18c432a87f70cda 0x1cfc00280130fa6 0x6600e874b0006)))) (q (q (q (w 0x3340ba864d00c1 0x16cc53280f110d2 0x6431888350cda 0x5c3a2801d0e96) (w 0x5e00282850006 0x44a00cc5d10395 0x8d43c9401d821a 0x85c07487090e5a)) (q (w 0x1d0c1ec85490e3e 0x643a0801f0202 0x443a4813f0e96 0xc07080150caa) (w 0x72008c005002e 0x10d4508874b0a2a 0x4c00884f3002e 0x16c46a58540802b))) (q (q (w 0x2554221893f1146 0x29241fb82bb0606 0x4c279808f13c2 0x1f4c34988090e82) (w 0x5c0088747002a 0x15241ff4019800a 0x1d0c24d83d90e5a 0x21dc1fb80a30a82)) (q (w 0x195440480190e96 0x13d400980150e82 0x443a38017071a 0xf7450c8cec802b) (w 0xa74384803f030e 0x8bc11a81190542 0x21cc09e805d0012 0x262e8824500ea)))))) (q (q (q (q (q (w 0x215443980dd0e11 0x243a580f70e86 0x21da004c7470e8a 0x1d041fb85a90042) (w 0x1b5c00985830012 0x543a288350dfe 0x1400b80110e8e 0x5cc05440058006)) (q (w 0x1e04980068013 0x461ee89cd186d 0xe4c198826700a1 0xcac2d485af0846) (w 0xc9c28884eb0606 0x1a4c34383f7034e 0x4e37f86d70fa6 0x99c09a8d4b15ed))) (q (q (w 0x463284eb0b5e 0xf9c37f86d707ee 0x4a00ac5c7000a 0x22469d8001054e) (w 0x18c432485c70072 0x313c28a87d30d0e 0x1cfc3a8823707ce 0x1d0c00187490e76)) (q (w 0x83461b4013800a 0x54009802f017a 0x58c69d8b9d02b6 0x224043807d0e76) (w 0x18c432485c70072 0x313c28a87d30d0e 0x8dc3a18751000a 0x4e001873f0e92)))) (q (q (q (w 0x3ec248852d014d 0x42422689fb10ea 0x1b7c009874b0386 0xfdc3e986550d0e) (w 0x141f380010e76 0x1d4439f80030e92 0x30c59d40138e86 0x255401c852d0722)) (q (w 0x1a6432485150922 0x4244fd86870d26 0x1f4c318820b189e 0x173c00d874b089a) (w 0x8dc00283e70026 0x1d4439f80030e92 0x3b405c40138e86 0x561f380010252))) (q (q (w 0xd7200bc2a3001d 0x163c25784c90ada 0x131c50a816e8033 0xd4402580190766) (w 0x14fc6a588f1090e 0x1a6434982370e86 0x195436287d30fee 0xf9c1fb838d0006)) (q (w 0xd6c2424019800a 0x3f42618853026a 0xc0c213895501f6 0x13cc3a380070696) (w 0x58c5ce873b0032 0x1f4c34c86930e86 0xf9c1fb85c70006 0x1e002801b000a))))) (w 0x1c3a180bf0009 0x3c7490026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(1,46),(2,32),(3,16108019936),(4,1121520014555586593),(6,132506587676826),(7,15436529818),(8,9187564043225038790801),(10,1035941174395543585),(11,136904633958553),(13,136904231542817),(18,104580975785781321778249783),(30,136904298848289),(44,886437914542977147263096021095),(70,1116976278055739479),(77,15100747921),(79,16644243543),(86,16643792983),(116,132506251927705),(132,66528037380129),(141,10537361555),(165,55501394720856859166868403804927549454),(166,206724830986470),(176,10470162465),(185,136904298438801),(199,9150621006135802208343),(226,16779256039),(244,1117024664418910255),(278,1121520016233332893),(284,508963937799495697),(291,85221144535073),(292,9150666050926625734753),(342,1008920128266493985),(348,9187564043226314358990),(356,2056419),(387,1121528813467205789),(392,8855364976075572961327),(417,463901001410535466),(475,1837530776011939919),(499,704545),(776,224853617901608),(783,2877773149089082458118),(789,3350817),(792,432),(804,3547439),(810,413),(822,3547457),(826,218258695880776),(828,224306009833544),(835,3514703),(841,3514711),(844,3514715),(855,3449191),(884,15033663521),(895,420),(936,131955220553809),(939,175929444237359),(943,10470228001),(1001,428),(1004,991320),(1031,463901001410535438),(1083,2031733),(1292,113809252556943),(1311,188022394642454),(1329,4464621032526035189812),(1395,113259361722383),(1397,13577884581332616077360),(1486,15033565217),(1544,190221686333466),(1571,113652604392411076950990896),(1650,111225640025564664534827056),(1688,8121057372),(1693,15033630753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x1d4400a801703d1 0xc0028d3b0e86 0x3ec51f4013800e 0x2c608861f0986) (w 0xd0c0948247008a 0x5ac39d800f101e 0x1a6434982370e86 0xf9c00187490fa6)) (q (w 0xe340038745000a 0x6c124400b8026 0x1c009800b055a 0x712003c743000a) (w 0x405682b90592 0x44056400b87ce 0x1c5ce8d3b0016 0x2e3a1800507ce))) (q (q (w 0x5400782a3031d 0x2c69d87430002 0x162000c00507ce 0x9408d87471432) (w 0x1ba4151873b001a 0x1abc3e986991a76 0xf7400587450dfe 0x145ce80070002)) (q (w 0x141f38743015a 0x1d7c04d81608003 0x2bac1d9814a800f 0x1c0b9822d15ce) (w 0x8dc000815b0b8e 0x18c432487d30d0e 0xc3a486550d8a 0xbc2005c73f000a)))) (q (q (q (w 0x19b411b872d05ca 0x3392006c0030c62 0x111c2908611076e 0x1f641708c4705c6) (w 0x18c433682370eae 0x1d2c32a86df0d8a 0x3e00283e70006 0x19d41db856d0b1d)) (q (w 0x1f62008c62b0c4e 0x19543628011088e 0x1cfc005800e8023 0xdc4698400b8e92) (w 0x298c308867919ca 0xb8c22884470a42 0x1d5c3ec85d905c2 0xf443b874b046e))) (q (q (w 0x18c433680010016 0x1d2432a86df0d8a 0x2e00283e70006 0x5cc00483110e75) (w 0x5b2004c003000e 0x8e400681430022 0x23428b81090232 0x130439f80090e96)) (q (w 0xc3a482370002 0x2c3a2800507ce 0xc01e814c8007 0x1432a86df0016) (w 0x3a404f40038002 0x40018007060e 0x283e702b6 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have good : Claims4 f s2501440 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1114 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z306,(R u92 (R u82 Z1329 82) 92),Z2273,Z3661⟩,⟨Z541,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2623,Z3884⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R (R Z2805 u114 114) u126 126),Z4154⟩⟩,⟨⟨(R u65 Z125 65),Z1161,Z2179,Z3385⟩,⟨(R Z351 u79 79),(R u92 Z1429 92),(R u62 Z2345 62),Z3760⟩,⟨Z606,Z1789,Z2665,Z3924⟩,⟨Z961,Z1991,(R (R Z2910 u119 119) u128 128),Z961⟩⟩,⟨⟨Z194,(R u32 Z1200 32),Z2222,Z3524⟩,⟨Z406,Z1482,Z2435,Z3816⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1828 98),Z2706,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2021,Z3007,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R u57 Z1239 57),Z2250,Z3613⟩,⟨Z486,(R u62 (R u32 Z1513 32) 62),(R Z2482 u128 128),Z3859⟩,⟨(R u32 Z791 32),Z1882,(R Z2750 u119 119),Z4061⟩,⟨Z1063,Z2052,(R u92 Z3112 92),Z1063⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1121 82),(R u34 Z2134 34),Z3321⟩,⟨Z319,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R u45 Z2300 45) u61 61),Z3688⟩,⟨Z548,Z1763,Z2636,(R (R Z3897 u15 15) u79 79)⟩,⟨Z917,(R u98 Z1950 98),Z2878,Z4163⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),Z2198,Z3473⟩,⟨Z384,(R (R u92 Z1441 92) u96 96),(R (R Z2380 u109 109) u126 126),Z3773⟩,⟨Z618,(R Z1793 u97 97),Z2679,Z3936⟩,⟨(R Z966 u81 81),(R Z2005 u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1212,Z2227,Z3543⟩,⟨(R u1 Z423 1),Z1493,(R Z2456 u64 64),Z3828⟩,⟨Z701,(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1027,Z2031,(R u127 Z3050 127),Z1027⟩⟩,⟨⟨Z277,(R Z1256 u17 17),Z2255,Z3617⟩,⟨Z497,Z1534,(R Z2487 u128 128),Z3864⟩,⟨(R u32 Z796 32),(R Z1901 u97 97),(R u62 Z2761 62),Z4109⟩,⟨(R Z1070 u81 81),Z2056,(R (R (R Z3175 u109 109) u121 121) u126 126),(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1132,(R u98 Z2152 98),Z3328⟩,⟨Z332,(R u92 Z1370 92),(R u45 Z2331 45),Z3719⟩,⟨(R Z560 u79 79),(R Z1769 u33 33),(R Z2645 u119 119),Z3906⟩,⟨Z935,Z1971,(R (R Z2884 u55 55) u64 64),Z935⟩⟩,⟨⟨Z174,(R u32 Z1184 32),Z2205,Z3491⟩,⟨Z398,Z1464,(R u63 Z2390 63),Z3789⟩,⟨(R u45 Z637 45),Z1799,Z2690,Z3949⟩,⟨(R u18 Z974 18),(R Z2010 u119 119),Z2965,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1224,Z2231,Z3572⟩,⟨(R u65 Z440 65),(R Z1497 u95 95),Z2462,Z3832⟩,⟨Z719,Z1852,Z2736,Z4038⟩,⟨(R Z1046 u17 17),Z2041,(R u127 Z3063 127),(R Z1046 u17 17)⟩⟩,⟨⟨Z287,(R (R Z1285 u81 81) u121 121),Z2259,Z3632⟩,⟨(R Z510 u66 66),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3874⟩,⟨Z816,(R u34 Z1916 34),(R Z2776 u50 50),Z4119⟩,⟨(R u18 Z1081 18),Z2060,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3337⟩,⟨Z345,(R Z1393 u95 95),(R u62 (R u45 Z2337 45) 62),Z3739⟩,⟨Z565,Z1779,Z2654,Z3913⟩,⟨Z950,(R Z1984 u55 55),Z2904,Z950⟩⟩,⟨⟨Z186,Z1192,Z2218,Z3500⟩,⟨Z402,(R (R Z1473 u31 31) u61 61),(R u127 Z2414 127),Z3800⟩,⟨Z652,(R u34 Z1811 34),(R Z2696 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u82 Z999 82),Z2016,(R u62 (R u57 Z2971 57) 62),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1232 u96 96),Z2240,Z3589⟩,⟨(R u65 Z449 65),(R u32 Z1502 32),Z2472,Z3839⟩,⟨Z723,(R u45 Z1867 45),Z2746,Z4054⟩,⟨Z1053,Z2045,(R (R (R Z3093 u28 28) u59 59) u64 64),Z1053⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),Z2266,Z3641⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1936 98),Z2795,Z4136⟩,⟨(R u82 Z1107 82),(R u57 (R u45 Z2083 45) 57),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2117,Z3317⟩,⟨Z307,(R u82 Z1331 82),(R u45 Z2283 45),Z3682⟩,⟨Z542,Z1746,Z2624,Z3885⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z2859,Z4156⟩⟩,⟨⟨(R u65 Z126 65),Z1167,(R Z2191 u59 59),Z3427⟩,⟨(R Z352 u79 79),(R u92 Z1430 92),Z2368,Z3762⟩,⟨(R u92 Z608 92),Z1790,(R Z2670 u50 50),Z3929⟩,⟨Z962,Z1993,(R Z2911 u128 128),Z962⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1202 32),Z2223,Z3539⟩,⟨(R u1 Z417 1),Z1483,Z2448,Z3823⟩,⟨Z671,(R u98 Z1829 98),Z2710,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2025,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z244,(R u57 Z1242 57),Z2252,Z3614⟩,⟨Z489,(R u62 (R u32 Z1515 32) 62),(R Z2484 u128 128),Z3860⟩,⟨(R u32 Z793 32),Z1888,(R Z2752 u119 119),Z4063⟩,⟨Z1064,Z2053,(R u92 Z3117 92),Z1064⟩⟩⟩,⟨⟨⟨Z88,Z1126,(R u98 Z2145 98),Z3323⟩,⟨(R Z322 u15 15),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R u45 Z2302 45) u61 61),Z3691⟩,⟨Z554,Z1764,(R Z2641 u119 119),Z3900⟩,⟨Z922,Z1955,(R (R Z2880 u55 55) u64 64),Z922⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),Z2200,Z3475⟩,⟨Z386,(R (R u92 Z1442 92) u96 96),Z2382,Z3774⟩,⟨Z624,(R Z1794 u97 97),Z2680,Z3938⟩,⟨(R Z967 u81 81),(R Z2007 u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),Z1214,Z2228,Z3546⟩,⟨(R u1 Z424 1),(R Z1494 u95 95),(R Z2458 u64 64),Z3829⟩,⟨Z713,(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1038,Z2033,(R u127 Z3051 127),Z1038⟩⟩,⟨⟨Z281,Z1262,Z2256,Z3618⟩,⟨Z498,(R (R Z1548 u96 96) u126 126),Z2488,Z3866⟩,⟨(R u32 Z797 32),(R (R Z1903 u97 97) u109 109),(R u62 Z2762 62),Z4112⟩,⟨(R Z1072 u81 81),Z2057,(R u62 Z3194 62),(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1135,(R u98 Z2154 98),Z3331⟩,⟨Z333,(R u92 Z1371 92),(R u62 (R u45 Z2332 45) 62),Z3722⟩,⟨(R Z561 u79 79),(R Z1770 u33 33),(R Z2646 u119 119),Z3907⟩,⟨(R Z940 u17 17),(R Z1979 u55 55),Z2897,(R Z940 u17 17)⟩⟩,⟨⟨Z176,(R u32 Z1187 32),Z2211,Z3495⟩,⟨Z399,(R (R Z1469 u31 31) u61 61),(R u63 (R u45 Z2394 45) 63),Z3792⟩,⟨(R u45 Z638 45),(R u34 Z1800 34),Z2691,Z3952⟩,⟨(R u18 Z983 18),Z2011,(R u62 (R u57 Z2966 57) 62),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2233,Z3575⟩,⟨(R u65 Z443 65),(R Z1499 u95 95),Z2463,Z3833⟩,⟨Z720,(R u45 Z1854 45),Z2743,Z4041⟩,⟨(R Z1048 u17 17),Z2042,(R Z3068 u121 121),(R Z1048 u17 17)⟩⟩,⟨⟨Z288,(R (R Z1286 u81 81) u121 121),Z2261,Z3633⟩,⟨Z512,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3875⟩,⟨Z818,(R u34 Z1917 34),Z2782,Z4120⟩,⟨(R u18 Z1083 18),Z2064,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),Z2166,Z3339⟩,⟨(R Z347 u79 79),(R u92 Z1423 92),(R u62 (R u45 Z2339 45) 62),Z3756⟩,⟨Z572,Z1780,Z2655,Z3914⟩,⟨Z951,Z1985,(R (R Z2906 u119 119) u128 128),Z951⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1196 32),Z2219,Z3505⟩,⟨Z403,Z1478,(R u127 Z2416 127),Z3801⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1813 34),(R Z2697 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),Z2017,(R u62 (R u57 Z2972 57) 62),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1233 u96 96),Z2241,Z3591⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),Z2474,Z3841⟩,⟨Z777,(R u45 Z1872 45),(R Z2747 u119 119),Z4056⟩,⟨Z1057,Z2046,(R (R (R Z3094 u28 28) u59 59) u64 64),Z1057⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),Z2267,Z3642⟩,⟨Z528,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1937 98),(R (R Z2800 u114 114) u126 126),Z4137⟩,⟨(R u82 Z1108 82),Z2094,(R u127 Z3253 127),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R u34 Z2128 34),Z3318⟩,⟨Z310,Z1341,(R (R u45 Z2297 45) u61 61),Z3684⟩,⟨Z546,Z1751,Z2630,Z3886⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2872,Z4158⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),(R Z2193 u59 59),Z3445⟩,⟨Z353,(R u92 Z1436 92),Z2370,Z3763⟩,⟨(R u92 Z611 92),Z1791,(R Z2673 u50 50),Z3931⟩,⟨Z963,Z1997,(R u57 Z2920 57),Z963⟩⟩,⟨⟨(R u1 Z206 1),Z1205,Z2224,Z3540⟩,⟨(R u1 Z420 1),Z1490,Z2450,Z3826⟩,⟨Z674,(R u98 Z1836 98),Z2719,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1012 82),Z2026,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u82 Z1012 82)⟩⟩,⟨⟨Z275,(R u57 Z1248 57),Z2253,Z3615⟩,⟨Z491,(R u62 (R u32 Z1516 32) 62),(R Z2485 u128 128),Z3861⟩,⟨(R u32 Z794 32),Z1894,Z2753,Z4103⟩,⟨Z1065,Z2054,(R Z3118 u128 128),Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R u98 Z2148 98),Z3325⟩,⟨Z329,(R (R Z1367 u31 31) u59 59),Z2329,Z3716⟩,⟨Z558,Z1765,(R Z2642 u119 119),Z3901⟩,⟨Z926,Z1958,(R (R Z2881 u55 55) u64 64),Z926⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),Z2201,Z3488⟩,⟨Z387,(R (R u92 Z1446 92) u96 96),(R u63 (R u45 Z2385 45) 63),Z3784⟩,⟨Z626,(R Z1795 u97 97),Z2681,(R (R Z3940 u15 15) u79 79)⟩,⟨Z970,(R Z2008 u119 119),(R (R (R u57 Z2935 57) u59 59) u61 61),Z970⟩⟩,⟨⟨(R u1 Z213 1),Z1215,Z2229,Z3553⟩,⟨(R u1 Z426 1),(R Z1495 u95 95),(R Z2459 u64 64),Z3830⟩,⟨Z715,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z4030⟩,⟨Z1039,Z2039,(R u127 Z3061 127),Z1039⟩⟩,⟨⟨Z282,Z1267,Z2257,Z3619⟩,⟨(R Z506 u66 66),(R (R Z1552 u96 96) u126 126),(R u57 Z2499 57),Z3868⟩,⟨(R Z799 u15 15),(R u34 Z1906 34),(R u62 Z2767 62),Z4115⟩,⟨(R Z1074 u81 81),Z2058,(R u62 Z3195 62),(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3333⟩,⟨Z336,(R u92 Z1375 92),(R u45 Z2333 45),Z3733⟩,⟨(R Z563 u79 79),Z1777,Z2647,Z3909⟩,⟨Z948,(R Z1982 u55 55),Z2898,Z948⟩⟩,⟨⟨Z184,(R u32 Z1190 32),Z2212,Z3496⟩,⟨Z400,(R (R Z1470 u31 31) u61 61),(R u63 (R u45 Z2396 45) 63),Z3793⟩,⟨(R Z639 u15 15),(R u34 Z1801 34),Z2692,Z3956⟩,⟨(R u82 Z997 82),Z2013,(R u57 Z2968 57),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),Z2235,Z3577⟩,⟨(R u65 Z446 65),Z1500,Z2466,Z3835⟩,⟨Z721,(R u45 Z1860 45),Z2744,Z4044⟩,⟨Z1051,Z2043,Z3071,Z1051⟩⟩,⟨⟨Z289,Z1288,Z2262,Z3635⟩,⟨Z516,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2594,Z3876⟩,⟨Z821,(R u34 Z1922 34),Z2783,Z4122⟩,⟨(R u18 Z1087 18),(R u57 (R u45 Z2070 45) 57),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,Z2170,Z3341⟩,⟨(R Z348 u79 79),(R u92 Z1424 92),(R u62 Z2341 62),Z3758⟩,⟨(R u92 Z597 92),Z1781,Z2656,Z3916⟩,⟨Z952,Z1988,(R (R Z2907 u119 119) u128 128),Z952⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1197 32),Z2220,Z3517⟩,⟨Z404,Z1479,(R u127 Z2425 127),Z3803⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1826 98),(R Z2699 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2019,(R u62 Z2977 62),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1234 u96 96),Z2242,Z3595⟩,⟨(R u65 Z452 65),(R u62 (R u32 Z1504 32) 62),Z2476,Z3854⟩,⟨Z788,(R Z1875 u33 33),(R Z2748 u119 119),Z4059⟩,⟨Z1058,Z2047,(R (R (R Z3096 u28 28) u59 59) u64 64),Z1058⟩⟩,⟨⟨Z300,(R u92 (R u82 Z1325 82) 92),Z2268,Z3644⟩,⟨Z532,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),(R (R Z2801 u114 114) u126 126),Z4139⟩,⟨(R u82 Z1109 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R u127 Z3255 127),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1120 82),(R u34 Z2131 34),Z3319⟩,⟨Z316,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R u45 Z2299 45) u61 61),Z3686⟩,⟨Z547,Z1754,Z2635,Z3896⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1949 98),Z2875,Z4160⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3471⟩,⟨Z383,(R u92 Z1440 92),(R (R Z2376 u109 109) u126 126),Z3765⟩,⟨Z613,Z1792,Z2678,Z3934⟩,⟨(R Z964 u81 81),Z1999,(R u57 Z2922 57),(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1211,Z2226,Z3542⟩,⟨(R u1 Z421 1),Z1492,Z2453,Z3827⟩,⟨Z675,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),(R (R Z3976 u15 15) u79 79)⟩,⟨Z1023,Z2028,(R u127 Z3049 127),Z1023⟩⟩,⟨⟨Z276,(R u57 Z1251 57),Z2254,Z3616⟩,⟨Z492,Z1532,(R Z2486 u128 128),Z3862⟩,⟨Z795,(R (R Z1900 u97 97) u109 109),(R u62 Z2755 62),Z4105⟩,⟨Z1069,Z2055,(R u127 Z3165 127),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1130,(R u98 Z2151 98),Z3327⟩,⟨Z330,(R u92 Z1369 92),(R u45 Z2330 45),Z3718⟩,⟨(R Z559 u79 79),(R Z1768 u33 33),(R Z2643 u119 119),Z3902⟩,⟨Z934,Z1965,(R (R Z2883 u55 55) u64 64),Z934⟩⟩,⟨⟨Z172,Z1182,Z2204,Z3489⟩,⟨Z395,Z1447,(R u63 Z2388 63),Z3787⟩,⟨(R u45 Z628 45),(R Z1796 u97 97),Z2682,Z3945⟩,⟨(R u18 Z971 18),(R Z2009 u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1218,Z2230,Z3561⟩,⟨(R u65 Z437 65),(R Z1496 u95 95),(R Z2460 u64 64),Z3831⟩,⟨Z718,Z1850,Z2735,Z4034⟩,⟨(R Z1044 u17 17),Z2040,(R u127 Z3062 127),(R Z1044 u17 17)⟩⟩,⟨⟨Z283,Z1273,Z2258,Z3620⟩,⟨(R Z509 u66 66),(R u32 Z1620 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873⟩,⟨Z814,(R u34 Z1910 34),(R u62 Z2768 62),Z4118⟩,⟨Z1076,Z2059,(R u62 Z3197 62),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3335⟩,⟨Z342,Z1381,(R u62 (R u45 Z2335 45) 62),Z3735⟩,⟨(R Z564 u79 79),Z1778,Z2652,Z3912⟩,⟨Z949,(R Z1983 u55 55),Z2901,Z949⟩⟩,⟨⟨Z185,(R u32 Z1191 32),Z2217,Z3498⟩,⟨Z401,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3794⟩,⟨Z650,(R u34 Z1802 34),(R Z2695 u114 114),Z3957⟩,⟨(R u92 (R u82 Z998 82) 92),Z2014,(R u57 Z2969 57),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1230 u96 96),Z2236,Z3579⟩,⟨(R u65 Z447 65),(R u32 Z1501 32),Z2470,Z3837⟩,⟨Z722,(R u45 Z1866 45),Z2745,Z4046⟩,⟨Z1052,Z2044,(R (R Z3092 u59 59) u64 64),Z1052⟩⟩,⟨⟨Z293,(R u92 (R u82 Z1316 82) 92),Z2265,Z3639⟩,⟨Z521,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2598,Z3879⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1932 98),Z2789,Z4135⟩,⟨(R u82 Z1103 82),(R u57 (R u45 Z2076 45) 57),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1158,Z2174,Z3384⟩,⟨(R Z350 u79 79),(R u92 Z1428 92),(R u62 Z2343 62),Z3759⟩,⟨(R u92 Z599 92),Z1782,Z2664,(R (R Z3919 u15 15) u79 79)⟩,⟨Z960,Z1989,(R (R Z2909 u119 119) u128 128),Z960⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1199 32),Z2221,Z3521⟩,⟨Z405,Z1480,(R (R Z2430 u79 79) u109 109),Z3806⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1827 98),Z2700,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),Z2020,(R u62 Z2978 62),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2243,Z3596⟩,⟨Z455,(R u62 Z1510 62),Z2479,Z3858⟩,⟨(R u32 Z789 32),Z1881,(R Z2749 u119 119),Z4060⟩,⟨Z1059,Z2051,Z3105,Z1059⟩⟩,⟨⟨Z304,(R u92 (R u82 Z1328 82) 92),Z2269,Z3651⟩,⟨(R Z534 u15 15),(R u98 Z1739 98),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1942 98),(R (R Z2804 u114 114) u126 126),Z4153⟩,⟨(R u82 Z1113 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u127 Z3258 127),(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
