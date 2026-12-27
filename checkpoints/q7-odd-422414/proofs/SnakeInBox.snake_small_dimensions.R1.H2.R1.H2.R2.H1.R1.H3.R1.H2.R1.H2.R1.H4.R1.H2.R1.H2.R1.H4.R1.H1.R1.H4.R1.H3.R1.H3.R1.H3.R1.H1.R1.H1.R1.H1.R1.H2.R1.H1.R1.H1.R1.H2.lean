import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2061010 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816283967642) (lf 3408207) (lf 141838208024582)) (node (lf 1237015) (lf 7583965201) (lf 131951059927056) (lf 1237015)) (node (lf 819750800968704134) (lf 128108608643239) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1080961228892078224) (lf 8121131061) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 92919001325703) (lf 1679561) (lf 3375457) (lf 92919001325703)) (node (lf 31338296188951) (lf 22951952406) (lf 1523770) (lf 31338296188951)) (node (lf 10994520702001000833034) (lf 136905372803273) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12685090997) (lf 136905574121688) (lf 12685090997) (lf 12685090997))) (node (node (lf 112710479126669) (lf 14564335817) (lf 3539307) (lf 112710479126669)) (node (lf 102814874558611) (lf 23220420634) (lf 138555109113976) (lf 102814874558611)) (node (lf 12684992683) (lf 1941613) (lf 12684992683) (lf 12684992683)) (node (lf 828762948696850582) (lf 1056893) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1204243) (lf 15906480331) (lf 3449251) (lf 1204243)) (node (lf 2214797329) (lf 6241853473) (lf 2214797329) (lf 2214797329)) (node (lf 96768768688294) (lf 13577380161132188991568) (lf 96768768688294) (lf 96768768688294)) (node (lf 136901614182553) (lf 3326245) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 9799024774) (lf 139100906021045) (lf 3359063) (lf 9799024774)) (node (lf 3691175955) (lf 114912656949392) (lf 100066027552796) (lf 3691175955)) (node (lf 11879653543) (lf 127558852591782) (lf 11879653543) (lf 11879653543)) (node (lf 11289668611578937106450) (lf 139104933028021) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 1812062219) (lf 1630279) (lf 3514795) (lf 1812062219)) (node (lf 972878684850667668) (lf 729173) (lf 136351925076026) (lf 972878684850667668)) (node (lf 102815948431499) (lf 1117024664621220008) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443154581) (lf 2072701) (lf 16443154581) (lf 16443154581))) (node (node (lf 9731956875) (lf 14564270217) (lf 3457393) (lf 9731956875)) (node (lf 85837127663781805736280084) (lf 761941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11879686285) (lf 139104396091627) (lf 11879686285) (lf 11879686285)) (node (lf 100617260679318) (lf 3187075) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10403094675) (lf 5436432455) (lf 3416479) (lf 10403094675)) (node (lf 1482921) (lf 1585337443753263136) (lf 1482921) (lf 1482921)) (node (lf 1450033) (lf 132506990739664) (lf 1450033) (lf 1450033)) (node (lf 1531963) (lf 3408183) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 139100905971869) (lf 3490135) (lf 13355786375)) (node (lf 100615582834835) (lf 14832836821) (lf 131951865233436) (lf 100615582834835)) (node (lf 12416589993) (lf 66528037642313) (lf 12416589993) (lf 12416589993)) (node (lf 102816619585683) (lf 138554908508340) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10403045515) (lf 581639) (lf 3424615) (lf 10403045515)) (node (lf 1946378259) (lf 8120901657) (lf 1966192) (lf 1946378259)) (node (lf 129204361715851) (lf 1630362445917274154) (lf 129204361715851) (lf 129204361715851)) (node (lf 34638307581975) (lf 139104597410012) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 11745239183) (lf 7181279307) (lf 3391859) (lf 11745239183)) (node (lf 990895282651873420) (lf 8389369885) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 26941189349391) (lf 139104396091597) (lf 26941189349391) (lf 26941189349391)) (node (lf 66524279119897) (lf 3449251) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 7748434236364146507923) (lf 183623408467982) (lf 3408255) (lf 7748434236364146507923)) (node (lf 56628540203047) (lf 7181492323) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318524526737) (lf 132506722107568) (lf 97318524526737) (lf 97318524526737)) (node (lf 11584834533905444192282) (lf 3506491) (lf 11584834533905444192282) (lf 11584834533905444192282)))) (node (node (node (lf 11208417415) (lf 4228341815) (lf 3440987) (lf 11208417415)) (node (lf 12282159251) (lf 14832803989) (lf 126456051843126) (lf 12282159251)) (node (lf 15637881001) (lf 132506789404873) (lf 15637881001) (lf 15637881001)) (node (lf 12416622771) (lf 13872528070710125068344) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624369291) (lf 14027399367) (lf 3391851) (lf 13624369291)) (node (lf 3959644171) (lf 119311240331416) (lf 136354877866086) (lf 3959644171)) (node (lf 1417261) (lf 129758144512170) (lf 1417261) (lf 1417261)) (node (lf 101717107957927) (lf 1056831) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 792713258540826760) (lf 13691871370) (lf 3539315) (lf 792713258540826760)) (node (lf 1237135) (lf 139103053652125) (lf 1237135) (lf 1237135)) (node (lf 97318524510375) (lf 1080994218401956012) (lf 97318524510375) (lf 97318524510375)) (node (lf 101717107875993) (lf 3162391) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 99516339658901) (lf 925777) (lf 3539327) (lf 99516339658901)) (node (lf 100617059360903) (lf 1612345848116297798) (lf 100617059360903) (lf 100617059360903)) (node (lf 132503030849681) (lf 24831082546) (lf 132503030849681) (lf 132503030849681)) (node (lf 846779546229620890) (lf 3178821) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 3440975) (lf 1138823)) (node (lf 1677910035) (lf 132505178579089) (lf 138548129792016) (lf 1677910035)) (node (lf 1035923583082487942) (lf 127558852821190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1466419) (lf 8389566549) (lf 1466419) (lf 1466419))) (node (node (lf 110511187435657) (lf 1745097) (lf 3408225) (lf 110511187435657)) (node (lf 84122774184073) (lf 188022394503190) (lf 126456320278586) (lf 84122774184073)) (node (lf 102816082665643) (lf 136905372803241) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622741) (lf 136905574121656) (lf 12416622741) (lf 12416622741))) (node (node (lf 1171471) (lf 15638077641) (lf 3342701) (lf 1171471)) (node (lf 12550627475) (lf 190221686226970) (lf 12550627475) (lf 12550627475)) (node (lf 11611234445) (lf 68727060930667) (lf 11611234445) (lf 11611234445)) (node (lf 101167352135846) (lf 1056889) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1812127763) (lf 14832771277) (lf 3506553) (lf 1812127763)) (node (lf 1297054836503805968) (lf 8657772625) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 96768768688270) (lf 13577380161132188794928) (lf 96768768688270) (lf 96768768688270)) (node (lf 833265998702641304) (lf 3162411) (lf 833265998702641304) (lf 833265998702641304)))) (node (node (node (lf 1543626759) (lf 103916399599773) (lf 3408215) (lf 1543626759)) (node (lf 3691175943) (lf 1736915) (lf 102265050841116) (lf 3691175943)) (node (lf 12416524455) (lf 127008761233574) (lf 12416524455) (lf 12416524455)) (node (lf 102816619602099) (lf 136905641074869) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 2885902347) (lf 598087) (lf 3539297) (lf 2885902347)) (node (lf 972878684850667656) (lf 729161) (lf 138550948364346) (lf 972878684850667656)) (node (lf 129205167038635) (lf 1925227) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002857885867424759956) (lf 14020102025498824900668) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 96216999387275) (lf 15638012041) (lf 3482023) (lf 96216999387275)) (node (lf 846763051944411276) (lf 761933) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15906250925) (lf 132507057873069) (lf 15906250925) (lf 15906250925)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577))) (node (node (lf 12013707411) (lf 183623811153990) (lf 3441021) (lf 12013707411)) (node (lf 1482925) (lf 1585337443484827680) (lf 1482925) (lf 1482925)) (node (lf 62125695688749) (lf 132506990739632) (lf 62125695688749) (lf 62125695688749)) (node (lf 33539064487979) (lf 3424567) (lf 33539064487979) (lf 33539064487979)))) (node (node (node (lf 10134610055) (lf 139100905906333) (lf 3539287) (lf 10134610055)) (node (lf 10268893319) (lf 16443449557) (lf 138548935098396) (lf 10268893319)) (node (lf 11879653513) (lf 66528037642281) (lf 11879653513) (lf 11879653513)) (node (lf 100067639189650) (lf 2039929) (lf 100067639189650) (lf 100067639189650))) (node (node (lf 11476787339) (lf 6912794631) (lf 3457383) (lf 11476787339)) (node (lf 1946378251) (lf 136903762026649) (lf 2031736) (lf 1946378251)) (node (lf 129205167022219) (lf 1630361895557480490) (lf 129205167022219) (lf 129205167022219)) (node (lf 11437260579666835947558) (lf 139104597409980) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 11745222795) (lf 876619) (lf 3424627) (lf 11745222795)) (node (lf 990895282651824268) (lf 8389369941) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11142112670088899674150) (lf 139104396091565) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 66524279021593) (lf 3482023) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 15944596496403) (lf 1712209) (lf 3441023) (lf 15944596496403)) (node (lf 100617059377319) (lf 1884387) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030849709) (lf 24831230050) (lf 132503030849709) (lf 132503030849709)) (node (lf 103916399648939) (lf 3522875) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 13355901063) (lf 4228341807) (lf 3473755) (lf 13355901063)) (node (lf 12282159239) (lf 16443416725) (lf 128655075131446) (lf 12282159239)) (node (lf 15637749897) (lf 132506789404841) (lf 15637749897) (lf 15637749897)) (node (lf 12685058227) (lf 13872528070709319761976) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624500363) (lf 14564270279) (lf 3441003) (lf 13624500363)) (node (lf 10537361555) (lf 136354006204568) (lf 138553901154406) (lf 10537361555)) (node (lf 7315234859) (lf 1062978719843958954) (lf 7315234859) (lf 7315234859)) (node (lf 101717107957911) (lf 25636634686) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 936845489248256140) (lf 1679437) (lf 3375481) (lf 936845489248256140)) (node (lf 10335993998) (lf 138553297895628) (lf 10335993998) (lf 10335993998)) (node (lf 97318524510351) (lf 1135037413930401964) (lf 97318524510351) (lf 97318524510351)) (node (lf 136901614297257) (lf 3522845) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 117110136316053) (lf 663569) (lf 85771570872336) (lf 117110136316053)) (node (lf 127005875364007) (lf 1612345848116297766) (lf 127005875364007) (lf 127005875364007)) (node (lf 132503030833297) (lf 2007157) (lf 132503030833297) (lf 132503030833297)) (node (lf 103366643826858) (lf 3293509) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 68723570860085) (lf 3457359) (lf 1204359)) (node (lf 1677910023) (lf 132505178546321) (lf 1245208) (lf 1677910023)) (node (lf 1035927981128999046) (lf 127558852821158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 32439284441139) (lf 68727597867093) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 900812294115631238) (lf 1745101) (lf 3440993) (lf 900812294115631238)) (node (lf 828746454143238280) (lf 22951804950) (lf 128655343566906) (lf 828746454143238280)) (node (lf 96218878664843) (lf 1080992019110232232) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443187381) (lf 136905573990584) (lf 16443187381) (lf 16443187381))) (node (node (lf 1140973575) (lf 14027399305) (lf 3375473) (lf 1140973575)) (node (lf 12550627467) (lf 23220273178) (lf 12550627467) (lf 12550627467)) (node (lf 15906218155) (lf 68727060930637) (lf 15906218155) (lf 15906218155)) (node (lf 101167352135830) (lf 1056881) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 3422773267) (lf 15906513101) (lf 3187075) (lf 3422773267)) (node (lf 160532187676712) (lf 1585337443753328720) (lf 160532187676712) (lf 160532187676712)) (node (lf 96768768655502) (lf 13577380161131920359472) (lf 96768768655502) (lf 96768768655502)) (node (lf 1116994424628740264) (lf 3522863) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 9597689991) (lf 139100906021037) (lf 3424599) (lf 9597689991)) (node (lf 10256632912558071889926) (lf 1744981) (lf 1277980) (lf 10256632912558071889926)) (node (lf 11342766217) (lf 1908841) (lf 11342766217) (lf 11342766217)) (node (lf 100617462112403) (lf 139104664330421) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 10403029131) (lf 6912811079) (lf 3359079) (lf 10403029131)) (node (lf 972878684850651272) (lf 991321) (lf 1884262) (lf 972878684850651272)) (node (lf 102816082649227) (lf 1630362445917470794) (lf 102816082649227) (lf 102816082649227)) (node (lf 1499191) (lf 14020102025498824769596) (lf 1499191) (lf 1499191))) (node (node (lf 9731956871) (lf 1663051) (lf 3506545) (lf 9731956871)) (node (lf 990878240020267148) (lf 1024093) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906349229) (lf 139104127639757) (lf 15906349229) (lf 15906349229)) (node (lf 31339772813337) (lf 3350935) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 12013723795) (lf 183623811153934) (lf 3359103) (lf 12013723795)) (node (lf 12081004712) (lf 12987084339227268874272) (lf 12081004712) (lf 12081004712)) (node (lf 62125695688745) (lf 1085497268139327664) (lf 62125695688745) (lf 62125695688745)) (node (lf 11584834534455804051498) (lf 3522871) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 11208351879) (lf 851282596235411612) (lf 3359067) (lf 11208351879)) (node (lf 12282175639) (lf 14564368533) (lf 1425454) (lf 12282175639)) (node (lf 15637815465) (lf 13282196222757367775272) (lf 15637815465) (lf 15637815465)) (node (lf 102266662445202) (lf 13872528070710125199448) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 13624270987) (lf 13423403142) (lf 3506535) (lf 13624270987)) (node (lf 3959660571) (lf 136903761928345) (lf 2064508) (lf 3959660571)) (node (lf 837765199746654346) (lf 130307900334251) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 11437260579666835947542) (lf 139104597278908) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 11745222791) (lf 614411) (lf 3473779) (lf 11745222791)) (node (lf 1269911) (lf 8389369885) (lf 1269911) (lf 1269911)) (node (lf 11142112670088899674126) (lf 132507057627309) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 101717107974297) (lf 3547567) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 86321931657363) (lf 663629) (lf 3473791) (lf 86321931657363)) (node (lf 127005338443943) (lf 1917155) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524493969) (lf 203417436569650) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916399583387) (lf 3350935) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 13356032135) (lf 4228309039) (lf 3490139) (lf 13356032135)) (node (lf 819738705199775878) (lf 5973270551) (lf 136351656640566) (lf 819738705199775878)) (node (lf 1400875) (lf 136904835915977) (lf 1400875) (lf 1400875)) (node (lf 12148170901) (lf 136905641238745) (lf 12148170901) (lf 12148170901))) (node (node (lf 7453250302387237781643) (lf 15638012103) (lf 3457387) (lf 7453250302387237781643)) (node (lf 10537361547) (lf 136354006106264) (lf 138554169589866) (lf 10537361547)) (node (lf 7315267629) (lf 129758144315562) (lf 7315267629) (lf 7315267629)) (node (lf 101717107859607) (lf 8658067577) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 936845489248256136) (lf 14027432139) (lf 3408249) (lf 936845489248256136)) (node (lf 2214830105) (lf 121510263619740) (lf 2214830105) (lf 2214830105)) (node (lf 97318524477583) (lf 1135039063399170220) (lf 97318524477583) (lf 97318524477583)) (node (lf 136901614297241) (lf 3326241) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 954862087250813074) (lf 7583965201) (lf 102264245534736) (lf 954862087250813074)) (node (lf 127005338427527) (lf 1612345848116068390) (lf 127005338427527) (lf 127005338427527)) (node (lf 132503030800529) (lf 8389599349) (lf 132503030800529) (lf 132503030800529)) (node (lf 103366643826842) (lf 3342661) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204363) (lf 103916399665309) (lf 3490127) (lf 1204363)) (node (lf 3691192343) (lf 131955422757064) (lf 126454038577176) (lf 3691192343)) (node (lf 1384489) (lf 1044962122311188646) (lf 1384489) (lf 1384489)) (node (lf 3959873587) (lf 139104933028053) (lf 3959873587) (lf 3959873587))) (node (node (lf 900812294652502150) (lf 14228750536) (lf 3490145) (lf 900812294652502150)) (node (lf 972861642219094152) (lf 1777753) (lf 131953878499386) (lf 972861642219094152)) (node (lf 129204361732267) (lf 1117020816129196200) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443220149) (lf 136904768684216) (lf 16443220149) (lf 16443220149))) (node (node (lf 3154255887) (lf 15638143177) (lf 3441009) (lf 3154255887)) (node (lf 837755303000948874) (lf 1810525) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685025453) (lf 13429788193594314162220) (lf 12685025453) (lf 12685025453)) (node (lf 101167352037526) (lf 3162371) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10134659219) (lf 15906611405) (lf 3391869) (lf 10134659219)) (node (lf 1417385) (lf 1585337443753328672) (lf 1417385) (lf 1417385)) (node (lf 96218677297294) (lf 132507057856689) (lf 96218677297294) (lf 96218677297294)) (node (lf 1116994424494424216) (lf 3309875) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 11208302727) (lf 139100906021021) (lf 3473751) (lf 11208302727)) (node (lf 10268893331) (lf 14832804051) (lf 126454307012636) (lf 10268893331)) (node (lf 15637749927) (lf 66528037642343) (lf 15637749927) (lf 15637749927)) (node (lf 102816485367955) (lf 136355885252788) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 11476770955) (lf 843847) (lf 3408231) (lf 11476770955)) (node (lf 1269787) (lf 729113) (lf 1917034) (lf 1269787)) (node (lf 129205167055019) (lf 1630362445917470762) (lf 129205167055019) (lf 129205167055019)) (node (lf 34638307680279) (lf 14020102025498287898684) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 96216999387271) (lf 630859) (lf 3359091) (lf 96216999387271)) (node (lf 990895282651873428) (lf 761885) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1433647) (lf 139104127639725) (lf 1433647) (lf 1433647)) (node (lf 31339772715033) (lf 3416479) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 12013756563) (lf 183623811121166) (lf 3383707) (lf 12013756563)) (node (lf 1368103) (lf 1859683) (lf 1368103) (lf 1368103)) (node (lf 62125695688721) (lf 132506990543024) (lf 62125695688721) (lf 62125695688721)) (node (lf 11584834534455804051482) (lf 3391803) (lf 11584834534455804051482) (lf 11584834534455804051482)))) (node (node (node (lf 13355835527) (lf 1135011022027194524) (lf 3391835) (lf 13355835527)) (node (lf 100615582834823) (lf 16443482325) (lf 1490998) (lf 100615582834823)) (node (lf 12416524425) (lf 136905372803303) (lf 12416524425) (lf 12416524425)) (node (lf 1482805) (lf 13872528070710125199416) (lf 1482805) (lf 1482805))) (node (node (lf 11476885643) (lf 1646665) (lf 3309929) (lf 11476885643)) (node (lf 3959644179) (lf 136354006204616) (lf 128658296356966) (lf 3959644179)) (node (lf 1053944578930204810) (lf 129758144512202) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 11437260579116744491030) (lf 139104060407996) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 97316510998665) (lf 7181262859) (lf 3506547) (lf 97316510998665)) (node (lf 1269903) (lf 139103053717661) (lf 1269903) (lf 1269903)) (node (lf 11142112670088899641358) (lf 139104127393965) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 136901614297269) (lf 3383707) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 99516071190675) (lf 663625) (lf 3506559) (lf 99516071190675)) (node (lf 127005875314855) (lf 1892455) (lf 127005875314855) (lf 127005875314855)) (node (lf 132503030849705) (lf 24831230002) (lf 132503030849705) (lf 132503030849705)) (node (lf 102816351084699) (lf 3547567) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 84122371432583) (lf 178126521466952) (lf 3318163) (lf 84122371432583)) (node (lf 1253401) (lf 22951952454) (lf 138550679928886) (lf 1253401)) (node (lf 58827831894059) (lf 136904835915945) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443154611) (lf 136905641238713) (lf 16443154611) (lf 16443154611))) (node (node (lf 95118293082253) (lf 13490512009) (lf 3506539) (lf 95118293082253)) (node (lf 12550643867) (lf 23220420682) (lf 138554572243056) (lf 12550643867)) (node (lf 11879686315) (lf 129207784521898) (lf 11879686315) (lf 11879686315)) (node (lf 100617327796375) (lf 8658067569) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 936845489248239752) (lf 14832738507) (lf 3424633) (lf 936845489248239752)) (node (lf 2214830097) (lf 6241853521) (lf 2214830097) (lf 2214830097)) (node (lf 96218744414351) (lf 1974385) (lf 96218744414351) (lf 96218744414351)) (node (lf 136901614280857) (lf 3309861) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 954862087519248530) (lf 7583965261) (lf 1179664) (lf 954862087519248530)) (node (lf 127005875298439) (lf 1612345298024710182) (lf 127005875298439) (lf 127005875298439)) (node (lf 797232803100295312) (lf 8121131093) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103366643761306) (lf 3359055) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa0b7c16f0929 0x90411344c384f2 0x10b6237842c898b 0x111a263c46108bd) (w 0x1092264c45f08c2 0xbac265c45f08c2 0xeea267c399099b 0x10821ebc3d708da)) (q (w 0x11bc23644d188de 0x13561dd842109a7 0xf4c21944d785d6 0x116a26cc2ff0867) (w 0x97426244d389a6 0x1376237844489b7 0xeea26fc12f02cd 0x2040e244e188ee))) (q (q (w 0xa0407082ea89c7 0x139e10d849489cb 0xeca0aac11f02a9 0xda2274c141028a) (w 0x3ec18244eb8692 0x12d410784a089db 0x119c234842289df 0x13ce10781fc89e3)) (q (w 0x109a27ac4090545 0x112c20244f78852 0x101e2148406880b 0x10521f5c3d107d5) (w 0x13e6210841588de 0x221f7c46907dd 0x13f605d84fb817a 0xf8410f83cd07f9)))) (q (q (q (w 0x11ce23983ba89ff 0x1032280c0fb02c1 0x11bc204440d88c2 0xf92282c45b0a07) (w 0x103420143e587aa 0x142607d81c88a0f 0x1272285c187036d 0x140c210449d855a)) (q (w 0x119e23484668a1b 0xf82287c3f9043d 0xdda1e6c0e5079a 0x12521e7c3cf08a2) (w 0x30c00443e1843a 0xcf2289c0c50a23 0x13c41764515825e 0x7be0c381ee85db))) (q (q (w 0x1084278c46f07fd 0x105a28cc26f0a2f 0x146e205841788d2 0xc5c25f451d8582) (w 0xf0c259451f8976 0xbf4219840e8a43 0x118420145238546 0x149e07d83088a4b)) (q (w 0xbf2294c0fb02cd 0x67403f452b861e 0xdac12183268a5b 0x10a423b452f86de) (w 0x14c60c881c488ef 0x91c1b845338122 0xf4c22445358482 0xe419e82f487a7))))) (q (q (q (q (w 0x5040a6833c8893 0x14e61be83988a6f 0xe6a29dc3d108be 0x116c29c44c98992) (w 0x14f623084528a73 0x14fe017803300b1 0x792227c46f089d 0x31a2a0c0e701d6)) (q (w 0x4440bf4543800a 0x114423483e88a8b 0xeb41e8846a8a8f 0x6840fe43ad88be) (w 0x119c22e43d18332 0x117e23283c688bb 0x1142235c37f0731 0x11a4217454988d2))) (q (q (w 0x10be1bc82ff08a2 0x92228c29500fd 0x2a4089854b8492 0xf1c000454d814a) (w 0x4fc09b43c78792 0x64a1e4c16702ca 0xf541f9454f8336 0xfce07882fe87ab)) (q (w 0x154601b8039067d 0x154e0198035067d 0xffa2aac3490671 0xdec1d843ff89ba) (w 0xdec10183b489bb 0x132626483648aaf 0x13722acc3490761 0xdec1da455b8682)))) (q (q (q (w 0x112c21e455d858e 0xedc0d383b0887b 0x5040a381628897 0x158608481628abf) (w 0x10e22b1c11f0661 0xd041db443988d2 0x114c230843a88d3 0x114e186839a8877)) (q (w 0xeba2b2c3710961 0xd0c1b145678686 0x118623084308ad3 0xdec1be83a10965) (w 0x15b607581808ad7 0x12822b7c33d095d 0x60c100457183fa 0x15d609881668ae7))) (q (q (w 0xfe22bbc43d0661 0xfe610f800108be 0x12d222fc4ff01c9 0x8ec11a44ff8782) (w 0x15ee0c681c48af3 0x134e1dd84d30731 0x1354173457d86fa 0x160620b84708aff)) (q (w 0xb342c1c3bb057e 0x9541fc45858782 0x8e4184424f849e 0x5341d842558486) (w 0x162618b83708b0f 0x162e151850d05d5 0x3b22c6c30d06e1 0x3f407a8009024a)))))) (q (q (q (q (q (w 0x67c0d381fa8b1f 0xac4266839a8b23 0x3401342b1861e 0xb0a013c05f00b6) (w 0x15840b344cd859a 0xb0427c82e68ac3 0xdcc21484568b27 0x12406d4595883a)) (q (w 0xbac28b826a8093 0x166613c83608b2f 0x10422cdc2cf0afd 0xeea23bc3bb08ee) (w 0x11bc27a447188e2 0x1676166857e89eb 0xa8a1fec3fd043d 0x10d420482ff0362))) (q (q (w 0x109c210842908de 0x11b426882e48363 0x104621484108813 0xeec0f883d508f1) (w 0xfb61fb83ec884f 0x6d61dd81b508f2 0x70c0e280190205 0x11be27c82e888db)) (q (w 0xa82268c111038d 0xe9a2cfc425081a 0x168618f83050216 0xb922d1c0f70609) (w 0x7411a45a58842 0xe822d3c303060a 0x43c19245a9862e 0xa8c28682e4864b)))) (q (q (q (w 0x87e1fd821e8a1b 0xba21fdc4090775 0xbaa204c26d0a2e 0x10a420e45178a32) (w 0xcdc01d8258883b 0x149421844298672 0xeec2c082c08863 0x1496117826a8a33)) (q (w 0xda22c0c30d0729 0x8a413745ab862e 0x71400c81c28b5b 0x14b6035852c8b5f) (w 0x13922bac0530ae9 0xf0c15844e5878a 0x61e580008563 0xeea072c3df01c9))) (q (q (w 0x11d41dd43cb88f2 0xf6e1fb83da8777 0xf8a1ecc46507b1 0x107c00043df88ca) (w 0x87e20f821e8003 0x11221eec3f507b9 0xf042ce43e3806e 0xfde129852487eb)) (q (w 0xdba20fc4170801 0x41f3444984ce 0xf9e28382708003 0x7f2232c51b0589) (w 0x2bc1624475817e 0xdcc29e840288f3 0x114119826e8a4b 0x8ce20f82be808b))))) (q (q (q (q (w 0xb0420fc51b0541 0x115c20e82c08b3b 0x8a404082a48b63 0x7ec06181928b67) (w 0x107422645b583fe 0x16e61a5836e8b6f 0x26c2ddc0990011 0x16fe1a083368b7b)) (q (w 0x222e0c0870541 0x60c27145c3802a 0xeb61d6839889c7 0x10da2e2c22b049d) (w 0x10f42074437843e 0x8bc178829f065a 0x20c127432d84a6 0x171e1a183608107))) (q (q (w 0xb022e4c34b06d5 0x69c1db45cb816a 0x16562ca82be8b9b 0xb922c1c2530b05) (w 0x9e41fd45cf89ee 0xb5c16c82268ba3 0x110e1e6844285af 0xdaa2e9c19f03f9)) (q (w 0x9c22eac36f0486 0x2e11882a30016 0xc122ebc14706d5 0xb9a11ec30b047a) (w 0x153c0ff459f8b3e 0x8bc14f454f8402 0x176e09581fe8bb3 0x134a1a2c34506c1)))) (q (q (q (w 0xc64179436186f6 0xc661a484eb0852 0x2ac056806700fd 0x177610680ec80cf) (w 0xba22efc11d03d9 0x10dc18a44d589aa 0xc0c00e8100862b 0x6640ca401d860a)) (q (w 0x3fc21bc1c9038e 0xa9c1d245e18136 0xc8411345e38396 0xb4c15482e48bcb) (w 0xc0c11d85a685a7 0xad415982268bcf 0xa4413184c48567 0xd3c29b83b6898b))) (q (q (w 0x17ae0f080ec8bd3 0x17b61c481d70745 0x17be1a7820d076d 0x17c61c482090769) (w 0x17ce239853d06e5 0x7f22fac30d05f9 0x3b22fbc2070316 0xb0a2fcc2110426)) (q (w 0xdc227cc2e709f2 0x2bc06d45fb84e6 0x8ac044824e8bfb 0x11dc2ec45ff8462) (w 0x18062d0801c88ef 0x1622e3c2790b8d 0xd4c1d94059807e 0x18160d085dc8c07))))))) (q (q (q (q (q (q (w 0x18022e0c2af0b81 0x92300c3a703ba 0x132c17346078226 0x182611182dc8997) (w 0xada032c065078d 0x1802305c221044a 0xa4032460d862e 0xc7c0f083a680cb)) (q (w 0x184603a80088c1f 0xe82309c3890749 0xfda30ac3b1098a 0xafa30bc2530466) (w 0xe741b4441f883e 0xe421cec3510762 0x2640ca42938526 0x16d230cc1c3038e))) (q (q (w 0xdf41d6461b8256 0xdc00443ad8772 0x7fc0cd82008c3b 0x188616785928c3f) (w 0x58a2c0c37d0b01 0x4bc0ff462382f2 0x189e0b981628c4b 0x18a62b0810502cd)) (q (w 0xc1228ec51d053d 0xf9c2ec462b81ea 0x11942ec43e7845e 0xb1428d829e88cb) (w 0xce413082588a37 0x88c15e462d867e 0x104415042238576 0x30406742bb89c2)))) (q (q (q (w 0x1a406940c1841e 0x92c01342bd81a2 0x412317c05f0236 0x3d40b04631821e) (w 0x7fc03781fa8c67 0x18de0a3836e8c6b 0x159a31cc2f50615 0xd8a140c28105da)) (q (w 0x5cc29742ed8682 0x974144456781ce 0x18ee03680088513 0x71a31ec12d0a9d) (w 0x43c080463f81f6 0x6ca320c3030616 0x91c1844643830e 0xecc13382dc8c8b))) (q (q (w 0x61c1bb4647876a 0x15ce08e85728c93 0x54a325c2f30675 0x5c185415387ca) (w 0x26c31d464d802a 0xeaa327c1c70386 0x9cc2c643ab88ba 0x61410281ec88bb)) (q (w 0xd5c1db41858432 0x47c178832e840b 0x16360c981fa86af 0x1ce05880730191) (w 0xcfa064c32106d1 0x9ba130c33904c2 0x9f41b24651845e 0xf861f084968ca7))))) (q (q (q (q (w 0xce232ac1110745 0x9e413646578696 0x16661e285988cb3 0xee4167846f0585) (w 0x196e20a82c088df 0x1976096805302c5 0x164a32fc4f708ad 0xc42e14593855a)) (q (w 0x16b2018c16302c2 0x64c0fc45c389e2 0x198606281fe83f3 0xc2331c1250061) (w 0x48c332c1ff0c6a 0x15a41ff826c8ccf 0xe3a334c27d04a6 0xedc1c7c3b3052e))) (q (q (w 0x19b617983388cd7 0xeae1dc83ab072d 0x19a2337c12301d9 0xc3c1d546698772) (w 0x14bc25883ab8686 0x12c41be83aa8ce3 0x19ce02a80088757 0x19c233ac52f0961)) (q (w 0x12cc10184ad06fa 0x764076814d028e 0xd6a338c1a10396 0xd6e1b5837104ca) (w 0x150408881190756 0xea40e5867103ca 0x684101832b095a 0x1542af43ab8966)))) (q (q (q (w 0x19c408281608ce3 0xf840768141028e 0x6841d581dd03c2 0x11fc33484b08757) (w 0x5a40b881730086 0x3b4337816102ce 0x125c10c84a107c2 0x8b41c283f88cd3)) (q (w 0x1141cb825104ae 0x13c4263865904de 0xc3c2cc8445088e 0x11613d83b90686) (w 0x184022835b0961 0x154028800908fe 0x5840b2812d0086 0xf8419583a90396))) (q (q (w 0x39c24b82190942 0x78425981190222 0xab42324045895a 0x77c25984ad04a6) (w 0x94c13d846e80c3 0x19a40578060845b 0x19a40cc81fd008a 0x86425083ab008a)) (q (w 0x14c3394045892e 0x94604a81c880c3 0x5840b281250ce5 0x4fc0b2412582e6) (w 0xe6212bc06102ce 0xdd4227845b055a 0xd0e1dc837d05e2 0x12341bb82d10b61)))))) (q (q (q (q (q (w 0xd0a1adc0af017e 0x60c0ee84b30396 0x116256804504a2 0xab41cc85050bb1) (w 0xe62128c1cb0772 0xdf412843438996 0x37c1164251895a 0x2fc0b8848d08fe)) (q (w 0x19bc0fc8031015e 0x3b410c80050942 0x77c1f08497020a 0x42c12884b303ba) (w 0x1022022c3ab008a 0x123423f80df04f6 0x157c105804300a2 0x1284337851303fe))) (q (q (w 0x125c07680fd0432 0xee40ee81df07c2 0x6842b8422d8216 0x125c0f282190332) (w 0x8040a081fc84a3 0x125410d84a1070b 0x7540dc80fb01da 0x10621cbc10b04a2)) (q (w 0xe5c05784cd0a76 0x94c11684b3055a 0x1140e583b9059a 0x6640dc81e4872f) (w 0x86c25043ab8216 0x3ec07f84950a26 0x86428984a087f3 0xfe41f0849701fa)))) (q (q (q (w 0x9ec129840887f3 0x139c25044098772 0x11be11e8234888f 0xbd4265c30b002e) (w 0x141602283970656 0x128229dc06107c1 0x240b38219025a 0x24c04783e1092e)) (q (w 0xab41cd4571812a 0x8f42d384b3061a 0xccc07682ef03be 0x59408e8111027e) (w 0x94c0e583b902ce 0x60c1be835a8b63 0x7740e484a10966 0x16c424a83e10436))) (q (q (w 0x106c20c843d098e 0x36c0578253099a 0x1141cb85050ae2 0x7240c1835a808b) (w 0x86c250837d01b6 0xf840ee84b3092a 0xbec187867486b7 0xbbc161841b0866)) (q (w 0x12cc29b8339049a 0xb44256814d028e 0x2bc1fc80bf091a 0x3bc0dc820103f6) (w 0x3b409581dd06b6 0x86c25081d903aa 0x11425783e1092a 0xb4415683ac86b7))))) (q (q (q (q (w 0x82c24682030396 0x77425980d703fe 0x114257812b06b6 0xf840ec81d501da) (w 0xd6e24a821b0942 0x9ec16685cf08c5 0x72c1dc82ad0732 0xdf41ad805108fe)) (q (w 0xeb611784ac872f 0x934168822d0209 0x51c29b848d02c2 0x49c25086350416) (w 0x78424b80ed0432 0xe5c25981dd03be 0x12bc1ad805500c2 0x18d40fc422d808a))) (q (q (w 0x864093855f0942 0x77c0f0849701da 0x8b406d41f983ba 0x8640ea8496845b) (w 0x4441cbc4a101da 0x59c0b2812f024e 0x123416882c288c7 0x2421a80bb083a)) (q (w 0xbbc126803905f6 0x12c419c833d061e 0x3e407681730296 0x2bc02284af03aa) (w 0xfe4256810b01de 0x13361ad8159045a 0x8640d081fb0941 0x564266849703ca)))) (q (q (q (w 0xeac259810b06b6 0x4bc0938396899b 0x3b40a5866c872f 0xfe426681df0a0b) (w 0x42c1cb8163045a 0xd6c02284af08c6 0x13361fc84ac86b7 0x8b611680d706b5)) (q (w 0x144c0fcc1f904a1 0x86423184a10216 0x23c1f0849700c2 0x12bc11680950126) (w 0x42c0fc4045808a 0x8342c641f988c6 0x7ea116c1df01da 0xeac0f2835b8342))) (q (q (w 0x12840fc80c3045a 0x11425a84970432 0x7e6231810b072e 0x7e40ea80fb0a09) (w 0x118c085839702c6 0xe6412f84dc83f3 0x100c26382ad04b2 0x9341dc827d04da)) (q (w 0x5cc2808566845b 0xd3c19e822d0962 0x76407684b3072e 0x12d40e581d503ba) (w 0x11fc0298043008a 0x582116c1f900a2 0x3b41cbc1110216 0x18d40d0820d0757)))))))) (q (q (q (q (q (q (q (w 0x125c10c84a1025e 0x12d40fc8061045a 0xe3c2f741f9808a 0x1284076820d069e) (w 0x86c0ea81dd03b2 0x12d40fc849507c2 0x77433541f9808a 0x3b402284b5041a)) (q (w 0xc2a116c1d503b2 0x146c256838f8452 0x118e156832d04a6 0x7ec05781b905ea) (w 0x8b41a0814503fe 0x12bc02284b5041a 0x3b40ee84b303f2 0x18e2116c1d503b2))) (q (q (w 0x94c1f384ad08de 0x12cc25782f5055a 0xf24021800503ba 0x7640768257000e) (w 0x86c24a81f903aa 0x119212bc22d0942 0xf9c02180db015e 0x3ec25682ad04a6)) (q (w 0x128410d849504ae 0x2540fc84af045a 0x164a10dc1dd0966 0x10c204422d8772) (w 0x594088866e84af 0x8342da44dd82ce 0x159e076866f0a0b 0x64a26ec4dd0216)))) (q (q (q (w 0x33c0fe807500f2 0xb3c246820f017e 0x8cc1364193858e 0x14423f825304f6) (w 0x118a119c3e10086 0x94c1a08465099a 0x94405782ad0766 0x6940ef81a10966)) (q (w 0x12d410d84af01d2 0x9460fc82f5008a 0x94426e81930465 0x7e42578045096a) (w 0x125c10c84a107c2 0x49c1e440458436 0x57c06d419382ce 0x86e167840883f3))) (q (q (w 0x49c119c34f0671 0x48c2af81fe84a3 0xd6e0cc835a88c7 0x119616682cf0925) (w 0x3b2249c3b90c41 0x9ec28b44cd83ae 0x6640e444dd8772 0x11422381e701f2)) (q (w 0x15c607c84368a2f 0x128410cc219092d 0x164e167848a8b1b 0xdaa26ec22909b9) (w 0x94c13545b18692 0x17be10580ec8b9f 0x19a625a82cd0811 0xb9a026c04d0011))))) (q (q (q (q (w 0xee42cf41b18362 0x2ac22880a48cdb 0x1407680930042 0x3f4177830a88a3) (w 0x6bc256853d06f2 0x1674114822f0832 0x36c057851d0582 0x15423284850126)) (q (w 0x6a433741af87c2 0x842598167074a 0x2a405582ad001e 0xa9c2428093008a) (w 0x6be1f08055035e 0x2a21acc26706b1 0x6a416e859d8c16 0xecc1db8389071a))) (q (q (w 0x106c21e83310682 0x11412984510586 0x121424684af059e 0x474097812303ea) (w 0x7ea198c0d5015e 0xa5403f852d0412 0x121402280ab014a 0x3541988167001e)) (q (w 0xf840d78055000a 0x36c0498484835f 0x125c1f08055035e 0x44e08980a4835f) (w 0xcc61f080c50c79 0x23c06d438d8012 0xe361c6841b8186 0x56c100806b0a99)))) (q (q (q (w 0xbbc0c1837888a3 0x113c097862d0402 0xba42048421095e 0x11fc06f827b059e) (w 0x14429d80c3091a 0xee41c6804300a6 0x37c204438d87c2 0x86e06f821a8813)) (q (w 0x6be0d7838d0909 0x12b41c6c25307cd 0xc2409784af0086 0x94086811b02c2) (w 0x114412482a70af2 0x23c03a80a50152 0x6bc05f8485008a 0x1841f0805100aa))) (q (q (w 0x24c00443e787c2 0x106c06d833108a3 0x6bc24283e7017e 0x12c40708280835f) (w 0x3b40ba817708fe 0x80c2778207059a 0x8bc2c5428183d2 0x9ec18480e1095a)) (q (w 0xabc0ba811508fe 0x33c163841e8663 0x7f419880ed033a 0x2fc15782530502) (w 0x5940b3812f095e 0x274231801b0032 0xee403080db0102 0x2fc0d7809f07c2)))))) (q (q (q (q (q (w 0xa06097862c813b 0xb3c198c2af0cd9 0x2041f3c48d01ba 0x6bc1f0806101b6) (w 0x94c27c453b813a 0xee406e82af059e 0x6c227cc0af035e 0xbbc06e82af059e)) (q (w 0x3f4256862d045e 0x13e4257812f09be 0x18424684970012 0x2740d783e10772) (w 0x6ba04ec53b018a 0x30c06d808107ce 0x38419841b1813a 0x8bc157850c8663))) (q (q (w 0x3d402e84ad04e6 0x11fc0ba8165021a 0x3b425a82cd0662 0x7f40d8820f040e) (w 0x36c040806d08c6 0x30c0d783e10772 0x384334406d813a 0x4bc257847f0363)) (q (w 0x27406181af0402 0xf8403680510086 0x10c0d843318752 0xcc427984b48363) (w 0x1232198c09d0186 0xbc425643e7859e 0x12bc1f3840889e7 0x2740618201025e)))) (q (q (q (w 0x1b4028847f0086 0xcc6198848d07c2 0x9341d783410a29 0x119c0ff826d0406) (w 0x1084211812f09e2 0xb340d882e9095e 0x9ec02183b9096a 0x6c6028847f01c2)) (q (w 0xba418485c30841 0x3d431982cf022a 0x83410780ed091a 0x4bc31681ff05e6) (w 0x1232174c0070772 0x95c16382cf0182 0x3840d882e9095e 0xcc40c7806b04f6))) (q (q (w 0x27406181af08fe 0xf8403680510086 0x276281853880db 0x3061d983590769) (w 0x6be32680fd02c9 0x4e009801902c9 0x71c0e180198c76 0xb5c13182dc8363)) (q (w 0x49c32b4257852e 0xe94123832485d3 0x52c0b043258746 0xcc09b4331828a) (w 0x42c073839702ca 0x141c13543598222 0x17342ac43af853e 0x95c1db44098692))))) (q (q (q (q (w 0xc5c1b542578766 0xe2410483b28847 0x13c615784d688cf 0xeca27cc1db074d) (w 0x94c16145078692 0x143614282268587 0xc12197c11f065d 0x13641dd4515863e)) (q (w 0x11405444d985e2 0x14ee15784848a73 0x153607480f30c31 0x1496178852507ed) (w 0x5822e1c19f0385 0xab425945cd8066 0x9412583a70c17 0xa9c0e380f301f2))) (q (q (w 0x5c43314657812a 0x195c07680090092 0x14e4055819d00d6 0x71c0e280f301f2) (w 0x114153858d012a 0x67629d81e9088e 0x59229cc5cd02c9 0x14c22e6c115021e)) (q (w 0x31406d45318132 0x195c28880da8caf 0x198e16f82be8a23 0x7f40ff812d0c75) (w 0xc5611583148cdb 0x2b2338c0810155 0xefc2b4467380f2 0x15a600285e0877f)))) (q (q (q (w 0xc522e3c3c50b8d 0xef42be4315845e 0x15f61e285d0877b 0x18f2169c3c105a5) (w 0x88418c45d1800e 0x27604e829e8633 0x17860ce80b50925 0x120a2a1c0030a85)) (q (w 0x9ec23d448384f6 0x14e40a2813688f7 0xbc02d463d82c2 0x1440b18145026e) (w 0x19de13d847e8ceb 0x111c139836f0cea 0x92c02e467583d2 0x140c2ec4327864e))) (q (q (w 0x19ee11782fc8cf3 0x5942e680fb064d 0x86413d847f00a2 0xc9e0f4844704e6) (w 0x2233ec0990af5 0x5940b180f90262 0x16e4076467f80c2 0x19f432780f30b73)) (q (w 0xd2c2664681800e 0xc9c191836f0d02 0x111c33a867f0bf6 0xc9e10c81e904e6) (w 0xdc419184cd0d01 0x12b2266c36f0696 0x72407780fb0cf6 0x16e422d818d085a))))))) (q (q (q (q (q (q (w 0x1a040e581190736 0xc3404c819d0772 0x111c26684b306e2 0x272266c21903d2) (w 0xcd418284ad045e 0x16c41b584b3096a 0x664076811903b6 0x193c0e481270396)) (q (w 0x111c0ce83b902c2 0x86404c800703d2 0xb9433c8420813b 0xe7c29745b98772) (w 0x12d41a485590b62 0x6742dc82c7059a 0x3ec25680f3064e 0x14be0f484470432))) (q (q (w 0x192c2acc25d04b1 0x19f4076834b024e 0x27407d80f30a5e 0x86400381e9088e) (w 0x10342ec409d899a 0x1336117826f0806 0xbec21a840707ed 0xdac25684af061a)) (q (w 0x59407784af05e2 0x3ec09b8145095a 0x111c193816502c6 0x27410c800703d2) (w 0xc3431e836a826f 0xbc417f82f901de 0x100c230809d095e 0x8bc193804304de)))) (q (q (q (w 0x12b40f48447026e 0x8d417a823c826f 0x100e07d82f98c72 0x140f48447026e) (w 0xfda04ec09d0432 0x204151840f080a 0xc9c0ce822f01b6 0x3ec256867f095e)) (q (w 0x59407c8009006e 0x274030821902c6 0x40a04ec1e9088e 0xbd2081c195000a) (w 0x3ec1924137824e 0x3ec26684ac864b 0x264021819d0392 0x11fc13e821900c2))) (q (q (w 0xc9e0f4844700a2 0x49c2748669095d 0x76c24280ed01c2 0x10c0b08619008a) (w 0xc9c0c6805108fe 0x111c030809d0962 0xc92230c21903d2 0x111c10c84610372)) (q (w 0x274258832703d2 0xc960ce84cc8373 0x12b2230c525095d 0x10c07d84cd864a) (w 0x864028847f04fa 0x14960f484470962 0x49c17a83050999 0x18640ed839f01da))))) (q (q (q (q (w 0x11fc13e804302c2 0xc9c10c818d00a2 0x111c030809d0962 0x27429281b903d2) (w 0xc9e09380ec8373 0x49c25a85ed01d9 0xb94257830d059a 0x10cc210825305fa)) (q (w 0x9e42078503075e 0x3cc256822f053e 0x5940b180ef01f6 0xee425884470372) (w 0x27410c819d03d2 0xc630e80308373 0x5940b180f90c39 0x1232266c06f00c2))) (q (q (w 0x2415880bb01ba 0xdc13c84ad090a 0xfe407c81cb008a 0x35c0e481c502c6) (w 0x27425884cd0966 0x8640f484470372 0x26c04c80308563 0x7a422382190562)) (q (w 0xc3c11785228063 0x59407780fb095a 0x674040809900c2 0x12cc0f484470432) (w 0xac60dc809d0962 0x9ba018c03101b6 0xc3c11782fd0862 0x86407780fb095a)))) (q (q (q (w 0x149a17ec1e9088e 0x12b4070811909ba 0x664192848503ce 0xbf40d881c9008a) (w 0x6e42598219033a 0x11fc13e80530086 0x111c158803100a2 0xc604e84b103d2)) (q (w 0x276182823d0651 0x14c0b1803701b5 0x6e607b86188363 0xce419b803b0269) (w 0x4d614d807c8077 0x220e0c18d0381 0x59a158c64f01f2 0x26c28b42fd837a))) (q (q (w 0x712192c21903d2 0x13361d18431833e 0x98619c826106b9 0x5a40ce83b90991) (w 0x10da1aec2790062 0x7a400480f90136 0x1392264c4e70432 0x12140ce844d09ee)) (q (w 0x139c0b8847f008a 0x44410c81d701da 0xdec230444d8062 0x9e417983b30672) (w 0x14a4256814b028e 0x75c076813f00c2 0x86401884e70222 0x192c01c80da88c3)))))) (q (q (q (q (q (w 0x118425a83bf095e 0x13240a5827902d2 0x139c09f80610a52 0x44410c81d701da) (w 0x18417e844d0062 0x75c076813f09ce 0xe601881110432 0x123217ec46f0615)) (q (w 0x1ac06580e10bc2 0x11424281c900de 0x5c423f8149028e 0x26408881d701da) (w 0x86401884e70072 0x934129856e8073 0xee411780e10b2e 0x3ec2568279033a))) (q (q (w 0x5c40a5847f0072 0x12140eb80ed027e 0x86402281110966 0xeba01cc4e70062) (w 0x94c13c819d045e 0x564098864e80df 0xcec1e982ec8293 0xebc14f824d081e)) (q (w 0x1bc257814905e6 0x6741dc82f7045e 0x139c01881690432 0x100c10c406f84f2) (w 0x193c04d857509ce 0x1bc25680fb0c7e 0xe601c84e70432 0x14aa037c2530589)))) (q (q (q (w 0xd94222842d045e 0x71c25680ef061e 0x5a410c83b90c7e 0xe413c84e70062) (w 0x72407d84ac8293 0x79c1ae8199061e 0x5240e580450222 0xe4c27380310432)) (q (w 0x32c24641498072 0x149c114858b01ba 0xc3c01b802f095a 0x6840d18167061a) (w 0x4440f381bd06ba 0xc40ce83b90396 0xe41c9808104f2 0x139c0308095090a))) (q (q (w 0x52404c809b0012 0xbd404e402f8432 0xbb4074819485db 0xbc0e1835f03d2) (w 0x242ba80390726 0x8640a480990136 0x13d4222402f89ce 0x12b41878365045e)) (q (w 0x6741dc802f05db 0x20413c803102d2 0xbb2017c1490072 0x6741dc802f01f6) (w 0x9e4273803102d2 0x8640a480810072 0x72419285ba805f 0x864327819903ae))))) (q (q (q (q (w 0x12c40bb817301da 0xe601884e7005e 0xbe20a4c2530665 0x3ec01c80030aea) (w 0x702176c4e70432 0x56409880090b7a 0x5dc0b980ed067e 0x12c427382190062)) (q (w 0x70617682f3005e 0x3bc0b3811d0291 0x103c219843d05fe 0x8bc273819d0546) (w 0xbe617684ad05e2 0xbe417fc08101b5 0x7060e082f9895e 0x36c2de81bd0ae9))) (q (q (w 0x86427381c105f2 0x101413d826a837b 0x67411782a3081e 0xbc258817908fe) (w 0x36c040803109ce 0x6f417684ad049a 0x12bc20484b4837b 0x147412982c705a2)) (q (w 0x5cc076819d0a36 0x139c01784b102ee 0x676246822f0062 0xbb425680090176) (w 0x6720e0c1bd015e 0xbb425681c1017a 0x7220cec1bd015e 0x1840ae8099031a)))) (q (q (q (w 0x5cc0768219033a 0x139c01784b102ee 0x3e401c402f8062 0x139c10c802f0006) (w 0xc619a836a805f 0x199201cc18b01d9 0xd6c2da40f9825e 0x90c12083a6833b)) (q (w 0x7062668292837b 0x866130814b0671 0xe2120c0fb0385 0x9860e281c701ee) (w 0xe9a168c0f705f9 0xd6c1d542ed8526 0x76407981c685f3 0xcbc21d837481e7))) (q (q (w 0x128a187c18705e2 0xde2192c4a5071a 0xfa42a4832f85e2 0x87407881870366) (w 0x240828538843b 0x3bc08e8160820b 0xcfe1e184d68667 0xf2a1aec02f0c85)) (q (w 0x4ac119415382a6 0x13fc1c485208467 0x32c02082da86bf 0xfac2854041819e) (w 0xe360ef85ea85b7 0xeae32e85310561 0xcc21dfc0510c45 0x9fc1a243c381f6))))))))) (q (q (q (q (q (q (q (q (w 0x3fc04b81c684ff 0xc142e6809c81ff 0xce408e8184868b 0xf4e0988162830b) (w 0xc5c1d143e98aa6 0x10b607a85148807 0x5dc21dc17301d9 0x23c05d80da889b)) (q (w 0x92c122837088c3 0x11be00a8630848b 0x172a264c02f07ad 0xbc0f744dd859e) (w 0x139602180da83df 0x55c0db804305fd 0x139e1a4836e82af 0x13d609f814b0679))) (q (q (w 0xdbc1b883550bc9 0x142e141850c86ab 0x6205ec0bd0561 0x3ec31f81c30a72) (w 0x118405e80da8033 0xeca05ec09500a2 0x95a0e1c1a50342 0xb5c16e450d8baa)) (q (w 0x145e08c85a28a2b 0xe9a1a3c443068d 0xad60ee831d056a 0x85a18ec2530ac5) (w 0x50410b4443828e 0x7fa28dc1fd0402 0x14960a68523828a 0x108a1f9c22f07e5)))) (q (q (q (w 0x92295c14d028e 0x9e4240452f8496 0xc7c184448184f6 0xa4412382b88a63) (w 0x167a123c3a50746 0x2142e24291859a 0xafc05883830ac7 0x124c2cf829f06ee)) (q (w 0x113c20a8503091a 0xe0e2bf82e70842 0x15be1c481df0749 0xa7a2c5c34d0565) (w 0x75407645978452 0xd0a2d1c1c503b2 0xecc1db837b058e 0x16e610685da8687))) (q (q (w 0x148a2e5c27909ad 0x14341aa4523841a 0x7fc301813f070e 0x19aa1aac20d0a46) (w 0x15742bf450d8a46 0x11c23f452389a6 0x143628680ec8abb 0x1fe034829b00fd)) (q (w 0x174a2edc29b0a59 0xe42d145d3840e 0xa0e14182b28b47 0xa2222fc2c908bd) (w 0xd2419e84e70baa 0xb2c164821e8bc3 0x17ae18b83a68bcb 0x15bc2fdc61b01d9))))) (q (q (q (q (w 0xbb4201461b8c1e 0x4a40ff42ed862e 0xce230ec20d0253 0x14b2311c5250256) (w 0x14b605580a5052a 0x82c0ff81430195 0x4a610581288c73 0x14b231ec2090bb9)) (q (w 0x25c2d781c7001e 0x16be0bd85c88a5b 0xacc1138321074d 0x172619183a68643) (w 0x2aa321c0790149 0xad4125846d037e 0xe9c1d28387044e 0x8120dfc1dd0566))) (q (q (w 0x11b2102c21305b2 0x92e074818b03aa 0xc121c7c2ef071d 0x183232ec1190216) (w 0x162c2b7460d8bce 0x165c184446788ce 0x14b4004458b854e 0x14b629980bf018a)) (q (w 0xb1c17083610769 0xd860f085c885c3 0xfda2e4c0f10cf5 0x2a222ec5c908ba) (w 0xacc19083a50536 0x15cc0ab432183ba 0xf2c1f683e502a6 0x15ce10380ec82af)))) (q (q (q (w 0x192218ac315053d 0xe8615383a106f6 0xc4c18882cb08bd 0x61c1bc43138afa) (w 0x1332332c2ef08bf 0x95a176c2ed062e 0xea15ac5ab056a 0x145201dc3390282)) (q (w 0xecc1db85d5052e 0xcdc12f83b6852f 0x145601d8429099b 0x177a306c3170c19) (w 0x136c12b833d0406 0x18541c383a7037a 0xee01d84cc89b7 0x17b4266c52b01d9))) (q (q (w 0x71c18b82b501ee 0x55a15ac09503ba 0xbd4306415788f2 0x8bc178842e88f3) (w 0x130c22e84b0885f 0x54c203843302d2 0x3c412984e10776 0x12840c3842e82a7)) (q (w 0x55a22ec49701e2 0x101c20e827102a2 0x3c412984e102a6 0xfdc17185d881e3) (w 0xfcc21a84070822 0xeb422e80f105e2 0x3c62578497095a 0x190404985fd0589)))))) (q (q (q (q (q (w 0x130c32c82290086 0x8a4320415184a6 0x54e04080930546 0x55e1e284790961) (w 0x54425842e38a42 0x54625782f50c1a 0x2bc320864d01b5 0xfce14f82c50452)) (q (w 0xc142f3810d0155 0xfca086c65d0636 0x1074208825302a6 0xbd415683e109c2) (w 0x101c20e81510966 0x12bc07882e309c2 0x11da078c3e1092a 0xc34239853d0742))) (q (q (w 0x125c1dd84330b92 0x12cc15685d882a3 0x12b4270841102a2 0xd24179851482a3) (w 0x54427f83c50962 0x125407883e10942 0x9ae331826a82a3 0x22c04482e3849e)) (q (w 0x11dc15282ab0552 0x138420e8411080e 0xe861d684ad092e 0x97c076839d06c1) (w 0xcdc214812b04ba 0xbcc12ec3490aaa 0x14841e284670962 0xf840a883a109fe)))) (q (q (q (w 0xc34300415181e2 0xd041a685990566 0x614072439d8a2a 0x87c1a0813d02da) (w 0xc3413f859906ca 0x15f415382ab0c02 0xe7425a82cd05a6 0x125430684b104f2)) (q (w 0x616250849707c2 0x5bc07183dd07f9 0xb3c16482cb0622 0x15f42cc833f06c6) (w 0xd041a484b104f2 0x38e1eb84450a2a 0x7608685810039 0x12d4166857d0962))) (q (q (w 0x12cc156815301c6 0x116c29e8665030a 0x104427b83d5088a 0x13841e583d708e6) (w 0x125c1f0809f0942 0xfcc16485fe821b 0x54c2be829f0542 0x186c2d085dc82df)) (q (w 0xf84233816f054e 0x61630684b1092e 0xf34095819701d9 0xd0409e816d0672) (w 0x9fc2cc836507fa 0xaac30085a1061a 0xb34169857d054e 0x12c413c8185096a))))) (q (q (q (q (w 0x104408684950c1a 0x111427084f7083a 0x13aa09ec3e107ae 0x5b618b83490c2a) (w 0xb3c1da84ef0919 0x18f20c2c3a9058e 0x15f4153861b0c1e 0x7a40b684b1030a)) (q (w 0x16ac1418544843f 0x9fe20185a90846 0x183c1d281df01d9 0x9fc258857d054e) (w 0x7f41008537066a 0x1614160824d015e 0xdec10f84b5059a 0xbbc1bc85f30306))) (q (q (w 0x11cc20e853d027a 0x4f608683e109c2 0xd2419b824d07e5 0x87c0b784b0843f) (w 0x12cc156849702a6 0x10440788151027a 0x5be1f084e1083a 0xdfc1278185057d)) (q (w 0x8c4115808906f6 0xbbc14f82a10be6 0x4340f4849702de 0x54409e84b3055a) (w 0x138420e841101e2 0x54c00e410d87c2 0xdf42f9401d855a 0x15f4258801d05de)))) (q (q (q (w 0x116c08684b5059a 0xf8427083d70822 0x54409e84b3055a 0x954144401d81e2) (w 0x3b407785af09ea 0x136c0e581e106ba 0x16ac2118317030e 0x8342fd410d8692)) (q (w 0x4242c5413d81da 0x434250813d06c2 0x115c1f683d50822 0xdec1af837308b2) (w 0xd240b6842305de 0xf14258860d062e 0x54400e84ff0a42 0x7624b83e101e2))) (q (q (w 0x9ec1b7817b08fd 0x8cc28a40f184e6 0x4f62f38600821b 0x10ba0a8c23301d9) (w 0x7140e3818301de 0x740ee8153812a 0x11da0b6c4af095a 0x12cc0a982ad008a)) (q (w 0x12bc256801d02da 0x10cc2fa83a682db 0x11dc07783bb054e 0x77404a822f038e) (w 0x11da0b7c4ad003a 0x5bc25984ad055a 0x24179855282df 0x25406d81c7002a))))))) (q (q (q (q (q (q (w 0x111c022852d0a66 0x5600e816d02de 0x14840ee81530959 0x54e2578015003a) (w 0xd2401d824b04b9 0x54c04a832105e6 0x14841e284b109fe 0xdda00ac01d002a)) (q (w 0x14f416385990ab6 0xf5c2398583088a 0x14cc30e80088077 0xec22383f904c2) (w 0xc3404a81c50306 0x77407f813d05fa 0x5430684b1003a 0x171a01dc4af05ea))) (q (q (w 0x4f418682bf0b6e 0x5417a860d0962 0x12d416684af04a6 0xee00a81570076) (w 0x43628a810d0071 0x13dc172820507cd 0x17b422b82a701da 0xbbc1808379074e)) (q (w 0xad42588279021a 0x7140c181bf069a 0x77404a81c701ee 0x54e0ee82ec821b) (w 0x111412685bf0b31 0xe20abc3d70b0a 0x55c22383f90c46 0x3dc0e2813d061a)))) (q (q (q (w 0x4f60ee8095038e 0xc041d381c10745 0x12d40a984b1027a 0x5404a81c7021a) (w 0x43601d801d03ba 0xf1425883490569 0x5401d810d09fe 0x16cc0e3403b803a)) (q (w 0xd442d5410d8616 0x2341ec850e827b 0xb14005822b00c6 0xb2416582a1053e) (w 0x160c2068417080a 0x94c23984710776 0x62c31e850c811b 0x714046844707f2))) (q (q (w 0x740d6809f012a 0x12cc1568521002a 0xbd416882fd0076 0x7400a80ff095e) (w 0xc342cb8302811b 0x11cc22d840d0736 0x180a0a9c2f507ae 0xb820abc3530bae)) (q (w 0x15f419f82c70b0e 0xc340ab84b104f2 0x134c22d837b0736 0x1140a9415787ae) (w 0x54156808d0396 0x23601d84b30a42 0x9e4258835301e1 0x8fc33882a281e3))))) (q (q (q (q (w 0x179c2d383030452 0xbd41be8395061a 0xf5c22d82ad002a 0x14842598473081a) (w 0x23604684b50076 0xab404681cb02a5 0xec2598521002a 0x10c10d848c811b)) (q (w 0x12406d812908fe 0x254004851304c2 0x111c022853301fe 0x12bc00a801d011a) (w 0x38c1198260811b 0xddc177837d096a 0x14f40e2818306f2 0x55c25a40e388e6))) (q (q (w 0x7640ea83bd01da 0x27c04a80e30396 0x2342908015003a 0xee01d84b3055a) (w 0xd401985250679 0x25406d800904c2 0x114296853301fe 0x138c1bc4033888e)) (q (w 0x38e206853d0542 0x5404680330075 0x4fc0764015803a 0xe2412383b4803b) (w 0x6f414340338422 0x18bc12483a68077 0x9e01f802700be 0xa5c18c828502fd)))) (q (q (q (w 0xd2420482d905ae 0x2fc1e8405f81d6 0x9cc13c8564811b 0x4a605f850c81ff) (w 0xabc07680f109ad 0x54e0a78015090a 0x54c0eb85230965 0x53c00a8485055e)) (q (w 0x12320a9c5f90396 0xabc0a9816d8b36 0x54e0a78015090a 0xaf40b7c38700f9) (w 0xfea0bdc3b501a6 0xfc0bdc17b058e 0xabc07681e701e2 0x38423f80dd091a))) (q (q (w 0x53c00a848502a6 0xc7402f84ae82ff 0xeec2be843d0962 0x12841da8341058e) (w 0x5fc04681a50386 0x54c06e848d055e 0x17e40a78015090a 0x12140a980dd091a)) (q (w 0x121202fc14f002a 0x204218415389e2 0x103416382a1076a 0x3c407684730afe) (w 0x54e24282af02a6 0x394172822b0bc9 0x74421084110546 0xf5c27080a103a6)))))) (q (q (q (q (q (w 0x4e415784b302ae 0xfc0bd80ed01e2 0x123415780ed01e2 0x54c070847f01ba) (w 0x114c181403f890a 0xa8417782290142 0x11cc20880e3053e 0x11dc270845b095a)) (q (w 0xfc01983d70966 0xabc0a980dd091a 0x2d432d4033890a 0x12342508421059e) (w 0x3c4109820d05d6 0x3b4108816c807f 0x17e4246403f807e 0x17c019803f01ba))) (q (q (w 0x53c00a8485055e 0xf5c17085a48067 0xc4a01fc2af09ae 0x12c41b1816b0702) (w 0xd0418e84af0b62 0xb941cd82c70762 0x111422d843d06f6 0xf5c1dd84d30842)) (q (w 0x135c06e848d09de 0x46425980ff007e 0xea40e581db0222 0x53c00a8485055e) (w 0x36402e403f8066 0x3fc087811b038e 0x9ec258847f02fa 0x4d202ec27304f2)))) (q (q (q (w 0x2fc0fe80cf0322 0x2841cc831480bf 0xd2425885990576 0x104421e831d095e) (w 0x17c25084e10776 0xed41db837b0682 0x116c222810701d2 0xb9416482cb058e)) (q (w 0x108417580dd091a 0xfc02e82af07ae 0x53c00a84850066 0x6e423b84ac8143) (w 0x37424680a1041e 0x1741eb842105d6 0xabc01980e9007e 0xce0a78015090a))) (q (q (w 0xf4424680af0925 0x121415781e7011a 0xdec1bb403f888e 0x7f40ff818309d2) (w 0x2fc249848c8143 0x108422780a1015e 0x75c07680f105d6 0x5424282af007e)) (q (w 0x5bc31c403f888e 0x7fc076819109d2 0x2fc046812903fa 0x121401f80dd091a) (w 0x111c3028447002a 0xafc0428082807f 0xb5c11b859f08d6 0x158c15f4083855e))))) (q (q (q (q (w 0x167c14f80b1011b 0x123416e828d045a 0x105426382670106 0x10941da81850a06) (w 0x133c175837b0842 0x20e01782af0686 0x64429f804d01b5 0x2fc0fe81ff0376)) (q (w 0x374070848d08fe 0x111c00a84850106 0x76c25981170396 0xfc088811901fe) (w 0x11ac046829e809b 0x105426380730b3e 0x108421283db0a06 0x37416782eb0856))) (q (q (w 0x134101820f091a 0x44408c84b301fe 0xabc0e5803f03b6 0xfe2238015090a) (w 0x3c4050865f05d5 0xabc05f85f701da 0x1362238015090a 0x2bc04080a104c1)) (q (w 0x1764249859f095a 0xb9c2108503089e 0xabc026848d059e 0x111c01f8015090a) (w 0xd5401d8026809b 0x3b4094813f040a 0x11fc05f85f703fe 0x13406e80e1091a)))) (q (q (q (w 0xfc2238015090a 0x432013c4470c7a 0x176417784ad01ee 0x1084212850301c6) (w 0x61402f848c8077 0xbac17280dd058e 0x3a424282af0076 0xec175404d80ba)) (q (w 0x134107848d01ba 0x111c01f802700ba 0x12141578033005e 0x121a013c14f002a) (w 0x9a42c24033855e 0x103421082e5053e 0xb34223847307ae 0x9c24282af096a))) (q (q (w 0x17da01fc14f002a 0x2cc000404d817e 0x124c03180850312 0x3741fa82910706) (w 0x3b40cb804d091a 0x12d416681e9035a 0x600a8485055e 0x32c068829900f9)) (q (w 0x7fc0fe81430322 0x13607580bf0416 0x124c0c180af0a35 0x12d416683f50706) (w 0x12340758485055e 0x5401f8001009a 0x123406e8027029e 0x121401f8001009a)))))))) (q (q (q (q (q (q (q (w 0x60a78015004e 0x174088811901fd 0x88c2b58398807f 0x72c0ed81190966) (w 0xb9421284c70076 0x416682af007e 0x5401384b5090a 0x2442bd4001829e)) (q (w 0x11b40818618804f 0x3dc08a83048077 0x1360d4807e807f 0x7b202ec02f03e1) (w 0xbc0aa405f805e 0x1f6017842680e7 0x3b203fc0e70209 0x2d43104083828a))) (q (q (w 0x2361228024810b 0x802048c2ad0951 0x12ba050c12f0322 0x152c052406f80de) (w 0xd5c25040b18152 0x522059c4af095a 0x11fa065c4af05e2 0x1122068c48d01be)) (q (w 0x37612f84f504c6 0x1752070c32309f1 0x88430440e38692 0x3c61e284b081cb) (w 0x14c207bc57d0961 0xc8c1b440ff81ea 0x41620e84e08207 0x10c02381630929)))) (q (q (q (w 0x41e20882a2808f 0x1532086c5ad0611 0x170c201410f8222 0xd4c31b412983ae) (w 0x16ac0a58588826b 0xac09d8120828b 0x12bc03780cb065a 0x105c207843d005e)) (q (w 0x1b2090c5d90816 0x123400a8045017a 0x185c15782cf090a 0x8bc01784a1075e) (w 0x409040bd84a6 0xb2428783df00da 0xbc25083b905be 0x2f413b82750656))) (q (q (w 0x5e41d5806c8243 0xabc2428015008a 0xafc20c840d053e 0x128413c84b10242) (w 0x2f4129822f005e 0x32a090c677017b 0x10040ff8439023a 0x12341fb820f017e)) (q (w 0xb34167827b096a 0x4ee195802f0942 0x2f609d80bd08fd 0x2f605e81210c2d) (w 0x12ba090c25304d9 0xbc25080bd0502 0x128404c806c817b 0x1b4250413b805e))))) (q (q (q (q (w 0xe41004149805e 0x125409684630ac2 0x144c1dc80d90002 0x2401784a10136) (w 0x26e0a4813b0136 0x2f2096c0fb0615 0x128425682f30cae 0x144209dc09b005e)) (q (w 0x41f0414981fa 0x59a0a9c3b9092a 0x52403681c903ee 0x30c030809b0276) (w 0x5260a9802f0942 0xbcc09d80530179 0x3ec03640bd895a 0x15401784a105fa))) (q (q (w 0xbd4050806c8277 0xbc25080610276 0x36c0a98149017a 0x148204dc09b0292) (w 0xea050c0f10806 0xc8c1cf80ed02e6 0xe241b785ab06d2 0x12542ae80728077)) (q (w 0x3840b480ed02e6 0x142c12b84c50baa 0xe241db80f10076 0x148427f83b3070e) (w 0x5cc00a40738942 0x6f408880ed03c6 0xecc1c482570baa 0x7340e78346817b)))) (q (q (q (w 0x874059813b890a 0x5cc2578495002a 0x3b412d80dd0272 0x3242568323044e) (w 0x2f41b785ab06d2 0x3c41e283a9092e 0xecc1c38389076e 0x2ce250852109fe)) (q (w 0xc0c08f80cb0959 0x8e425082f5095e 0x3b40b984950486 0xe241db84c501c2) (w 0x2cc01d82570baa 0x3c427f85210766 0xbbc12685948197 0x4fc065855509ea))) (q (q (w 0x13142ea80e101da 0x3c4059803b04ae 0x14841d9838906f6 0x2ce27f83b7058e) (w 0x1254126855d04d9 0x3b4257817309ea 0x101c2ea80e100e6 0x142c12b84c507ca)) (q (w 0xec220843f04e6 0xe241db80f10166 0x148427f83b3070e 0x13d41f182588077) (w 0x38407685b90466 0x95c13184c50baa 0x1ce1d98389076e 0x16ac08182f302a1)))))) (q (q (q (q (q (w 0x1ce1d9838900e6 0xdd422b841d0585 0xd540fd80af0306 0xc8c17880ed027e) (w 0xdbc2d58369095a 0xb1c1d9838906f6 0xec03984af076e 0x1ce29084ff01e2)) (q (w 0x3b41aa80bf01c9 0x1cc12b84c501c2 0xe241db80f10076 0xee29084ff0766) (w 0x128410e813b061d 0x16d424a8015095e 0x4e409f817301ba 0xc8c11380ed04b6))) (q (q (w 0x16ac1b480c9095a 0xec24b80bd06de 0xedc1bd8389070e 0x13fc1d485210766) (w 0x137201dc0f1078a 0x80c0f783f1083a 0x13fc108848d016a 0xda409a832301da)) (q (w 0xec07884ff0a42 0x112c26283a480e7 0xae2059c1a70342 0xe1c00a83a7037a) (w 0xdac30a81770222 0x3c427f85210646 0x11542028650817b 0x11c25782f106ea)))) (q (q (q (w 0x142c23f85e1030e 0x13fc290837b070e 0x582064c27301e2 0x78c00a862708de) (w 0x3241d884c5074a 0x50407380b3035a 0x834250814706d6 0x1484078852b095a)) (q (w 0x1472064c4ff0076 0x121405a822f055e 0xb1c26283a503ba 0x12b410684a10762) (w 0x123429080f10a56 0x125c27f803b0426 0x101c09040cb8192 0x12bc17882fb086a))) (q (q (w 0x11fc2f080ef008e 0xe1c1cf850b0c32 0xc3406484970196 0x834295836b095a) (w 0x9cc0788141028e 0x148427f803b0166 0x11c05e80ec808f 0xec27f85210166)) (q (w 0x71404a8246808f 0x112c2508073092e 0x8240d381a10336 0xda409a832301da) (w 0x1484078803b008e 0x19541b8403b89fe 0x94c20f40478646 0x125c16382af010e))))) (q (q (q (q (w 0x6840eb8485076a 0xd24257852103be 0xd7c27f803b01e2 0xa9c19684ac80e7) (w 0xd7c03983a50142 0xd2425783410a42 0x1ce27f803b01e2 0x21e11483030759)) (q (w 0xd2425782730b9d 0x101401d84ff01e2 0x286157829f081e 0x4241b9830509e5) (w 0x284023837106f6 0x12bc14f840b0a92 0xd4c03980ed0646 0xd2417a82af0a42))) (q (q (w 0x21c27f803b01e2 0x3b4191834905ea 0xec27f835300e6 0xd82023c52101e2) (w 0x11c24240878566 0xd4403980ed010e 0x13fc01d80f106a6 0x6841da403b8a42)) (q (w 0x1ce2ed80a8808f 0x3b2043c3170bcd 0xec26a40a1828e 0x2f61a482568167) (w 0xc0a064c1730ccd 0xc12065c5a70472 0x27604e84cb0b9a 0x11c206ec4110549)))) (q (q (q (w 0x10141dd40e1879e 0x3c617a80ca81cf 0x15ca081c5770775 0xc6c1b8411f8416) (w 0x5e00b8234826b 0x3e2064c52b0191 0xbaa07cc14d0296 0xec1eb413984f2)) (q (w 0x4fe02880da8277 0x5a0a0c05102c9 0x4d40b283070472 0x40a00bc31b01ea) (w 0x39c1fb410384a6 0xf0416a84d4826b 0x41e08384e08293 0x10440a6c03b09c1))) (q (q (w 0x54e01d847282a3 0x6020aac64d0a51 0x12e29c81670096 0x1f20abc03b08e1) (w 0x5dc319407d830e 0x58c08484de82d7 0x83c23a416d825e 0x4ce099866082df)) (q (w 0x1382070c03b01c1 0x20bdc03b0136 0x4bc19c40018076 0x5fe13e826e82fb) (w 0x8f20c2c0eb0a09 0x5e41b8418981fa 0x9e0ea80268317 0x5f209cc3c50271))))))) (q (q (q (q (w 0x5dc00b40f981f2 0xdac180833a802f 0xd2c31380350c96 0xd60b9812702c2) (w 0x12440bec3c50b95 0xdbc2ac833c832f 0xd2c093803502e6 0x154c10c8162806b)) (q (w 0x18ac08a86328337 0x66e0cd862c822b 0x592084c10909a1 0x12a006c00f001a) (w 0x7c02c400f8262 0x68c053404b809e 0x414037404f8156 0x155c32440598076))) (q (q (w 0x1be2a483ef03de 0x11ea023c1a5008d 0x4162bf84d7059e 0x16220d6c0f30b45) (w 0x135a0dcc42304ca 0x46c29741bb855a 0x29e03a80a68237 0x71c0e481190071)) (q (w 0x6fe0028570837b 0xcf20e0c0e90ad9 0x3f41a241c78696 0x25c0df41cd8c9a) (w 0x6e00d82fc812f 0x150c06d41bf8616 0x4320e7c0550126 0x194a086c04302ba)))) (q (q (q (w 0x16441d141d187fe 0x5220e9c12f06b6 0x38c05e414984f2 0x38e0ee81c4817b) (w 0x5c0b5831b0061 0x51418b80ca8063 0xc60bb80308197 0x139a0b5c0950c7d)) (q (w 0x2fc31240bd817a 0x51c17c4177840e 0x3ec0b0824103f6 0x137c0c88060838b) (w 0x1544004419181f6 0x4bc0c881c483c7 0x436186810c8323 0x142404c80610a51))) (q (q (w 0x26409885bc8133 0x39c0bf40998a12 0x11fc11c836d0962 0x10c0288229046a) (w 0xe5c19a81650a4e 0x79c28b81090232 0x15d431d864f0332 0x26c01d83930ad2)) (w 0x27c0c8809901f6 0x213 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1499183),(5,1540414696908734471),(6,96768768417927),(7,72544219934816898037104779),(9,96768768532615),(10,1425561),(11,1085494518957334697),(12,1040432681274704047),(13,1040455772092547223),(14,98967926169768),(19,100617461899411),(23,516155),(24,1085496718316134569),(25,126454038577241),(26,132506923163821),(28,842273747646120104),(29,129),(31,1040455771018895529),(32,76170148901971942800785553),(34,12416393279),(35,139102986379445),(36,84672462856331),(37,53199193202678539496857735),(38,134700644655253),(39,972877035583225992),(44,15703982106),(46,1414162721943142426),(47,1414163272303001642),(48,11745247375),(50,1751928294405693446),(51,65289816507438526236926088),(54,12550848575),(55,15385724089129729712154),(57,74054676273596627674144918),(62,576493191587774490),(63,69519950035413761118060678),(65,130304208887976),(66,576509134774730781),(67,1121528813870399705),(70,8892123369431062618246),(72,136351924822074),(75,837770147750158471),(76,1058472918307455151),(77,63),(78,9150666051479267565734),(80,103915929870504),(83,7969700589106730524808),(88,55616786497414924738887814),(89,50582904094752),(94,1139543212648005808),(96,9335151511563211866284),(100,9187564043223696793773),(101,1121528813870399661),(104,10470162465),(110,28790276118),(112,7785136178),(113,1121496924475826326),(114,14832705692),(115,22482518078),(120,128658431598801),(121,824254950418882710),(123,131947570069566),(124,1058470169796796589),(127,1121523314097250473),(129,576520133112479786),(130,5756032739718371721248),(131,576509135513174038),(132,8671010146774470828057),(134,100953829130816940810248272),(135,837770147884556457),(137,6789199049178161004692),(138,1040455770481967273),(141,128102769434758),(143,103916399558813),(144,183625623142414),(146,1085463729074913426),(148,9187564043223428407462),(150,1040455772025577647),(153,129205234262155),(154,576519583088377918),(155,124806315221163),(156,193521630511136),(157,3383358),(158,9335174030110903369933),(159,96217603424401),(160,96768768655505),(162,1121528813870252205),(164,563012079989293085),(166,3506238),(168,2809918),(169,3440702),(170,8523413676186657964167),(171,3407934),(181,1040432681274695833),(182,1058448728514699406),(183,139100771729565),(187,1058448728917401757),(189,428),(190,62128313057312),(191,1504264402646474766),(194,1139513522277163178),(196,1040455772226838663),(197,1085495067505189009),(200,1058472918575931567),(201,6862977020473640075402),(203,8855139765305127206940),(205,9298240006267967234218),(206,846779546699481258),(214,6899906538517992513686),(215,1040455770549117063),(216,96768768524427),(218,4722645736836559159318),(220,1121528813870227632),(221,576527278126120992),(222,8597025012095827361942),(223,127008760971415),(224,131953543487632),(225,139104060121269),(227,1085496716369961130),(230,9150666051479267565703),(231,837765748428578951),(232,12359895052267089690641),(233,9187537022175688433839),(241,1058470167649075334),(252,788223954242453654),(295,378343605217148934),(296,1139539913509036205),(299,1139540462124204220),(309,1558429095485325382),(320,1058470169796796554),(329,138554908549300),(344,828762948495360138),(345,136903761952921),(365,15532437765679623749654),(369,856755455775319758842397605894),(372,1085496717980590253),(382,127008760971398),(383,10335928343),(402,8634112156670852808718),(403,1058444880224018600),(407,203416832630834),(408,130303873360038),(409,96768767647783),(428,1053944579802652841),(429,102816753819818),(430,1396148323836420134),(450,102816283992218),(454,136901614207129),(455,127004733890631),(470,1884231),(477,28455206974),(478,563016479780880440),(479,132502896590993),(481,1067480117562171565),(483,213856219643910),(484,8633913992245169733770),(488,102816753819802),(489,1058442681200525451),(490,3547451),(499,1278045),(500,1058470169058599051),(501,3449143),(503,3416379),(506,68725382823968),(514,3481935),(515,3514703),(518,3449175),(520,3514711),(523,3416411),(525,102814606057614),(526,3514715),(534,1121523315976298665),(539,837770147146154130),(541,1085466478122492072),(545,1135011022027235484),(550,132503232192687),(552,84122774159498),(559,203416228290615),(560,86321931640974),(562,16912711773),(564,139102986403949),(576,16107307089),(577,138548129792081),(590,136351656386614),(612,27717009467),(613,127008760971407),(614,9187564043223831052456),(620,4722848424659320815654),(623,1058448728514674830),(626,10335993871),(630,1044962122311065775),(637,86322065850502),(638,10537361542),(640,1040432131049119914),(643,1139544862318485692),(644,1040432131183337622),(647,213310893555784),(648,102814404690054),(652,70374918701082),(655,9298280537558256320614),(660,1040432130981970062),(661,1121528813870096557),(666,132505715417264),(667,129206173802669),(668,96768768655499),(669,1245273),(670,3449203),(672,136351858475181),(675,3039543),(676,3416435),(679,842273197286178962),(680,129207784136843),(684,14027415690),(687,103915594293390),(691,9334894774494990557352),(692,127006076756103),(695,1139547609419391129),(700,14564253830),(702,62128581705790),(705,70375925579838),(706,8389214270),(708,1121528813870252208),(710,12483739711),(711,8523206506205483950226),(713,102265051127866),(718,9150508399648887193748),(723,127558852821192),(733,100615448510598),(736,22951682073),(738,378343605150040070),(742,128104850071694),(743,183625623142470),(744,842273197621723275),(745,1103484725190959258),(753,136905572950073),(755,127558852821209),(756,1139539913106604205),(757,1121528813870317752),(759,851283145991192733),(760,1139547609687875765),(771,900817241917956230),(773,2031705),(775,1121523315305160857),(776,707149264137044102),(777,1139547609419415733),(780,837770698043064486),(783,102816485294234),(786,1058449279075868826),(787,1085463729074946190),(788,8486322025257252274310),(790,129207784259722),(792,1049465169229701254),(793,1040428282691272873),(794,103366643761299),(798,139100906021032),(799,1040432681274695830),(801,6789217056979600720008),(802,1040450824424702118),(803,1139544860371943580),(804,203417436250167),(814,127008761127081),(821,1139547061005811892),(822,6936818041062713122950),(823,842272098110234792),(825,7969822201690302128264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2061010,get4 s2061010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2061010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1114202810d06c9 0x5a413e84c90776 0x5c4258810d88fe 0x49c0c98161089a) (w 0x63430c81db01da 0x3ec04d803b000e 0x12cc0c880990942 0x3c15840078212)) (q (w 0x3a407581d70252 0x4242598007032a 0x1e0c8809901f6 0x12c429481710219) (w 0x634226801d01da 0x264250809b0076 0x3e24a8191021e 0x3ec0078095086d))) (q (q (w 0x12540c88007090a 0x6640ec8326801f 0x1214007801902c2 0x125404c80fb000e) (w 0x12bc1298270800f 0x12540968229000e 0x26c01d83bb080a 0x3e00382f50086)) (q (w 0x3c1e4800305f9 0x125400382f501f6 0x19b401f8012801f 0x7cc0fb8039037a) (w 0x13b407d800f0246 0x3e24a800705ea 0x4b4007801b0a11 0x125407d800705ea)))) (q (q (q (w 0x3c0298528801f 0xbd40aa85bb092a 0x4e24a800f000e 0x12c423f81d102fd) (w 0x664076844d02e2 0x5a4009863f0a12 0x14a40b081150086 0x4b41868229001e)) (q (w 0x3ec01d82f509da 0x1232007c007092a 0x40074013816a 0x3e07385ce8003) (w 0x55a00cc20f08d1 0xccc02f401b882e 0x93c15f403986ba 0xb24165850e807f))) (q (q (w 0x17e093819a8087 0x2660ba817101d9 0x61c05782ff0369 0x39e01d802f00fa) (w 0xb9a084c03b05d5 0xec0da410d8076 0x45601d83ba821f 0x1362094c03b0b05)) (q (w 0xec042412d8076 0x55601d8518810b 0x40a03ec03b00f9 0xec09a41038076) (w 0x41e01d8106826b 0x6ea082c03b0209 0xec00741698076 0x1e0a78006801f))))) (q (q (q (q (w 0x2ca01dc3eb02a5 0xec0db414f859a 0x5c616d81528077 0xc02981310c51) (w 0x5fe081849a8007 0xa8205ac0b502a9 0x6360a68411054e 0x5020a8c1510541)) (q (w 0x1fa0a0c0f502ea 0x12c0b281630b1e 0x1912025c0ed0132 0x37c23e407f8476) (w 0x1841e940df8916 0x40600480e90202 0x12820bac04d0151 0x35402041918c92))) (q (q (w 0x184c1c581a70152 0x118402583a500f2 0x541d380510b9a 0x89412b83908083) (w 0x12e1d285eb050e 0x1ce04a807301c5 0x19a071c17501b5 0x19e14d80a30352)) (q (w 0x20c318804b00b5 0x157c0b181650286 0xe9c2e680ed0132 0x2b4011809300e6) (w 0x5402880e300ce 0x14f40c84023874a 0xdec04d8153092e 0x67c0d381fd074a)))) (q (q (q (w 0x1cc07180d50046 0x8e00a8051074a 0x3da025c41b0011 0x52202dc09b08ca) (w 0x12ac24584a701be 0x1ce16780b480cf 0xbc25982ad0779 0x28e0e581df0107)) (q (w 0x3ec17e800705e9 0x1612003c0150ad2 0xbc198833d049a 0x151c22f40ad824e) (w 0x2b4077849706ba 0x49c01a819b05de 0xbc09484af01da 0x28c003808303c2))) (q (q (w 0xfa041c0150396 0xaa420b80b70116 0x55c0aa810f0556 0xfe0c3802f0afa) (w 0xdfc14f85c5057d 0x103420b80b70116 0x55c0aa810f01c2 0xab40c3802f02a6)) (q (w 0xc407681df0982 0x72c01f84bf006a 0x28e0178129097a 0x127c041c2cd0105) (w 0x4740734007800e 0x35c00480fd02ce 0x34c067802d0176 0xb1c0e581a10346)))))) (q (q (q (q (q (w 0xb600a80a308ca 0x59432e801d02cd 0x117c07782ef0996 0x54c1f5853d0366) (w 0x1c0c38083005a 0x121400a802f0396 0x3c42c440078942 0x5fa016c317017a)) (q (w 0xd3c070864903d6 0xed41db837b0682 0xbc0a9853d0406 0xb1c01f84968107) (w 0x132a041c4b10106 0x28e0b28161026e 0x72c0ee808301d9 0x12c2041c1e103be))) (q (q (w 0xfe1638497007e 0x3b40a58147076e 0x125c0c38038815b 0x54c0ab83eb07de) (w 0xbc0e58083015a 0x7840ef81dd002a 0x10ec266802c8073 0x540ef81e10072)) (q (w 0xb600384a1090a 0x41c1f5835d0939 0x13c040802f02a6 0x179c0778229047e) (w 0xbd418283030b4e 0x6940e1850706ce 0x5cc07681d50342 0xe608880150396)))) (q (q (q (w 0x72c0ea803f008d 0xf0c0a3866a807f 0xe401f81e501da 0x3b201cc0150222) (w 0xfe0ec80fb0146 0x18cc1ac83350cd5 0x13e01f81e50cba 0x3640048579014d)) (q (w 0x59429c830900aa 0x8540858119022e 0xfc00a854103ca 0x27201fc015009e) (w 0xa2a027c161066a 0xca42d34083851e 0x2ec0b180e5066a 0x404047807101ae))) (q (q (w 0x54060804f01fa 0x12ba027c0eb01d2 0x20c02780bd0252 0x6640e181a3058e) (w 0x7540d08047034a 0x12140178039007e 0x1e00384a1005a 0x1974319812f05e9)) (q (w 0x4bc02c402d8222 0x541e8835b015e 0x7dc294402f808a 0x110c0ce40398a12) (w 0x159c01fc66f02c6 0x2fc06a80d70072 0xe60178015005a 0x32406884810165))))) (q (q (q (q (w 0x119401f821700a2 0x7940ff80450c7a 0xe400a802f005a 0xbc00a802d0bde) (w 0x140201fc03903fe 0xb40ff803f0142 0x19bc01c802f002a 0xb600a802d005e)) (q (w 0x4cc0958559038d 0x514065852b05ea 0x1c0168484805f 0xb604d813a800f) (w 0x12fa01cc10d0842 0x9cc241851f0316 0x3b40a08480807f 0x541d382b3027a))) (q (q (w 0xc7c076404584e6 0x42401f85f1008a 0xb3401684210272 0x5417b8039058e) (w 0x5f41fa84be805b 0x48c01781850136 0xb600a816b005a 0xbd40e9803101d9)) (q (w 0xbc2f58317010e 0x8e0208022805f 0x60c1f3816f0969 0xdec0a780b301c2) (w 0xe94011809b0902 0xbc0b5802d054e 0x1540b6402d802a 0x3fc216857905ea)))) (q (q (q (w 0x5a017c0150c1e 0x174200bc03105ea 0x1ec15b4031818a 0xc2c00880a50156) (w 0xbd404980fd0312 0x7e430f4039802a 0xbf400480c3011e 0x5ac01680310072)) (q (w 0x49201cc2f5002a 0x1600280ed01fa 0xe142a7806b0149 0x189c04680d701b2) (w 0x3b40918173077e 0x5c0b58039000a 0x3f426f4005802a 0x187c06b80c30012))) (q (q (w 0x1401a812f01da 0x540b58031002e 0x3f426f82f4800b 0x60201cc055039a) (w 0x58402881470226 0xfe00a812f09be 0x3b429b859d04b1 0x804035803f01ea)) (q (w 0x30c04786350c3e 0xfe00a812f0012 0x12cc240806d02d1 0x23c288801500a2) (w 0xb400280390012 0x1600a816b0062 0xb600a80310095 0x184068811f0c69))))))) (q (q (q (q (q (q (w 0x3f4016805102be 0x16a016c01501ea 0x13403d82a70c8e 0x29405580bf03ea) (w 0xbc00880db003a 0x6fc17e816502ce 0xb4265809d0616 0x1400a816b05ea)) (q (w 0x189401785ee8023 0x35c01f80d10382 0x137c0b0805500a2 0xc4008812f000a) (w 0xa4a016c01502d6 0xe8c1d381d30c7a 0x3f4004803f0c6a 0xa0401680f50602))) (q (q (w 0x5ac0188011025e 0x5dc0684011802a 0xd409780ed077e 0x187c2f781fe805b) (w 0xbe1df80d1017e 0x63c030845101b5 0x174c03c82070356 0x2201ac015017e)) (q (w 0x1440bc841b035e 0x48c076803501a2 0x5c01682f5005e 0x5ac01880050022) (w 0x160038485002a 0x4606d80810075 0x5ac2c680730919 0x27c0028007002a)))) (q (q (q (w 0x29403f8606802f 0x57403080750152 0xb600a805501b2 0x3bc07e84fd0021) (w 0x61c00b802d02ce 0x1c00a816b0b1a 0x5ac24b809f000a 0x128404f8007002a)) (q (w 0xbd2008c09f000a 0x5e00482fd0262 0xb604f80050941 0x2ac03c80210039) (w 0xe3c1bc401d8152 0xf542098459053e 0xa9c24b818700ba 0x31c00e80168043))) (q (q (w 0xdc01080a900d2 0x1c0b580db015e 0x56408e809f000a 0x5a00ec01502b6) (w 0xb400e808f0126 0x4600a801102b2 0x2042c68171092d 0x27c003816b000a)) (q (w 0x23c049801701de 0x15bc255401d802a 0x94c15380910b0a 0x163c09884a502a2) (w 0x24c00b801d0012 0x5ac2c68081011e 0x27c0028007002a 0x2ac006811a802f))))) (q (q (q (q (w 0x5ac01183a70022 0x3604f8007002a 0x2aa00ec0170c16 0x3f40b28011003e) (w 0x27c003801500aa 0x8e06881048043 0x2a40d8800900ea 0x5ac2c68011003a)) (q (w 0x27c0028007002a 0x2200ec0170042 0x36c054803700d2 0x54010801d00a2) (w 0x7600b809f000e 0x474057807d0941 0x29408d83088043 0x118403a805102be))) (q (q (w 0x1634011402d802a 0xa9c24b8021027e 0x14003816b003a 0x8e00a8017013e) (w 0x8c0d8802d0011 0x15e4010813f0022 0x7424b8017000a 0x27c003801502d6)) (q (w 0x7c32181ce803b 0x3f40b280110132 0x5400b801d00aa 0x5e04f8005000e) (w 0x7602a80fd02cd 0x122200fc46109f5 0x164c167846500de 0x860ab8155058e)))) (q (q (q (w 0x163406d80af003e 0x862c68020803f 0x4e01080130941 0x934163801b057d) (w 0x15c004803d019a 0x540b1818d0ce6 0x23c06a801300f2 0x4404c801f0102)) (q (w 0x1c0b5858d02c6 0x5c00e809f000a 0x14c3084013802a 0x5402880d90162) (w 0x163404281968037 0xadc0dc8226803f 0xa54250801f0a6a 0xab400f4021854e))) (q (q (w 0x3b417a85e900ce 0x12cc12c830300ee 0x884072823f0012 0x2ac08d808d004a) (w 0x6c0688021001a 0x36400886330162 0x74009805300a2 0x140b5858d002e)) (q (w 0x1604f8015000e 0x104424b85c10909 0x6000800502f6 0x178a002c0dd0299) (w 0x384087815106f6 0x1c0328042800f 0x126425c82c50242 0x105c2028231053a)))))) (q (q (q (q (w 0x55c08a800f026a 0xab4094825305be 0x382003c09b0556 0xe340c383a506f6) (w 0x18b414081270946 0x121c25b84b90006 0xe04d800105e6 0x22c20b840505c5)) (q (w 0x140ab81150112 0xab41538003045e 0x1c15482af0556 0xe24b809b0002) (w 0xe00180150a75 0x40a002c0310501 0x2e401583250032 0x12ec24783c70052))) (q (q (w 0xb1c2c282cf0086 0x2c20e82c50252 0xa7c1158253080e 0x26c25b814d0822) (w 0x2c14e826a8017 0x1074162840700c6 0x26c25b8253029a 0x25427281208017)) (q (w 0xa84003803305be 0x107416280af0016 0x53409484070822 0x1e04d84b704a6) (w 0x4b2005c09b02ad 0x94402f400d8136 0x10441d6829e801f 0x14ec000801182f6)))) (q (q (q (w 0x1404a81ac8027 0x602002c013002a 0x3cc1f485510092 0x9c0048013012a) (w 0x4c04a80f301da 0x4179800f012e 0x12004c013002a 0x60c197400581f2)) (q (w 0x1840f180da801f 0x25c17480ed004e 0x3cc00082f30012 0x140098015012a) (w 0x41798013002a 0x3bc00781c8800b 0x1c0098095001a 0x1c11784af0002))) (w 0x2c2a480050002 0x40018010800b 0xa 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h111 h119 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s2061010 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1499 u95 95) u125 125),Z3682,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z512,(R u48 Z2031 48),Z3914,Z512⟩,⟨(R Z964 u81 81),Z2624,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1234 u96 96),(R u57 Z2969 57),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z175,(R u98 Z1735 98),Z3758,Z175⟩,⟨Z571,(R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59),(R (R Z4050 u32 32) u96 96),Z571⟩,⟨(R Z1044 u17 17),Z2690,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u82 Z1325 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z288,(R u98 Z1836 98),Z3809,Z288⟩,⟨Z650,(R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61),Z4167,Z650⟩,⟨(R u82 Z1107 82),Z2753,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R u63 (R u48 Z3267 48) 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z406,(R u98 Z1937 98),Z3861,Z406⟩,⟨(R u48 Z795 48),(R u48 Z2448 48),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2880 u55 55),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1440,Z3496,Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1533,Z3716,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 Z528 43),(R (R Z2059 u103 103) u112 112),Z3944,(R u43 Z528 43)⟩,⟨(R u82 Z997 82),(R (R Z2645 u119 119) u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1256 u17 17),Z3004,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),Z1746,Z3763,(R u1 Z205 1)⟩,⟨(R Z614 u80 80),(R u48 (R u43 Z2224 43) 48),Z4063,(R Z614 u80 80)⟩,⟨Z1057,(R Z2699 u114 114),Z1057,Z1057⟩,⟨(R u82 Z1334 82),Z3177,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1840 98),Z3829,(R u79 Z328 79)⟩,⟨Z694,(R u48 (R u45 Z2330 45) 48),Z694,Z694⟩,⟨(R u82 Z1114 82),Z2781,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3318,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u39 Z1959 39),Z3875,(R u65 Z437 65)⟩,⟨(R u82 Z907 82),(R u48 (R Z2459 u47 47) 48),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1182,(R (R Z2906 u119 119) u128 128),Z1182,Z1182⟩,⟨Z1447,Z3574,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1545,Z3722,(R u65 Z118 65)⟩,⟨Z541,(R u98 Z2154 98),Z3957,Z541⟩,⟨(R u82 Z1007 82),Z2664,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1273,(R (R Z3016 u114 114) u121 121),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z231 65),(R u43 (R u39 Z1764 39) 43),Z3787,(R u65 Z231 65)⟩,⟨(R u45 Z625 45),(R u48 Z2242 48),(R (R Z4075 u32 32) u96 96),(R u45 Z625 45)⟩,⟨Z1065,(R (R Z2724 u55 55) u61 61),Z1065,Z1065⟩,⟨Z1358,(R (R Z3224 u125 125) u128 128),Z1358,Z1358⟩⟩,⟨⟨(R u79 Z334 79),(R u39 Z1855 39),Z3835,(R u79 Z334 79)⟩,⟨(R Z721 u80 80),(R u45 Z2339 45),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1132,Z2793,Z1132,Z1132⟩,⟨Z1410,Z3333,Z1410,Z1410⟩⟩,⟨⟨Z455,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3882,Z455⟩,⟨Z935,(R u57 Z2499 57),Z935,Z935⟩,⟨Z1211,(R (R Z2910 u119 119) u128 128),Z1211,Z1211⟩,⟨(R Z1473 u61 61),Z3595,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1566 63),Z3737,(R u65 Z128 65)⟩,⟨(R u79 Z550 79),(R u98 Z2161 98),Z4044,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),Z2679,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R Z3094 u59 59),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1826 98),Z3803,(R u65 Z238 65)⟩,⟨(R u45 Z638 45),(R (R Z2271 u107 107) u112 112),Z4156,(R u45 Z638 45)⟩,⟨Z1076,(R (R Z2748 u119 119) u125 125),Z1076,Z1076⟩,⟨Z1369,(R u63 Z3236 63),Z1369,Z1369⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3841,(R Z400 u80 80)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2375,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1156,(R Z2802 u114 114),Z1156,Z1156⟩,⟨Z1428,Z3422,Z1428,Z1428⟩⟩,⟨⟨Z497,(R u48 (R u39 Z2019 39) 48),Z3886,Z497⟩,⟨Z960,(R (R Z2615 u55 55) u59 59),Z960,Z960⟩,⟨Z1218,(R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61),Z1218,Z1218⟩,⟨(R Z1494 u95 95),Z3632,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,Z3683,(R u65 Z24 65)⟩,⟨(R u43 Z516 43),Z2053,Z3917,(R u43 Z516 43)⟩,⟨(R Z966 u81 81),(R (R Z2641 u119 119) u123 123),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1235,(R u57 Z2971 57),Z1235,Z1235⟩⟩,⟨⟨Z185,(R u98 Z1736 98),Z3759,Z185⟩,⟨Z593,(R (R (R u43 Z2195 43) u47 47) u59 59),Z4059,Z593⟩,⟨Z1051,Z2691,Z1051,Z1051⟩,⟨(R u82 Z1328 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3817,Z300⟩,⟨(R u79 Z656 79),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u82 Z1108 82),Z2755,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z3270 48) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1942 98),Z3863,(R u1 Z417 1)⟩,⟨(R (R Z798 u15 15) u32 32),(R u48 Z2452 48),(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2883 u55 55),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1441 u96 96),Z3517,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1534,Z3718,(R u1 Z99 1)⟩,⟨(R u43 Z532 43),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3945,(R u43 Z532 43)⟩,⟨(R u82 Z998 82),(R (R Z2646 u119 119) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1262,Z3007,Z1262,Z1262⟩⟩,⟨⟨(R u1 Z211 1),(R u43 (R u39 Z1751 39) 43),Z3764,(R u1 Z211 1)⟩,⟨(R Z616 u80 80),(R u48 (R u43 Z2228 43) 48),Z4064,(R Z616 u80 80)⟩,⟨Z1058,Z2700,Z1058,Z1058⟩,⟨Z1337,(R Z3199 u61 61),Z1337,Z1337⟩⟩,⟨⟨Z329,(R u98 Z1841 98),Z3830,Z329⟩,⟨(R Z718 u80 80),(R u48 (R u45 Z2331 45) 48),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u82 Z1115 82),Z2783,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1394,Z3325,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3876,(R u65 Z440 65)⟩,⟨(R u82 Z910 82),(R u48 (R Z2460 u47 47) 48),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1186,(R (R Z2907 u119 119) u128 128),Z1186,Z1186⟩,⟨Z1452,Z3575,Z1452,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1546,Z3724,(R u65 Z125 65)⟩,⟨(R u79 Z543 79),(R u98 Z2157 98),Z3960,(R u79 Z543 79)⟩,⟨(R u82 Z1008 82),Z2665,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1285 u81 81) u121 121),Z3071,(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z1765 39),Z3789,(R u65 Z232 65)⟩,⟨(R u45 Z627 45),Z2265,(R (R Z4077 u32 32) u96 96),(R u45 Z627 45)⟩,⟨Z1069,(R (R Z2726 u55 55) u61 61),Z1069,Z1069⟩,⟨(R Z1363 u59 59),(R (R Z3225 u125 125) u128 128),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 Z340 79),(R u45 (R u39 Z1866 39) 45),Z3837,(R u79 Z340 79)⟩,⟨(R Z723 u80 80),(R u48 Z2341 48),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1151 u55 55),Z2794,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1414,Z3335,Z1414,Z1414⟩⟩,⟨⟨Z460,Z2011,Z3883,Z460⟩,⟨Z948,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z948,Z948⟩,⟨Z1212,(R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61),Z1212,Z1212⟩,⟨Z1478,Z3596,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u63 Z1568 63),Z3738,(R u65 Z129 65)⟩,⟨(R u79 Z555 79),(R u98 Z2163 98),Z4045,(R u79 Z555 79)⟩,⟨(R u82 Z1012 82),Z2680,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),(R Z3096 u59 59),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1827 98),Z3805,(R u65 Z239 65)⟩,⟨(R u79 Z645 79),(R (R Z2272 u107 107) u112 112),Z4157,(R u79 Z645 79)⟩,⟨(R u18 Z1083 18),(R Z2749 u119 119),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1370,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z1370,Z1370⟩⟩,⟨⟨(R Z403 u80 80),Z1905,Z3858,(R Z403 u80 80)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2376 u109 109) u112 112),(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1158,(R Z2804 u114 114),Z1158,Z1158⟩,⟨Z1429,Z3458,Z1429,Z1429⟩⟩,⟨⟨Z501,(R u48 (R u39 Z2020 39) 48),Z3896,Z501⟩,⟨Z961,(R (R Z2616 u55 55) u59 59),Z961,Z961⟩,⟨Z1224,Z2965,Z1224,Z1224⟩,⟨(R (R Z1495 u95 95) u125 125),Z3639,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1507,Z3684,(R u65 Z25 65)⟩,⟨(R u43 Z521 43),Z2056,(R (R Z3925 u32 32) u96 96),(R u43 Z521 43)⟩,⟨(R Z967 u81 81),(R (R Z2642 u119 119) u123 123),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1236,Z2977,Z1236,Z1236⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1739 98),Z3760,(R Z190 u66 66)⟩,⟨(R Z612 u80 80),(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z4060,(R Z612 u80 80)⟩,⟨Z1052,(R Z2696 u114 114),Z1052,Z1052⟩,⟨(R u82 Z1329 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1838 98),Z3826,(R u39 Z307 39)⟩,⟨(R u79 Z658 79),(R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u82 Z1109 82),Z2767,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z3272 48) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1943 98),Z3866,(R u1 Z423 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 (R Z2456 u47 47) 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2884 u55 55),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1442 u96 96),Z3543,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1535,Z3719,(R u65 Z115 65)⟩,⟨(R Z533 u15 15),Z2117,(R (R Z3946 u32 32) u96 96),(R Z533 u15 15)⟩,⟨(R u82 Z999 82),Z2647,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1264,Z3010,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z225 65),(R u39 Z1752 39),Z3784,(R u65 Z225 65)⟩,⟨(R Z617 u80 80),(R u48 (R u43 Z2229 43) 48),(R (R Z4073 u32 32) u96 96),(R Z617 u80 80)⟩,⟨Z1063,(R (R Z2721 u55 55) u61 61),Z1063,Z1063⟩,⟨Z1341,(R Z3200 u61 61),Z1341,Z1341⟩⟩,⟨⟨(R u79 Z331 79),Z1852,Z3831,(R u79 Z331 79)⟩,⟨(R Z719 u80 80),(R u48 (R u45 Z2332 45) 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u82 Z1120 82),Z2787,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1397,Z3328,Z1397,Z1397⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3880,(R u65 Z446 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2461 48),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1189,(R Z2908 u119 119),Z1189,Z1189⟩,⟨(R Z1469 u61 61),Z3579,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1547 u96 96),Z3733,(R u65 Z126 65)⟩,⟨(R u79 Z544 79),(R u98 Z2158 98),(R (R Z4019 u32 32) u96 96),(R u79 Z544 79)⟩,⟨(R u82 Z1009 82),(R Z2671 u50 50),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1286 u81 81) u121 121),(R Z3092 u59 59),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3791,(R u65 Z233 65)⟩,⟨(R u45 Z628 45),Z2269,(R (R Z4078 u32 32) u96 96),(R u45 Z628 45)⟩,⟨(R Z1070 u81 81),Z2733,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1364 u59 59),(R (R Z3226 u125 125) u128 128),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R u45 (R u39 Z1867 39) 45),Z3839,(R u79 Z343 79)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u48 Z2345 48),(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R Z1153 u55 55),Z2795,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1423,Z3339,Z1423,Z1423⟩⟩,⟨⟨Z486,(R u48 (R u39 Z2013 39) 48),Z3884,Z486⟩,⟨Z950,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z950,Z950⟩,⟨Z1214,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1214,Z1214⟩,⟨Z1481,Z3613,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z1571 63),Z3739,(R u65 Z130 65)⟩,⟨(R Z562 u107 107),(R u43 Z2179 43),Z4048,(R Z562 u107 107)⟩,⟨Z1023,Z2681,Z1023,Z1023⟩,⟨(R u82 Z1322 82),Z3111,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z244,(R u98 Z1828 98),Z3806,Z244⟩,⟨(R u79 Z646 79),(R (R Z2274 u107 107) u112 112),Z4161,(R u79 Z646 79)⟩,⟨(R u18 Z1089 18),(R (R Z2750 u119 119) u125 125),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1375,(R u63 Z3265 63),Z1375,Z1375⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1932 98),Z3859,(R Z404 u80 80)⟩,⟨(R u48 Z790 48),(R (R Z2377 u109 109) u112 112),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1161,(R Z2805 u114 114),Z1161,Z1161⟩,⟨Z1430,Z3475,Z1430,Z1430⟩⟩,⟨⟨(R Z509 u66 66),(R u39 Z2021 39),Z3902,(R Z509 u66 66)⟩,⟨Z962,(R (R Z2619 u55 55) u59 59),Z962,Z962⟩,⟨Z1227,(R u57 Z2966 57),Z1227,Z1227⟩,⟨(R (R Z1496 u95 95) u125 125),Z3641,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1532,Z3686,(R u65 Z28 65)⟩,⟨(R u43 Z522 43),(R (R Z2058 u103 103) u112 112),Z3934,(R u43 Z522 43)⟩,⟨Z970,(R Z2643 u119 119),Z970,Z970⟩,⟨(R u57 Z1248 57),Z3003,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z191 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3762,(R Z191 u66 66)⟩,⟨(R Z613 u80 80),Z2223,Z4061,(R Z613 u80 80)⟩,⟨Z1053,(R Z2697 u114 114),Z1053,Z1053⟩,⟨(R u82 Z1332 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1839 98),Z3828,(R u39 Z310 39)⟩,⟨(R Z669 u109 109),Z2329,(R Z669 u109 109),(R Z669 u109 109)⟩,⟨(R u82 Z1113 82),(R Z2779 u50 50),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3317,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1948 98),Z3874,(R u65 Z434 65)⟩,⟨(R u82 Z906 82),(R u48 (R Z2458 u47 47) 48),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2898,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1446 u96 96),Z3560,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1536,Z3721,(R u65 Z117 65)⟩,⟨(R u79 Z539 79),(R u98 Z2148 98),Z3955,(R u79 Z539 79)⟩,⟨(R u82 Z1000 82),Z2652,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1267,(R (R Z3015 u114 114) u121 121),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z226 65),(R u43 (R u39 Z1763 39) 43),Z3786,(R u65 Z226 65)⟩,⟨Z618,(R u48 (R u43 Z2230 43) 48),(R (R Z4074 u32 32) u96 96),Z618⟩,⟨Z1064,(R (R Z2722 u55 55) u61 61),Z1064,Z1064⟩,⟨Z1353,(R Z3201 u61 61),Z1353,Z1353⟩⟩,⟨⟨Z332,(R u45 (R u39 Z1854 39) 45),Z3833,Z332⟩,⟨(R Z720 u80 80),(R u48 (R u45 Z2333 45) 48),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1129,Z2788,Z1129,Z1129⟩,⟨Z1402,Z3331,Z1402,Z1402⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3881,(R u65 Z449 65)⟩,⟨Z917,Z2488,Z917,Z917⟩,⟨Z1192,(R (R Z2909 u119 119) u128 128),Z1192,Z1192⟩,⟨(R Z1470 u61 61),Z3591,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1552 u96 96),Z3735,(R u65 Z127 65)⟩,⟨Z546,(R u98 Z2160 98),(R (R Z4035 u32 32) u96 96),Z546⟩,⟨(R u82 Z1010 82),Z2678,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1288,(R Z3093 u59 59),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z237 65),Z1799,Z3799,(R u65 Z237 65)⟩,⟨(R u45 Z637 45),(R (R Z2270 u107 107) u112 112),Z4153,(R u45 Z637 45)⟩,⟨(R Z1074 u81 81),(R (R Z2747 u119 119) u125 125),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1367 u59 59),(R (R Z3227 u125 125) u128 128),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z391,(R u39 Z1868 39),Z3840,Z391⟩,⟨(R u111 (R u79 Z765 79) 111),Z2374,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R Z1154 u55 55),Z2799,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1424,Z3341,Z1424,Z1424⟩⟩,⟨⟨Z488,(R u48 (R u39 Z2016 39) 48),Z3885,Z488⟩,⟨Z952,Z2594,Z952,Z952⟩,⟨Z1215,(R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61),Z1215,Z1215⟩,⟨Z1490,Z3620,Z1490,Z1490⟩⟩⟩,⟨⟨⟨Z172,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3756,Z172⟩,⟨Z565,(R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59),Z4049,Z565⟩,⟨Z1038,Z2682,Z1038,Z1038⟩,⟨(R u82 Z1323 82),Z3112,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z287,(R u98 Z1829 98),Z3808,Z287⟩,⟨(R u79 Z647 79),(R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61),Z4164,(R u79 Z647 79)⟩,⟨(R u82 Z1103 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1381,(R u63 Z3266 63),Z1381,Z1381⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1936 98),Z3860,(R Z405 u80 80)⟩,⟨(R u48 Z792 48),(R u48 Z2446 48),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1167,Z2859,Z1167,Z1167⟩,⟨Z1436,Z3495,Z1436,Z1436⟩⟩,⟨⟨(R Z510 u66 66),(R u48 Z2025 48),(R (R Z3903 u32 32) u96 96),(R Z510 u66 66)⟩,⟨Z963,(R (R Z2620 u55 55) u59 59),Z963,Z963⟩,⟨(R Z1229 u96 96),(R u57 Z2968 57),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3680,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
