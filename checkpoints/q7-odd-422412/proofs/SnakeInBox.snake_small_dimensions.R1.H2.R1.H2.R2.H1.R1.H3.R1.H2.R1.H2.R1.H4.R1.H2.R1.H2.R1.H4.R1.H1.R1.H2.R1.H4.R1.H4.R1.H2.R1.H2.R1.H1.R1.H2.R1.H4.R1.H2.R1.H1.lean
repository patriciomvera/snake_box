import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981398) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 7852433429) (lf 3195173)) (node (lf 5570224147) (lf 133603213598867) (lf 1135028616763703500) (lf 3514795)) (node (lf 50029859659787) (lf 35738222026805) (lf 129758144315562) (lf 10200989720)) (node (lf 864779649745617040) (lf 7047028745) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 1540279456911376406) (lf 3359031)) (node (lf 117108257235091) (lf 12685090997) (lf 860261) (lf 3211631)) (node (lf 120409073868947) (lf 103916399599773) (lf 139104396091565) (lf 10469425180)) (node (lf 1482925) (lf 129207314784459) (lf 136905574121688) (lf 138550143057966))) (node (node (lf 614411) (lf 62126769446959) (lf 136354006204568) (lf 3522881)) (node (lf 47832446984199) (lf 35737953558553) (lf 127558852591782) (lf 3506553)) (node (lf 8117414157133615939724) (lf 1532063) (lf 16175177961) (lf 102265185058846)) (node (lf 7046766631) (lf 1679501) (lf 139104597410012) (lf 119859250413626))) (node (node (lf 918828892453707914) (lf 132503030833297) (lf 6241869909) (lf 3408215)) (node (lf 119307280507017) (lf 864792845361676440) (lf 1117020816129196200) (lf 9664118800)) (node (lf 2214830105) (lf 680003) (lf 134156727763122) (lf 12482723875)) (node (lf 58827831894059) (lf 63227757748243) (lf 3514795) (lf 136352327729216)))) (node (node (node (node (lf 1204363) (lf 128657491050586) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 14295916693) (lf 3326245)) (node (lf 12013707411) (lf 1089973376418857106) (lf 23623073880) (lf 3228003)) (node (lf 87421711769747) (lf 68723570860085) (lf 68727060930667) (lf 10201251864)) (node (lf 811043) (lf 15638012103) (lf 1135043461982863540) (lf 11677384750))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 3154468903) (lf 5973401673) (lf 3522871)) (node (lf 954862087519248530) (lf 16443220149) (lf 7047274567) (lf 3359091)) (node (lf 1286173) (lf 139101174472885) (lf 925803) (lf 10469687324)) (node (lf 56628540153895) (lf 129207314768011) (lf 1121530463204868280) (lf 704566))) (node (node (lf 10403029131) (lf 35737416572945) (lf 1558296054712647706) (lf 3260741)) (node (lf 83573018345606) (lf 66524816023605) (lf 66528037642313) (lf 3375485)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 1990771) (lf 119857371365406)) (node (lf 7046897705) (lf 1654982) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 3154370571) (lf 132504104607889) (lf 68725718605853) (lf 3293529)) (node (lf 7969714099905612644488) (lf 1414163272303001642) (lf 7315742795) (lf 9664380944)) (node (lf 2214797329) (lf 1679561) (lf 66528306159669) (lf 1335363)) (node (lf 129205167038635) (lf 133605361361107) (lf 3178773) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 16443482325) (lf 3244331)) (node (lf 14161207443) (lf 7852171315) (lf 193520221224992) (lf 3211625)) (node (lf 120407060603027) (lf 68723839311917) (lf 110016382146554406048989228) (lf 128653061865496)) (node (lf 1859747) (lf 15638143177) (lf 2039929) (lf 11677646894))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 8120901717) (lf 3440955)) (node (lf 47830836387863) (lf 1396146674501828646) (lf 6912794663) (lf 3539315)) (node (lf 86322065875085) (lf 139100905971869) (lf 876591) (lf 131951865233436)) (node (lf 127005338443943) (lf 7315497035) (lf 1711436585663037532) (lf 15704342582))) (node (node (lf 13624369291) (lf 106114751783085) (lf 121510733439131) (lf 3211591)) (node (lf 31338296188951) (lf 94300641436780481642561560) (lf 132506789404873) (lf 3506557)) (node (lf 1318945) (lf 1441187618913452064) (lf 1666395641519685682) (lf 131951999451166)) (node (lf 12416589993) (lf 1646737) (lf 3227907) (lf 12885450816))) (node (node (lf 97317584773261) (lf 32439284441139) (lf 8389369885) (lf 3473755)) (node (lf 7969822190145161560200) (lf 12685107379) (lf 7181262891) (lf 131951059927056)) (node (lf 88521357631633) (lf 1630279) (lf 68727597867061) (lf 14631067738)) (node (lf 129205167022219) (lf 119860996235410) (lf 3391773) (lf 16643981379)))) (node (node (node (node (lf 319495) (lf 16241279077) (lf 319495) (lf 319495)) (lf 15906349229) (lf 48934106587159) (lf 3244337)) (node (lf 7748434236364146507923) (lf 12416622771) (lf 128658297348258) (lf 3244397)) (node (lf 102815008776339) (lf 106115557187741) (lf 139104127639757) (lf 138548666662936)) (node (lf 1417379) (lf 58829979607051) (lf 1693419988130136120) (lf 128654538260526))) (node (node (node (lf 106507) (lf 138554706460786) (lf 106507) (lf 106507)) (lf 1450033) (lf 136903762026649) (lf 3375425)) (node (lf 47832446984211) (lf 1515577) (lf 127008828350631) (lf 3375481)) (node (lf 121508719730829) (lf 1581243) (lf 7584194665) (lf 10603487262)) (node (lf 1035920284480454790) (lf 15906480331) (lf 139104664527069) (lf 16912449590))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 120960977617050) (lf 3342667)) (node (lf 101715094462613) (lf 106115288604825) (lf 136905372803273) (lf 85771570872336)) (node (lf 35736342749209) (lf 12953526449) (lf 134706483585203) (lf 11677319203)) (node (lf 15637749897) (lf 131955087179920) (lf 3326211) (lf 126456722931776))) (node (node (lf 1204243) (lf 92487031301390908245950482) (lf 121510733389981) (lf 3375457)) (node (lf 50031738724379) (lf 12550824091) (lf 129207851638955) (lf 85772107743256)) (node (lf 106113677893785) (lf 126457260597382) (lf 136905641320629) (lf 15704809578)) (node (lf 3288703019) (lf 5973385299) (lf 3440927) (lf 15435874390))))) (node (node (node (node (node (lf 1138823) (lf 16912449622) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 14564368595) (lf 3227941)) (node (lf 3422773267) (lf 837768498751226002) (lf 995415378645057692) (lf 3539297)) (node (lf 50031738740763) (lf 35738222026797) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 319523) (lf 12101532535098123534344) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 3288719403) (lf 1540278906820018198) (lf 3408183)) (node (lf 117108525670547) (lf 12416622741) (lf 893029) (lf 3244399)) (node (lf 120409073868939) (lf 139100906021037) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 98967590600866) (lf 15772377291) (lf 136905574121656) (lf 12482723894))) (node (node (lf 2885902347) (lf 62125695688721) (lf 136354006106264) (lf 3547567)) (node (lf 87421443301523) (lf 66524816023607) (lf 127008761233574) (lf 3539321)) (node (lf 8117414155484147122316) (lf 1433759) (lf 16175177905) (lf 105563719991326)) (node (lf 3825606697) (lf 15906611405) (lf 139104597409980) (lf 12483076154))) (node (node (lf 2080514059) (lf 106114751733905) (lf 6241869901) (lf 3424599)) (node (lf 119309428007063) (lf 1116998273120764072) (lf 1117024664621220008) (lf 102264245534736)) (node (lf 35736342732817) (lf 811075) (lf 133605831098546) (lf 12483584058)) (node (lf 58827831861259) (lf 63228026183699) (lf 3547567) (lf 138551351017536)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 14832836821) (lf 3162407)) (node (lf 14161191059) (lf 1482805) (lf 193520221224992) (lf 3309923)) (node (lf 87421711769739) (lf 68723570860077) (lf 68727060930637) (lf 119856968712216)) (node (lf 1368227) (lf 1777865) (lf 1117027414004367540) (lf 102266258800686))) (node (node (node (lf 891803995751907463) (lf 133056611369066) (lf 891803995751907463) (lf 891803995751907463)) (lf 385067) (lf 8120901719) (lf 3211577)) (node (lf 1237015) (lf 9002857885867424759956) (lf 7047274535) (lf 3391859)) (node (lf 33537319477275) (lf 106115557073053) (lf 925799) (lf 119857237147676)) (node (lf 30239724199943) (lf 1053962173263995018) (lf 2072701) (lf 14630469686))) (node (node (lf 11476770955) (lf 62126769446953) (lf 1558296054712582170) (lf 3293509)) (node (lf 86871620378758) (lf 66524816023593) (lf 66527500509225) (lf 3391869)) (node (lf 10805829783) (lf 35738221944865) (lf 64329148424243) (lf 10604027934)) (node (lf 11879653543) (lf 1974477) (lf 3162371) (lf 133053390143546))) (node (node (lf 3154370567) (lf 7084346957107568115856) (lf 8389369941) (lf 3359067)) (node (lf 7969822190145161576596) (lf 1414163272303001626) (lf 7315742763) (lf 119856431841296)) (node (lf 4362346521) (lf 1745097) (lf 68727329415253) (lf 704547)) (node (lf 129204227498123) (lf 120410819158163) (lf 3277077) (lf 15704342595)))) (node (node (node (node (lf 73735) (lf 15435874405) (lf 73735) (lf 73735)) (lf 11879686285) (lf 14832803989) (lf 3309867)) (node (lf 12013756563) (lf 4094107701) (lf 1859683) (lf 3309929)) (node (lf 102814874558603) (lf 68723839311901) (lf 139104396091627) (lf 131951596797976)) (node (lf 368681) (lf 14564270217) (lf 66528305946681) (lf 119858445107246))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 8120901705) (lf 3506491)) (node (lf 47832447000599) (lf 1396146674501828630) (lf 128108608643271) (lf 3277173)) (node (lf 103914386186381) (lf 139100905906333) (lf 843823) (lf 133051376877596)) (node (lf 127004935774343) (lf 7315628109) (lf 1711436585663037500) (lf 16107044918))) (node (node (lf 13624500363) (lf 97318524526737) (lf 120410684874907) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 106115288703129) (lf 132506789404841) (lf 3539325)) (node (lf 18144022470681) (lf 1441187618913386528) (lf 1666395090623021106) (lf 133051511095326)) (node (lf 15637815465) (lf 1974417) (lf 3260675) (lf 12885606464))) (node (node (lf 11879456909) (lf 32439284424723) (lf 139103053766869) (lf 3490139)) (node (lf 1269787) (lf 12685107355) (lf 130307900334283) (lf 133050571571216)) (node (lf 88521357598865) (lf 12027736542807803314182) (lf 112434676557187076642734132) (lf 15435874339)) (node (lf 6862972516324592599178) (lf 133055135768722) (lf 3490077) (lf 16912449603)))) (node (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 1540279456911474758) (lf 3162419)) (node (lf 10182981059645284720658) (lf 12685058227) (lf 133056343859362) (lf 3309933)) (node (lf 120407194820755) (lf 139101174472891) (lf 139104127639725) (lf 86871887822876)) (node (lf 1482915) (lf 12175328511995280900106) (lf 1693419987324829752) (lf 131953073193006))) (node (node (node (lf 2885787659) (lf 138555109113976) (lf 2885787659) (lf 2885787659)) (lf 35737416622125) (lf 136903761928345) (lf 3408193)) (node (lf 30238650327047) (lf 35737953558581) (lf 127558852821190) (lf 3408249)) (node (lf 6936696433977169445004) (lf 1581231) (lf 7584194609) (lf 10940039198)) (node (lf 1384489) (lf 13758980237) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 95118293082253) (lf 106114751783057) (lf 120960977551514) (lf 3162451)) (node (lf 119307280507029) (lf 136902151184553) (lf 136905372803241) (lf 86871082516496)) (node (lf 2214846489) (lf 869298094524989600) (lf 133605898215603) (lf 11678277678)) (node (lf 1400875) (lf 1728595) (lf 3350935) (lf 128655746220096))) (node (node (lf 1812111379) (lf 92487031319405306755432466) (lf 139103053766813) (lf 3408225)) (node (lf 32437673615379) (lf 12550758555) (lf 129758144512202) (lf 86871619387416)) (node (lf 106113677893777) (lf 1646665) (lf 139104664576213) (lf 16107044899)) (node (lf 4094009387) (lf 7852433491) (lf 3490079) (lf 15704342614))))) (node (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 14832804051) (lf 3260709)) (node (lf 5570453523) (lf 1089973376486105250) (lf 1135028616360984732) (lf 3162467)) (node (lf 50031738707987) (lf 35738222026781) (lf 129207784521898) (lf 105563317338136)) (node (lf 352291) (lf 1646791) (lf 136905641074869) (lf 16644333688))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 1777753) (lf 3424567)) (node (lf 99516339658901) (lf 16443187381) (lf 958565) (lf 3285391)) (node (lf 6862900449933387776138) (lf 139100906021021) (lf 1135037413930401964) (lf 105563585773596)) (node (lf 1368103) (lf 14698504331) (lf 136905573990584) (lf 12885426230))) (node (node (lf 5033385995) (lf 35737416605713) (lf 1794139) (lf 3178821)) (node (lf 87421443301511) (lf 66524279136297) (lf 1908841) (lf 3187075)) (node (lf 8117414157133615890572) (lf 105565599940766) (lf 16175145137) (lf 10603749406)) (node (lf 3288670217) (lf 15906480269) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 2080514055) (lf 132504104607913) (lf 8389369947) (lf 3490135)) (node (lf 101715094446217) (lf 1531963) (lf 1925227) (lf 105562780467216)) (node (lf 2214830097) (lf 630857) (lf 2007157) (lf 12885426211)) (node (lf 90068884478223274941366282) (lf 102157552558725185994768402) (lf 3383707) (lf 704579)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 16443449557) (lf 3211559)) (node (lf 10403111059) (lf 3825639475) (lf 23623073824) (lf 3342691)) (node (lf 120407194837147) (lf 68723570860061) (lf 68727060930605) (lf 10201374744)) (node (lf 1400995) (lf 1908937) (lf 1135041812513849524) (lf 105564793733166))) (node (node (node (lf 40134926016521) (lf 136355146301546) (lf 40134926016521) (lf 40134926016521)) (lf 385063) (lf 5973401625) (lf 3359035)) (node (lf 17044108140563) (lf 31339772796951) (lf 6913024071) (lf 3424627)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 925743) (lf 126454307012636)) (node (lf 56628540137479) (lf 1679437) (lf 68727329366109) (lf 827446))) (node (node (lf 13624254603) (lf 62126769446929) (lf 1558295504352788506) (lf 3342661)) (node (lf 86871553228934) (lf 66524816023577) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 10671579287) (lf 11806208974138999439392) (lf 1666395641519816786) (lf 126454441230366)) (node (lf 12416524455) (lf 1679505) (lf 3187075) (lf 136351925076026))) (node (node (lf 1215997189231296518) (lf 8855301943827363070096) (lf 8389369933) (lf 3391835)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 7181459531) (lf 126453501706256)) (node (lf 4362346513) (lf 1745101) (lf 68727329415221) (lf 1335382)) (node (lf 129205167055019) (lf 133604958691475) (lf 3490073) (lf 16107044931)))) (node (node (node (node (lf 2617319431) (lf 15704342629) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 16443416725) (lf 3326251)) (node (lf 14161240211) (lf 7852204085) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 120407060603019) (lf 68723570810909) (lf 132507057873101) (lf 133051108442136)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 1693419988130267224) (lf 11677769774))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 8120901657) (lf 3522875)) (node (lf 30238650327059) (lf 1396146674501730326) (lf 128108608643239) (lf 3342709)) (node (lf 103914386137229) (lf 7084401006900703232156) (lf 1648379043383132206) (lf 136349911810076)) (node (lf 127005338427527) (lf 1679563) (lf 1711436585662906428) (lf 16241279030))) (node (node (lf 909820593553113227) (lf 132503030849709) (lf 120960977617098) (lf 3424585)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 136904835915977) (lf 3383707)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 134706483716307) (lf 136350046027806)) (node (lf 12416524425) (lf 16174915729) (lf 3285391) (lf 119859653066816))) (node (node (lf 11879587985) (lf 63225878470707) (lf 121510733455517) (lf 3539291)) (node (lf 32437673631771) (lf 103916399648939) (lf 130307900334251) (lf 136349106503696)) (node (lf 106113677910161) (lf 15503794375) (lf 139104933028083) (lf 15436374118)) (node (lf 8633913990596238000266) (lf 133055538421906) (lf 3359007) (lf 14630469718)))) (node (node (node (node (lf 4764917767) (lf 16912449637) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 12617969311018801217558) (lf 3277107)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 133056612294818) (lf 3342701)) (node (lf 102815008776331) (lf 103916399665309) (lf 130307900154029) (lf 10940022812)) (node (lf 1417385) (lf 14698520779) (lf 136905641238745) (lf 133052584837166))) (node (node (lf 221195) (lf 35737416622121) (lf 136354006204616) (lf 3440961)) (node (lf 47830836371463) (lf 66524279136309) (lf 127558852821158) (lf 3424633)) (node (lf 8117288054694580748428) (lf 1581215) (lf 7584161841) (lf 95668115193886)) (node (lf 3288670247) (lf 1810637) (lf 139104664395965) (lf 12482797626))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 120410617757850) (lf 3342675)) (node (lf 101715631349911) (lf 136902151184537) (lf 132506789159081) (lf 10939924496)) (node (lf 2214846481) (lf 581699) (lf 134156727894226) (lf 442403)) (node (lf 32438747504683) (lf 63228026200147) (lf 3449251) (lf 131954281152576))) (node (node (lf 3422724115) (lf 133603213615283) (lf 139103053717661) (lf 3440993)) (node (lf 50029859659795) (lf 102816351084699) (lf 129758144512170) (lf 10200834072)) (node (lf 106113677861009) (lf 7047028807) (lf 139104664576181) (lf 16107462768)) (node (lf 3020251149) (lf 6241853525) (lf 3522847) (lf 16107044950))))) (node (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 16443416787) (lf 3309861)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 6241853473) (lf 3195235)) (node (lf 50031738707979) (lf 68723839311931) (lf 1941613) (lf 10201096216)) (node (lf 417827) (lf 14564270279) (lf 139104664330421) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 401455) (lf 5973401685) (lf 3506487)) (node (lf 117108525703317) (lf 12685058197) (lf 1892455) (lf 3457393)) (node (lf 8043618172539877081226) (lf 106115557138589) (lf 1135039063399170220) (lf 10469531676)) (node (lf 30239724216359) (lf 15772246155) (lf 136904768684216) (lf 548918))) (node (node (lf 5033517067) (lf 62126769446957) (lf 1558296054712647754) (lf 3195205)) (node (lf 86871620378770) (lf 66524279136281) (lf 66528037642343) (lf 3219847)) (node (lf 1302559) (lf 1581121) (lf 132506990739632) (lf 10603905054)) (node (lf 7046832169) (lf 1663175) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 3154370577) (lf 132503030800529) (lf 6241869853) (lf 3539287)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 7315742819) (lf 9664225296)) (node (lf 4362346525) (lf 11953940565911115726914) (lf 68727597867123) (lf 12886237248)) (node (lf 129204361732267) (lf 102158438020455122562727954) (lf 3244303) (lf 14630469699)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 14564368533) (lf 3309863)) (node (lf 12013723795) (lf 4094074931) (lf 23623041056) (lf 3178857)) (node (lf 102814874558611) (lf 68723839311925) (lf 68726792233005) (lf 126454038577176)) (node (lf 1466531) (lf 1646729) (lf 1135043461982617780) (lf 11677491246))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 66526426882073) (lf 3391803)) (node (lf 30238650343447) (lf 11437233557518980268054) (lf 6913024039) (lf 3506547)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 876647) (lf 128653330300956)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 68727329235005) (lf 15435874358))) (node (node (lf 11476885643) (lf 91882494582086001678942224) (lf 121510733439179) (lf 3162439)) (node (lf 1253401) (lf 94298575369917379513745432) (lf 136905372803303) (lf 3473789)) (node (lf 87971601793174) (lf 1441187618913452080) (lf 1666395641519816754) (lf 128653464518686)) (node (lf 15637749927) (lf 1974473) (lf 3195139) (lf 138550948364346))) (node (node (lf 97316510998665) (lf 1466419) (lf 6241755165) (lf 3440987)) (node (lf 7969822190145161576584) (lf 1414162721943142426) (lf 7181459499) (lf 128652524994576)) (node (lf 88521357631641) (lf 14228750536) (lf 68727597867093) (lf 14630469667)) (node (lf 129204361715851) (lf 133605361344659) (lf 3522841) (lf 16241279043)))) (node (node (node (node (lf 188423) (lf 16107044965) (lf 188423) (lf 188423)) (lf 12684992653) (lf 9003002018649834406036) (lf 3211569)) (node (lf 14161436819) (lf 4094074901) (lf 133606435250403) (lf 3178861)) (node (lf 120409073885339) (lf 68723570745373) (lf 132507057873069) (lf 136349643374616)) (node (lf 1384611) (lf 1663051) (lf 1693419988130267192) (lf 126455514972206))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 96768768688294) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 47830836371475) (lf 1396146124410372118) (lf 128108608413863) (lf 3252619)) (node (lf 121508719730837) (lf 9298023808194401697964) (lf 1974385) (lf 138548935098396)) (node (lf 783718705347707014) (lf 14832738507) (lf 1711436585126035516) (lf 16643981366))) (node (node (lf 42333143965709) (lf 97318524493969) (lf 990912328639266970) (lf 3162443)) (node (lf 84122774184073) (lf 136901614280857) (lf 136904835915945) (lf 83572547584016)) (node (lf 2214846493) (lf 12953559225) (lf 134706483716275) (lf 138549069316126)) (node (lf 15637881001) (lf 16174882961) (lf 3293443) (lf 12885729344))) (node (node (lf 792721505079361672) (lf 92484965266054652776169490) (lf 139103053766861) (lf 3318163)) (node (lf 50029859676187) (lf 12550824107) (lf 130307900137643) (lf 138548129792016)) (node (lf 88521223381137) (lf 15503777927) (lf 136905641320661) (lf 15704342563)) (node (lf 1417261) (lf 1744981) (lf 3408159) (lf 827478)))) (node (node (node (node (lf 4765048839) (lf 128658296356966) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 1540279456911474710) (lf 3309875)) (node (lf 86321931657363) (lf 16443154611) (lf 827491) (lf 3162479)) (node (lf 120407194820747) (lf 139100906021045) (lf 139104396091597) (lf 95667980976156)) (node (lf 1482921) (lf 15772262603) (lf 136905641238713) (lf 136351119769646))) (node (node (lf 352267) (lf 35737416622097) (lf 119311240331416) (lf 3506497)) (node (lf 47832447049751) (lf 35737953558569) (lf 1044962122311188646) (lf 3449251)) (node (lf 8117414157133615939732) (lf 1532079) (lf 1657386792527921200) (lf 10603642910)) (node (lf 3825541159) (lf 1941709) (lf 139104127525053) (lf 12482953274))) (node (node (lf 918828891648401546) (lf 132504104607917) (lf 1810525) (lf 3359063)) (node (lf 101715094462601) (lf 136901614182553) (lf 1080992019110232232) (lf 95667175669776)) (node (lf 4362346527) (lf 614467) (lf 134156727894194) (lf 1335350)) (node (lf 58827831877675) (lf 63228026216531) (lf 3482023) (lf 133053792796736))) (node (node (lf 1812127763) (lf 133602810945683) (lf 139103053652125) (lf 3490145)) (node (lf 32437673615371) (lf 1548349) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 864779649745649808) (lf 7047159881) (lf 134706483601589) (lf 16241279011)) (node (lf 7315234859) (lf 7852466261) (lf 3178789) (lf 16241279062))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90e121824d0f19 0x90c36f82410dc9 0x20f61c5836e8487 0x1e5a41fc3850791) (w 0x1e6a420c8210a5a 0x2106420852b0a66 0x17d2421c0670dd9 0x211631c85f58daa)) (q (w 0x1b5431c48478292 0x212e08181489093 0x1d543e6884d82be 0x178c320484f901e) (w 0x214635f86bc8c83 0x125c25d48538c7a 0x215e35f867c90ab 0x216624786bd8d7a))) (q (q (w 0x57c247485b8b32 0x201c08187c490bb 0x21862fa867890bf 0x18b2431c6d50d71) (w 0x219e33c88658daa 0x65432586770c0d 0x5b4247486986ce 0x218e431862090d7)) (q (w 0xf22436c3a308a9 0x73c271486f86e2 0x21ce1da883c90e3 0x21d61e683d106dd) (w 0x1cc22fec5e30bf9 0x212a43bc80b08ce 0x21ee0af8879817e 0x208243ec3050e61)))) (q (q (q (w 0xf22410c5290a5e 0xe941e4487f90e6 0x63c140800e9103 0x186e362861a8503) (w 0x220e0ca82790bfe 0xd3a442c2c30561 0xa942c74887860e 0x222e14c82829113)) (q (w 0x2236105820f0b85 0xba4447c8650c71 0x57c18383511123 0x225619781409127) (w 0x13ea44bc5750ac1 0xc643e748998a26 0xc943dd489b8fc6 0x19ea44dc89b065e))) (q (q (w 0x1cf244ec6cb0d9a 0x3c244fc33d0676 0x179436448a18572 0x2296340867e9147) (w 0x22a624688a78c7e 0x177431248ab86a6 0x1896430848c8bbb 0x22b636586cd0c75)) (q (w 0x22be0888115001d 0x19e4458c6d50cd5 0x22d62f086329167 0x17dc317c6cd0c5d) (w 0x22d645a8672916f 0x22be3b188af0f81 0x44c3b8c771001d 0x22be4578117021e))))) (q (q (q (q (w 0x3a45cc8b10d91 0x1d8c00747678ece 0x22ee45383528ec7 0x1662310c6d50c41) (w 0x188431c48bd90a6 0xbaa460c2b5117f 0x178431348c384de 0x231e2fd82b5118b)) (q (w 0x17e4464c6bf0cc5 0x197a466c4211197 0x234635c88cf8daa 0x332469c5dd0bf1) (w 0x1d7c00748d5811a 0x1ea416188008ebf 0x11dc1b748d78fa6 0x1ea421587b691b3))) (q (q (w 0x2376467867891b7 0x3c246fc6cd0d95 0x17842fd48e185ba 0x17ee424865e8bc3) (w 0x65431586c70c01 0x9ec2ea861c9093 0x1db40d145d58c0a 0x238e32283668edb)) (q (w 0x176e0ca85db0c11 0x1162304c65f0841 0x15d42d248e58122 0x7b60f6850091cf) (w 0x188a474c093001d 0x15d42af48eb8c5e 0x23be24b84fc91db 0x19b2478c11b001d)))) (q (q (q (w 0x23d633088f38d9a 0x15d42d048f78892 0x1ff426787f891f3 0x6c426984c091f7) (w 0x104c09b80a891fb 0xe9422a4137854e 0x1d44294874e854f 0x24061ef880691ff)) (q (w 0x240e18383050e6d 0x24163e283050e59 0x241e39983050f95 0x242638f83130f41) (w 0x13fa485c75b001d 0x24361cf81e70a3a 0x13862a3838d09c1 0x243e297852b1051))) (q (q (w 0x1f143a680f50e59 0x177e2ef86a69223 0x1a9e41485310f35 0x1a9c29685290f31) (w 0x1e44215879e8d4f 0x82c10c85009227 0x245e1df8526922b 0x24661b5836d07b1)) (q (w 0x1ab248dc23f06a9 0x247631886ad8d7e 0x18e448fc6d50d51 0x248e28385469243) (w 0xb8e0ce81a105c5 0x16d4492c8ad06a1 0x24a63668622924f 0x228c354492b8d56)))))) (q (q (q (q (q (w 0x124635e84909147 0xbaa496c39710dd 0x1b142e5492f911e 0x24c60ca80010bfe) (w 0x1662499c4c50b2d 0x159c3aa4935886a 0x1aae36686aa926f 0x153a49cc91f0d71)) (q (w 0x2a2354c5e50d52 0xe4c01a40a9881e 0x20b416187da9277 0x24de49b8756927b) (w 0x172e2e685cb0001 0x15422e6c38506f1 0x218c2cd493f8ace 0x17341e44941856a))) (q (q (w 0x121620284848b9b 0x250e16082c30e2d 0x1e7a4a2c88f05d9 0x1e320f0c7cd03c2) (w 0xdba4a3c7890586 0x178c31a4949879e 0x18d616389348bc7 0x1b2224dc1910935)) (q (w 0xe9c1e4493590ca 0x13c02885049297 0x253e1d183c8929b 0x153a4a8c51309f9) (w 0x15942e049538aca 0x159417f85c492ab 0x256628985c092af 0x154a4adc2c30e85)))) (q (q (q (w 0x11cc46c495d84ea 0xaca4afc45511b3 0x15942e24961917e 0x23ac174496388be) (w 0x171c15485c091d7 0x259e13a82ea92cb 0x1da4b4c40707e5 0x150c291496b84c6)) (q (w 0x25be0d284be92db 0x196a4b8c4110b8d 0x166232dc6450d8a 0x1b1432b49738aca) (w 0x23c6478880e8caf 0x12fa4bac3a308b9 0x16042e244bf898a 0x1e6c11f86f092ef))) (q (q (w 0x69415a42438486 0x25ee28485b692f3 0x1c924bec2c70fc1 0x102c1b7497f861a) (w 0x9b60d0826c9303 0xdba4c1c40d06dd 0xdba4c2c40d0726 0x24a43364987870e)) (q (w 0x2626202836e9253 0x16842d382a50b19 0x263621785989317 0x137a4c7c5650b41) (w 0x26462d085a503ae 0x17962f286c90b6d 0x264e13882731261 0x26562de82a90b1d))))) (q (q (q (q (w 0x17020cbc197001d 0x100c22a4997881a 0x1e2416086fe9333 0x267645d848a9337) (w 0x267e0a780510791 0x11644d0c4110ab9 0x75c2d249a387d2 0x19c37049a58b42)) (q (w 0x6524d4c789134f 0x232c20f45d58baa 0x26b6430848a9357 0x26be22e83b708b1) (w 0x126a4d8c0b10291 0x1b342fb49b38972 0x112449482b2936b 0x13024dbc3df04ea))) (q (q (w 0x15724dcc38d070a 0x22dc17649bb892e 0xa8410c81a2937b 0x26fe2d289a50b82) (w 0xd424e0c31306a1 0x179433548bd917a 0xf7c3d445e5888e 0x271613285469387)) (q (w 0x10844e3c8dd091d 0x19b64da866c9393 0x26d6081844b1096 0x21cc1b783bf09fd) (w 0x218424744ff8716 0x272e07a814890e7 0x26c4058842d1199 0x273e232844a939b)))) (q (q (q (w 0x11244e8c8b30915 0x153434086ae93a7 0x75401a49d58ce6 0x176431b865883ab) (w 0x13ea4ebc0010736 0x276e1cf89d98a32 0xd2e246834b0b6d 0x15dc0d1851709c5)) (q (w 0x9bc2b049dd8afe 0x2316462866493bf 0x15944ef49e18566 0x279646982b293c7) (w 0x144c3d049e78292 0x198c42b848a93d3 0x189c25882b68cc7 0x215e05f867f0d02))) (q (q (w 0x5224f5c8730291 0x134c25e48cd919a 0x27a64f4884093db 0x119c3d083250e3d) (w 0x1b5430449ef88ca 0x2fc245867910ae 0x193632683668c13 0x3440a880eb0dfd)) (q (w 0x166424584210572 0x1b3435d867b0cc2 0x1e8423285b10d96 0x1594206857b082a) (w 0x149c0d989ec81a3 0xa425e48578346 0x215c0ce89dd0976 0x125c2ae857f0af6))))))) (q (q (q (q (q (q (w 0x222c2d249ed86da 0x27ce45685b693e3 0x12324fac89f0f19 0x15042d049f78cf2) (w 0x122444e85b093f3 0x15ec3d0846513f7 0x57430449fd8aca 0x1e34183878a93ff)) (q (w 0x199634086649403 0xa02501c0ab0841 0x240f94a0583e2 0xd0439e4a078506) (w 0x18a632186289413 0x1cf444f83411401 0x27fe4ff87889403 0x1a0436885b71402))) (q (q (w 0x12242b0867f04de 0x27e24fec46513fa 0x27f421289130aee 0x21041e986df0f22) (w 0x27a43c987970a0e 0x12a450180d093d3 0x1b3435d86610b2a 0x159423285b10d96)) (q (w 0x15ec3d085770f3e 0xc3417546cb8f2e 0x1a043c5863313fb 0x3cc244867f05f2) (w 0x280e13787a10e3e 0x280c48989f91081 0x11cc20584110ac2 0x117422a845f08ea)))) (q (q (q (w 0x27a64f483a313d2 0xa0a17ec2fd03e5 0x6dc25e4a03940a 0x277624b819d13ba) (w 0x2ac3698629056d 0x244c23280d10b62 0x12f41b881a50f12 0x149c0d184d30976)) (q (w 0x141c3c9879113ba 0x15943ad89ed06da 0x1e7c2b1826f0afe 0x15742bd87a10aee) (w 0x23a2068c9e9092e 0x3444d1845500a2 0x27b42ae85630822 0x3463ad89e9092e))) (q (q (w 0x23a61b785151081 0x13c17e49dd81a2 0xa45028a0685fb 0x163c26b84bb097a) (w 0x158c282829f0346 0x14744ee84970aba 0x3441b783b90a32 0x22cc24640d18eb6)) (q (w 0x28024f4c44913bb 0x16dc20f89ed817e 0x1a0436a86d10cbe 0x122433f86790f12) (w 0x281e48984650a0e 0x100c203879113f2 0x144c28a87a106de 0x282e06883db1082))))) (q (q (q (q (w 0x23a2506c0bf0291 0x344505879307d2 0x282e1df836e91d3 0xd9c34286c50c89) (w 0x11a41cb85e48c8b 0x283e38f89090a0a 0x284633e88c9083d 0x135c25e81cd0b4d)) (q (w 0xdbc28e81a29427 0x169450ac4070af2 0x171250bc4971426 0xdbc2018405137e) (w 0x282a4dfc5190aea 0x122250cc0d1080e 0x287636a8a1b8cf2 0xe5c2238a1f8cd6))) (q (q (w 0xdb4293820f0a0a 0x3441ed84651416 0x28862d588e9092e 0x147428282fd08b5) (w 0xfa41b783b90786 0x157c3c982fd892e 0x23a424b8a191442 0x1d6c06889bf0f42)) (q (w 0x1e340a18a0e9433 0xbe417b82f10436 0x68c20484050672 0x25c14c83f10506) (w 0x284c50b8a150abe 0x125c1ed8507088a 0x3444df87a111d2 0x26fe50c84250eb6)))) (q (q (q (w 0x13c25e81b3001d 0x2854282845b09ae 0xdbc2af83b90786 0x1e4c1f483ef05fa) (w 0x125c068875b137e 0xddc0db42fd91d2 0x26fe27184bb097a 0x125c25d83771405)) (q (w 0x287432f4a03833e 0x130c1b8841b141f 0x1d6c4df8a03039e 0x130a50ac4970a0a) (w 0x3c0d98a1786ee 0x26fc50a8a19874e 0x157c489879107b6 0x34450583ed080e))) (q (q (w 0x1d6c474849705fa 0x19e40a8848e942b 0x13c02586d5027a 0xddc20d800f0cbe) (w 0x280c0e784c306e2 0x26fc50c84970a0a 0x2854233871f092e 0x10143c889130abe)) (q (w 0x282c1f68409080e 0x125c06883db0eb6 0x130a17ec2fd11d2 0x282a32fc4bb10e2) (w 0x34417e879307d2 0x21c626785a085fb 0x1e442898a070f41 0x100c203879310e2)))))) (q (q (q (q (q (w 0xbf428a836f07d2 0x34647480d107b6 0xbbc17ec1031401 0x15d42e048e985d2) (w 0x5740b689f4937f 0x1b7a503c6df1407 0x15942da4a1582da 0x2886081844a9433)) (q (w 0xd9a507ca0f0841 0xe8422a464b8c96 0x158c14f858e9447 0x251c1a84a258aba) (w 0x56c0b589f4944f 0x28ae1e5836e9453 0x5b41a84a2d9082 0xd9a517c78d128e))) (q (q (w 0x18243c4465b8cb6 0x28c61a9878c8c13 0x76c17b88e90f15 0x10e42d248e984de) (w 0xd4415c899b1467 0x182444f8a010f1a 0x1e2251ac4650aee 0x10942d282b90566)) (q (w 0xe5c2238a350832 0x18cc33588e90a02 0x1a0436a863f0c4e 0x280c246867f0cf2) (w 0x9bc2bb83d30dbe 0x3443cb87911082 0x1a04339466b88ca 0xbac45a844a946b)))) (q (q (q (w 0x1e2c48a80f9072e 0xbc44d2871f0346 0x102c23e82ff0536 0x1d6c4df85c308be) (w 0x1e8251bc26f0aee 0x15840688a370cd6 0x27c2335ca2d0aee 0x115417b80930816)) (q (w 0x1e2a4f8c50108ba 0xe8c4f84a379412 0x34433587930eb6 0x19ae51685770ac2) (w 0x18224f8c0bf0565 0x57405f80b71106 0x12a45008207141e 0x16542da81c90526))) (q (q (w 0x1a0436086d10b32 0xf4c24486df0cfe 0x1e4448986cb1082 0x1e7c2a487950eb2) (w 0x11942b287970cd6 0x1826516857b0f42 0x1044304886d0f25 0x289c3c64609945a)) (q (w 0x280451746cb9402 0x1a0431f89ff113e 0xf4c24486df0cfe 0x1e7c3cb84651082) (w 0x28da33fc79104de 0x105a4ffc0f701f2 0x244c33f4a2f814e 0x19fe30485610cd6))))) (q (q (q (q (w 0x27fc1758a1d0c59 0xbc438f878b1226 0x170c22f847d05fe 0x34433f87a10b82) (w 0x1584137866b145a 0x684141466b8c12 0xbdc027809303e6 0x19fe1d1850108ba)) (q (w 0x1e4a50ec4730b81 0x3443ad866b0cfe 0xbaa304c6090ac2 0x40c245866b90ce) (w 0x214c1a8467f82be 0x219e2e087a090a7 0x1e22516c45f08ca 0xe5c27d4a39817e))) (q (q (w 0x28f626285469477 0x5b41aa859b0472 0x7ca51fc78d128e 0x273a520c2f50416) (w 0x1b2433985b505fa 0x18b431986d50d02 0x119417b88e90f16 0x1e841d1879305fb)) (q (w 0x158c2b288ef0af6 0x125c27d83970aba 0x1e82316c60901a2 0x24d42da42fd85fa) (w 0x1e4c2e382fc8ce7 0x18b41b783a1076e 0x29041cb855d0aca 0x125c2b184fb00a6)))) (q (q (q (w 0x1d6c068860911de 0x18264ff871e85fb 0xa1a24cc1910931 0x62c0db4287831e) (w 0x12760c8849c836f 0x7d20f9c18d03e5 0x62c0dc41f5831a 0xa260c782888373)) (q (w 0xa0a142c18f0509 0x63c4454283831e 0x90e1a382428c5b 0x290236ac4111329) (w 0x6140f2475b831e 0x133625084cc83cb 0x15ca1cdc35f0735 0x61c13d4573894a))) (q (q (w 0x9e60c3827884f7 0x144213bc18704ed 0xd841f345118946 0xf961b083e487cf) (w 0xdca0d7c183035d 0x62424a437386ba 0x222e3c288f0892b 0x275a441c1871105)) (q (w 0x1c42b48e986be 0x175e2eb800090af 0x22ecc5d90001 0x174400045cf8b9e) (w 0x62e980008ba3 0x6522e9c5ff0329 0x180c0ca45ff8c02 0x180e30281948c03)))))))) (q (q (q (q (q (q (q (w 0xd9a0cac6070329 0x19241b346058c8e 0xe0e32a838286cf 0x14d2303c6a30a69) (w 0x1a7c29a46478d42 0x17c636685f08a6b 0x17b21c1c6bf0705 0x1a042f945ed8d02)) (q (w 0x17be32185ee8be7 0x193a321c6c50d09 0x1b1430546498d8a 0x14d636285348c17) (w 0x173a327c6c70d0d 0x1b1c2ff45cf8d8e 0x181636386048bff 0x174232ac6b70d11))) (q (q (w 0x1adc30045d18d6e 0x635280008c03 0xd9a301c6a50c05 0x19dc33443678d4a) (w 0x175e33b85d68cd3 0x1852325c6770c95 0x18dc2ec46158c6e 0x62e0c5800e8bb3)) (q (w 0x3a0cdc19b001d 0x63400741918322 0x63e0c7800e831b 0x3a0ccc199001d) (w 0x1cec00746378ed2 0x1a063ba800e8cef 0x3a342c781001d 0x1c7400746878efa)))) (q (q (q (w 0x1a7e3c2800e8d13 0x3a350c779001d 0x1c0d1400f8dba 0x2e00581a2800f) (w 0x1252006c00d0345 0x25b20d1c49f06c6 0x56c4e64495877e 0x1a9631782ea8d47)) (q (w 0x1e5a35bc0f913f9 0x1b163cc86bf8a5e 0x63a363c52f0f31 0xd42366c00b000e) (w 0x25c2af46dd860a 0x19041a9471d87e2 0x1da62eb861e8e77 0xbaa3bac30705d5))) (q (q (w 0x1df6182877981ea 0xaca352c6a50bed 0x3dc50647818c52 0x23c620289a08f0b) (w 0x25b62af84070ac5 0x26562e282190a45 0x3e42db88b90895 0x197a45cc30d08d2)) (q (w 0x15dc43849a186e2 0x275e04883f0939b 0x242a4fec5d90d19 0x2906005800d000e) (w 0x9bc521c3db0ac1 0x13140d284c0948b 0xc6e18d85c6948f 0x1e2a524ca39113d))))) (q (q (q (q (w 0xd4438f8307022e 0x26c437f49c19382 0x19041a84a4b8e7a 0xb5416d8a40949b) (w 0x29463368448949f 0x108a529c84506a1 0x279a52ac3c906e2 0xc942e24a5784ea)) (q (w 0x296e107852694b3 0x297e27d8a5d8a0a 0x2782530c0b3083d 0x15942a64a6384ea) (w 0x1662533c49314cb 0x190435c835112ae 0x1a6a534c667119e 0x133234dc5110c96))) (q (q (w 0x68a348c5ff0d22 0x12b42a649fd93fa 0x116a536c41b14d7 0x21bc20d4a6f8746) (w 0xacc2a5859890df 0x29ce1d888e894e3 0x1436286850b10d1 0x21a608f811b1215)) (q (w 0x171428d82a11481 0x16044d285a50b82 0x29de329837294eb 0x16044cac9950b81) (w 0x29ee079845894f3 0x170253ec0f308b5 0xe8c52f4a7f8b02 0x2a060798a0c94bf)))) (q (q (q (w 0x2a0e15c85650b49 0x219e2b2856710cd 0x162a542c2a90b8d 0x1ab43374a878552) (w 0x27564ea84469513 0x2a1e2e08a870b8d 0x8e41ea8a1506a5 0xed427d4a158a8e)) (q (w 0x1b7c452886a9517 0x134c50a83d50c7e 0xcbc199878d1482 0x28b42e3857d05fe) (w 0x119c38f845f0a3e 0x28560b3899c90d7 0x27be22f89ef0b8d 0x1332546c1a50979))) (q (q (w 0x9d43c444cd8392 0x251c2cd4a8f8f16 0x2a4e1a8878c9523 0x2a5623e847f06dd) (w 0x1e341978a978b8e 0x2a660ab815f0e3e 0x111a54dc3db088d 0xf6c27d8a9d872e)) (q (w 0x265a54fc2fd092e 0x28a424549978816 0x2a8e0b586fe9543 0x1442552c16b06a1) (w 0x2a9e2d885b5040e 0x12ea34cc6990a21 0xf6c2244aa989a2 0x2ab61c685469557)))))) (q (q (q (q (q (w 0x13ea557c4971449 0x15f42af4ab1892e 0x55c0b389f49567 0x2ad6086814e93eb) (w 0x215255bc10d08b5 0xfa417e4ab9870a 0x13342cc4abb86de 0x44448544cd8b2a)) (q (w 0x153424984ba957b 0x153404283e4957f 0xe8427d40858a9e 0xd942664ac18a2a) (w 0x122a553caa71587 0x2b1e2da8ac5913a 0x2b26557836b05f9 0x6ba042c65b0109))) (q (q (w 0xda4293465b8c1e 0x2ac428280d1041e 0x31455a4acb892e 0x28a40b386ff0e3e) (w 0x227c3c6873d02a2 0x130c1c484bc956b 0x2846508848a8713 0x52250ac3051429)) (q (w 0x9bc1594acd8c4a 0xce43c64acf8c52 0x15f413e855e95a3 0x116c04a83f295a7) (w 0x158407988c295ab 0x12ec3cb4ad788b2 0x2b241cb8a9a95b3 0x68c2a64a9b9596)))) (q (q (q (w 0x2b6e28f8a869593 0x123256ec3231481 0x18cc2388adf914a 0x16dc11c892295c3) (w 0x19ec32088df06a6 0xd42491c48d0d06 0x16943c68a010572 0x11d41b74ae3913e)) (q (w 0x13544c5447988f2 0x2b9638f847508f2 0x2b9e44f878d02ce 0x13ec28283c314b5) (w 0x180430881e494b7 0x248e26789228c23 0x9d4574c30505d5 0xd043c6878b0f12))) (q (q (w 0x14942a34aeb867a 0x116c0ce81cb076a 0x12f40148869036e 0x16da576c4cf0976) (w 0x2bbe246889d913a 0x6da578c471061a 0x147c2e04af38052 0x2a3e1a08a8e95eb)) (q (w 0x2bce25e8af30975 0x28ea57bc4250b49 0x101c4c54a3b8a26 0x2bca57cc4cf10e2) (w 0xae42d14afb9426 0x2bfe16e878c95fb 0xdba580c51509f5 0x13c0f94b0389b2))))) (q (q (q (q (w 0x2c1e26a84ba960b 0x2c2623584270911 0x2c2e21d843906dd 0x21c4586c4111315) (w 0xef441e4b0f899e 0x2c3e5878b118816 0x262a17dc2fb1609 0x2b92582c36b09b2)) (q (w 0x2a0c1a84ae582ae 0x1152541c3070b6a 0x24542e34ad595aa 0x14641b74b138a36) (w 0xbec2824b158b8e 0x169a17dc45b1626 0xc1c1a84b1785ba 0x2c6e08884589633))) (q (q (w 0x2bea58ec30706a5 0xe844ec4b1f899e 0x160c18f85c493b3 0x183630681ae9643) (w 0x2c8e0ad80b11391 0x2c961b5838d1315 0x1632368cadf0da1 0xccc2e34b278552)) (q (w 0x2992595c51b1653 0x7442d34a658346 0x2cb628984db0a8e 0x1e32597c5831481) (w 0x126c27d4aa39546 0xcc41998a409663 0x2cd6183899c9667 0x119c38f8b330b89)))) (q (q (q (w 0x2cac38f4b3788be 0x174a59cc45f08ce 0x125c57d4b3b8606 0x2cfe46c89be967b) (w 0xc1c4914b4181a2 0x2d1610c85c49687 0xa0a5a3c1670f19 0x2d2614c809305f2)) (q (w 0xdba5a5c0af0291 0x117c53e4b4d877a 0x286e2328a1a969f 0x290452782d71545) (w 0x263e4c785b0949f 0x2822551c05b00ed 0xae42d34a0982be 0x2d4e29085c296a3))) (q (q (w 0x26fa56ec2a115b9 0x23645aac36f0a3e 0x1c742ae4b5787d2 0x2cc17382768e3b) (w 0x15b425686ff0aa6 0x16c42db83730872 0xec4329861f06de 0x17642eb83ad06ca)) (q (w 0x7403f804511d2 0x106c20f84470892 0x233c458891f11be 0x9de24486790cf6) (w 0x1d643c7879107be 0x13941c8879d084a 0x296c1b68ad48c3f 0x100c56a4b5994be))))))) (q (q (q (q (q (q (w 0x1e4c1d18b1110da 0x187e3d0861f16b7 0x14bc35384cf0f2d 0x187e30f8b5d8f32) (w 0x9da5afc51506dd 0x1e3c3c883df0716 0x13943ce84250eb2 0x233c50d427796b6)) (q (w 0x2d861ef841b16b7 0x10e45254b638f42 0x115c1b780f310d2 0xf6c58883cb078e) (w 0x19e42fe88cf0836 0xe2c212848b0d06 0x1bfa434c37706e2 0xdbc36f843902d2))) (q (q (w 0x1e4c43483cb07a6 0x12ec1b8879116c6 0x14bc35387970716 0x187c13b8799093a) (w 0x9de3d084250f3a 0x170230fc40310d9 0x2ccc30448699622 0x210445884d70892)) (q (w 0x12244ac85c50cf2 0x10942ce8b5d1622 0x129c4ac88408c13 0xd941b78373081a) (w 0x292e27288e9075a 0x127456cc52f15b1 0x17643298a4b0f32 0xdc400e804500fe)))) (q (q (q (w 0x106c20f84470892 0x122433c88cf1162 0xf7c304838b1622 0x1e743ac878f0f22) (w 0x2b52304c277084a 0x23641b78a4b873a 0x2b625b1c43b0872 0x12741e385230a82)) (q (w 0x21b422a82190f32 0x103420189970b8a 0xe2c588843f06da 0x9dc304879316c6) (w 0x18261cf836e84ef 0x23a4329836506e5 0x11403fc07f0bb2 0x106c2238449003a))) (q (q (w 0x233c4588365883e 0x7ca329c4890cf2 0x17fc30b4ad9841e 0x11f453a4617849e) (w 0xdba5b2c36f16c7 0x195c1cd4b67880e 0x16c36f465791c6 0x29c3c6813b02da)) (q (w 0x269438f82dd149e 0x159417f812b0b4a 0x2c942d885b706de 0x4ae0a880f30f42) (w 0x15342a982910ae5 0x9d40af8a3696d3 0x169416e87890f1a 0x28de2a685530aca))))) (q (q (q (q (w 0x15941a58aff0b49 0x1e6c28585b10a7e 0x263a1a5c4c5099e 0x192c1a586470a16) (w 0x28dc0d1868b0c9e 0x22c42ef86ad0d92 0x1e3c3ca86710cde 0x10a42468b09094e)) (q (w 0xd2e244842d0dfe 0x2992285c42d1541 0x1e6c32388710c9e 0x146c2e14671894e) (w 0x1a2c0d18b68931f 0x29961b3864b0d66 0x106c20f801d00fd 0x16c09d407f808a))) (q (q (w 0x1e3448480a702ee 0x269416b82dd1482 0x16dc2b282ff0b4a 0xec41b783d90b62) (w 0x10b432b86ff075a 0x14dc03f8429084e 0x112433880f3008a 0x22c448f88df088e)) (q (w 0x1e5433c867b119e 0x129c1ef87590f1e 0x15b42a84aa18f42 0x92c39e85db151e) (w 0x293c3c681f702be 0x293e3ac879505ba 0x105407580ab14a9 0x131429f4aff8b4a)))) (q (q (q (w 0x1a3457f8a4f15e6 0x28dc24981a31426 0x233c48f85df0ce2 0xdbc09586c90d9e) (w 0x11432b83ad0762 0x111c22486ff072e 0xd2c0a88429085a 0x2a84584848d0912)) (q (w 0x1e3c3ca87a1164a 0x4ae253879d07be 0x13542d08a6715f5 0x29941d68b6306de) (w 0x27fc21484270e3e 0x247c223844900fe 0x1e3c3ca88cf1162 0x13941ef85910eb2))) (q (q (w 0xf221a5c5ab094e 0x2d8c1b7853f86ea 0x27fc32b871f075a 0x111c2248397008a) (w 0x177e272878f0f2a 0x169438f82dd168d 0xe341b7858116c6 0x28dc1d6849315f6)) (q (w 0x177c33786ad14ca 0x142c21484270dfe 0xd2c33c848d0912 0x1e54253812b0b56) (w 0x1e741ef85910f1e 0x4ae27282770f22 0xd2e2b289f909f5 0xeb61cb84ad0a9a)))))) (q (q (q (q (q (w 0x195c1d8834b0b61 0x1141d6841b0852 0x237c2238449072e 0x19ec46788b1123e) (w 0xf7c3c787950cf2 0xf2c1b783f709ca 0x28ec2234045879e 0x19e402288b10f42)) (q (w 0xf4c36f8a03091a 0x4ac3cb849b1082 0x9dc3c8879d07be 0x14bc57d8796808b) (w 0x1143cc849d16ba 0x29d456a404584ee 0x101c436412b91b2 0x2bac39e434b8822))) (q (q (w 0x11e4079871f141a 0xeb61d1886d08ba 0x28621fbc42d14c1 0x1a0c3208ae31402) (w 0x2952285c67b11be 0xeb41ed850b017e 0x178c2fe83a30f12 0xeb633c88cf0d06)) (q (w 0xf22285cae515cd 0x101c52f85a10966 0x21b456a8af906da 0x2c941d6850b8a16) (w 0x1e743c883a30f42 0xeb613b80450f26 0x4ac1d6850b0919 0x1143c983a30a7e)))) (q (q (q (w 0x29e41b743ad84ee 0x177e1b68a4a8a17 0x135426788d90a16 0x2bea32bc49d15f6) (w 0x9dc1d6849d16ba 0x16e41c685a0875b 0xdbc1a589f88ce3 0xefc59289170d9f)) (q (w 0xbec338812a93ff 0x13ec282820f13fe 0xdba095c49b0746 0x1b1a17dc8d914fe) (w 0x1e4c1d687970256 0x2d62022c277008a 0x11e422d412b8746 0x106c00e837284ef))) (q (q (w 0x14e42d8401d883e 0x2a1a1d6c5670b2a 0xd9229cc36f0a32 0xf7c329436587be) (w 0x1e3c25387911226 0x1e4c27280450eb2 0x2a9a329c8410f3a 0x247c53646718ace)) (q (w 0xf7c2b38a1b119e 0x247c3278ac893ff 0x159c4ff8a1b0c8e 0x2cc24ffc3df0a6e) (w 0x111c03f8397094e 0x280c46788b113a6 0xf4c24486df0cf2 0xf7c4ff87a10a26))))) (q (q (q (q (w 0x1e4c32987911226 0x1143cf87590f1e 0x187a03fc4e50f3a 0x21441d6461f8816) (w 0x122433d867d11be 0x194e3cd879d075b 0x21be43683db10dd 0x233c29f83a311b2)) (q (w 0x1e843c884890cf2 0x1e7c1d189130ca6 0x14fe03f8841008a 0x19c43d088d912b1) (w 0x214429a868f0d2e 0x19ec33e834b11be 0xf2c1e7848906de 0x14dc272879d094e))) (q (q (w 0x1e842b389fa8a6b 0x126c27d85070a26 0xe8c29f89130a6a 0x1e74022879f00fe) (w 0x166c29e835480ff 0x14fe1cf8b008a6b 0x111a329c3a310dd 0x22c420d8671925a)) (q (w 0x122433c868f919e 0x1e8234bc79307be 0x16542b3886711b2 0x16d2437c4c50a82) (w 0x1e84484892d8ace 0x1152484c8d908f2 0xf6c3c68909078e 0xdc4507841b1492)))) (q (q (q (w 0x1a9c1e7886f0976 0x19f446788df10a2 0x1a5c24486790cf6 0x1143cf87911226) (w 0x1b143ce807f093a 0xdac241404580fe 0x91c12585da80ff 0x11ec19785c48d2f)) (q (w 0xdc455f49098e3e 0x13bc2a949fb8836 0x34454f49ff87b6 0x283e14688829403) (w 0xf6c17e84d51571 0xe5c1d18793088e 0x22c402288411596 0x28245684a198cf2))) (q (q (w 0x286e1f6836e9413 0xddc1ba890b05fa 0x1a9c50c8488946f 0x23c44df4a198f3e) (w 0x13545a080d10e3a 0x1e4420d837110aa 0x15d424b89bb07b6 0x122433c88cf1082)) (q (w 0x293e1db89809477 0x51c0ab89090689 0x286451d86a69213 0x2a6a50cc0450f3e) (w 0x2b2a50fc6a7143e 0x29863538a3b8746 0x164450f8a678f26 0x287e42080451432))))))))) (q (q (q (q (q (q (q (q (w 0xf6c1b589a10835 0x28024d0c55d0e3a 0x1654262885506ea 0x22c442889a10aca) (w 0x1e4433c867d119e 0x122424b84450b22 0xe3442a49a18d4e 0x125c4ec8abb06ea)) (q (w 0x2214523859a9403 0x1e341378789128e 0x29b650086a6948f 0x287c50c89a10f26) (w 0xac24d0c841008a 0x1e240768a198572 0x9bc31480250046 0xfb44b686751216))) (q (q (w 0x3441b78a9f0812 0x130c26a81a505fa 0xe9c3c98a3710aa 0x125c5658a3b073e) (w 0x1e4421686ff0d4e 0x157250fc79f084a 0xf3455d4a378aee 0x287c4204a3b87a2)) (q (w 0x26fa50fc9a1008a 0x26ec068871d080a 0x15d426a84971402 0x28041c689909403) (w 0x11450f85750b42 0x1a9c3cf89a1084a 0x26842c889129403 0x25e426049a19402)))) (q (q (q (w 0x10842d183710572 0x1bfc21f80b30aee 0xf4c36f49798f22 0x287e21c8a2a9403) (w 0x1a0c31489790f11 0x122c50f8679119e 0x25e64d08045099e 0x25e4500ca031401)) (q (w 0x28aa4bcc9a10716 0x1b1c1e782fd0806 0xf2c4a44a1f8f2e 0x1144bc8a1e94f3) (w 0x133c59e49799342 0x2b8c51c841e943f 0xf6c2bb8641119e 0xdbc34186791406))) (q (q (w 0xf3c24486df05fa 0x29fe3c883d30796 0xf2c4a489cd0d7d 0x1144bc8a7f0f32) (w 0x172a4bcc7a11342 0xf403285d30106 0x283418782490566 0xd441aa81f7017e)) (q (w 0x1e243c68a4115c6 0xb5c32085fd0c52 0x269434182b905ba 0x280c2bb848d0b4a) (w 0xf2c1e786df06de 0x1e4421686ff07a6 0x1e543d08979084a 0x1e7c02287590f1e))))) (q (q (q (q (w 0x265c1b7403d9342 0x2a4a4bcc5130716 0x19042d182b906ae 0x1a0c501854105fe) (w 0x122436f89bf0b8a 0x15d421283d31622 0x256420282fc94ff 0x2a4c24c88f09527)) (q (w 0xf2c4fc836f137e 0x15d42d084d910e2 0x1143cf803d14fe 0xdb421e403d9342) (w 0x6f43064a7f86d2 0x30444283550b9e 0xa043c48947006e 0x1e3413787590f1e))) (q (q (w 0x291e19c8a468c1b 0xc1c2db84eb05d1 0x19e434787929537 0xf6c1e584891576) (w 0x1644489879105fa 0x2a7e14d82828d1f 0x11624e2c4d31389 0x1e4c38f83db08f2)) (q (w 0x21e44e5841f01e6 0x227c5248a0d0f16 0x1582550c7890672 0x25ce523894712e6) (w 0xc1c54d89e30b69 0x14bc3cb89730f16 0x27b42db49738f1a 0x1e4c22384e90f12)))) (q (q (q (w 0x233c1ed83e9083e 0x19ec46f86791162 0x28e436549e38912 0x278c4b983710842) (w 0x1a0c2f186290c82 0x214433d88df119e 0x2a8424486790cfa 0x1a0c2fe83cb06de)) (q (w 0x280c2448679119e 0x1a3c3cc83d30dbe 0x164448987910f42 0xf44d08045079e) (w 0x69444287888d1f 0x9bc51f85410982 0x15ec1e986df0ac2 0xbfc51346cb8f1a))) (q (q (w 0x1b2c20289738b8a 0x19043c88aa10f1a 0x233c34186290bfa 0x122c33e88510cf2) (w 0xdbc2bd85911226 0x19044b946cb8796 0x25ce3c6848b0d06 0x1e4c38f80f915d1)) (q (w 0x1e2c4b988d908fa 0x2042b0826f0c1a 0xddc20d842107b6 0x2a84365878d06e2) (w 0x15ec54986c5094e 0x178c46783cb06de 0x19e432085fd0c52 0x1e44489848b0d06)))))) (q (q (q (q (q (w 0x1a3c1e78a010b22 0xf602289a1007a 0xd92022c3b71311 0x122c33c88cf1162) (w 0x18364e68a7886cb 0xf22347c8590b29 0x45448586c586ee 0x4ac22d849b012a)) (q (w 0x4ae353886d0746 0x1c7c232879308be 0x1b2e3d0803d08e2 0x123c33c88cf0ca5) (w 0x7ca329c03d08be 0x126c27d85050a2e 0x1e44329891310e2 0x45c08a834b0c3e))) (q (q (w 0xf2c1e7845b06de 0x11c438f845f0746 0x25ce01e84650f26 0x1bfc58584391495) (w 0x2bec1b889c90162 0x262624e84cf0976 0x11624d0c679091d 0xddc1ed82a7157a)) (q (w 0x165426284bb13f6 0x27b6452848e93c7 0x1c7c22f885913c5 0x233c232879308e2) (w 0xf42b389a1123e 0x1e4c22f89890f3e 0x12743c8803d08ca 0x1e7436587a112e6)))) (q (q (q (w 0x1e844b987990d7e 0x2c7c35f49898d96 0x12744c484251226 0x1e8436589730f32) (w 0x247c54785508d97 0x2bb43cf85671342 0x11641ed86a7093a 0x117c086845b0746)) (q (w 0x1e74365873d0f26 0xf423284710e3e 0xe8c36349738f42 0x11c438f810d08b6) (w 0xf4232879308be 0x244c57686a69313 0x12744c4879712e6 0x1cf4086845b0746))) (q (q (w 0x11c438f845f0d96 0xf43d084650f26 0x25ce1f78b1a8d97 0x25224c4c3770981) (w 0x27ee1ce89e387d2 0x9e2513c45b08b2 0x270430e82eb051a 0x18c3c68001060e)) (q (w 0x17f42f188cf1542 0x19e405f80b70c82 0x123c4f586df0d06 0x1cf400883d3079e) (w 0x454086878b1216 0x1a9c51380f3022e 0x15243ac878f0ca6 0x1c7c36589730f22))))) (q (q (q (q (w 0x1e84232879308e2 0x1b1a008c03d08be 0x183453047598ca6 0xf43d084650f26) (w 0xf2c1e78aba8c1b 0x1e5c420852f0f32 0x4421289130c1a 0x1e8423287930d96)) (q (w 0xe9c0f94011807a 0x27bc306c4fb09fa 0x2104365c5131672 0x2cda4f7c49b1383) (w 0x1ac2513c4d70b3a 0x1e342a6899b149a 0x28b417f832f0aca 0x12ec24984f30b8e))) (q (q (w 0x1c7c22f8b0b144e 0x1ae42ca499b88ce 0x7459b88cf0aca 0x12ec32484c5039e) (w 0xdec27988e30986 0x1e3c3ca8539150e 0xf7c230846308be 0x14e63cf84a70f3a)) (q (w 0x1aec1a9853d0b29 0x1e3435886ab0c82 0x219c17f832f0a9a 0x197c24984f30b8e) (w 0x1c7c22f853906d6 0x1e441ef803d08ce 0x1e6c00887930f3a 0x132434745398f3e)))) (q (q (q (w 0xed44cd8b6490cf 0x1644532837b0792 0x442d5878f0f2a 0x119c38f846108c6) (w 0x266e25384e5007a 0x7647186490039 0x247c4cd85390791 0x1e4c3c883df0cf2)) (q (w 0x28c229cc48f0f3a 0x106a324c2ff065e 0x14e44cdc371138e 0x1e4c3ce879107be) (w 0x289e33286ae8a73 0x151c32082390c91 0x2ccc2a684d30d62 0x256424985c70aca))) (q (q (w 0x117c29c86cb0a26 0xf7c01e84670e3e 0x443c9879d0f22 0x1e4c01e801113de) (w 0x133c4cd84ba8a73 0x266e1b68ada8c93 0xdf42cd8a49128d 0x214420f841b003a)) (q (w 0x123c33c867d119e 0x1e7c253878f0f2a 0x148452049ef8c92 0x2cdc1b785c70b0e) (w 0x117c26984d11666 0x1a9a516c4670e3e 0xf4230846313de 0x1e4c3ce879107be))))))) (q (q (q (q (q (q (w 0x1e6435f8539093a 0xb7c2d345398a72 0x2cbc59b49ef89ae 0x133c3534a319672) (w 0x27bc518849d15f6 0x27040084a31807a 0x1e5c24d86c7007a 0x244c21686ff1462)) (q (w 0x1e4c3c88539084a 0x29d448945398022 0xe8c3298ad5084a 0x4429c803d08be) (w 0xdd458346538f22 0x133c1e384ba9383 0x1a9a518c9c10a16 0x21644374a398ca6))) (q (q (w 0x1e7c3ce84bb09a2 0xf6c22a839d1462 0xf422f8653093a 0xf1c29c80111472) (w 0x117c29c83db08aa 0x21bc25d4859807a 0xdc432483cf0f3e 0x233c428841b0d4e)) (q (w 0x14e424786790cfa 0x1e74329849d0f22 0x195c489464990b2 0x443298649084a) (w 0x194c36345398a72 0x290229cc5390f2e 0xe2414f84bb039e 0xbf42b1855d06ea)))) (q (q (q (w 0x27040684649892e 0x72329c497137e 0x3444aa401d938e 0x1e7c00e837b10ce) (w 0x1e4432483db0ca6 0x129c24b86cb0f36 0x118c22f878f0f2a 0x1e4c01e8b3908c2)) (q (w 0xbf200ec0110a72 0x1b2c4ac8555079e 0x7442042fd88be 0x4429c879305fa) (w 0x251c3cf401d807a 0x1e341a882b90b46 0x171417f85fd1542 0x19e42bd8641119e))) (q (q (w 0xf3c247836f0d06 0x1a9c4358a2d0f22 0x1e4c008853908be 0x1e6435f801d007a) (w 0x269459b401d803a 0x14e400889130aea 0x74212803d0f26 0x14e45368010803b)) (q (w 0x24c54f42fd803a 0x278c22c856105e6 0xbce2e085c50a3e 0xbf4179857b14f1) (w 0x74008803d08be 0x1d643c842f38a72 0x761798797003a 0xb7456e82190669))))) (q (q (q (q (w 0x1bfc2e28b3305ae 0x15d44df89a50b4a 0x1e442128913085a 0x117c0088539003a) (w 0xf4c0954011807a 0x4422f8a030dbe 0x11c438f84650f26 0x299a00ec03d0f42)) (q (w 0x1e8400e803d08ca 0x1b1a095c0111402 0x4450186df1476 0x1e842328793003a) (w 0x760958797007a 0x49a095c3df083d 0xcbc09f814500b2 0x57c37f878d014e))) (q (q (w 0xbce0a8814702b6 0x39c0d286291431 0x1134017802b0cea 0x267c1cb80f31216) (w 0xdc405583c9029e 0x2a4217ec41b083e 0x2c2c325879f0992 0x15940d184170d16)) (q (w 0x1aac35c85510aa6 0xf7c17e8661119e 0x1cf444f879107ea 0x1e2c17980a704ea) (w 0x28a450487890dfe 0x5443c787950a52 0x1e6c2308463090e 0xdbc253845f0f3a)))) (q (q (q (w 0x119c38f83cd07a2 0x4400e803d0f26 0xbf6084814e85e7 0x13260558a49068a) (w 0x124c26183c70a09 0x1aac15b8553034a 0x107c33386610c52 0x1a9c59c81f30992)) (q (w 0x1e2c13a879107be 0xbcc0048a090f12 0x1c7c3ce848702a2 0x7401e879308ce) (w 0xbce0088a070022 0x2102264c3df0835 0xccc29142f385e6 0x15ec2e085c501a2))) (q (q (w 0x1c7c1e683d106de 0xf422f801d08ce 0x1e4c00882f3140e 0x148a179c0111402) (w 0x24240a2834b0436 0x54444f832f1532 0x28a437f836f014e 0x30c1d2890a8a73)) (q (w 0x4340a78ab508b6 0x14e43c6834502be 0x28240a883cd07a2 0x741798a290dfe) (w 0x1c7c008803d08be 0x281c1e9801113ea 0x159c45e40118022 0x111c47a8422803b)))))) (q (q (q (q (q (w 0xbce45a82ec807b 0x168a29cc5830b49 0x2c442d04649881a 0x171232bc5c10ca7) (w 0x18a415a46bf8afa 0x1b2e16d85a68d8f 0x168c2c6c40d0b19 0xeee1dd805e8dbf)) (q (w 0x197a38fc0f90891 0x2440c5465f892e 0x119459a4759804a 0x1e36084875e8f17) (w 0x1eda3c9c5610f69 0x22a458e42cd859a 0x125c282479588ca 0x1e66201887e8f2f))) (q (q (w 0x1e323cdc54b1105 0x27cc58e478d8216 0x15942b387928f3f 0x3ec07f85d88f27) (w 0xb2418783508f43 0xd4414a85b490b3 0x8f42e94295861e 0x251458e423d8476)) (q (w 0x4042eb430f860e 0x119c50a486781fa 0x21be23e897690d7 0x2426006800b0ebd) (w 0x2422485c46713a5 0x100c2ae4909800e 0xd0c39f4913881a 0x5b411f8794928f)))) (q (q (q (w 0x1e243d187a50f72 0xd0c1a0833d12b2 0xdbc206861f0f56 0xe2c1e983cb0dc2) (w 0xd0c3c449559622 0x25543d9852d13c7 0x27ce24b891292ab 0x212a4fac61f10fd)) (q (w 0x1e8c4d5c3df1356 0x22c44e1844c9403 0x21741cb81030cf2 0x1ed43d283c90f46) (w 0x1e244f9833b067e 0x1ecc295852d0f5e 0x27d43d5887f084a 0x1e6a4e1c9550e7e))) (q (q (w 0x274c33f85b50102 0xc1c42582450492 0x1e8c58e82950206 0x1eb419d833f0f4a) (w 0x26a43cdc46502ba 0x19ec32085fd11be 0x1ee40ae848f0d06 0x270c1e989590dc2)) (q (w 0x27d43d5887f081a 0x2c4421289550e7e 0xbac4ef849c92ab 0x17142a082ff0976) (w 0x1e8c3dc8103132e 0x1e24588833f0f36 0x103429787af0a62 0xe2c1e5836f0806))))) (q (q (q (q (w 0x1a0c2f185fd0c82 0x574247867b11be 0x1ecc21283d30dc2 0x270e4aa87b10a52) (w 0x133c3db85670b29 0x1ed424e84bb098a 0x14bc3d785290f66 0x270c4a349df8f62)) (q (w 0x25543d885310f12 0x1ec429889e29387 0xbbc3d149e392aa 0x151411b833f03b6) (w 0x9bc3af81b50982 0x11642b080f30126 0x1ee42a0899693eb 0x27d424e89df0976))) (q (q (w 0x1a0c2f185310f12 0x574247867d10a2 0xf4c37089e30e7e 0x100c4e187ab084a) (w 0xe2c1e5836f081a 0x14a43d9852f0f5e 0x220458889550f62 0xa9a440c9c30f56)) (q (w 0xe2c1e5836f0806 0x125c27f49559622 0x7bc30f886d07e6 0x14ac29487af0f62) (w 0x2458889550f66 0x270e20183f092ab 0x277e467867910b9 0x278e264873f0f4a)))) (q (q (q (w 0x125c3da83430676 0x22043d48371084a 0x1ebc3d881ef0a0a 0x1eac3d9852b0a52) (w 0x2a7c2e249f592aa 0x1e6c3da87b90ac2 0x19042fe88df0992 0x1a0c33d867d1192)) (q (w 0xcfc39f87a510ba 0x10943d483430676 0x1eac004888106e2 0x10341e986e11622) (w 0xe2c1e5836f0806 0x22041e3895513ea 0x1cfc19e87a48f37 0x27d60ae816d12ab))) (q (q (w 0x13244678679091e 0x10944f98a038f6a 0x1eac3d7888106e2 0xf2c370836f0c3e) (w 0x1ec43d987a907a6 0x1e2429885330a5a 0x12223cdc38b0f36 0xf2c3d94a0788ca)) (q (w 0x23da504c7af0a56 0x1eaa47bc4c907be 0x2b541a1833b13c6 0x2c441df8ab10f6a) (w 0xf2c3d9852d0f12 0xdb41cf8a090f52 0x278e4408371084a 0x109430f8b610f55)))))))) (q (q (q (q (q (q (q (w 0x265c3dc888106e2 0x28261c589e306de 0x187c3d58b610f51 0x10941c589e306de) (w 0x285644083710f6a 0x11c47480bd1099 0x23dc22682ed075e 0xcbc3d187a50206)) (q (w 0x17f41ef875d064a 0x198447986670bc6 0x213617f87b90992 0x1c8407b846711ed) (w 0xddc3af8079109a 0x17143d9852b0f5e 0x1ea450a87b912f2 0x1e6c4408371084a))) (q (q (w 0x1eac206840b09ca 0xe2c4f1836f0c3e 0x23de4a3884d8f6a 0x282428384650b6d) (w 0xcf43d187a5060e 0x1ecc4bc87b90682 0x237c47b87890a5a 0x1cfc3d484c90cc2)) (q (w 0xdc421287b5109a 0xdbc30f87ab1102 0x19fa426c38b13c6 0x1e8c137830708ca) (w 0xcfc2b0873f0f4a 0x103421283430676 0x19fe1c5836f0806 0x1ecc3c489790f72)))) (q (q (q (w 0x27cc3d7852b0a66 0xdbc30f87ab109a 0x26ca426c38b13c6 0x13ac2d948f78a92) (w 0x278e1e388809367 0x282622d809508a9 0x1ebc1bb875f13c6 0x220442687b10a5e)) (q (w 0x17124f1cb110f36 0xf2c33f4a158662 0x13243da85310f12 0x1ecc5038679119e) (w 0x1eac21287a90a52 0x1ec4440837113c6 0x8da33fc7b9109a 0x244c19f84b903ea))) (q (q (w 0x10342e085430a42 0x286619e873e940f 0x1b8433f8a071405 0x10941e583d306de) (w 0x1e243cd83710716 0x1ea429487b30a62 0x21343d8852f0f5e 0x2c444f187ab1102)) (q (w 0x1e6e0d884bc8cff 0x275a426c3070039 0xed41d548818806 0x278e459844693af) (w 0xdac2214a038916 0xc9c48444418882 0x21c0a244438656 0x8542e340878282))))) (q (q (q (q (w 0x73c0dc4a078422 0x2ac424b8a5c8373 0x28b61c8836e9453 0x28c613e85790abd) (w 0x4f409f821700bd 0xb4c16c89089473 0x28fe0b2871a9477 0x291e0d28239046d)) (q (w 0x1682524c8d908b1 0x9d42a74a4b961a 0x153449582b4949b 0x16842d385650572) (w 0x13140d2894094bb 0x1382530c4bb0986 0xd4a532c19d04aa 0x23041aa4a67928a))) (q (q (w 0x29d6047818e94db 0x117422d84051699 0x157414f8282951f 0xb045364a918ac6) (w 0x130c0e781b694db 0x42c0a741b78976 0x2a6604f80ea9527 0x13ea550c40901d5)) (q (w 0x1302553c50515b2 0xe145474ab58722 0x2aee08f8ab98792 0x154a55ec3a30a09) (w 0x24742a84abf87b6 0x2b2e13a85509593 0xac2568c3bd07b1 0x127c4984ad984ea)))) (q (q (q (w 0x18841584adb86c6 0x8841744add8c72 0x2b8e2de8b268443 0x2b9600180090191) (w 0xfca573c9b907b1 0xfa45244ae9880a 0x133c25e4aeb86de 0x2bec0e6864895db)) (q (w 0x2d7a57fc4bd15e6 0x146c3664b018716 0x18b414c82f709fa 0x1c72583c5a5134a) (w 0xbc428285c5089e 0x15d42ae855f05ee 0x18b451685a29613 0x25c5838b09145b))) (q (q (w 0x2c1e2ba855f0aba 0xa6c28182f50505 0x14642e085c3076e 0x146c19185c285eb) (w 0x269431682990d9a 0x244c58345038b4a 0x157404b82f50a06 0x13fa17ac5750abe)) (q (w 0x157404b8a2d05ee 0x141217bc9130abe 0x2a2a27fc4fd0772 0x107a17bc2f7077e) (w 0x5743724503817e 0x3d439849138e86 0x13f2516c7c90ea2 0x28343a84a8b8a2e)))))) (q (q (q (q (q (w 0xac2583c7b311f6 0x14b43d98b0711a6 0x63c1bb84c3034a 0x2c1e253826f074e) (w 0x202c3a880f70e61 0x3a40a88b070a5a 0xddc26187590046 0xb840a183a7031e)) (q (w 0xcfc19c82f901a2 0x23c41f484090682 0x2a2c15c899106de 0x86c10c850509fe) (w 0x1b3431681e909fa 0x16844d285a50532 0x157c2ae809705ee 0x34617b85a1071a))) (q (q (w 0xbde00580070d09 0x3400580070ec5 0x1c00586768d0b 0x343b34b07801a) (w 0x1492584c0070016 0x1662292c547077e 0x4743b344918922 0x125c2614b0d8232)) (q (w 0x2c9624b84bc9637 0x162a593c40507e1 0x2d142e0458b92e2 0x2cbe2908a6492e3) (w 0x79c598c51b09f9 0x16262c585889667 0x162e23284670e6d 0x151a59ac4670e45)))) (q (q (q (w 0x11c44084b378a26 0x1bca2c5c58b0e56 0x170a59cc6f70ace 0x198c0954b3d8aea) (w 0x1dc1e080608cc7 0x3bc05480e680c3 0x2d061e185228153 0x1712521c5651485)) (q (w 0xd3a5a0c5c31682 0x9545834add95ba 0x23642414b4584b2 0x2d1e2088a95077a) (w 0x2a2a5acc5170a01 0x14b439e4b5d83ce 0x2d860e8854696bf 0x137626e83850975))) (q (q (w 0x9861308267160d 0x2562133c03301d1 0x171a542c513150a 0x151a5a3c5c3168e) (w 0x10ac3474b63899e 0x17043aa85650e8e 0x29e41e5847305f6 0x1d3a5b2c547098a)) (q (w 0x112c1cb84f1122a 0x19e42f188b105da 0x119c07c848d0d06 0x1b6c0b18b650e92) (w 0xccc38d821105fe 0xcb419187410e86 0xf4c29083cf168e 0x160c18f85c282c7))))) (q (q (q (q (w 0x2456297874e863f 0x15043294b658e9a 0x194e2c18b21063e 0x26942d385b916c1) (w 0x18fa5b5cb1109b6 0x5ac1a88b6d93da 0xb7c17f87430df6 0x168c2e282b905b6)) (q (w 0x1d325b7c42509b6 0x108425881a5097a 0x268431088cf056a 0x1bec16080b302d6) (w 0x147c24e8b0b0e8e 0x268639f84250a26 0x2db41a982390a8d 0xbfc192871b02ce))) (q (q (w 0x136c21289a10b8e 0x26865b58b6f0aea 0x26864d083390e85 0x26945b5c58114f1) (w 0x194c58389a116df 0x12f4297874c8ca7 0x169c3a7849d039a 0x26942ba84db165a)) (q (w 0x2cb62c185a09343 0xc145b8c8a906a1 0x171422f8a950e36 0xb5c3a186fb02d6) (w 0x160c15c82a105aa 0x144c2e14b7389b2 0x2cb45b985a496eb 0x1d044d08b070b06)))) (q (q (q (w 0x256448a46538ca6 0x2c44267874d0b3a 0x2c4432949158ca6 0x5b445d848e9343) (w 0xe2c2128b4705fe 0x9942a186db0e86 0xd42130c23904c2 0x123c341864115fa)) (q (w 0xb6c2d148bb82d6 0xbfc45d874315fb 0xdbc37d85810b8a 0x9842a3851f1616) (w 0x194c583838b084a 0x168a130c9a1122a 0x9842c185c50542 0xdba130c9151342))) (q (q (w 0x237c330465387ae 0x2ac4029875a9177 0x11943a4475b91de 0xe441c38854922b) (w 0x2cb61df8ab09343 0x27cc1b78b73873e 0xa0c0048aa696ef 0x28145838b798362)) (q (w 0x125c2ae85630af2 0x2dde1ba8b7696f7 0x125c2bc8a13160d 0x2df61d38b2c9427) (w 0xe9c5be82f51451 0x157c43880970cee 0xddc24b8b771426 0x19dc1cf8a1a9427))))))) (q (q (q (q (q (w 0x284c10781eb1562 0x19da509c37506ee 0x13fc1d3836f07da 0xddc24b8a130a0a) (w 0x135c25e4a1386ea 0x14745bd8b071437 0xdbc27f839f1562 0x284c2ae85770af2)) (q (w 0x14761ba8377092e 0x122c38d81510279 0x233c2f186790d6e 0x1194215841b0cce) (w 0x14b43a84a138eae 0x1cf4509851316ef 0x7bc027804b0e82 0xe9c5588505140a))) (q (q (w 0x10241f687490cee 0x23c43a383db07d2 0x284e24b896d04de 0x2c1c2698b790979) (w 0x1414514820f140a 0x15ec1e384971562 0x25b4509855d0afe 0x14743aa8b7306de)) (q (w 0xdc424b837706ea 0xfbc1d486768a3b 0x1454268836e940b 0x138c1b48a289427) (w 0x6da5b9c57d1426 0x147424b800303de 0x25c0da867696f3 0x28c42ae855f03e6)))) (q (q (q (w 0x6d40f94a318af2 0x157c04b827d0cee 0x15fc5b94b7b8aba 0x13dc5838a3116f6) (w 0x125c26181cf041e 0x2dce5bc851d10aa 0x1cf42968a790ea1 0x2de40d08b7b0afe)) (q (w 0x2df624b851d0986 0x16525bfc465088d 0x2dfc33788510856 0x6d450287490e8e) (w 0x28943ab83db16fa 0x1d542b2857f0afa 0x130c0d08a3116f6 0x147442a84c5092e))) (q (q (w 0x2dcc558839716f2 0x28c600281b6940b 0x2c1c0f3840707e2 0x130c42a81cf140a) (w 0xa0a5bcc4970a3a 0xe845bc4b7b812e 0x25b42c784d506de 0x2dcc5588b7b0abe)) (q (w 0x281458385ab03d2 0x215424b84c3039e 0x28c41414b738a3a 0x1d5c0b18b769463) (w 0x1cf4518856316e6 0x281458381e703d2 0x215424b84c3039e 0xe9c33b4a058a3a))))) (q (q (q (w 0x1d44296873d036a 0x141428e84c30a26 0x1cf624b8a0509fa 0x2d7c0d0833f0505) (w 0x138c1b5858f0abe 0x147442a84c3039e 0x13fc29381a10ea2 0x125c50284fd0e7a)) (q (w 0xdbc2bb80d09463 0x13fc28e885509aa 0x28c65188497140a 0x10ac16380b314c1) (w 0x9401180ed0df6 0x1d1c39f84c3036e 0x134028814296bf 0x1c6c5af81b50cee))) (q (w 0x1d041f487491172 0xa6c14c829d0aba 0x27cc4b6857f04fa 0x284c3aa8b0711e2) (w 0x1d5c51884cf1516 0x215426181cf0e7a 0x141c28283970a3a 0x1cf624b8a0509fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1425454),(14,309521584070535900715876286496),(30,27808651550416138681237526),(34,121510196502728),(48,53199082463666751790989448),(63,995415378108162204),(66,503637179181652529255754080857739783372866),(67,8117414157133615882380),(84,455616342022563348727372857480),(104,1121530463943221474),(149,12618090910408166268950),(155,121508719665298),(177,1139543208487010334),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(209,194620672491619),(215,10847144907794660253702),(219,1040455772025503878),(220,128108541042822),(234,900821639964467334),(240,9150422825756194070571),(242,10994736874783114616842),(246,1062978718233223343),(249,837765199746654346),(250,1053944578930204810),(272,94902890714777104454901799),(286,117269494144196338226946082),(289,1080959577744744497),(304,9335174030106943537182),(307,65289410570967669760229521),(310,8855301946026721869968),(315,986399382491603098),(316,11289920813158069854226),(317,11289920815357093109778),(320,1094477525801844870),(321,102266662445202),(322,133053390684339),(323,1089973376486105234),(324,133053390676114),(330,114859759342597481028821024),(339,120960977617035),(358,1116928445541433369),(369,136352328261805),(377,1562782060006162458),(378,1139547611231772898),(379,8929034874177625145458),(381,9335174027361318961352),(382,720663362091008147),(391,37781330205425513064038426),(397,1139540462862344379),(399,1139547610761617589),(421,134705946779861),(434,19109802627393729415829663466138124320),(435,14794739153262386675778),(441,1468229558448218118),(449,15532626932808100134920),(452,127008761258150),(461,1486246156249423882),(470,4612231017211802386520),(477,914325292021031050),(498,12470404365078758055954),(499,12470512453668838203410),(507,1540278906819895321),(544,16644776088),(545,869298643206905910),(572,121510733349021),(578,1135028616293875868),(584,4464634533977927385120),(586,130307832815788),(588,15705358563),(589,16242229475),(590,16242262243),(607,1040455772025438313),(612,12618090910408166268998),(614,931039717331005828323848421448),(622,1085494518957547689),(624,9150670557827942449320),(639,129207784546474),(641,12617969311018801094687),(645,76473745650166570851860680),(646,20771479616325677961960456857401491490),(648,13429734148749316948012),(654,8966176092742223118366),(658,9298244509318241452204),(666,931027628072796158036596424736),(668,1139547609419415733),(671,132506923581645),(697,13724936103172250435636),(708,9150688575525389566132),(709,138553096110173),(710,1135041812513890484),(741,14351864145614343323654),(742,15436693638),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,2312442300355490579888528234397714),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,3449143),(751,133055672705229),(752,3514655),(753,3547451),(754,37782916774058281973399612),(758,3514649),(759,3547417),(760,3416349),(761,3514653),(762,3383583),(765,2810177),(766,3547423),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,14499591248083033849922),(771,1783487032204247086),(772,129206845006024),(773,3186983),(774,8707921672960638042284),(776,2150183021712667094620374800023562),(778,3350827),(779,2271877479334687806636249575604240),(781,3186995),(783,129207314882773),(784,3383607),(786,19260997664),(788,3547447),(790,102266997989522),(791,3416379),(794,1693419988129865753),(795,80273610948675),(800,3547457),(801,3187043),(802,13097638698481107927106),(803,1765472633694765102),(804,1121523865128444088),(805,14942313105852063088706),(806,15052993570294320398402),(807,3219811),(809,132505379897489),(810,3252579),(811,1139547611298889960),(813,14905428604010761609222),(815,74962367014719950362837190),(817,34760011924706101771370518),(818,3514711),(820,3318105),(821,1589803657770450970),(822,2842911),(824,1558296054712647751),(825,1418702609883824188),(827,711649014735487006),(831,1777718),(832,1035908187906162790),(834,837768498281513018),(835,1080944184179867760),(836,702641815480746012),(839,544999333566283808),(840,2271889873848535090615370251567138),(843,123616834470152191827386402),(844,14610325769466728251436),(845,2271899778577775247328590166507564),(847,1116972981198831736),(848,1053922586415644778),(849,391851652568793113),(850,1292566082363998234),(851,16108044462),(852,1860050425496748082),(853,3416435),(854,3449203),(859,11585118278274758623261),(862,3088737),(863,1139544311153000629),(866,15503802503),(867,1950089428668301334),(869,1121523865061171369),(870,810746350761476242),(871,616566986089566315569319870664),(872,25569230880),(874,136355885326525),(878,11806208973589243494429),(879,76171514204269013099806900),(910,1099011914909565140),(911,12765561280206010277917),(925,1950094376806252576),(926,8966176092739471556638),(940,116009685147786),(941,73450951463264431981879470),(943,80273610948662),(945,837749804301860922),(947,864771402066083904),(948,11326598117525976858630),(950,98967590600790),(952,981864992377716826),(954,11585118263981107462170),(956,11584825526706189361181),(958,11584848044704326213661),(960,1950089428668399638),(962,86441553801710807428620317),(965,37782289566731082144284704),(966,716158662817660982),(969,7748434220419281494070),(970,4612095881731566338080),(971,1094503917571096746),(972,14564352198),(973,1044962122311000233),(975,309517654212968340240143351840),(976,123615100291544634567647238),(1040,16108011627),(1054,14564360396),(1055,1654985),(1056,16108011694),(1057,1035907085977903135),(1058,2629919),(1059,1445673074652561430),(1060,11548112178695171801122),(1061,10551947470165694996502),(1062,309521584070535900715809177632),(1063,708176663915671796788658446358),(1064,3449209),(1065,1697892797673570336),(1066,1094503917638443206),(1067,623993417178057513059625566343),(1068,11806479223652350337056),(1069,544999332492279840),(1070,193519952601119),(1071,8486484160886587252763),(1072,2892063),(1073,3088695),(1074,3383611),(1075,122407096840658888262115334),(1076,139104597410009),(1077,3357703773920434716701),(1078,129207382008018),(1079,1139547609218121885),(1080,1121530463808970968),(1081,19260964896),(1082,1736849),(1083,1080983767806247005),(1084,86441553801713007995387935),(1085,86441553801716306798895135),(1086,8855139778499468304443),(1087,14564360390),(1088,119861331779735),(1089,282280554095039643588122443794),(1090,11437526296992653131814),(1091,11806479192865622130736),(1092,1135043461982617785),(1093,74959267578856266007511130),(1094,139104596893867),(1095,2629947),(1096,1445688469694595114),(1097,37781330205429911647502367),(1098,76472675527300427052957836),(1099,1139547611231568050),(1100,1139543212648317130),(1101,851266649557827642),(1102,1589839395187032124),(1103,12952387614),(1104,7969714099905478328377),(1105,3121523),(1106,3514721),(1107,2892097),(1108,21542699040),(1109,414366903872913440),(1110,3121473),(1111,707150362641645626),(1112,3383643),(1113,2892123),(1114,2842939),(1115,2580767),(1117,3121495),(1118,36574286084320138514333728),(1119,2629943),(1120,1445686270402805782),(1121,1414228693312036890),(1122,2810167),(1123,1292563883072208918),(1124,3449175),(1125,2810143),(1126,26599578080260235488083990),(1127,3383639),(1128,3088727),(1129,2547999),(1130,86871821705350),(1131,136352327450681),(1132,139103053766856),(1133,16643727414),(1134,2892119),(1135,3416445),(1136,75263602133733207933354120),(1137,14315123807345938333762),(1138,990912324880752787),(1139,1139547611231617208),(1140,32039338462675541940060166),(1141,1400652473420890154),(1142,1139547611231699122),(1143,1094504467595583658),(1144,133605831188693),(1145,3416411),(1146,2842967),(1147,124807925784691),(1148,1139547611231748312),(1149,1121524407836917846),(1150,1085494517078286505),(1151,131957100101662),(1152,8486484121853924925523),(1153,1134992872366907451),(1154,8486340029205837258813),(1155,8929061886975671803965),(1156,98967590600758),(1157,3357703783264471457818),(1158,1058470171004756141),(1159,16108044391),(1160,8486340030308973068315),(1161,864777999537930273),(1162,981871588574732318),(1163,138554573168812),(1164,16107872400),(1165,11806208971939372072977),(1166,3039547),(1167,3383667),(1168,3039553),(1169,616566985867709920896671514656),(1170,1715907196183052320),(1171,37783211921949166198521888),(1172,2842935),(1173,3039543),(1174,14020088512500852293692),(1175,1445688469694595098),(1176,2028404384168011861222355525255174),(1177,1693481561117065272),(1178,3121467),(1179,9298275992726473170974),(1180,3088755),(1181,977373487780929670),(1182,9150639008432972570679),(1183,13651153631026661179442),(1184,36573843362457421347078166),(1185,1116976274834137143),(1186,1445688469694529562),(1187,11744493598),(1188,16174973132),(1189,15772205195),(1190,129207784136843),(1191,15772377286),(1192,1139543212648317098),(1193,1666466560019808306),(1194,4295409694),(1195,139102985822269),(1196,1139544862318485724),(1197,7084261359569871495198),(1198,13651108582383788974135),(1199,1139531116342493384),(1200,1445686270402904086),(1201,139100838338653),(1202,139104060407989),(1203,11585073225236054728730),(1204,134706416476306),(1205,7121204408759574691976),(1206,133605831123122),(1207,1044962122311188519),(1208,139104597278893),(1209,1094495670428213395),(1210,129207314825370),(1211,1139547609688088764),(1212,1139543212648243404),(1213,14020088508102268911676),(1214,9150449786876590481433),(1215,7084252354570109820987),(1216,121510599164104),(1217,134704738697416),(1218,134704738697353),(1219,119311240364231),(1220,127558852329607),(1221,9298280542513307254996),(1222,13872496542762007986201),(1223,1139544861915447469),(1224,9187577558973267247304),(1225,16616688732438838669006218255830958086),(1226,9335151511563212128460),(1227,139104060383445),(1228,990912329109119178),(1229,9335169527061703000269),(1230,3394597262067920928800),(1231,891800697821118603),(1232,1094503917571219657),(1233,1094498968963555482),(1234,136905573990569),(1235,79168461463583),(1236,95667175735327),(1237,284753715345052498618726211606),(1238,157786093322272),(1239,120410617782426),(1240,10551929440923711389721),(1241,14020088509751536091179),(1242,27808651491856696322809878),(1243,2332704912893443004169322554933270),(1244,15503794342),(1245,1099011915513651410),(1246,1292566082363932698),(1247,1139547611231781084),(1248,136904701657289),(1249,119861331779730),(1250,1085497268072095913),(1251,23019061280),(1252,396364600662294550),(1253,10551803340134145040406),(1254,9187573055923462799573),(1255,1558314196654440474),(1256,190771442155552),(1257,3394610785512663023642),(1258,35063091961364546388115530),(1259,128657491845258),(1260,1139539913509396685),(1261,139103993348301),(1262,23287529504),(1263,188572150276127),(1264,1544765462205054998),(1265,1589821252104241226),(1266,1292563883072307222),(1267,16926990841650492131721238),(1268,414381199000338458),(1269,396334361475235862),(1270,28790423584),(1271,1121523315305160857),(1272,11437373169657520209951),(1273,1094503917571219669),(1274,3624149009),(1275,27649605664),(1276,1121530463809020120),(1277,1094507215300747467),(1278,262474119589653374185372729350),(1279,13651540937295543025707),(1280,3772812939994555751350058686341142),(1281,3394610785512663367712),(1282,8966176092740344070174),(1283,139102986313901),(1284,120960977551507),(1285,15906537672),(1286,10551929453568162258970),(1287,282280554205729115229634494482),(1288,3394597274164025098262),(1289,8892398125847945208020),(1290,1139544860908757149),(1291,127008760971399),(1292,12952453150),(1293,1121523315976249510),(1294,1139544861982810325),(1295,75264598474127207284015278),(1296,12765561280205473407007),(1297,1058466873409683661),(1298,9298276039463033012434),(1299,3039575),(1300,76171292834334579537576138),(1301,16174973128),(1302,8855274911783164182555),(1303,73752592536779443454320793),(1305,1121530461929537689),(1306,3514715),(1307,1121529913046376658),(1308,544755278406032920444406988938),(1309,869296444452053046),(1310,132506990280809),(1311,711654505246343185),(1312,810743601982406702),(1313,133602609111123),(1314,134156726722611),(1315,96218676338727),(1316,1139531116342476954),(1317,9298280542513307295960),(1318,13651113095330338922551),(1319,121510599155912),(1320,1292583676697788442),(1321,1292568831210225696),(1322,1540342129074257942),(1323,284744042757759830836367278102),(1324,1139544860908806301),(1325,9298240006267967611082),(1326,5050894460773731803735194545209366),(1327,9298240006267967594700),(1328,571996609764109550677930729494),(1329,12654984380961251581974),(1330,9150670557827942441133),(1331,19647258443765338347929626),(1332,849303339624973870246088081440),(1333,13651113095330674655303),(1334,19647073926779507122053142),(1335,129207382007962),(1336,7626953570371634206016490371997718),(1337,32947139632030936394186758),(1338,98416425255046),(1339,1837524727892598790),(1340,1974484),(1341,120960977616923),(1342,120960977551387),(1343,16644776141),(1344,10552235715936553009183),(1345,7708108006276379231926934898696224),(1346,1139543212648267957),(1347,9335169527061367455956),(1348,3039579),(1349,1085496717980573866),(1350,127558852821031),(1351,120410080870554),(1352,1094498968359354514),(1353,720663362091008139),(1354,139103053611165),(1355,1139540461520126109),(1356,65288783381671362860073107),(1357,940929335145896711482962829362),(1358,1558357077675171922),(1359,103916332540050),(1360,65289853522526062886723734),(1361,6494033124652764766344),(1362,1441187618913452057),(1363,8670987639222433071242),(1364,1085494518957547718),(1365,1558361475721682970),(1366,132506990485680),(1367,76171477315286115515269330),(1368,1094504467595583690),(1369,1139544311555596466),(1370,1040450824424702118),(1371,990912328102043805),(1372,14698496154),(1373,120410080534667),(1374,129207784661162),(1375,1666447868322136114),(1376,1085496717980950733),(1377,931039717331005828323848421453),(1378,209463139827744),(1379,4612208486567603830816),(1380,1418697662014308402),(1381,13651113095329265180727),(1382,414348759984717846),(1383,1950157048700657686),(1384,131956228030608),(1385,1139544311555645621),(1386,1089992070801293514),(1387,777500098112323837167787278395),(1388,11437499272096421175334),(1389,245127845437653925773738852358),(1390,19647258430258388293517350),(1391,28790456352),(1392,173181470244893),(1393,1103514964445528253),(1394,10201784459),(1395,1080990917853495440),(1396,133055739748498),(1397,9335146996416699236506),(1398,1121528813870399654),(1399,563009333223718944),(1400,563009331008897053),(1401,1044962122310992040),(1402,1139544862318362829),(1403,136905573728345),(1404,76171514204273961841918163),(1405,9187523510829668040878),(1406,1121530463204679849),(1407,9187523510829668016302),(1408,1085497818096541908),(1409,1121528814004502732),(1410,9298280542513911234761),(1411,810742502202261534),(1412,864790096045736000),(1413,136903761952921),(1414,7084391984856363483200),(1415,9298280542513911357661),(1416,1810649),(1417,1139539913106604205),(1418,9335110968169972957372),(1419,1121523865061171353),(1420,11806479192865622130720),(1421,1094503917571063974),(1422,11806479192865622065184),(1423,9187564043226314375342),(1424,1139547609687875765),(1425,396364600662286361),(1426,1094503917638443174),(1427,121510666330258),(1428,1139540462862180509),(1429,1139539913106366621),(1430,1094503917571121354),(1431,9335169526511208620205),(1432,1139539913509019818),(1433,1139539913509036205),(1434,837755298839748666),(1435,1139543212648366256),(1436,9298248963432396005392),(1437,960671696029296940649682370594),(1438,1139547611231781052),(1439,9335174031210750632136),(1440,9335151511563211866284),(1441,616566985867709920896671506464),(1442,8892141388779454971934),(1443,139104060244156),(1444,12416606363),(1445,10551785325735635533849),(1446,14832795848),(1447,120410079993883),(1448,136904768684089),(1449,1139544862318100653),(1450,76473745663681218024734920),(1451,76473745663681217957617864),(1452,1085496716369961130),(1453,188574633517144),(1454,1085496717980590253),(1456,1085497268139139241),(1457,1121528814205984944),(1458,128658296782878),(1459,134704336044232),(1460,921139219441970303187357958226),(1461,139104933028081),(1462,21542666272),(1463,1139547611097399465),(1464,414366903872978976),(1466,1139544862318485692),(1467,131951998918686),(1469,116010960453811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284c583827f12d9 0x215426181cf1516 0x125c50284fd0a3a 0x15dc32f48b98e7a) (w 0x13541b7465f86d6 0x2c1c28d865f144a 0x73c04b827f0aba 0x13f428e88550986)) (q (w 0x1cf424b8a0509fe 0x146c2c7465f9172 0x15f4293473d960e 0xdbc26a873d0342) (w 0x22e432f855f12da 0x73c50284fd09fe 0x125c28e88550986 0xf61ef803c8a3b))) (q (q (w 0x197e215842d0e2d 0xa1a38bc4350e11 0xa1e14f8559012e 0x156632f87171001) (w 0x1c4238bc8a30b65 0x10b438a473d885a 0x28161c780349173 0x284e1958327160d)) (q (w 0x124518c3c500bd 0x2d7e09f81450b8e 0x2dce132825f160d 0x2c025bcc51d0ea5) (w 0x169c29285a3081a 0x4ac51385529603 0x136c2924b7d87be 0x54e0a98b4a96ff)))) (q (q (q (w 0x1b6a32cc6150cb1 0x171a5a5c15f02da 0x9a44d44b818a32 0x2e1629687b29707) (w 0x1e2419e873f1706 0x98c4844b838676 0x26a439f4b8784ba 0xd24d4c33b067a)) (q (w 0x2940784b898042 0x2e362c3836e9717 0x68448b83bf0b8a 0x17141df8982922f) (w 0x260e1c58b11168e 0x22ae18281671155 0x3a4150814d0275 0x1d7a5c7c0a51716))) (q (q (w 0x12525c8c0c3018a 0x10445714495842a 0xeee02683ba95c7 0x2872489cb4b1225) (w 0x343664a1d8af6 0x6260c48ada8d9b 0x2dfa56dc42d1645 0x5bc5c74b23833a)) (q (w 0x1436251850c9697 0x31e06380050195 0x1b2065c17502fa 0x157a036c5d10bce) (w 0x4920bac96d0b1e 0x11622e8c003000a 0xe8c55c45e788be 0xa425b81b896ff))))) (q (q (q (q (w 0x14c10781f48053 0x14c2e641b989ee 0x12f41c484e2896f 0x17fc31582ce89ef) (w 0x14c10481f2859f 0x168a315c8ef1562 0xe8c41f42a98552 0x13f427f8526971f)) (q (w 0x2e5619a85c49727 0x1c005800d0d3d 0x1ffc2b38802972f 0x2e6e27a85469733) (w 0x2d4a5cec3df0a99 0x6425cfc5210b12 0x2e86003800b001a 0x1eda5d1c00d0315))) (q (q (w 0x16242e14ba58ace 0x12fe1b884be974f 0x2ea62c0840b0b49 0x179a5d5c6ab0a9d) (w 0x228c4964bad87b6 0x112452185b49147 0x2ebe295874c9487 0x2ec63a9851d0e9d)) (q (w 0xb1c21780b31281 0x250613a82b2885f 0x2e8238bc7170a9d 0x2bf62d18afd05aa) (w 0x133c57d8aff130d 0xf6c56482ee95f7 0x2b2622d845501e6 0x3400580070d41)))) (q (q (q (w 0x34003818c95ff 0x168c2dd85469767 0x2ede4c185a6976b 0x16041b7851f168d) (w 0x147c5d4836e9773 0x13645dc85c30b8a 0x14c440f4ba9976e 0x3d43954bb78a66)) (q (w 0x2eee2678af29773 0x14c4520c33b1481 0x2e840c6895115fe 0xcb4006800b000e) (w 0x17e25decba90652 0x15d42d14bbf8d5a 0x2ee60818bb89783 0x2ef413284db1769))) (q (q (w 0x14845204ba99752 0x14c45d482db05aa 0xb54289852115fe 0x1a025dacba905b6) (w 0xb6c16a80070a66 0xb5416d800b1752 0xb6c16a800d1752 0x2e8410f8bbb1752)) (q (w 0x29045d482d505b6 0x29065d482db05aa 0x2ea42a3859f16a5 0x2ed4520832d04be) (w 0x2fc05787088b3f 0x4fc024805e9483 0x40c38d4049828a 0x3dc3914ba981f2)))))) (q (q (q (q (q (w 0x1c0405887a8976b 0x2c0074a419482 0xbde00682f6977b 0x2f0e37780670e9d) (w 0x2f1637980670ea5 0x54a5e3c0bf0569 0x7a45984bc981ea 0xb040ac83509663)) (q (w 0xbac02181e49797 0xf142934bcd85d2 0x4ec02e8480878b 0xf7c5654481827e) (w 0x2bde2b28af69597 0x112a5e7c0090505 0x290452b42f385e6 0x14a43fe4bd18f52))) (q (q (w 0x2cac2908bd38ff6 0x1ba4033874697ab 0x19045524bd78f22 0x2f6e235864a97b3) (w 0x11ae236846b0c99 0x285a5edc46d17b5 0x64c0d74a17836a 0x9d456c801b179a)) (q (w 0x64e43286211282 0x2f3616282bd0bb5 0x29ba5eec0590275 0x67c1414a6f822e) (w 0x1ffc5cc8a4c97bf 0x2f8624b87f8949b 0x2f8e2e9860b035d 0x79c4774be58036)))) (q (q (q (w 0x2fa6232848c97cf 0x11aa5f5c3a31411 0x6840ba4bed8bb2 0x2fc61f48a7897df) (w 0x1194236891f0109 0x249c31c84310866 0x18ca042c351003a 0x40c1768bf395be)) (q (w 0x2fd60af830708ca 0x1fe25fbc0ff0b95 0x2fee24b8bf98a56 0x1ff25fec4cf0b45) (w 0x67c2708bff8a56 0x28ac26f4c018ff2 0x168c2d283910806 0x1fd226fc19f1802))) (q (q (w 0x219417681031572 0x57c46b83510c72 0x109442e4a2b8fa6 0x224c46b8c018b4a) (w 0xc1c1748633114a 0x23ec2d14c038fa6 0x224c46b85290a5e 0x3cc55c4c058fa6)) (q (w 0x21943fa82ed180f 0xc1c1a8863917ea 0x137a604c15f03b6 0x1f4c60482b90462) (w 0x125c27c84f50ac2 0x2ffa26fc7fb0abe 0xae446b85a309b6 0x1fe426f876d1812))))) (q (q (q (q (w 0x79c2af84f9092e 0xad226fc7d30ff6 0xbb43d080bb0032 0x18e4235862110ca) (w 0x22f41a889270866 0x1fdc3f2880111ae 0x57c18387a90ed6 0x6c450d4bff8fa6)) (q (w 0x1ff2604c4971437 0xefc53c84fb17f6 0x1fd41d1883f06de 0x15dc3fd81db17ea) (w 0x1f4c26f856517fe 0x180434c44df83b6 0x81429d846d0d33 0xd4c2b285b30b6a))) (q (q (w 0xaec31c86c91806 0x224c43282b9057e 0x137c3ff827505d2 0x1ea43b587f702be) (w 0x1d1c0ed87d3060e 0x28ac4fd87f489bf 0x14a407981030ffa 0xd4431c886505da)) (q (w 0x57c0ed830711ae 0x83c29249fb8fa6 0x129c3fe88fb16c6 0x10fc16b876c9457) (w 0x96412a838b0806 0x1ff45158bfd10e2 0x13942d589fb0a52 0x158427284990e8e)))) (q (q (q (w 0x27ee3df84df0abe 0x1db25fac52f0ff1 0x1ff4515825904aa 0x2ffc2bc8bf50a52) (w 0x159427281db0b56 0x1efc3a384df13f6 0x2e6427385b293f7 0xc1c2d58801149a)) (q (w 0x12f2273c7a90fa6 0x1fe447d8a2b045e 0x14a427285ab0a5e 0x219435686c909ce) (w 0x127413a82e90c62 0x137c27289fb0ffe 0x1f4c18387a903b6 0x40c4e7422f8f7e))) (q (q (w 0x137e1cb83a30fea 0x1584273cbf10fe9 0x16cc2db856508ca 0x237c26f85010a0e) (w 0xd4431c863b1162 0x1d1c4fdc30702be 0x2fec5f78b929457 0x16ac46b8a2b0ffa)) (q (w 0x27ec3fe4a2b8fa6 0x14024fdc7f90a56 0x2fc628a8bef873e 0x16942d385771605) (w 0xb043848bf11616 0x14ac3fe89fb0572 0x27ee3fd87470ff2 0x13fc4b689c106dd))))))) (q (q (q (q (q (q (w 0x1ea451589fb092e 0x137a27fc7fb0fa6 0x40c1758633146a 0x126c28283a30fea) (w 0x27ee3ff8275060e 0x6c0d187a10d19 0x22144a082eb149a 0x1f943108865123e)) (q (w 0x9d418385ab0ed6 0x14ec34d4a2b8ffe 0x8141fe837f0766 0x16642cb892d0b66) (w 0x18e435c86c9110e 0x200446b8b991456 0xc1c2d587f70fca 0xece3d487ff0fa6))) (q (q (w 0x175c30786130325 0xbac00d80b50086 0x188443282b11282 0x57c44983510c72) (w 0x1dac3f28275060e 0x1fec4fd84a70ffe 0x14541d085008327 0x169c2328b0b0fea)) (q (w 0x11721fec4cf1246 0x14143fa8493157e 0xbac26f80f30206 0x137e43288b1123e) (w 0x14ec42e8af70b65 0x18e433c86c906a6 0x57c1fe87fd09be 0xae41608709060e)))) (q (q (q (w 0x27ec25383b30326 0x1ffc13a87fb0fa6 0x13fc3a381938f52 0x16b424643b3843e) (w 0x119427343fd82be 0x15942b083fd0b6e 0xff629487fd060e 0xc1c2d984eb17fd)) (q (w 0x237c45283fd0fa6 0x57c1a8863b0c7e 0x116226fc7d3060e 0xbb453c80f307d2) (w 0xff42d944e789d6 0x117c23287f509ce 0x1fe40af83071246 0x219429487fd0a5e))) (q (q (w 0x18fc26f88df114a 0xc1c1a886390c76 0x29e21fec7d302be 0xae446b8bfd0aee) (w 0x14bc3fe87f907fa 0xff61d987470a52 0x154c32e856b07c9 0x13bc08187a10a9e)) (q (w 0xba417580b50176 0x1884432891f1282 0x9d418383510c72 0x684119852487cb) (w 0x2ff42d384bd0b1a 0xf9415c88d711f6 0x1f9429487fd02be 0x1ffc3e985ab0ed6))))) (q (q (q (q (w 0x129c272849d0f52 0x137e00c82b687cb 0xff41f2c3e517e9 0x1d1c3df822f0766) (w 0x158c4b683f0845f 0x8be1a1822e8767 0xff646f88f31485 0x139e0818bf305d5)) (q (w 0xb542d244ff88ca 0xcec11742d58af2 0x15ae1d18500845f 0x16dc54d85070ff6) (w 0x1c41dd458d860e 0xa6c14e813f0286 0x25cc22d82830342 0x237c118858d08be))) (q (q (w 0x40c3fa80f30c76 0x219417580f50e52 0x8e40af83530c72 0x8bc13787d3060e) (w 0xf943a340718f7e 0x1c40ed81930777 0xd4c31c886505d2 0x9bc10f823902be)) (q (w 0x1efc3e98307045e 0x10cc5f640718e8e 0x2a6c2cd80b50176 0x219446f88510566) (w 0x18e431d863d0c42 0x23ec40088d706a2 0x1f9429b8525098a 0x16ac3d4876b0fee)))) (q (q (q (w 0x1fec29787d3060e 0x3d457082ea87cb 0x1f4a2d6c7290b1b 0xf3c23c460f82be) (w 0x14142ad886d0c27 0xa7c14c8c0303b6 0x25d22adc3a304de 0x156c14180970222)) (q (w 0x30122adc22f0f7e 0xa7c14c83e503c6 0xf963fd826f0342 0xf94141861312e5) (w 0xc1c27f87f50ab6 0x8bc137860f0fa6 0x2cb451443e58f7e 0x14ac3fd87f90746))) (q (q (w 0x16ac1f287fd0a52 0x1f4c18384ff0fea 0x1efc117826f0c1e 0xc1c2d6874700e2) (w 0x9bc3a3860f0fa6 0x300a038c7bf045e 0xa7c14c819303b6 0x87c03882850776)) (q (w 0x1d1c3df822f04de 0x64e05d85ca80e3 0x694117c1db046d 0x188443282af05d2) (w 0x29041608bcb0c72 0x1c2157c7a90e12 0xc342c640718686 0x40c2328acc8777)))))) (q (q (q (q (q (w 0x1c619d807087cb 0x14ac3fd8b250ff1 0x74c0e587fd0a52 0xccc3b644ff84b2) (w 0x136c3fe455b8662 0x16b62698b368b1b 0x14842e38aad1529 0x1fe428d8be68c1f)) (q (w 0x1ff4294852b0ff6 0x1594499469b8c1e 0x151c40088d71267 0x15824fdc9bf0b82) (w 0x40c31c88b11556 0x11ec15c87f506aa 0x2942e282ab08be 0x8e412a876d0afa))) (q (q (w 0x4ea514c4ff0ab6 0x125c1c44a2b8426 0x2362521c7f90362 0xef44ac4a4d955a) (w 0x133c2d284991616 0x235c5e0857511da 0x13fc2ad4a9b8572 0x18d44004aab9006)) (q (w 0x2aac2e285650aea 0x214442587f508f6 0xd5431c863d0bea 0x2aae11c82c11006) (w 0x1fe424b88ed09ed 0x1ff4294852b0ff6 0x1efc11984ff1452 0x1d1c3e980711006)))) (q (q (q (w 0xdbc1e785228467 0x17042af83b909e6 0x131c3cd87f889ef 0x27ec2cb87fd098a) (w 0x15d42dd85551002 0x11641f484f70aca 0x3cc08187f508b6 0x2cdc29787fa89ef)) (q (w 0x73c3fc852b0ffa 0x8bc17645238362 0x11ec3fa49fb90ca 0x21444fd810309ee) (w 0x1f4c1a886390c7a 0x13de2ad85230666 0x2f043fe84d717f1 0x13dc15c88d71536))) (q (q (w 0xe8c3fd44f78ab6 0x155425e87f90a5e 0x40c3fa845b08b2 0x148c26289fb01e6) (w 0x15f4400876d0b2e 0x15562e285650aea 0x1554514c45f0919 0x18f431f8851114a)) (q (w 0x155634d83510c72 0x16942e2843b1529 0x155415c88d70aea 0x1fe227bc7d309ee) (w 0xdbc3fd852f1372 0x2c522aac51f0a26 0x14a429587fb1486 0x1db429185550ffa))))) (q (q (q (q (w 0x17142e3857b0afa 0x14ac52187fa957f 0x1db455687fd0a52 0x27a22dcc57d0b72) (w 0x40c2dc856107b6 0x117c23d8a950fea 0x13dc17f869b157e 0x40c22d87f489ef)) (q (w 0x8cc27b45b981e6 0x1c440187470f7e 0x156c35f876c8467 0x1d1a27bca0709fe) (w 0x7d227fc7a91556 0x1fd411b80530746 0x17d44fd884b0b72 0x156c5e585230c72))) (q (q (w 0x200c3df82ff0666 0x1ea43848a4100e2 0x1a6e34d8abe80a7 0x13fc038880300a6) (w 0x1c438487471482 0x225c2ac40538f7e 0x19e4224848b07b6 0x212c2fb85f511e6)) (q (w 0x117c23d87f50206 0x1efc1198a4100a6 0x1c440187470fa6 0x8ce233871e80a7) (w 0x14a42958be10ff5 0x1fd445882328d7f 0x29e41a883e90c72 0xf6c35f87fd1536)))) (q (q (q (w 0x1f4c18285610abe 0x26c237812c93d3 0xfc2e585e911c6 0xbb405a80bb04e2) (w 0x21942f889cb05d6 0x10c431c863b0bea 0x235c45e83510866 0x27a42b285751002)) (q (w 0x1ea43b587f70fca 0x33c07a87d3060a 0x1efc03888030e52 0x54a04dc74700a6) (w 0x2f2a096c0f50bea 0x1c24182812d0c72 0x26c3e987470e52 0x14e3d487bf00a6))) (q (q (w 0x15ca04dc4ef0a9d 0x1714401412d87f6 0x7045f2415385fe 0x165c44289410956) (w 0x1dac3fb880111ae 0xc0c3d487ff04ea 0x1fea1fdc7d30602 0x23ec3b685291656)) (q (w 0x12bc3fc84bd03a6 0xbba2b9c493034a 0x2ec0c480ff007e 0xadc15f89e9816a) (w 0xfec2c1857315b2 0x21440a985650a9e 0x18f43108865123e 0x1ffc13a88030c72)))))))) (q (q (q (q (q (q (q (w 0x1f4c18083030f52 0x15cc4f482b682a7 0x1884432891f0a9e 0x123a2b9c7ff04ea) (w 0x74c2d389e9884a 0x9545958bd283a7 0x27ec0e9876c93f7 0x15942c185730cf2)) (q (w 0xae446b82bf0b8a 0x87c3d4815306aa 0xc0c17f82391006 0x1d1c0a9c7d30602) (w 0x11644ff87fa83a7 0x40c2dc87f50746 0x247c17582e901e6 0x8e41a9863910ca))) (q (q (w 0x9d43a387d303a6 0x151a0e9c7a90ffe 0x15ce2ad85bb09b6 0x2cac21289ef0ed9) (w 0x14ac3fd87f910ba 0x8bc17449fb8a52 0x8be3ff827510ca 0x235c2d189fb0b19)) (q (w 0x18e433c83510572 0x17142ad8523045e 0x8be3e987a9142a 0x40c1ed84590fe9) (w 0x247c175855101e6 0x148c2aa455b90ca 0x15cc2e3860f0eda 0x160c2c089fb0ffa)))) (q (q (q (w 0x18e433c835111ae 0x200c11785650ab6 0x1ffc13a87d300e2 0x1aa2117c7bf0f52) (w 0x165c34686b90346 0x235c1aa853d0d2e 0x1f4c3b587f71002 0x68a2adc52b0a52)) (q (w 0x190c3fe85290a56 0x6ec29185d30aaa 0xfec2c185810eda 0x188448f88510a9e) (w 0x1dac3fb86390c7a 0x1ea43ff8275043e 0x15943e983010606 0x6c0de8be287f7))) (q (q (w 0xc0c13a88851282 0xf1c2dc401b8602 0x13bc26282ef0976 0x1aac35c854f0b2e) (w 0x6c31186210c5e 0x1fec24e852f0ff2 0x156c1aa87fd0a26 0x1dac3fb880111ae)) (q (w 0xc043d487ff04ea 0x17142b285c70fa6 0x2c2c4f7401b85fe 0x14ac3fd87f91702) (w 0x148c2aa87fd0a52 0x6c2c185810eda 0x17142e38bd507f6 0x87c3df822f05fe))))) (q (q (q (q (w 0x169a00dc0711006 0xb7c28f84db1616 0x1efc0e9801a837b 0x6e029874700e2) (w 0x18c3fd8529049d 0x18040c484fd0c32 0x171c19a81f70416 0x626249876b0fee)) (q (w 0x6f60de85210ed9 0x1a5c127c68d0345 0x6f43fe85290a56 0x15942c1854f0312) (w 0xaec05a80bb1802 0x272c15c88d7057e 0x1dac3fb835106a6 0x22940388803043e))) (q (q (w 0x219431c86310d5a 0x9d417586330bc2 0xc1407a87a90ffe 0x6263df87d30e52) (w 0x6e02987470036 0x3d439484f703a5 0xd4c31c886505d6 0x1d1c3e988030472)) (q (w 0x25cc198828283a7 0xbac08187f50d36 0x235c1a8863910ca 0x1f4c03888030f7e) (w 0x1afc2ae43fb84de 0xa0c0de80970ffa 0x15d44df85c50662 0x1c4401822f07f6)))) (q (q (q (w 0x235c2ba8c00837b 0x229431c83510572 0x3d4175863310ca 0x74c0de87290312) (w 0x1f4c03888030f7e 0x62600d826f0e8e 0x6f614d829f0b89 0x50c2e481771461)) (q (w 0x2240d0829f027e 0xa2414280090126 0x5dc10d8a3083a7 0x24c044813f0286) (w 0x155c1438a910012 0x1ca40e985c50b8e 0x6c0c482ff060a 0x1f4c03888030f7e))) (q (q (w 0x9d402987fe8037 0x14e3d487bf04de 0x290411c89610699 0x1ea438482c10e8e) (w 0x2f220c4c747055e 0x54a0e9c0f50d4a 0x1c243a38a4109fe 0x1f4c0c483050e52)) (q (w 0xbfc34d880282a7 0x1f4c0c483050e52 0x1c4029801b02a6 0x29ec5e841538f7e) (w 0x17142b2855107b6 0x1784355884b0fea 0x1ffc4a086270c46 0xb040c482ff02a6)))))) (q (q (q (q (q (w 0x1efc00d87091482 0x1f4c03888030f52 0x1fd200dc0530e8e 0x117c3a3847b09ce) (w 0x62607a892e82a7 0x2d405d80390b95 0x4bc10185d31396 0xbac31985f30bc2)) (q (w 0xd4c1a882bf0576 0x1ea43b587f70fca 0x62407a845f0fa6 0xe63a381530e52) (w 0x10417788b51441 0x2d405d85cb007e 0x10da0a9c1030292 0x19e4224848b07ba))) (q (q (w 0x54c2fb85f511e6 0x65433488e70ffe 0xb0c15f843b0ba6 0x1fdc3f282b911ae) (w 0xdec06787a90ed6 0x1ff20c4c7d30206 0x92412586e907ae 0x1fdc3f281530ba6)) (q (w 0x6241aa86250ed6 0x11ec54a87f51152 0xc0c18283010e52 0x1d1c3e987a90072) (w 0x40c566403988be 0x117c23d87f502a7 0x1ca418281d28313 0xe43848a410312)))) (q (q (q (w 0x1ea43df80530036 0x1d1c3e980711006 0x6e3e9874702be 0x171201cc56512b1) (w 0xd0c00d40538aea 0x18e443289668037 0x62641f8ad080e3 0x74e34185e312cd)) (q (w 0x6a101c32d0ed9 0x8be1a2801b8676 0x10c40d1846d0c89 0x7404289270866) (w 0x1fdc3f287ff1732 0x2aec553401d9006 0x2fa43fa40858746 0x229400e8497010a))) (q (q (w 0x1fe43fd83510c7e 0xc1c3c885310a66 0xbf200ec7bf1006 0xf4c37440858186) (w 0x74157c16d050f 0x235c3c8852d0ffa 0x8bc3e9801b1002 0x215429f8afa803b)) (q (w 0xe8c55b434d892e 0x119423887f50e52 0xabc49143dd88be 0x1ff43fd87f907ba) (w 0x1e4429685310a66 0x6c3df801d060e 0x7611787d31006 0xa1a117c8eb0561))))) (q (q (q (q (w 0x1e4429687fd00ce 0xac2143c7470036 0x2fda157c2c5034e 0x2d40c943dd81f6) (w 0xfee32181a28327 0x7600e833d050d 0xa1e00d85330f21 0x29e45a3875b12d9)) (q (w 0x144c24b862b155a 0x14b429887fd0ff6 0x10c600e801b0f22 0x9d456e8223045d) (w 0x1ea43df84310ffe 0x1fe2117c01b0f22 0x22441a744318862 0x1ffc13a82250452))) (q (q (w 0x1ea43df822f0862 0x235c3fc801b0f22 0xdba117c2870fa6 0x2dac32b44318a3e) (w 0x1ff447d84378a26 0x4b42a9443b8a5a 0x190c35a81a30a9e 0x1fea096c5d30bb6)) (q (w 0x6c3c885310876 0x125c17a443b803a 0xa1c21d822e89cf 0xa1e23e8a78845f) (w 0x1ff43fd85130b8e 0x6c3c8852d0a62 0xc1439482ff003a 0x8be3e987bf045e)))) (q (q (q (w 0x29e2101c3290405 0x171c2e1843b8822 0x1fec28989c50406 0x1e4429685310ffa) (w 0x76117801d0036 0x6540d185690a9d 0x743fc42038d16 0x6e00d87910a66)) (q (w 0x1e4200ec8d90b89 0x15ec2e2422f8a5a 0x13de520874689df 0xff6232810307f9) (w 0x13fe282804f1571 0xff2291c3a3154e 0x14021fec1031186 0x194a10ac209042a))) (q (q (w 0x20c507455587aa 0x2a522abc2ed05d2 0x239c5e080530722 0x15a654a89768ab7) (w 0x2a5a2b9c5831681 0x16c0a2458d87ae 0x17261c780e88b73 0x207a2f9cb010a8d)) (q (w 0x1c82300c821121e 0x1da413d460f8586 0x20ec232880e8c33 0xd442d785988c57) (w 0xc8448445af8d72 0xf7c2a8431d863a 0xd741b084228643 0x61c04186188c8b))))))) (q (q (q (q (q (q (w 0x186612483548107 0x14745d74653857e 0x283228ec8ff0ea2 0x16d2334c0bf13ca) (w 0x233c28145b588ca 0x8641088b628d37 0x1aa603386f08d4b 0x130235ac5291015)) (q (w 0xe4421f46bf89ae 0xe462d285a30816 0xb364a182cd0e01 0x1c264a1897d0e09) (w 0x1d6e52080b30df5 0xd323b4c1e91515 0x2c5d9434d899e 0x160c16b85a48ed7))) (q (q (w 0x1e4628c8bee8edb 0x1e163c284671359 0x1d3a3d4c60909f5 0x14b429887510a26) (w 0x20861b884c89003 0x230e37a82c30dc1 0x8fe1a98351047e 0x235e37b84650dd5)) (q (w 0xbba475c9150ead 0x1d3247dc2b70452 0x8ac18749159762 0x169a187c103044e) (w 0x2fc3d54961899e 0x22fc5e347f58fea 0x25f60af897786aa 0x2ef24f2c05b0281)))) (q (q (q (w 0x1a9a4fdc007001a 0x8724ffc841092e 0x40c3d14a0f85fe 0x290e2c085a49463) (w 0x4fa4f2c33313c9 0x20b253dc0a50662 0x5b436c41e183c2 0x15e42d24a9782ce)) (q (w 0x10ac2cd4a9b85ae 0x104c0744aab8586 0x183c39a4ab78816 0x24241618b968c1f) (w 0x2afe05380ea9577 0x29c0a24ad18872 0x1c006868695bb 0xf7c2a94ae18016))) (q (q (w 0x16c10e4afb84ea 0x151c10c8524843b 0x20bc23288089603 0xcdc10b813c962b) (w 0x157c04b862c842f 0x41c2eb4b2d8aba 0xb7c5d04105820a 0x226e44d8724820f)) (q (w 0x2cde1b785190f51 0x1c92168c84905a1 0x119c392484982ae 0x208621288209733) (w 0x1d9a5d7c43914f1 0x55c3914bb38226 0x2f261968b9e977b 0x2f46366800d0765))))) (q (q (q (q (w 0x2e825e9c0670ddd 0x1b625eac32d0652 0x2d025f0c15702ba 0x3a25a0c1a10652) (w 0x1b341d94be3804a 0x2f8451f86da97cb 0x2f860ab89ca947f 0x23ea4bdc6c912f5)) (q (w 0x17dc2fc862f0bba 0x1e160ab878491f7 0x1f72354c6a90ea1 0x1c125f3c71302d6) (w 0x1bea5f6c15f02b6 0x2f925f7c15f02d6 0x1dc25f2c00d1742 0x1dc6006800b000e))) (q (q (w 0x2fd60ad81570df1 0x2fd437d81610e35 0x2fde28989c497eb 0x2fe640781030f99) (w 0x1bea5fdc4710e69 0x10b44014bff885a 0x2fec41d4c018e32 0x5740b486fa97f7)) (q (w 0x1b6c0ad86d69807 0x10b43874c039806 0x1c4c0b08730980b 0x5ec12e835a82c3) (w 0x303636688ec9817 0x18325e4c1a11791 0xcac6054c0f8a26 0x1f3c08188109817)))) (q (q (q (w 0x1bac08186e29823 0x115a609c14900ce 0xeec39a4457878e 0x141260ac7cd1076) (w 0x1c5d141f183e2 0xcb44c74ba38016 0x305e59a87c0931f 0x25aa60cc4d30a49)) (q (w 0x212c395496b8062 0x6342824c1b9396 0x1c4c21687fc983b 0x1cf639e87fa983f) (w 0x1fee381842d0f7d 0x2f221e2c21b0789 0x6845cf4bc98b3e 0x128e2518698973f))) (q (q (w 0x264a1ddc1570775 0x83c3b54699830e 0x242e07c890a841f 0x201a4c9c6450fc9) (w 0x1efa610c72d01f2 0x14bc41147bf8856 0x14bc4134c239056 0x10ac4014c25905e)) (q (w 0x1f1c29787c49007 0x1cb4297872e984f 0x201c29788089853 0xbac522871e9857) (w 0x1de2616c8651162 0x14ac3e24779861a 0x117c4364c2f8f92 0x10ac3fe4c3187b6)))))) (q (q (q (q (q (w 0x1efc3e64c339066 0x30de233880e986b 0x30e65d48bb90e91 0x209261dc15d091d) (w 0x30fe4198c3d8a56 0x1d0a620c18d1725 0x1b92621cbed17de 0x1fac286416982d2)) (q (w 0x2b142da450d8eee 0x296c5044ac588ca 0x5dc5ee4c458746 0x1c940878bb297bb) (w 0x2c36586874302ae 0x116c1ed845f1421 0x5a43824a1188ba 0x27c0bb80e69767))) (q (q (w 0x4fc198800c988f 0xc40198a9513ca 0x21243a14c49813e 0x312e018800a9093) (w 0x14d2626c1770275 0x1a0c33e864110a2 0x2e643ea4535891e 0x59c0af871a9733)) (q (w 0x11ec22c48499092 0x1f640af874c989f 0x3ac49d80e698a3 0x314e0af86769277) (w 0x2c364248b0d021e 0x50a629cc530ecd 0x14bc3ed4c55853a 0x1ffa62cc7d918af)))) (q (q (q (w 0x14bc3504c5b8856 0x2edc00846818d02 0x1866165861898bb 0x209a62fc5330f89) (w 0x82c5cf4c618a66 0x5d2631cc0f12a2 0x6340cd818f12a2 0x145c532418f8322)) (q (w 0x319e299801098cb 0x303e4a8820b181d 0x2932563c567158d 0x14cc3ec4a4d8b7e) (w 0x31ae1838ac698d3 0x2c72636c17701d5 0x11c43924c6f8472 0xc345634c718fc6))) (q (q (w 0x31d61a1801098e7 0x158a63bc1810091 0x1b5a63cc093012a 0x2c2263dc16d02d6) (w 0x44c5864c7d82be 0x5943724b0d9092 0x20b20b2ca970e4a 0x209254bc8250a5e)) (q (w 0x25c45ca4c7f8a66 0x32061d18a8e972b 0x253c55383770935 0x16ca641c0030746) (w 0xcec0084925924a 0x247648e8966990b 0x296a27bc75b09ed 0x1164788a25008a))))) (q (q (q (q (w 0x3102286c5090a19 0x2c8a3adc1910332 0x2eec26784bd0396 0x46408e86869647) (w 0x4761d583c88233 0xd3a4fec36313f9 0x1e92497c903125e 0x40c22447098e12)) (q (w 0x321e425866d1883 0x1f52644c15f0fb5 0x5b43ea4c8b82be 0x5b43774c8d8dd6) (w 0x322e6458748991f 0xbca644cc890e9d 0x2982648c0f9061a 0x2bc4234a61858e))) (q (q (w 0x19ec24648479796 0x325626d87709927 0xad264bc16f029d 0x18b264cc2c50352) (w 0x18bc1fe4c9b811e 0x1684259855c87fb 0x57c4ee8a20993b 0x209c295883493bb)) (q (w 0x57c4e88a20993f 0x3e418282f293a3 0x231e463814885e7 0x1fa650c5131559) (w 0xef4241407f86d2 0x328e16485d286d3 0x32961828a531395 0x2e2a5d9cc7b1765)))) (q (q (q (w 0xbaa653c2830c5a 0x21f43ee4ca99752 0x32ae166835490fb 0x2ea46548a450891) (w 0x19e445886830bc6 0x1f1c29487c8948b 0x30660ce8c18995b 0x1afa657c10f0321)) (q (w 0x44c65746bf8362 0x2f661608bd8995f 0x1d52658c1670e61 0x57c39f4cb382be) (w 0x32de2898b46996b 0x24b2606cba11819 0xad249ac2eb126a 0x19043148355148e))) (q (q (w 0x305660a8754948f 0x1b2a65cc9f90b81 0x136c16d86df09b6 0x1cfa16dc59f033e) (w 0x107a27bca4109ee 0x11a464846cb93c2 0x1c742bc8bd088d3 0x1b7e46584228af3)) (q (w 0x1c7a363c6c70ccd 0x212c5da471d916a 0x8dc00848cb8292 0x2f461a18752976b) (w 0xb82648c33f0021 0x18e458e4cbb854a 0x2a660bb8a98997b 0x169c2d284d916cd))))))))) (q (q (q (q (q (q (q (q (w 0x86e10d814289b3 0x2d8a5b3c58110e1 0x17840a44cbf8a2e 0x1ec0a44cc187ba) (w 0x3a203dc0ad01a6 0x14b441840ad9622 0x33163ce83d31987 0x1d4c0b686f30686)) (q (w 0x330c3ce4cc782be 0x332e23e85549993 0x574379833b1989 0x1d4a666ccc70fbe) (w 0x331c3ef8ccd067a 0x33360398144998f 0xcec667c52d0f39 0x512669c83119a3))) (q (q (w 0xf1629383c50432 0x335602c810b0279 0xdba66bc5311055 0x12f44e081cd0c92) (w 0x17ec552464989ae 0x1ed41b880b30842 0xae40e687df0982 0x135c32485a315fa)) (q (w 0x1ffc5858715084a 0x1a0c5ec87b48bf7 0x1ccc0b584670916 0xbdc19483310fbe) (w 0x2c4c40682ff0bf6 0x1034205861f0b8a 0x1094585836f0e2a 0x2a962c188688bf7)))) (q (q (q (w 0x59c23382411339 0x7b43ef87330f3a 0x7b617f831b064a 0x233218dccd10669) (w 0x2f4408180bf02be 0x333c35f83710ffe 0x160c19782f70fbe 0x17ea192c5c10b8e)) (q (w 0x2a9418d45fb8716 0x17ec28c85c7064a 0x203458984250f96 0x2c440f685c68637) (w 0x14642fd41ed884a 0x2a961e58978864b 0x7b619281ed1062 0x11140f68b110635))) (q (q (w 0x7b63da8aa51062 0x17ec30f847715a9 0x122c459844a8637 0x1f2c399846701f2) (w 0x192417b8b210662 0x265c2e2851b09e6 0xe2c527836f081a 0x331c21285fb072e)) (q (w 0xc6e1d1831a864b 0x2034192839f03d9 0x4ac3ea41ed8636 0x9d407a86688637) (w 0x17ee13a8668864b 0x226a324c6650991 0x113244dc10301ee 0xa842e248b387be))))) (q (q (q (q (w 0x2a962c185a5149f 0x2b2a513ca270845 0x9843aa491d923a 0x19b6336844c95fb) (w 0xa844d2820b0ed5 0xc25b4b138b4a 0xb5c3b544b783ea 0x9d43e44b2185be)) (q (w 0x9d4081866897a3 0x333e45b8a0c97b3 0x334638280b30f49 0x81e10381ff05d9) (w 0x111a384c2cd0e11 0x2eac3304cd988be 0x1b2e13a86ca9757 0x27e266dc275056d))) (q (q (w 0x14845944cdd8b02 0x2d9e5b38a789653 0x1c3b589510d01 0x1a065d0800d0016) (w 0x317266fc3df0891 0x2d7462b4c5d8686 0x19e461680110936 0x226c24687bb00ce)) (q (w 0x1f5439286e50646 0x16ac3a18b090fb2 0x244c5b882ff1226 0x29e417d858105fe) (w 0x2d9c1e983cb079e 0x15042dd85a09137 0xccc5b88b088b77 0x244c2dd82ff1136)))) (q (q (q (w 0x290c53c45bb87a6 0x29e22ddc5bb0572 0x226e1e78b4719ba 0x15a61e7856914f1) (w 0x16ee5b785bb1135 0x1692465c8cb0f81 0x2dbe2c18a438542 0xc7a465cc1b1195)) (q (w 0x17f42c188cb13f2 0xb5c27b848d0d06 0x2dbc2b4801d0b4a 0x16ec0d0858304c2) (w 0xc7e1e98913079e 0x117c2b4cb6b1971 0x16a218fc31f0b77 0x1a022d4c4db16c2))) (q (q (w 0x16fc2de85a91486 0x19041a88c688b53 0x53c0a8848d0d06 0x158414180931936) (w 0xd0c53c8011080a 0xc8c0d088e70572 0x16f617f85bd0b52 0x16f424d895118b9)) (q (w 0x15a444d85a90416 0xc08e45698b76 0x2d9c2b4831e823b 0x2bc0ac8a6c8ad3) (w 0x16ee0ac88468b53 0x7922dec3310555 0xebc1cdc39b0cb2 0x310422681fb008e)))))) (q (q (q (q (q (w 0x178c51a82ef05d6 0x40c2a986b10d5e 0xebe0ac89b083f7 0x57c00d83410e8d) (w 0x1f4c19c801a8cb3 0x119424546598cb2 0x211e45483548d03 0xad244dc33f0035)) (q (w 0xa8415449f9845a 0x168465d85a68553 0x2d8658588e69487 0x2d9e00d834117ad) (w 0x112a147c28f0ba9 0xcfc1174b6b88ce 0x6842b9422f8036 0x1a460e386908ae7))) (q (q (w 0x1ff41e9889b16cd 0x11e4537422f845e 0x114404a83f09137 0xe2c2184451880a) (w 0x15840e884030a8e 0x15d426d8bc111f2 0x16dc274844a8863 0x25042c98aca89b7)) (q (w 0x19d431480bf0a06 0xf7c33786ad1192 0x164e28985c689d3 0x193621384290c99) (w 0x29be24788dd0255 0x3e45b54b67885a 0x2dbe54287b896d7 0x4c10082971261)))) (q (q (q (w 0xd5403d80d3038a 0x924651401381aa 0x1ee1a98351048a 0xd420e2c1550db9) (w 0x1fd43a440138026 0x1eea100c4c90842 0x1f2214bc7cd0586 0xba2498c80b0206)) (q (w 0x26ce31788df1366 0x13860ce852109c1 0x10823bcc8b70ef1 0x15a2531c0b314c6) (w 0x22fc58c497992f2 0xf4c4184bd79282 0x108c1fc83e69837 0x14b400843e78842))) (q (q (w 0x105a616c33b07f3 0xd0c6644c578b02 0xbfc62d88bc9937 0x331c4ac85c70aca) (w 0xcf43ef87b50586 0x122a651cc9b0a26 0x1b7431f88a518b6 0x1f2c663847d0e66)) (q (w 0x1f7c3da82c30682 0x1bca62dc45f067a 0x1a0c2aa86411236 0x316c3ff842b0916) (w 0x446638ca308be 0x1f7c3da82c30686 0x4466b8c9b067a 0xe8c13b4c5b8686))))) (q (q (q (q (w 0x1194399880d021a 0x331c2464ca388e2 0x328e1e78ca29973 0x14c4452882b1972) (w 0x316c41c8b190c7e 0x1f2c1a18011198e 0x1f7c3da82c30682 0x20aa62dcc9b067a)) (q (w 0x14c42b4882303da 0x328c49141ed8a66 0x14cc29888231056 0x446638839060e) (w 0x1f7c1a087cb0686 0x7b462d8837067a 0xd0c0088c5b106e 0x82c27e41ed867a))) (q (q (w 0x7b46614c5b8b8e 0x1ffa0f6c3430022 0x1ed40a98c9b817e 0xc1c41c847b101a) (w 0x7b43a98cc7120e 0x1ffa0a9c45f0f96 0x7b43a98cc710f2 0x1ffc6038a0c9947)) (q (w 0x1ed4651880d0746 0x18e44158c078bea 0x331c0a983530a52 0x54e3e581ed0ea6) (w 0xf6c1b886df0291 0x116c22a83c901e6 0xe8c294882a9973 0x331c3da80bf1972)))) (q (q (q (w 0x1ffc0a981ed0ea6 0x1db44f782f69977 0x20dc5c08b2b1616 0xb0c17f89070e2a) (w 0xd541a988390582 0x328c2fa8639163a 0x14ac41588230f6a 0x20343e58cc70a52)) (q (w 0x6520a9c1531976 0x2dfc40642f78602 0x7b43a980f30206 0xe8c5148cb89047) (w 0x1ed43ff80bf198e 0x315a483c1ed0ea6 0xf6c3998b81814e 0x109445c88371072))) (q (q (w 0xf94211845f08ce 0xdc4246885d1556 0x2fc66383c910ea 0x7b43a987b50ffe) (w 0x1ccc5c0887498af 0x109445c88371072 0x217455583e516d6 0x17e442880bf198e)) (q (w 0x288422f85f50cf2 0x17dc47981ed0ea6 0x315c1cb844d07b6 0x232433c8907101a) (w 0x17e42fa88f310a2 0x1ffc4118a0d0bee 0x1ed4294853d1056 0x331c0a9824d0de6))))))) (q (q (q (q (q (q (w 0x54e3e581ed0ea6 0x2c2c4b0453d9836 0xb0c38a88370e67 0xf2c38ac2b90582) (w 0x241e66383551057 0x130c1b883e70ffd 0xe7438a82b5034a 0x3ec3d08ab90cba)) (q (w 0x328c0a4880d01e6 0x1fbc2fa8621119e 0x1d4c64d8cc70efe 0x33042e943e783da) (w 0xd4415983010c4e 0x241c122882b0d32 0x326c1f386390ca6 0x1fbc03280631846))) (q (q (w 0x1d4c663877f1032 0x1ed424e883103da 0x14f437981530f96 0x331c603863887cf) (w 0x141232ec1ed0ea6 0x1ffa38ac3a703de 0x7b43a98cc7141a 0x15042f9477f8f6a)) (q (w 0x13ec2b482311642 0xf1c41b88b90a0a 0x2fc21084250856 0x7b43a98b5d0ffe) (w 0x17e446487b5068e 0x1fbe1b888230efe 0x241c11c8b9b046d 0x1ed424d84b90966)))) (q (q (q (w 0x10ac41b44b98fde 0x273c41c89790ffe 0x20341e5839710ba 0x19e425c894f0792) (w 0x1dfc2fb85f511e6 0x7b43a980670f3a 0xf9c411865d068e 0x54c418853d0de6)) (q (w 0x334c3ef41538f96 0xf4c37943e782a6 0x440f6875300ce 0xf9c0a987df0676) (w 0x23641a5895882a7 0x13fa1f3c3cf14f2 0x23447244b98746 0x99e0bb826689ff))) (q (q (w 0x260229ecca1196d 0xe4e07380eb0726 0x4ea32ec2390b59 0x1d4666410f821e) (w 0x16044c385a68de7 0x121422e47538b46 0x22b42da448588b6 0x10b436b477f86a6)) (q (w 0xc6e18d87d28f6b 0x10fa3e5c2530021 0x2ff44b0840d0716 0x10b405984208fa7) (w 0xed61da83c88fbf 0x16d23bcc7791395 0xf6c20d45b58a96 0x177e23b85de8fdf))))) (q (q (q (q (w 0x122a3ffc8511555 0x10ac247480d8856 0x15ec1f485609047 0x20c662788489057) (w 0xd6a34dc3db0d35 0x1572131c26305b2 0x167c2b448378aea 0x20e60678bec8ad3)) (q (w 0x266a131c17d04c5 0x5c466a485d88ee 0x6160c28610915b 0x25e2250c4a10d21) (w 0xb4c00346118b3e 0x29a420f400785b2 0x22e621584908d23 0xf0e2e283c31679))) (q (q (w 0x2032472c95b0e7d 0x1d0c1a88907914e 0x25e641f8a0a92b7 0x1d544c0c3df127d) (w 0x142457849878e92 0x3004232870a8a13 0x266e247848d085a 0x1b32510c5771939)) (q (w 0x134c3cd4a69837a 0x85e10b813e9643 0x3b4075817d0069 0x2cf65e781f282fb) (w 0x1f825b5c94d024d 0x23943aa4b819966 0xa5e14b87a29737 0x1ecc3ee82c31065)))) (q (q (q (w 0x2fb6206858e979f 0x8660298219137d 0x16ea600c2c31631 0x5fc05445bb860e) (w 0x1c8c18987ce8153 0x15f450a49039206 0x116c574845c980f 0x1e7e183879e95d3)) (q (w 0x83e27d820f0a09 0xbba60dc5310fb5 0xf7c13a844d116a 0xadc46284229847) (w 0x1f7429587d8918b 0x326e295882698af 0x1d3264ec3431081 0x2c5a651c7af017e))) (q (q (w 0x5cc0744cb39616 0x24c44b4cb9805e 0x8142e94cbb812a 0xd440e185b7052a) (w 0x7e40c24cc186a6 0x330e17582e90086 0x32a638d83051951 0x331e1298257160d)) (q (w 0x43a664c33b1885 0xbc551410f813e 0x334e2988010999b 0x1d4266ac8b512cd) (w 0x227a66bc74d0a56 0x309a66ec74d0a66 0x2ea43914ce1867e 0x3de5dc87c101ee)))))) (q (q (q (q (q (w 0x2692528ca510291 0x255c5654ba98aea 0x255e355862f12ce 0x2ee638582c10fa9) (w 0x16b2518ca310f55 0x5543984ce384b2 0x19c6424ce58ea2 0x33a6212868099cf)) (q (w 0x1c7a527c2a5149d 0x1c7e1ef812b11ea 0x316a582c5491609 0xefc5b14c5b8a36) (w 0x33b61b68a7899d7 0x187c2b08b490b49 0x29e4547857707d2 0x30325a4c3a3079e))) (q (q (w 0x14c4738ba90542 0x2ea624b8c7891cf 0x71618289450389 0x1692277c47d09dd) (w 0x187c41e4945965a 0x2cb619f87ba907b 0x2cb263cc683091d 0x31e405786291282)) (q (w 0x1c243d287e1086a 0x123a596c7051072 0x27e241cc839086a 0x4441c86830c52) (w 0x1f8438280af165a 0xbb241cc7090f4a 0x86447346738ce6 0x2d8c0e58bba91cf)))) (q (q (q (w 0x2d841c841cb95da 0x13a462043918aea 0x159c56544e987be 0x27cc4d0836e93f3) (w 0x27ce0178be29343 0x21b2596c0c5029d 0xfa42e88be388f2 0x11322e8c36b16fe)) (q (w 0x33be1ef844d8206 0x1fda678c40301d1 0x127c4028819173a 0x10ac264449f894a) (w 0x1bd44c086f68fef 0x208c41248198dd6 0x15d41e149818ff2 0x2e761cf8aa68787))) (q (q (w 0x212a679c52d0f91 0x201a422cb19108a 0x33d6630874d061e 0xd541a88239141d) (w 0x33c62048cf0941f 0x25d267bcb8f11b1 0x1cba67cc091011a 0x67c1364cfb8a52)) (q (w 0xe540ec84e284db 0x233c32085ae872b 0x14ec57745af8cce 0x1b2e1ef86ca8a77) (w 0x1b5654f86d50ac1 0x1f6a577c8a71631 0x2bb267ec6ef049a 0xbba67fcba31742))))) (q (q (q (q (w 0x2a7c62a4d0183b6 0x5c45494c558506 0xc9c195800c82e3 0x341651a84469a07) (w 0xf72683c5291059 0x18aa684c14900ca 0x54a542c45f150a 0x14842e34153867e)) (q (w 0x7b45e24d0b8646 0x25f20f6ccc50f3a 0x54c0f6479d845a 0x7b616382b482a7) (w 0x79428886150d39 0xec02b84eb03cb 0x144609785b703fa 0x7f401d80570735))) (q (q (w 0x23cc09782ed0896 0xaaa01dc5f10c5e 0xb0c4be405785ae 0x7f65b68b1c825f) (w 0x7fc02383b103c9 0x18e4458879f0896 0xf7c0fd41e5963a 0xe6e352833683ff)) (q (w 0x265230ac0f90e49 0xf4c389469d880e 0xd0c37fc6ff0a5a 0x2c6e58d8152978b) (w 0x331624384190891 0x1186230846311c5 0x54a1e1c3c302a5 0x2f145f742f585ea)))) (q (q (q (w 0x88456c48e398f6 0x11ec44a422184ea 0x300c19d86fe912b 0xff61fe81528dff) (w 0x2f163aa815d0de9 0x2fbe38980b30f65 0x54a63dc33d0e9d 0x2ab45a345638ac6)) (q (w 0x255c22f8c86968f 0x343e19c860c9a1b 0x54a688c45f12ad 0x6b434c4897912e) (w 0x14a43ee4d138352 0x3c268bc7db1a2b 0x75e1ca84e303ae 0xe5647988df09b5))) (q (q (w 0x331a26dc8e30e09 0x95e129825718fa 0x122471c2050945 0xa8c15081450782) (w 0xe3c5c480ea8547 0xe3e0cf8b8b014a 0x1dd21e0c0a70091 0x15fc4dd47758206)) (q (w 0xaec6614b89955e 0x14225c5c1c304ea 0x23bc0a9450982ae 0x31f6186875691df) (w 0x54a13ec27d02a5 0x15fc0a9427f84fe 0x15f62be81528aff 0x54a2afc55f02a5)))))))) (q (q (q (q (q (q (q (w 0x15840a9455d8aba 0x125e24b81528ac3 0x1272140c28102a5 0x15d40a9449d8a92) (w 0x15ee2bd81528aeb 0x54a1f4c3e902a5 0x15241f943ed87da 0xfd62a483f487e7)) (q (w 0xa221f7c3ef02a5 0x152414242898a92 0x15de2bb8152850b 0x126a4b4c54912d1) (w 0x15244c5449b8a92 0x268e4d181529317 0x54a512ca2502a5 0x2abc0a949bf937e))) (q (q (w 0x2a1e2a48a86955f 0x54a4e6c9cd02a5 0x23c40a9485590aa 0x25b64b6815291e3) (w 0x54a50eca1d02a5 0x2ac40a94a1f943e 0x2b5e56b81529563 0x54a56ac54915a9)) (q (w 0x25cc0a94b5796ae 0x346068815292e7 0x292a575caeb02a5 0x15245714a4b8a92) (w 0x16262a4858895c7 0x2ce2476c8ed02a5 0x5d40a94b398a92 0x2e7e2a48b9e82eb)))) (q (q (q (w 0x2e9a559cab302a5 0x2f040a94ba78a92 0x2a4654881529783 0x54a59fcb3f02a5) (w 0x14c0a94ad395a6 0x156e2ad815280a7 0x54a1d9c3b302a5 0xd340a944e789ce)) (q (w 0x1e5e3cb8152869b 0x54a604cc0902a5 0x27fc0a9451d8a3a 0x26ee4dd815293ff) (w 0x54a5e4c5491791 0x15246314045808a 0x21762a4885c98c7 0x320a0c7c18f02a5))) (q (q (w 0x29140a94c838a92 0xb6e2a482da948b 0x54a57cc54915f1 0x15e40a94be597ca) (w 0x20de41b81528af3 0x54a47cc8f902a5 0xb540a94b5596aa 0x2d865b0815285ab)) (q (w 0x54a218c43102a5 0x15242ef4b25964a 0x20ae41581528bbf 0x54a510ca2102a5) (w 0x15245744a37946e 0x86610c815295d3 0x54a65dccbb02a5 0x301c0a94c0d981a))))) (q (q (q (q (w 0x2d265a48152980f 0x54a277c4ef02a5 0x152458743918722 0x2ea65d48152961f) (w 0x54a4d0c9a102a5 0x152424f46d58daa 0x15264738152893f 0x54a473c94502a5)) (q (w 0x2a6c0a945d18ba2 0x54e5c48152928b 0x1f22461c8c30dc9 0x5ac0b4487d90fa) (w 0x1c7638e86b682d3 0x171c2e2851f1719 0x2e26215880e9537 0x20225c6c885101d))) (q (q (w 0x49c0a046b58d6a 0x8cc39a4141810e 0x1ec429487b2998f 0x182c00c81ae9a33) (w 0x55c3a741af8ba6 0x16e451d460b8e5e 0x55c50c45b9865e 0x26664cc8ad49a37)) (q (w 0xdb41d0847715a9 0x2e0e5c1835a88ef 0x57c38087a505ba 0xf4c4d34d1d82b6) (w 0x56c0b589549a3f 0x346c3d249558e02 0x332c5c24d1b82ce 0x2a8a665c3430f12)))) (q (q (q (w 0x2e0c1698a3b170e 0x332c65a87a5065e 0x2a544fa86e10066 0x5444aa8d1b0e42) (w 0x2a8e0728aa293eb 0xb4c2dc8a3b170e 0x32d43d2832f1706 0x21d22dcc9f502a2)) (q (w 0x7440734ccb814e 0xcc41998b911212 0x1dc6658145115a 0x4cc4c18cb883a3) (w 0x2e440a7878d0262 0x24220e8c1d100b2 0xc43c689e514f6 0x5442dc81d1005e))) (q (q (w 0x346c39041d193ea 0x1e920e8c1d10b73 0x744380833d02d6 0x260c0ad873e9307) (w 0x1cfa0e8c1d10e02 0xcf40e886e102ba 0x27960b687a49307 0x7460e886e11306)) (q (w 0x260e1b684130725 0x1d7c3d28b2d1969 0x4d4098809f06b6 0x27d62dc805902a2) (w 0x5444fa867f01e1 0xc9c5c3407380e6 0x32d44568b9093eb 0x2c4437989f50f4a)))))) (q (q (q (q (q (w 0x16e40a880f101ce 0x54403980771996 0x2cb43af40738b72 0x2e44074809f0262) (w 0x16e402c867f02a2 0x16c51d87a5196a 0xcda098c0730b72 0xd045a58c4d0422)) (q (w 0x32d45c8810b00ee 0x16e40e88151068e 0x1cc06c81310cfe 0xb4c5c38076866f) (w 0xcdc3d249f582a2 0x1ce098807313ea 0x5440398ccb01d1 0x2d32039c5b90cfe))) (q (q (w 0x2a7c2b086d50aee 0x24b445d812a8263 0x2b8c2d287b711b6 0x11e43d58b270262) (w 0x30c11788ad08be 0x38406f80d71722 0x32d43c6814f0156 0xbfc221831d0f4a)) (q (w 0x16e40e887b902a2 0x1cc018802f0066 0x35c5ee8b9081c3 0x16e40a8878d029e) (w 0x35e0708073005e 0x32d43d280df1705 0x1cc070815101ae 0x122435e859881bf)))) (q (q (q (w 0x2e9407582b911b6 0x1edc0e887b90cfe 0x117c06b873f1a3a 0x4c60a880e101be) (w 0x158465780930c59 0xef41b7841111e2 0x260c21e431d8b72 0x4ec228831d02fa)) (q (w 0xbc09881510b72 0x54439f8d1d0062 0x35c65a87a501c2 0x4c606f80730066) (w 0x17402d8a3b0725 0x1e942dc81510262 0x37e06f80d7196a 0x2940728b8706b5))) (q (q (w 0xd6a072c5b902a2 0x51402d806f1476 0x32d43d280e501be 0x54403980e101ae) (w 0x27944d4806f8b72 0x1be4aa806f0dc2 0x1e22039c2ff06a1 0x14ac3d940d7928e)) (q (w 0xbc414140df8f5e 0x22e2070c1bd0b8a 0x29e2072c7cd052e 0x1382098c521143a) (w 0x2c442b4417d8422 0x151c2ce8568863b 0x14842e38211066f 0xd3a221c31d12e2))))) (q (q (q (q (w 0x440f082c30442 0x178c17486290c82 0xd0c42441e184ea 0x259c667822e869f) (w 0xd0c0b18a4901e6 0x2a1c2038163869e 0xbfc5e488d912e2 0x8442908aad0666)) (q (w 0x16760988443173e 0xb0c4b885650b2d 0x334c361882d149a 0xc8c17f859d03c2) (w 0x8442908547098a 0x7860988443173e 0x25c420381630021 0x1f6c526836f0a62))) (q (q (w 0xbfc42e8bc903c2 0x8442908aad0666 0x58e0988443173e 0xd3c2b28c351179) (w 0x1f1c5268cd312e2 0x58c3e687bb052e 0xccc19182ff1792 0x4c42218b9f0422)) (q (w 0x24ac4a0416387ce 0xf4c0b241e19596 0x110e1998b9e869f 0x16760d08323174d) (w 0x16e6290825f168d 0x1af6199832d069d 0x2e7c2e1857b14f1 0x244a35ec6bd0a42)))) (q (q (q (w 0x167c1a746d587a6 0x2a54594434f8d7a 0x14c463a43d787ae 0x11fc58585688f13) (w 0x5ac26d8b290f1b 0x217635e859f069e 0xf5c0b4878d09b5 0x5a635e859f069e)) (q (w 0x2cac3c6c7890fb5 0xf5c489885d02d2 0x5a635e859f069e 0x6745b182551775) (w 0xf5e18e8b28869f 0x110a42ec3851551 0x13bc53c43d787ae 0x16e21ebc33307ae))) (q (q (w 0x1e143a0432d865a 0x8bc39187c10f7e 0x16e6262859a8887 0x32423dfc25519a5) (w 0x22ee3e28b31176e 0x14cc0088b5d19c1 0x15a245dc49b1176 0x954532833710d2)) (q (w 0xcde29085330022 0x20942b4899714f1 0x219431c86dd0586 0x1cb43ec830512ce) (w 0x5a429083371842 0x22ec0b1832d07ae 0x185630a87d4866f 0x127465b807f0b8d))))))) (q (q (q (q (q (q (w 0x1fe290834f0d4a 0x165c2b28a290b81 0x18f431f8851114a 0x1f3414b87bb06a2) (w 0x74a434c547098a 0x1f54392848d01f2 0x203a0e9c8a906a2 0x185430782c301f2)) (q (w 0x123434185e312ce 0x844434845f03a6 0x1fc2ce8b9f05fe 0xcb419b816307ae) (w 0x165a07cc52102d2 0x1ffc3ea41d390a6 0x259c48e8631101e 0xc841148b8c8fff))) (q (q (w 0x1884432891f05d2 0xd0c008823f0c72 0x8bc3ff8c390c2a 0x3e44b8856507a6) (w 0x151c262886904ea 0x2e7c2ce82ff0422 0x58c290833700fe 0x1fe19683d702d2)) (q (w 0x86207cc2c303a5 0x15ec52241d3863a 0x334c53c848d0686 0x203c4168c370433) (w 0x2e6410c431d8e6a 0xc7407c87d50fb6 0xcb41eb816902c6 0x82c4778547098a)))) (q (q (q (w 0x1fc29084e1168e 0xda210cc07f03a6 0x58c190c5c30822 0x86410885c707ae) (w 0x28f407c42198a42 0x342c2e387cd0422 0x28f219bc1690a42 0x1f343e380f90f7e)) (q (w 0xda4191832086d3 0xf5c0b481630a42 0x5f21b4c219066e 0x15ec2028b751376) (w 0xcdc1b483bd0906 0x86403f83d702c6 0xc8619085c682fb 0x14840be87bb0646))) (q (q (w 0x86419683d702c6 0x2dc20bec07f03a6 0xc8c3dd81d3052e 0xbac55586148433) (w 0x19f418e85e310a2 0x117c10c848d0d06 0x15841378169065a 0x23bc2a384c5080a)) (q (w 0x120c270822f111a 0x2d4c10883d7077a 0x15940b185210b82 0x1fc0e9807f02fa) (w 0x5a417f832082d3 0x5a6290816307ae 0x104c07581d5156d 0xc2c28785b682fb))))) (q (q (q (q (w 0xdcc32886050bfe 0x7e0e0837d003e 0x15a20e0c34318a1 0xb04412870f175e) (w 0xd1c0e041d38586 0x74e0e987ae8383 0x201c32080730039 0x2cc2478b670d06)) (q (w 0x100c0e988370f5e 0x29e438787f90b02 0x12641e5838b1616 0x15a42128cd30382) (w 0x18042cf87d9103e 0x11f42aa891280e7 0xb4c16c800c8383 0x4ec046800d8726))) (q (q (w 0x1554601805f013e 0x7042cf832f0d7a 0x240a8847d08fe 0x1c8c27485608383) (w 0x29d404887290672 0x167c39a8009000a 0x74c050800c83a7 0x155420884730e56)) (q (w 0xf545fa815708be 0x167c35e8151147e 0x74e0e0884903a2 0x110c215871f0ac1) (w 0x2ac53a86590672 0x1044239800d0e92 0x2fd42aa80a1080a 0xf540e98afd0e36)))) (q (q (q (w 0x28fc2cf81d10d7a 0x1400481c11092 0x3c2006c45f02a2 0x2a050c007005e) (w 0x312a0e0c2d305b2 0x7041ad80f10652 0x102c20980a10cee 0x9a40068bf50aaa)) (q (w 0x167c35e8151147e 0x76407841d19092 0xca458885470016 0x7041ad85bf026e) (w 0x4de0ab86888017 0x2c09b802f00c1 0x9a435e81d117ea 0x5444248a3f0b3e))) (q (q (w 0x227a005c287001a 0xe1c55a400d96ee 0x4de549876680c3 0x7060ab8c2d0e61) (w 0x320e8c1ab056d 0x2e00588490382 0x70611b81b90791 0x74e3d8852f0f5d)) (q (w 0x13320ecc0f313d5 0x1eb45ed8ba50d26 0x84642887b70f4e 0x86608881150ebd) (w 0x1a1218ec29b0509 0x24ac57d432185ae 0x228c4fc432395b2 0xcb656f86ae8653)))))) (q (q (q (q (w 0x1ecc43e8cd50465 0xdba19bc7c90e62 0x33fa1b4c43d19d6 0x9544b08871054a) (w 0xae41aa425584b2 0xf561ef83f6854b 0x20ba1ebc2c306a1 0x1f8a202c5290a76)) (q (w 0xf5a209c90312fe 0x188456c443d920e 0x1336215853488e7 0xcec68744e18586) (w 0x107c468859a8a43 0x16764f1848c8aab 0x16fe42581030cd9 0x12744dc83e906dd))) (q (q (w 0x17fe261894f076a 0x4f602680510279 0x18160088cd317a5 0xd4a30ac3970b7d) (w 0x334c35042438486 0x712344cb7f0cdb 0x2f5c10b872101ea 0x309c02b82b901ba)) (q (w 0x16944898c590c5a 0xcec19f81db1626 0x442d08545046e 0x15a45b28bb7184a) (w 0x253c01280ab07b2 0x2c2c1e4844f08a6 0x33401383b5018e 0xfcc204836b12d2)))) (w 0x578122 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,869296444452053127),(5,1139532212364083233),(6,131954348638238),(7,657604719695413264),(8,1425454),(9,239478555724302879372056982676053456799775627191435274),(13,1523798),(14,1139544860841803964),(15,34712057826119396263493039813858120101784226947106),(20,15637995687),(28,1139543212648267893),(29,567608602161276513951392656056229189337105),(30,34760011924705551143452694),(34,623996742056143391110653870194),(36,544755279439118145865691332752),(41,1139547609687883890),(43,616563660879371468755021463667),(48,127008157278374),(54,19948973277228446670471174),(55,442401),(56,11843327642267988451354),(57,1139547610627752038),(61,7870367244415686452791706793541649),(63,1139543208486658103),(65,282270278373146871828672757766),(66,720663362091032723),(67,8117414157133615882380),(77,13651113095330942828587),(80,534848433988481306033139097735),(84,31905204307911225325734336770589458568),(86,8154181540642708160648),(99,10604445847),(101,106113677844625),(104,1121530463406276722),(107,3624255518),(111,16108011574),(112,1139544860908740754),(114,614076294787601382110453514272),(123,8043618172539943247899),(124,36574286156377732552253472),(130,122407096840672632358789126),(131,9187500967539676381337),(135,56826413324833400894414988),(140,8855279415932480438384),(142,1053962173263954055),(149,12618090910408166268950),(150,4125806661722910743014263376384913609589063714),(151,36573216069575573567225887),(152,1139543211574141042),(155,475417337985142373782557605952),(158,8117481711128026448011),(160,4462669911486872350414054800588938),(169,76171477279255118063509618),(176,1080949682677350433),(177,1139543211574140983),(178,105563586428961),(180,139104395567159),(184,716158662482206859),(186,9298276030114096889970),(190,4482947376886669760739649415938182),(194,262473513392659557448776220682),(196,131956228046992),(197,91819019944070),(198,94018043199622),(199,74962293205176722878677106),(200,124804368777350),(201,117570471175457090184601610),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(209,194620672491619),(215,252569993078376515249381892130),(219,1040455772025503878),(220,130305752514731),(222,139102986346675),(224,8744648505930940801190),(229,9187564045975429071022),(232,11437229051170372370439),(233,15705358390),(234,900821639964467334),(235,614090803631881119930512515220),(236,698106322901786646),(240,287236849089221411387440816150),(242,1393949039022681677936019624959045249339228186),(246,11437526291493953937430),(248,1058470170803527819),(249,837765199746654346),(250,1053944578930204810),(253,2332739577330310856679650824142879),(254,4612082370932684226592),(255,2332739577330310879197648960995359),(256,103371201069098900751310918),(257,549957784193497929607120731413282958934050),(259,1414190210337841178),(263,1058470170803470504),(264,69955653625282673997017065585254137910),(266,129206173704365),(268,986374640459890742),(269,71636972226331059042861204),(270,71333560125763489681875089),(272,6369444173129812637842476311650351),(279,86),(281,1558295504352665629),(286,117269494144196338226946082),(287,96723215802784978410266656),(289,96722920790031218923503648),(295,224307486441571),(298,9187564043225642967215),(299,58035080966602087740874785),(304,9335174030106943537182),(305,869298093518168209),(307,65289410557456870878118033),(310,1080969475833340048),(315,986399382491603098),(316,11289920813158069854226),(317,11289920815357093109778),(318,102816485367922),(319,99517816004722),(320,842271545871089778),(321,102266662445202),(322,102266662445171),(323,139104395960477),(324,102266595065971),(327,2312442301262406305528384630046738),(330,114859759342597481028821024),(331,1116998273186873401),(337,66497746189357978435690640),(338,1441253589946597408),(339,120960977617035),(340,136904768463029),(343,11437526291494759424041),(358,136349642924089),(359,2028399433919380983149711151349784),(360,2434136759790973803798492227059736),(362,1121515067424546930),(365,1121528811319795827),(369,136352328261805),(377,27808651491859996669722653),(378,1139547610694828146),(379,1000285777286429109445917474850),(381,9335174027361318961352),(382,720663362091008147),(391,37782289463144991374442527),(397,103371201222221288081719318),(398,103916332540019),(399,9335174030109896605854),(400,75262495293066586417733690),(401,284755831075917288663650066470),(402,284752505349182113926925770781),(404,2535600816705977789725482202652727),(406,24898142240),(411,4868253730072293001979691482628122),(421,134705946779861),(422,9187564045425672831090),(423,9187564045975429071021),(434,19109802627393729415829663466138124320),(435,14794739153262386675778),(436,8892371094353166794928),(441,1468229558448218118),(449,15532626932808100134920),(452,127008761258150),(455,65288783476248604570755216),(456,9335174019113974956146),(457,66800678634040638034854036),(458,126035128862779262621941786),(461,623997044324473749823011897524),(470,4612231017211802386520),(471,10551929459065653248025),(473,1017933374499733618),(474,1679558),(477,562982392370028573),(480,4462657536922256616090412386558096),(481,1139547608681250930),(482,623994324093756131316914692244),(490,12618090910408098897945),(491,11806461178467179749408),(494,117570471193471488694116358),(498,4612095878431219376150),(499,139104396075227),(500,120410819158130),(502,117112149532786),(503,120410684416114),(505,116562393710707),(506,119860928594035),(507,1540278906819895321),(508,1425521),(509,213862125977699),(510,126035128894303908177338399),(514,76170960220905473531322400),(521,9298023806543120015419),(535,4464580488031405129753),(536,9335174030107346280562),(539,1139547611097555176),(541,16443646173),(542,36573400636101000828477472),(544,16644776088),(545,65893320069447221126840375),(550,12765556771658043711519),(552,14832787611),(555,990912328639242394),(560,14315123812294747291714),(564,4612095886679368613917),(565,15053106169082238533698),(569,15237528551280588808230),(571,1139539913039519859),(572,121510733349021),(576,5111707026057354508643886771110033),(578,9298145413631751454874),(584,4464634533977927385120),(586,15906717873),(587,129208120270962),(588,15705358563),(589,15436898419),(590,15705333875),(591,203424281813093),(592,277330306866150144393750085666),(593,277331515939561726010775109666),(603,1053968769125548203),(604,129207784661131),(607,1040455769877454919),(612,12618090910408166268998),(614,4464621020428722700320),(620,9187564034978970435768),(621,105563317084184),(622,1085494518957547689),(623,1396146124410241031),(624,4464621020428722692128),(627,1139547610694869106),(628,299616249518986732075724759071),(631,1139527816330846322),(635,10604445719),(639,120960977133715),(641,12617969311018801094687),(644,4612194984013112533021),(645,76473745650166570851860680),(646,579393721486876025016562384936),(648,4237528169261099874800303179665015762296455185),(654,131951999467550),(656,1062978719843885228),(657,1058470171944370350),(658,9298244509318241452204),(666,4464621020978478514208),(668,1139547609419415733),(669,4612194975766842581024),(670,1139543212648005808),(671,132506923581645),(676,1139547609688113266),(682,36573843362474465589395478),(683,52174511276858908223245567086349860904),(684,16644243545),(685,9335174000970690699378),(686,134155586912370),(687,134155586650226),(688,134154512908402),(689,124258908258418),(692,139104932995288),(693,129758144454826),(697,9335174029561348718773),(698,139104933027954),(699,136905641074802),(700,75263971181233261386203250),(701,139104664330354),(702,139104664068210),(703,134704470073458),(708,9150688572223633391731),(709,138553096110173),(710,9335137998562219237521),(713,1139543212648267964),(718,414381199000682528),(719,139104932995265),(724,2398324453952576544793),(726,9335137998015349260457),(727,849264650346164774728439889952),(730,114852565067372189482188851),(732,1693481561116835896),(733,37781330205429360616488985),(734,76473560930495114746503316),(735,27506087995559712257204246),(740,7969898751338826875028),(741,14351864145614343323654),(742,15436693638),(743,14499438098204019736582),(744,71032472535632734613201010),(745,14315123789751604543522),(746,2312442300355490579888528234397714),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,3449143),(751,139102919434355),(752,3514655),(753,3547451),(754,37782916774058281973399612),(755,120410617364573),(758,3514649),(759,3547417),(760,3416349),(761,76171514199765411257778348),(762,3383583),(765,284752505349182113926925770778),(766,3547423),(767,1040451924607418534),(768,16108044518),(769,14794739135668052885538),(770,128654538571807),(771,1783487032204247086),(772,129206845006024),(773,1053929184693141537),(774,8707921672960638042284),(775,1116978473857392668),(776,1139547611097555148),(777,132505984000157),(778,61356343022191452939870230),(779,2271877479334687806636249575604240),(780,11806461178465904492561),(781,3186995),(783,129207314882773),(784,3383607),(786,19260997664),(788,3547447),(789,1135043460169924701),(790,102266997989522),(791,3416379),(794,1693419988129865753),(795,80273610948675),(800,3547457),(801,3187043),(802,188022327369750),(803,1765472633694765102),(804,15827824379233628250182),(805,14942313105852063088706),(806,15052993573043837698114),(807,3219811),(809,11806208971389213605905),(810,3252579),(811,1139547611298889960),(812,704545),(813,14905428604010761609222),(814,9335137998015349202993),(815,136349643120727),(817,34760011924706101771370518),(818,3514711),(820,26296202859679909463449626),(821,1589803657770450970),(822,1053937980115337350),(824,1558296054712647751),(825,37783211921946417352228890),(827,711649014735487006),(831,1777718),(832,1585335794418778144),(834,837768498281513018),(835,1080944184179867760),(836,8080457615292140437638),(839,544999333566283808),(840,42041297796418856933272514776873041942),(843,123616834470152191827386402),(844,2028404386284037923462673126735878),(845,15237960912789815353375),(846,76473413581743949264609484),(847,1116972981198831736),(848,1053922586415644778),(849,391851652568793113),(850,1121528813870096557),(851,16108044462),(852,1080950781652107311),(853,3416435),(854,3449203),(858,131957100593242),(859,11585118278274758623261),(863,1121523314097250473),(866,15503802503),(867,1544765462204956694),(869,284753715345052498620337020950),(870,98968060395688),(871,616566986089566315569319870664),(872,25569230880),(874,132504037343265),(878,11806208973589243494429),(879,1292580927314640918),(889,8117414166479464726673),(895,869281599701917720),(900,136352327991353),(906,129207784300683),(907,37783212025555599678210098),(910,37782326473739374294351901),(921,9187564043224837718169),(925,1950094376806252576),(926,128653061865561),(937,9335174025161289031864),(940,116009685147786),(941,9298240006262598221958),(943,80273610948662),(945,837749804301860922),(947,864771402066083904),(948,1085496717980688557),(949,98967590625448),(950,1139547609419391129),(952,981883686357368922),(954,94905288935630121780789279),(956,37781108803955435071840278),(958,11584848044704326213661),(959,37783211917445566571085856),(960,1950089428668399638),(962,3357703786014794047517),(964,1302635),(965,37782289566731082144284704),(966,128655746654272),(968,139103993176234),(969,7748434220419281494070),(970,4612095881731566338080),(971,1058472919582457970),(972,14564352198),(973,1044962122311000233),(974,26296534905579585715691551),(975,37782916774043986778521632),(976,123615100291544634567647238),(980,1062978719844040904),(986,684626314170916880),(997,97318390079534),(1001,1121528813870055576),(1007,1540278906014588953),(1015,1540347076943732806),(1018,119852807479319),(1019,12618117945200271351878),(1021,102264782659642),(1024,1139541008456212510),(1025,138546787590233),(1030,1585333595462623264),(1036,7505115550092362133623752429551632),(1040,12618550336945597931607),(1041,193522167373856),(1045,1139531116543623282),(1048,76472638710391065552306209),(1051,1139547610090717298),(1052,9150449835258994491423),(1054,129207314882764),(1055,1654985),(1056,16108011694),(1057,1035907085977903135),(1058,309512515282083774287235506198),(1059,414366903604477984),(1060,105563720744993),(1061,10551947470165694996502),(1062,309521584070535900715809177632),(1063,708176663915671796788658446358),(1064,3449209),(1066,1058473471284658290),(1067,623993417178057513059625566343),(1068,11806479223652350337056),(1069,544999332492279840),(1070,132506655146185),(1071,8486484160886587252763),(1072,2892063),(1073,3088695),(1074,3383611),(1075,122407096840658888262115334),(1077,3357703773920434716701),(1078,129207382008018),(1079,1139547609218121885),(1080,1121530463808970968),(1081,19260964896),(1082,1736849),(1083,1080983767806247005),(1084,86441553801713007995387935),(1085,86441553801716306798895135),(1086,8855301948774091194429),(1087,14564360390),(1088,119861331779735),(1089,282280554095039643588122443794),(1090,11437526296992653131814),(1091,11806479192865622130736),(1092,1135043461982617785),(1093,74959267578856266007511130),(1094,139104596893867),(1095,2629947),(1096,1445688469694595114),(1097,37781330205429911647502367),(1098,76472638633812279633854604),(1099,1139547609016713330),(1100,1139543212648317130),(1101,1058466322378612893),(1102,1589839395187032124),(1104,7969714099905478328377),(1106,3514721),(1107,2892097),(1108,21542699040),(1109,414366903805804573),(1110,8117283551094550700171),(1111,707150362641645626),(1112,3383643),(1113,12765664862997775466522),(1114,2842939),(1115,2580767),(1116,4464634533977860276256),(1119,2629943),(1120,1445686270402805782),(1121,1116998270368292880),(1122,26297162157928486757777430),(1123,16926990787607296603275286),(1124,3449175),(1125,86446239720617418101612566),(1126,26599578080260235488083990),(1127,3383639),(1129,2547999),(1130,86871821705350),(1131,1135026962529230864),(1132,139103053766856),(1133,16643727414),(1134,2892119),(1135,3416445),(1136,75263602133733207933354120),(1137,277331515939561726011110653986),(1138,864777997994369054),(1139,9187577551275746082930),(1140,32039338462675541940060166),(1141,1135026963468754974),(1142,1139547610090455154),(1143,1062978720179241074),(1144,124259646742642),(1145,3416411),(1146,2842967),(1147,124807925784691),(1148,1139547610493419634),(1149,86742604520875811462660118),(1150,1085494517078286505),(1151,131957100101662),(1152,8486484121853924925523),(1153,1135009371148263485),(1154,8486340029205837258813),(1156,98967590600758),(1157,3357703783266283421725),(1158,1058470171004756141),(1159,16108044391),(1160,8486340030308973068315),(1161,105563720646689),(1162,711631420401696798),(1163,8855504629451973951669),(1164,16107872400),(1165,11806208971939372072977),(1167,3383667),(1168,3039553),(1169,616566985867709920896671514656),(1170,37783211994006760236449824),(1171,37783211921949166198521888),(1172,2842935),(1175,623968930305139101836910133274),(1176,8855419042361449373723),(1177,1693488165703065656),(1178,309521584070553912365539541018),(1179,9298275992726473170974),(1180,3088755),(1181,455612715245090992391564951686),(1182,9150639008432972570679),(1183,13651153631026661179442),(1184,11437499272096421175318),(1185,1116976274834137143),(1186,1121515066619011186),(1188,16174973132),(1189,15772205195),(1190,129207784136843),(1191,15772377286),(1192,1139543212648317098),(1193,1666466560019808306),(1195,8458391268877788209022059355234330),(1196,1139544862318485724),(1197,3894613869526935537662992150954014),(1198,13651108582383788974135),(1199,1139531116342493384),(1200,1121528813870317752),(1201,139100838338653),(1202,139104060407989),(1203,11585073225236054728730),(1204,134704335569011),(1205,7121204408760111603852),(1206,124259109585010),(1207,1044962122311188519),(1209,990912325082046578),(1210,129207314825370),(1211,215421213946507966182341214239),(1212,15906537674),(1213,15200680128819680215100),(1214,26296534905579585715617823),(1216,1585403423712133152),(1218,134704738697353),(1219,7505105637502890508614596360028190),(1220,127558852329607),(1221,9298280537014675341427),(1222,13872496542762007986201),(1223,1139544861915488429),(1224,9187577558973267247304),(1225,22951780374),(1226,9335151511563212128460),(1228,990912329109028979),(1229,12987642854854590390304),(1230,3394597262067920928800),(1231,891800697821118603),(1232,1058472920589369458),(1233,1017933926604423282),(1234,136905573990569),(1235,79168461463583),(1237,284753715345052498618726211606),(1238,157786093322272),(1239,120410617782426),(1240,10551929440923711389721),(1241,126035128903319903525101618),(1242,27808651491856696322809878),(1243,2332704912893443004169322554933270),(1245,1099007517198532722),(1246,1292566082363932698),(1247,1139547610761887858),(1248,136904701657289),(1249,119861331779730),(1250,1085497268072095913),(1251,23019061280),(1252,396364600662294550),(1253,10551803340134145040406),(1254,9187564043225643262066),(1255,1558314196654440474),(1256,27808651554915339658027039),(1257,3394610785512663023642),(1258,35063091961364546388115530),(1259,128657491845258),(1260,1139539913509396685),(1261,139103993348301),(1262,3394610777814940999711),(1263,188572150276127),(1264,1544765462205054998),(1267,16926990841650492131721238),(1268,23624097824),(1269,396334361475235862),(1270,28790423584),(1271,1121523315305160857),(1272,11437373169657520209951),(1273,65288156192370657376477319),(1275,27649605664),(1276,916113412467674390415538610231),(1277,810742502202146832),(1278,32040297801453765893636102),(1279,131956630470770),(1280,3772812939994555751350058686341142),(1281,3394610785512663367712),(1282,92368641532038),(1283,139102986313901),(1284,120960977551507),(1285,15906537672),(1286,10551929453568162258970),(1287,792352958149339777467081490464),(1288,66196141802109452939427862),(1289,7121294485151041167390),(1290,1139544860908757149),(1291,127008761045127),(1292,12952453150),(1293,1121523315976298665),(1295,75264524660127114651353202),(1296,75264155639667351533183090),(1297,1058466873409683661),(1298,9298276030116244635762),(1299,1670883296013762582),(1300,23624130592),(1301,56826044448500371395133588),(1302,8855274911783164182555),(1303,73752592536779443454320793),(1304,981886976972283931),(1305,1121530461929537689),(1306,3514715),(1307,1121520566325100658),(1308,544755278406032920444406988938),(1310,132506990280809),(1311,86871888756769),(1312,10200801303),(1313,9187523502581048737944),(1315,1072108970797933207916078432278),(1317,9298280537015010918515),(1319,139102986379445),(1320,27808651527870649867649046),(1321,1292568831210225696),(1322,1540342129074257942),(1323,284744042757759830836367278102),(1324,1139544860908806301),(1325,9298240006267967611082),(1326,5050894460773731803735194545209366),(1327,9298240006267967594700),(1328,571996609764109550677863374870),(1329,284752808613717738307371589657),(1330,9150670557827942441133),(1331,19647258443765338347929626),(1332,1139531664017686696),(1333,13651113095330674655303),(1334,19647073926779507122053142),(1335,4243161012903637942294),(1336,7626953570371634206016490371997718),(1337,32947139632030936394186758),(1338,98416425255046),(1339,1837524727892598790),(1340,1974484),(1342,120960977551387),(1343,16644776141),(1344,10552235715936553009183),(1345,7708108006276379231926934898696224),(1346,74962293205216308182843485),(1348,3039579),(1349,1085496717980573866),(1350,127558852821031),(1351,120410080870554),(1352,1017928976990093426),(1354,139103053611165),(1355,136355147202680),(1356,65288783368158364753354897),(1357,9335137989766931775669),(1358,1558357077675171922),(1359,103916332540050),(1360,65289853522526062886723734),(1361,458091013654947857162178830481),(1362,1139547609688113333),(1363,8670987639222433071242),(1365,13872496536164938293303),(1366,132506990485680),(1367,76171477279255118197964914),(1368,1062978720179503218),(1369,1139534962686836850),(1371,8154420235271450837128),(1372,14698496154),(1373,9150395803062139101241),(1374,129207784661162),(1375,65289853400915678606860438),(1376,1085496717980950733),(1377,931039717331005828323848421453),(1378,4612208486017848016928),(1379,37783396492987540009615392),(1380,544759813427198308464242081834),(1382,414348759984717846),(1383,1950157048700657686),(1384,75263491412736369298186390),(1385,1139534963089514610),(1386,990912328773484659),(1387,777500097263769101223275757627),(1388,11437499272096421175334),(1389,47833453682713),(1390,66498779238544706291048588),(1391,28790456352),(1392,1080962878159519856),(1394,10201784459),(1395,1080990917853495440),(1396,986399379404505203),(1397,9335038901779036323954),(1398,1121528813870399654),(1399,13023964301730452537376),(1400,563009331008897053),(1401,1044962122310992040),(1402,1139544862318362829),(1403,136901546647641),(1404,76171514199764863649734771),(1405,111829881506892948957519927),(1406,9335137963375833579550),(1407,1053941280395296874),(1408,9298244509318241558704),(1409,1121528814004502732),(1410,9298280541962477576307),(1411,810742502202261534),(1412,864790096045736000),(1413,136903761952921),(1414,7084391984306607669281),(1415,9298280541963484373107),(1416,1810649),(1418,1135035763588415581),(1419,1121523865061171353),(1420,11806479192865622130720),(1421,1058472919313989746),(1422,11806479192865622065184),(1423,9187564043226314375342),(1424,1085494518957334697),(1425,76171514199766513923932334),(1426,1058473471284396146),(1427,121510666330258),(1428,1139543211641249949),(1429,1139539913106366621),(1430,720663361889706119),(1431,9335169526511208620205),(1432,1139539913509134509),(1433,1139539913509036205),(1434,837755298839748666),(1435,1139539913509339336),(1436,9297807598024261525520),(1437,960671696029296940649682370594),(1438,6862999541770848927915),(1439,9335174027361318928498),(1440,9335151511563211907253),(1441,616566985867709920896671506464),(1442,8892141388779454971934),(1444,1121528814138777714),(1447,120410079993883),(1448,136904768684089),(1450,76473745654662473360932978),(1451,76473745654661923538010226),(1452,1085496716369961130),(1453,188574633517144),(1454,1085496717980590253),(1455,626464157735231702525732356240),(1456,9335174009766783688818),(1457,1121528814205984944),(1458,128658296782878),(1460,921139219441970303187357958226),(1461,71032730812567764683939986),(1462,21542666272),(1463,8892389110398862721078),(1465,8892199937224012447774),(1466,1139544862318485692),(1467,131951998918686),(1468,1058472916629209118),(1469,116010960453811),(1470,34760233285634986286137366),(1471,15772377242),(1472,1116998271308333089),(1474,16106569775),(1476,1117012560395837527),(1477,427413762655321143917864083924467887513646),(1479,15772377289),(1481,9298240006267967209642),(1482,76473561092630749182853276),(1483,1116991675178483832),(1485,1116998271307816990),(1486,8670987640871700512906),(1487,9335169526508390031475),(1488,124806650757288),(1489,98967590600871),(1490,1116961434917298230),(1492,1058472916428152946),(1493,1544798451580813362),(1494,120406858768467),(1496,1040418382992457758),(1497,105563317993505),(1498,96768433111086),(1499,15705358383),(1500,8043645190834743615543),(1501,9187564043226314031272),(1502,837755296490463263),(1503,3039519),(1504,1139547610493157490),(1505,1053929183887835183),(1506,1116979578671136801),(1507,11437373169657520111647),(1508,1139543209829310579),(1509,11806208974138932191257),(1510,123617129618052973334986786),(1511,1117024661869035577),(1512,8855274888140710928435),(1514,1139535513248047272),(1515,309519768837001462063827255318),(1516,284753715308032908034016804895),(1519,102266595254418),(1520,1288061931101593622),(1521,1058466323049808029),(1522,981883686357368946),(1523,1080969473886650401),(1524,193522435842080),(1525,129207382007955),(1526,1135043461982658740),(1527,1080947480969535511),(1528,132506923409578),(1529,21140045856),(1531,9335137998015349399721),(1532,9150566947541339070491),(1533,1135043456009175133),(1534,1121530463808970936),(1535,711652309981650974),(1536,96718677800160054364004384),(1537,86871620321313),(1538,1035911484024758359),(1539,1139531664151781490),(1540,9187537021625127215218),(1541,869295894763380881),(1542,9335173996571838972018),(1543,76473450479738993235148974),(1544,9298140900131283918875),(1545,708167595791243854139286085654),(1546,623996740063548215489028571168),(1547,981886983817895994),(1548,9298244509318174343337),(1549,128655745876015),(1550,8670987639219748421766),(1551,131951596798041),(1553,284753715308100463677694885914),(1554,138554170458236),(1555,128658297012282),(1556,128658296766492),(1557,128658297274458),(1558,1581169),(1559,131956831895610),(1560,129207313866835),(1561,136355548889177),(1562,136351924822074),(1563,1117012562409136157),(1564,981871590654828571),(1565,193519952322577),(1566,136354877866097),(1567,136355549855864),(1568,12765561280206010277919),(1569,105563720712225),(1570,9298240006267967594643),(1571,55616380669045303061651592),(1572,626446022704158281875865084041),(1574,56825306493165181198278796),(1575,1139531116342124698),(1576,1035933478015516705),(1577,7084261373319203307553),(1578,66497783073830679860101260),(1579,131956831944768),(1580,128658297061440),(1581,1139539913509404845),(1582,15705358495),(1583,126456319918127),(1584,138553901154351),(1585,626472622171607639805522198643),(1586,9150670557278186627245),(1587,1425511),(1588,126456722620463),(1589,309521584070553927759105056800),(1590,65288783368158364753363089),(1591,11806713413031996907552),(1592,1135012669683376192),(1593,309521584070553927758702182429),(1594,1302574),(1595,36557907971070132391120708948521549968),(1596,28991750176),(1597,128655813328926),(1598,9297870615429802868765),(1599,136354877866031),(1600,129207314743450),(1601,8670956105228142829683),(1602,1581102),(1603,27808651527885493341773846),(1604,1053947876525031457),(1605,981890282486972449),(1606,981890281547448353),(1607,1053921484755968033),(1608,1531950),(1609,27918041120),(1610,75264524651112766155096154),(1611,716158662750707862),(1612,11437526317883373985814),(1613,138553901154417),(1614,16108011679),(1615,138554573111420),(1616,1139543212648112304),(1617,1035914782559625239),(1618,19647221536757595215470614),(1619,534846318626551399663375892616),(1620,777474102996887604790609461278),(1621,11807033183448947097632),(1622,131957100331066),(1624,1080949679992610849),(1625,1121523864255864985),(1627,1139543212648104124),(1629,1139547605325471858),(1630,15200680102428179562528),(1631,9187564045425672847533),(1632,64475265903537215234865257122017591328),(1633,52174349017582079009859655311515041832),(1634,104575441104955036557066263),(1635,104581233684353502224728123),(1636,96217871876129),(1638,53199119357155449502834823),(1639,11621840609843316252698),(1640,864774697177841687),(1641,1425515),(1643,131956831666206),(1644,1558366973212639306),(1645,11437499272096353927190),(1646,126456790499358),(1647,12765664863547799822362),(1649,9335137998015349252265),(1650,8855148809891133005857),(1651,12952264721),(1652,1585386374235381792),(1654,1974477),(1655,104576326557677776622018591),(1656,7859263322892843270280),(1657,131953878057007),(1658,5111736738430579021288643240517664),(1659,139103993307355),(1660,129207314342035),(1661,128653330358300),(1662,8633940996796946661425),(1663,9187564043223227007144),(1664,1414224295198343194),(1665,869298643206906003),(1666,1932094823784398922),(1667,136355146301553),(1668,7890565457472423925014783756255249),(1670,4650049758758457268843672161872494016852082710),(1672,8458391237142673787398800298926106),(1673,2089335797133432116889645822042122),(1674,131954281111616),(1675,131957100380224),(1676,16108044342),(1679,132494775410719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdac02b83d31321 0x31c58583f312d2 0x2440668027076a 0xfa453c860080af) (w 0x9c4a7805701bb 0x20ea02bc091019a 0x253c06e41c59006 0x37604880cd004e)) (q (w 0x1254669833f0381 0x229c4c042178b82 0x31642978c27163a 0x12dc11b8239184a) (w 0x12540e043d994ca 0x104c48187ba8383 0xcfc0e083d88827 0x85c6698027004a))) (q (q (w 0x3741f989691232 0xf24227894f004a 0x15c04880cd004e 0x271c20f40dd9226) (w 0x20b410bc42b0383 0x2ac48980dd07b3 0x9c4a7822f07b6 0x37602b8091019a)) (q (w 0x10ac3aa8ce70de9 0x37433c88cf083e 0x2ac1ed822f00ae 0x12dc2978980896f) (w 0x8bc1ed80ab07b2 0x2440668027129e 0x281c1ad44b780ae 0x1a4e44a832f00be)))) (q (q (q (w 0x1a4c19c8ca702e9 0x29c06c80db07e6 0x54451f8a39014a 0xc06380dd096e) (w 0x113c22983b50042 0x9c4a784990792 0x15e02b8091019a 0x253c02b83d30c01)) (q (w 0x15e04880cd004e 0x15a06cca39147d 0x33401380250bfe 0x14ac40340578122) (w 0x24641f840db9016 0x18aa06ec09100ae 0x19e420f848d0856 0xfce2fc85f51192))) (q (q (w 0xfcc10b884f0fc1 0x151427c8236842f 0x244c10b85a111ce 0x2ac19f833b0792) (w 0x36210bc027004a 0x14cc42140d982a2 0x2c9c4ac82170022 0x8bc4e183f1080e)) (q (w 0xfd40128b1b07b6 0x334013805701ba 0x10ac50142178122 0x114e46b848c87e7) (w 0x167208ec0270239 0x36401383c9072e 0x1d24633833f024e 0x256410b874d11d6))))) (q (q (q (q (w 0xf6c06e811d1636 0x33401380250006 0x10241b683f5164e 0x24402b83f1080e) (w 0x4764ef841e81bb 0xcec62b41278856 0x16fc61a42179082 0x85c19f815f023a)) (q (w 0x2c6c28e80ab1082 0xfc41b683ab004a 0x9c1e483970006 0x33411780dd07a6) (w 0x2c9c1fa854907b6 0x85e04880571386 0x286065898f0141 0x49e40781270fa9))) (q (q (w 0x2ac2a480a1042e 0xeac28e84070812 0xf2400183f106da 0x31c06e83d3004e) (w 0x15c4e18b2707ea 0xf6c04880cd045e 0x85e5ad841e8143 0x14ac41288270856)) (q (w 0x32c4508554896f 0x203c093842b098e 0x8bc05584b7100e 0x30cc10b88348197) (w 0x8bc05580cb1016 0x2c6c28e80a11322 0xc1ed83c90756 0xfd40108027004a)))) (q (q (q (w 0x101c204836d06d6 0x3744e183d307e2 0x24406680c700ae 0x15e41c87428043) (w 0x2863a0815b0e05 0x31e3a4815b0e15 0x1e8a065c33f0f79 0x107206ec7ab0b7e)) (q (w 0x702093c48f11ba 0xf6c1e98bb30f6a 0x10761e98bb2842f 0x31d225bc44f164d) (w 0x14cc63a44c78a5a 0x15561a181b689f3 0x2ac11785590381 0x21c462e41c187b6))) (q (q (w 0x70453c8403080e 0x136438445598042 0x246c38244d98572 0xd0c20f8011085a) (w 0x19e432088cf09b2 0x85c4ac899b0d06 0x8bc25b83f1080e 0x8404883db0156)) (q (w 0x15641d18881073e 0x942ff89d6842f 0x2440648ae5004e 0xfc226cc2170c02) (w 0x7022acc36d073a 0x2c6c1b584071322 0xe8c3cc83f507e2 0x324012802709b2)))))) (q (q (q (q (q (w 0x8419e8091042e 0x65c0cd8be48193 0xe8c1d383f50332 0x8406480c50122) (w 0x20b423383f2832f 0x66e66988090e5e 0x239c24c88710d4d 0xd0c0a5813d0336)) (q (w 0xeac20484070682 0xf6c44083f507e2 0x156425b822f072e 0x52e0cb80910042) (w 0x52c1d283430cd9 0x24406480c5032e 0x53455c40c98042 0x65e064814b8042))) (q (q (w 0x1a9c66989cd07b1 0x841ed80ab0686 0xde41fa822f1102 0x2440cb83f106d6) (w 0x150448b419b804e 0xa0c54f819f15e6 0x6340f7896d03e2 0xdac3cb84971562)) (q (w 0xdac1bc819b0383 0x9c59383f507e2 0xf240cb80c90122 0xfd41d940c98192) (w 0xd0c0a686890322 0x5360488a750042 0x130c1fa84970755 0xf243ac80910bfe)))) (q (q (q (w 0x9e0a68027076a 0xcf45d983d31081 0x8406480c50686 0x1a9a013c14d004e) (w 0xcf41a1816507a6 0x5441e483a7027a 0x5361a186a6827b 0x323c3ed419787a6)) (q (w 0x65c19e834319a6 0x4f41bc83c70382 0xfc4593836b0812 0x9c001809107ea) (w 0x52a010c0c90042 0x860138021074a 0x332013c33b1081 0x2cc0f640c98006))) (q (q (w 0x52e2b28560827b 0x5560aa80bf1949 0x24520cdc3db112d 0x7060088cd30a66) (w 0x7b63f280bf1325 0x1d1210bc33b19a5 0xcfc66943f38682 0x12de1a1874487eb)) (q (w 0x1abc3328645017e 0xd841b182750aa6 0x156617389f089b3 0xebe1608bcb075e) (w 0x57c50682e706a1 0xda2173c7d113e2 0xe2c3f9815f18de 0x2ff44b08bc1081a))))) (q (q (q (q (w 0xae416187f1099e 0x19042fe862905ce 0x1d1405f86450cce 0x85c3e884d90f12) (w 0x1f941fa8cd30f7a 0xb04113835486d3 0x136622f8acc87eb 0xf5c11c82ff0a79)) (q (w 0x3e22cec2c306aa 0x131417f8a950072 0x144c2a3853d1942 0xd841b1895c8073) (w 0xb0c4b087f08bff 0x17f431482e70572 0x2fc32286670c82 0x2682173c7d10fca))) (q (q (w 0x29e2336c4970a7e 0x9d40fd87e70c3e 0xd841b182e70cda 0x32c10f83690fd6) (w 0xd7c22642e78676 0x8ac177436386c2 0x19c1e986e6889b 0xfcc173c2e70f1e)) (q (w 0x1f9c234872687e7 0x24c47889a30286 0x1fcc1b782830112 0x82c106853f02ea) (w 0x18340ed81a102d2 0xd7c477885d0396 0xd0c1f987bd092e 0xb9c3a283690fd6)))) (q (q (q (w 0x6dc1e387968417 0x125c0ba8857167a 0xd7e28b85150a26 0xd7c0cf854115e5) (w 0x82c28a89a1143e 0x125c17387450686 0x82e1f983690fd6 0x1fc11288870fe5)) (q (w 0x33fc3c787d115b2 0xd0c58b82b905ae 0x1fc4267896113de 0x109405987070856) (w 0xd841ae841b0c8a 0x18a432082e70e8a 0x17fc35786650d62 0x1ef203fc7e50416))) (q (q (w 0xb9c3a2807f0682 0x17342e88a7880ff 0xd8c3f3820b8746 0x23cc3a2833f0f7a) (w 0x1d1405f89930cc2 0xb9e3f2807f0686 0x34021aec363096d 0x2a3c1b0c50501e6)) (q (w 0xd743f383638746 0x1abc2f18a35079e 0x1ef413a85ff0d62 0x1fc173849b067e) (w 0xb9c299878e85cf 0x1faa173c07f0fd2 0x1fc3f482e70a5e 0xb9e0d98b1a80ff))))))) (q (q (q (q (q (q (w 0xe8c52f83bf09f5 0xf1e24b852286d3 0x1fc3f6852d0f1d 0xfcc0f684b687e7) (w 0x1fb429587e888d3 0x199423444b780fe 0x2ea41f7897488d3 0xd7447a81ec8a2b)) (q (w 0xd764ba81ed8fce 0xd741f983ef03d9 0x18dc5d483430e8a 0x17fc24b8715142e) (w 0x1fac35784b707e6 0x32c03f87ed0a52 0x1fe3d3846907e6 0x2a0a065c3e9146d))) (q (q (w 0xfb451b41ed99d2 0xe161c2836e86bb 0x1f8a1f9c3750c11 0x21943ee87db12f6) (w 0x522234c2eb125e 0x26f40a444b794a6 0x211a304c1030bff 0x125c0ba461f82da)) (q (w 0x20bc1a6882682eb 0x18de10f8cd30a66 0x1f22322c9330abd 0x1f743d988331802) (w 0x87c4204689906a 0x18845e3822e8d27 0x8b411383550c72 0xd1e1a38bcf0f66)))) (q (q (q (w 0x54e0a9857d1375 0x1fe210ec3330439 0x10b424746bd980a 0x1c1e2388c728dcf) (w 0x178438fca0d0ff9 0x3394393c77d0c66 0x1d44079833b0fba 0x9d408887310236)) (q (w 0x1ca63d981210f92 0x1d423a2c97909f5 0x14423acc73102ae 0x17fc2fb85f111be) (w 0x117c312871e8a23 0x1ecc3ac860110da 0x46c3a8809501e6 0x21f41eb45f18222))) (q (q (w 0x32ec19d88330fba 0x1c7e3d981110242 0xc342d984eb05d9 0x237c31c871f106a) (w 0x28342fb85f50c5e 0x15843fe85650f66 0x3cc5d488290d4e 0x46c3a880950126)) (q (w 0x44439881210f92 0x23ec506430d8be2 0x1ecc3fe8275017e 0x1d4407987290022) (w 0xc3409087c90236 0x46e08d81110eb2 0xd4c1a881c30aad 0x1d420e1c6410bc6))))) (q (q (q (q (w 0x25d40a6430d82b6 0x25d419d86a6829b 0x17f432083af0fba 0x1d421d7c6830c52) (w 0x307c24583af029a 0x46c22c845f0e26 0x1ecc3fe87c907de 0x5bc43e8242875f)) (q (w 0x46c0a6417382e6 0x117c312414d87de 0xb7458c87dc8487 0x90c22c45578572) (w 0x155a121c3ef0236 0x20d401980f10c82 0x11e404f81770d06 0x2834516848d189e))) (q (q (w 0x2c2c3e4845f0486 0x26bc22c87fd0ea2 0x3302121c3ef0236 0x135465987dd060e) (w 0x313c23c8d09106a 0x28b432085fd11be 0x123456686830cf6 0x1f2422f88170ef6)) (q (w 0x25d4300807f0ea2 0x1d4405f82430de2 0x11644d783af029a 0x1ecc3fe83ef0236) (w 0xebe19e87dc8487 0x23822abc33d17cd 0x57c37887dd0066 0x1c4c585809f02ba)))) (q (q (q (w 0x1d443ac830d08f2 0x26bc1218151029a 0x5361f7811b08b2 0x3c404788890ac1) (w 0xcc04f817b04ce 0x5ec07180ac8487 0x17c65f6856081c7 0xd6c512825b13fd)) (q (w 0xe4c04785f1064e 0x27c019824301c6 0x12c400f40e382f6 0x214409e84210b36) (w 0x15c431488cf11be 0x19e433d867d0ade 0xb1c40688b90d06 0x117c40b877b061a))) (q (q (w 0x7e03f8751017e 0x108403287a114ed 0x17f4467890f141a 0x1234341867912ea) (w 0x1c4c07186f102ba 0x11e441a837b003e 0x26bc3bd8c4f08ea 0xfbc08d845908be)) (q (w 0x1d4405f88330f92 0x38e03f8c330ffa 0x272c09ec8611019 0x117c07187310eb2) (w 0x1f241f7811b08b2 0x1ff43a880bf1066 0xc1c627883481c7 0x1f740af843d10fa)))))) (q (q (q (q (q (w 0x116422f875101c6 0x1ff43e483ef0236 0x313c43e40e39066 0x1ecc3ee8689087a) (w 0x20cc40686830c82 0x116422f833d02f7 0x38c3fe83ef0236 0x313c658814d0f66)) (q (w 0x1a9a121c3ef0236 0x90c1a189ff188a 0x38c19e80e30fba 0x1aa2071c7b3029a) (w 0x104419f801110ea 0xa041f784590ac2 0x46c002800901c6 0x1662071c0e30682))) (q (q (w 0x1de20a6c9f110c6 0x1802121c7310eb2 0xc3608d809712ea 0x15be6278b4110f9) (w 0xe4a344c5311051 0x20cc00f871302f2 0x1ff423c89c11866 0x90e1218750803f)) (q (w 0x27043ee815f02f5 0x1f241218479003e 0x2fc22c845f135e 0x7e3fe87b30ea2) (w 0x28b43ee8bcf096d 0x15cc5a0856f1062 0x2fc00f8835189e 0x1a2400883430ea2)))) (q (q (q (w 0x1ecc18e82850532 0x29d4044826f061a 0x25d424e80050012 0x1ff407180970236) (w 0x2262278ab8803f 0xdcc462838d12dd 0xe741b7837b06ea 0x243c328808908b6)) (q (w 0x2dfc2e7849d0c02 0x21d4378806500c6 0xf6c071877b00f2 0xd0c3a880bf07d6) (w 0x1ecc03f87fd0236 0x9d419f87c88113 0x22607180890f66 0x5ee08d8b7f0d4d))) (q (q (w 0xd0c0bd40898112 0x270423c84fe8487 0xc364a08601179e 0x25d424e86310bba) (w 0x38c3e4811b0112 0x188c186431d8156 0x46c0448975093a 0xc3605580e30f92)) (q (w 0xc1c27585e70b6d 0x20a462788350fba 0xc3446f87c912ea 0x38c13a831d05d2) (w 0x313c41a87dd060e 0xc363e4811b0112 0x566057815917ad 0x38c00f829f0509))))) (q (q (q (q (w 0x5661608158803f 0xc3404c809f0e26 0x1d443e480e30fba 0x313c41a801f0486) (w 0x5ec19d811b0112 0xcec39387dc803f 0x7c3988759145a 0x38c13a82430ea2)) (q (w 0xcfc3d9817b0f92 0x46c04489750d4e 0x2f8445b877c803f 0xb641698ae08113) (w 0x21dc0b3848c8133 0x7c398833d0fba 0x5440b940e3992e 0x1f741a18341029e))) (q (q (w 0x1a0c32080c3067a 0x21da071c0c301c6 0x46e0718109003e 0x2ea413a83df0e39) (w 0x7c40588410d4e 0x32c41d741678f92 0x32ec1ef833682e7 0x59c21e88351066)) (q (w 0xcf41a187dd10fa 0x464079801f1016 0x1ecc0848731000a 0x38c08481730ffa) (w 0x58424540e38236 0x28c20b411990ee 0x26341f9856507da 0x20cc2208aa7058e)))) (q (q (q (w 0x20d422f82f50682 0x202c00486810916 0x233c33c81190d72 0x140db83710fbe) (w 0x307c3d987130ffa 0x27fc2ab801f01c6 0x38c1a188410d4e 0x199c16087808147)) (q (w 0x1f241fb87dd04ea 0xd043d98bef067a 0x1ff41ef80e30e26 0x28e00f880b0146) (w 0x9d416089e10255 0x11944548b1881c7 0x1f2449885ba8233 0x1f244988a568237))) (q (q (w 0x59e1ca85f682c3 0x1ecc5e780bf096d 0x9bc0cd41738fba 0x10943e482eb0a06) (w 0x14c2a48a5905fe 0x21dc23288350aea 0x17dc317880b08be 0x283456685f91192)) (q (w 0x2b820bdc7fd017e 0xb7407882d50062 0x66c1e68b0a8337 0x1cc416e8c0b013e) (w 0x55c3ee87130de2 0x5440af815b02ba 0x1d443d9801f02f6 0x23c2f841578146)))))))) (q (q (q (q (q (q (q (w 0xcbc62380f10122 0x5e404f82630062 0xcbc5af419b833e 0x122c340845f106a) (w 0x57450685f50cf2 0x90e3c287310de2 0x311c0758a7f1309 0x15f42bf8481011a)) (q (w 0x340c570827f0556 0x5e404f82430336 0x55c61987850e62 0x1ff43d9801f1016) (w 0x28aa0cdc0a30ea2 0xcac49d835b011a 0x140cd819d1816 0x1e143988179013e))) (q (q (w 0x7c40581571866 0x28c3a887fd0f66 0x90e05f89ea8337 0xa7e2088a950b1d) (w 0x25405685610066 0x51409d808d0126 0x90c0ae86f100b6 0xb6416980991a06)) (q (w 0x1cc404f81790336 0x202c0ab8c330f0a 0x1d443fe87b3003e 0x57c12140338146) (w 0x90a04cc7b30fba 0x264019871302b6 0x1d443fe81571866 0x2019c7b30146)))) (q (q (q (w 0x1fc2eb400180fe 0x55e03f85d8815b 0x192a0cdc07f06cd 0x1fc2e542d580fe) (w 0xc3603f85ce85eb 0xd9218ec07f10cd 0x1fc3d0433780fe 0xd9e03f846a86cb)) (q (w 0x1a620c9c07f0325 0x1fc1ee437b80fe 0x20e03f8082871b 0x4a082c07f0209) (w 0x1fc326401380fe 0x1b603f806c8727 0x11821d7c07f1a11 0x1fc68943dd80fe))) (q (q (w 0x1a0c567856080ff 0xb9400d43f38aca 0x3de0a380f685cb 0xa8a064c0090191) (w 0xe9455c42a38342 0x113e32f88cc8883 0x3462054c0a91482 0x169415c8cad0bf6)) (q (w 0x118611789690806 0x32b468c827508d1 0xa415c82370472 0x2c442088a4b0b4a) (w 0x2423082a708be 0x454209804f01e6 0x2c4451040298246 0x23fa230c3e9054e))))) (q (q (q (q (w 0xa608f84610052 0x2832234c5290f61 0x3464235c0bf0dbe 0xef422a83db11fe) (w 0xdc441f802906de 0xc2e6822f0792 0x47c42480f3074a 0x2be2014c33b022a)) (q (w 0x118458784551332 0x17341e4802914f2 0xc7a014c3a50006 0x2cfa230cb571332) (w 0x118428583bf0bbe 0x20fc014895f11b2 0xa619d811f074a 0x2a2227c4f7089d))) (q (q (w 0xcd40ce82e3006a 0x21d44b285c711fe 0x8bc066883f12f2 0x2a41b6869c8153) (w 0x13dc32f81268153 0x2e54150819f1276 0x5fc20384090b8a 0xf6c05483d314f2)) (q (w 0xdc441f895f11b2 0x48c07983a50792 0x21240018009019a 0xa408a811f0676) (w 0x11c449340a9845e 0x1d0c3ab871b126e 0x75407541279736 0x113c201840919e2)))) (q (q (q (w 0x5fc11783e9024e 0x13dc32f89c8824f 0xa9c588817d03ab 0xf4c53c817f024e) (w 0xe941e48371107e 0xc00480cd01e6 0x8bc014811f1092 0x48c08a80a90826)) (q (w 0x12dc3a741278676 0x30cc294893d0fb6 0xa9e11789c911b6 0xcd65cd895b0ea9) (w 0xcd40b980bf08d1 0x1ee2153c22f054e 0x1ec43d187210a12 0x2fc29483d8866b))) (q (q (w 0x23fc2098173066a 0xa9c22f845507b6 0xa40548413024e 0x8bc1d283c906e2) (w 0xcec424812301e6 0x752014c115023e 0xa84136807501d6 0x23642e28b950812)) (q (w 0x8542d0852712be 0x8dc41e834b0a86 0x12cc47b83bf12f2 0xa425c85010f2e) (w 0xdc441f833b1092 0xe942e6822f0792 0x3340918115009e 0xa60018009023e)))))) (q (q (q (q (q (w 0x1d647f80bf1a31 0xa61d280291571 0x1f6c3e38c011059 0x1d3a054c82f0f62) (w 0x28fa093ccd30c0a 0x110408f811507a6 0x5cc296875882e7 0x47c08a80290022)) (q (w 0x200463e41738882 0x75635885e312ce 0xf6c4af8af10ead 0x124c28381d50aa6) (w 0x9d43a784b90a02 0x3cc01480110a62 0x1cfc0b9883f009e 0x1d0408a871b074a))) (q (q (w 0x7042208123023e 0x756220811f0052 0xa435383d3024d 0x21b2093c441023e) (w 0x2fc23583db09b2 0x5cc1e4837101e6 0xe94093822f03aa 0xf9c5c241d58882)) (q (w 0x1c843d18af10f72 0x49c280850703aa 0x13c08a812302e6 0xe9401480110882) (w 0x442918bb68053 0xa45f58c1c822b 0x48e50480290322 0x29c2093c94d029d)))) (q (q (q (w 0x224458e41738586 0xba402182ea83ab 0x1f740af87508087 0x1c60388352842b) (w 0x16fc31784f105dd 0x28341ef826d8bee 0x9d4414822f017e 0xa9e334801a8543)) (q (w 0xcd649887c904ea 0x6a1d2c03f0309 0x18cc2f083bf941a 0x24c43e4896707b3) (w 0x10260318192880f 0x205c27285330749 0x18bc35582ef025a 0xafc16183bf0bee))) (q (q (w 0x24c413a877b102e 0x101c18383030602 0x16da220c7c909ca 0x122a103c30b040e) (w 0x233c452841f175a 0x189a227c6390c7e 0x56c159845593da 0x56c4f64461815e)) (q (w 0x118c2a589d288d3 0xbd40cd827b0202 0x2742f485eb0c36 0xe0400a807d0802) (w 0xa440ad80d501a6 0x542f78c78802b 0x189c31a859b056a 0x2bc23084690d82))))) (q (q (q (q (w 0x174a00ac43502b6 0xd0c664407d85ea 0xf4c3a8409d819e 0x14b40678c0301a7) (w 0x27419e80d58022 0xf4c3ee419b82b6 0x44296816b0336 0xcf45d9419b813a)) (q (w 0x56c04e80d50336 0x5743a8409d819e 0xb644fd40cf8de2 0x3cc06c40d585a6) (w 0x2b455b82ef006e 0x2ac04082290356 0x250456c893f0406 0x18a42f1891f055e))) (q (q (w 0x29c2cb86c30d72 0x151c1e58a79098a 0x7dc28b8757126e 0x2c1c3aa8a050a7a) (w 0xae416982dd06b2 0x1d2c2998c0302a2 0x334c3a780110e72 0x1bc19c874104ea)) (q (w 0xcf4509833b0382 0x23402f813a806f 0x3240f9867717e2 0x97c5b980a51276) (w 0xce40a8803706b6 0xcec669874f1806 0x12201bc33d1426 0x2941558bf10876)))) (q (q (q (w 0xd6c12f8b7303e6 0xf6c5f140038006 0x1ae448f893f130e 0x151c2628597045e) (w 0x145c3ab8937155a 0x1c1ac87551792 0xa2400182b905ba 0x5445098037000a)) (q (w 0x9d4669874f1806 0x70403783390e82 0x8ba001c33b067a 0x124c48f8523130e) (w 0xbfc2d987170d92 0x1d5c49b850706b6 0x16b44e282d905b6 0x1d0413a800304ca))) (q (q (w 0x5440e0874f0e9a 0x300c669833900de 0xcec0088533067a 0x148c40c86e88007) (w 0x1c5c3648493123e 0x1bbc13a85670b66 0xd7c37b86e319a6 0x141c1ad8bc505fe)) (q (w 0x16b44e282d90be6 0x67c0ce826509a6 0x300c19c806f02a2 0x1bb466986ef067a) (w 0x1e19d80110a66 0xde195832713f5 0xf2c1c78b110091 0xd6c12f89fb014a))))))) (q (q (q (q (q (q (w 0x12601b8c0302a2 0x2ce42a789390b2d 0x17e249849704ea 0x8bc0a084e911e1) (w 0x7ac10686eb11ae 0x131402f8a8b0a46 0x14f428b854714f2 0xb741ac80d5178a)) (q (w 0x1c01b80490572 0x57437786ed0dc6 0x14b429980cf0006 0xce40088cd31806) (w 0x1bc0a8833b067a 0xc19e8a3e8007 0x1e26387dc8007 0x1c0b684c70de1))) (q (q (w 0x244a01bc0031226 0x21400740498686 0x2bec1ef8a2680bf 0x2312040c493092e) (w 0x9d41ef8541151a 0xdc40408a9109f6 0x2ac0108659010b 0xe9c646814f0792)) (q (w 0x54400480290216 0x1bb466986ef02ca 0xd04371806f0a66 0x244c01b80490022) (w 0xb8c30640a58006 0x8c267854101ce 0x22ca064c4c30976 0x125c067cafb1512)))) (q (q (q (w 0x196407980c90926 0x53c0538397191a 0x31453c83c9129e 0x1b8c052805f06ee) (w 0x1bbc376834100de 0x1240088cd30a66 0x244c04e84db02a2 0x12601b800302ca)) (q (w 0x3cc3ea8397019d 0x53c64183c90cb2 0x64202fc7bb02a2 0x125c249805f05fa) (w 0x5444cf834300de 0x244c1a081651226 0x244c17e816480bf 0x17c1bb813702a2))) (q (q (w 0x17e0b2891302a2 0xddc09382fd0ecd 0x29c06440a582a2 0x15541a1834114f2) (w 0x244c0a8805f014a 0x13e43ec405f82ca 0xf2404287ba814b 0xa41d387d50682)) (q (w 0x1d9c32c80ab0042 0x17c06280c300de 0x1240b680a50f1a 0xc26d8913006e) (w 0x125c5484037813a 0x20423e8a5a8093 0x29c32c8371115a 0x21d4055880b0792))))) (q (q (q (q (w 0x1bc0b88029074e 0x2b6202fc3410f92 0x268445982b91252 0x1964405839701ce) (w 0x3cc05381a513e6 0x21d4015894f0792 0xddc062802f165a 0x1f24051805f0d0e)) (q (w 0xd041a180110a5a 0x17e0a8806f079a 0x1c02f84c71961 0xf4c01b809d09b6) (w 0x121c6824007806e 0x124c57d8b7d0d5e 0x2ac32c83df0986 0xac13a8c8b072e))) (q (q (w 0x6d4037894f0792 0x27426d8377005e 0x4419f874116f2 0x1c01b82150a5a) (w 0x28d466284c88057 0x20457d86af0cca 0x1bc0798b6b0926 0xdc464580550cb2)) (q (w 0x7bc02c8029074e 0x1d0401586771296 0x444248b79067e 0x1c1e982150a5a) (w 0x204282402b806e 0x322c02a8b0d0f76 0x16401483a7017e 0xddc629865903de)))) (q (q (q (w 0x1c424803706e2 0x7fc32c405582be 0x130c3dd849304ea 0x322c0da833f1636) (w 0x1544a5894f18a6 0x1394015815f00de 0xf4c10a852d0022 0x1d02015c007006e)) (q (w 0x1f8a02ac7bb02be 0x16f202cc75702be 0x2e8c5348a4f0b0e 0xcc4379405f8362) (w 0x3142042c84904ae 0x310c053805f0a56 0x170202fc8491656 0x9d44b6857b09ea))) (q (q (w 0x1fdc32c409d84de 0x14ac6288a1b1702 0x2dfc3198c8b0cca 0x1dc1b8813305d2) (w 0xbfc018896d0792 0x17143b584f50372 0x310c0a88a150b82 0x2740ed88491656)) (q (w 0x1bc19f834300aa 0xae40f0865880ef 0xc407480f10156 0xd2c2c38c8b0ed6) (w 0x5442b2857b081a 0x2764248c43014e 0x38404b82850ab9 0x28542e0807709ea)))))) (q (q (q (q (q (w 0xcfc02a806f013a 0x1de1a188491656 0x21403b805f046d 0x212443a8a95014e) (w 0xf4c1a182151886 0x2c2c078405f87a2 0x2e84107407785be 0x2762328662810b)) (q (w 0x29617688b519bd 0x1eca061c2050385 0x171c47540c997a2 0x2bc4f340cf88be) (w 0xf5a06ac275058e 0xf7206cc967111e 0x2a5454d40e98326 0x40c3dd41278662))) (q (q (w 0x94448941378faa 0x29c1b7413b84a6 0x5c65de87408283 0x7020cdc49715e5) (w 0x2a2449f41b98676 0x5b437641e18892 0x6fc168416d8fb2 0x31442958214837f)) (q (w 0x7be12b801083d7 0x20a20f9c519137d 0x3222101c24107a6 0x65e3ed8c8f032e) (w 0xcac193896b15fd 0xca2102c151032e 0x11642b08809162a 0xe2c1b78403041b)))) (q (q (q (w 0xbfc3d88659153e 0xcbc41783190f8e 0x2441064241832e 0x20b45f68241011e) (w 0x17407880e700ee 0x81409c81350266 0x20bc57f82d90062 0xcbc193832b0f8e)) (q (w 0x19640a882ff0632 0x1a9a018c1970f62 0x1761ad825b04d2 0x54402d8aff05a6) (w 0x16e0cb803104c6 0x65c018815100b9 0x2fc4a0856080ef 0x44c3a787c70c5a))) (q (q (w 0x39e15c87b10216 0x15940738ccd0d41 0x19f431488510b32 0x117c22884890d06) (w 0x16c0a88c4d028a 0xb74416842b0572 0xb4c57f825d0cb2 0x65c018826300ee)) (q (w 0xb4c57f825d1546 0xc4131815100ee 0x99c14f4077832e 0xb4c4db8b110ac2) (w 0x117c3d882b905ba 0x17462680f308a2 0x2343a78809017e 0x1f1c08481110126))))) (q (q (q (q (w 0x27c0878087189a 0x544018805b00ee 0xc60cb87b10cb2 0xc4388815b18f5) (w 0x57463d4031832e 0xc60cb80310dde 0x65c018833d0c15 0x16e19d8c668063)) (q (w 0x6fa02ec10313d5 0x81c15b880d0612 0x237c2ee867912ce 0x17dc2fc85f50c5e) (w 0x9d405f8a0d0cd2 0x11b41c9848e80ef 0x2fc31084de810f 0x122c1f988b8811b))) (q (q (w 0x42605989c881cf 0x1a9c1e9833d1785 0xf5a085c33b0022 0x159432085c505fe) (w 0x43e247885b0d06 0x44e01884551281 0x42c3ed8031021d 0x4d62b3885a8267)) (q (w 0xc422f8133105e 0x4e626a88d88267 0x51643c8bbf13f1 0x7ea0cbc6bf0021) (w 0x203a0dfc46b095a 0x17bc00942058256 0x1a0c07f86410bfa 0x1a02103c6e713d6)))) (q (q (q (w 0x16e442a420d95de 0x23342fc837110a2 0x90605881031096 0x110c3a081290029) (w 0x563d187610f86 0x1eac3d1805d0e7d 0x12a42cd4129858e 0x17e435187af10a2)) (q (w 0x1cfc42581030482 0x90609487ab0f46 0x42425484b1085d 0x5402e8b790e9a) (w 0x5611782410252 0x132204cc0990a39 0xf7c2b3833714d6 0x19e448f88cf08ca))) (q (q (w 0x5cc20f41098d02 0x4a642885dd1192 0x2763e0809d0f9d 0x5ce1ef8465190d) (w 0xb044d881010025 0x1f0c32085fd0bde 0x199c3d187bb0ec2 0x906058812b1356)) (q (w 0x17b42f086390025 0x279c313862101fe 0x1f0416082751282 0x1dbc40287d50f56) (w 0x1cfa009c0b10482 0xd245c542419402 0x208a129c94104a3 0x2341b242578cfa))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c58e80710c72 0x27212dc30704ea 0x117c5b7425d986a 0x1eac3ae83370212) (w 0x81212fc42b09ca 0xc6c102c8c90252 0xf7452842639192 0x2fc1ef81031036)) (q (w 0x236c5c4842b0852 0x97c3db426585ca 0x30042ce881084bf 0x98c40787d50c7a) (w 0x98e17280bf1356 0x2c72133c45f14a1 0x190431485e304a6 0x9a605f8cda84a7))) (q (q (w 0x1d9213dc01f0d0d 0x159c0848ac5060e 0x2fc0b942858856 0x236c21581c50eaa) (w 0x10ac61e8c328513 0x2e6c29a87508523 0x17da14fc7430eaa 0x2fc4d542ab9a1a)) (q (w 0x2fc29787b0855f 0x1f1a168cb651946 0x20243d887db10f6 0x1ee443c87ce85a7) (w 0x2cd452842d99022 0x10ac02e42e381ee 0xbf605f873505cb 0x1cac40782c302a9)))) (q (q (q (w 0x110c3e643198f56 0x33ec398431b8f46 0xcae2338acc864f 0x39e073869b0cf1) (w 0x119409ec13d10f1 0xd0e5b68c00867f 0xd2641a8529105d 0xd2e2be833116e9)) (q (w 0x230a1acc89d1019 0xd6e1a98351049a 0x1ea1a1c42b0685 0x67c135435f85ea) (w 0x14f45ba858d0b12 0x2e5a135c513173e 0xcc419983530cba 0x2e821c0c26b05fe))) (q (q (w 0x259a1c7cb2912ca 0x1f843db883b060e 0x100618380d887e7 0x6a206c80313d5) (w 0x2114206442f817e 0x10361618103085e 0x3ac01780910199 0x1cec358402f81e2)) (q (w 0x16b42a682390123 0x171c1c7856505fe 0xcdc22f8c1712b2 0x129c3b087bb186a) (w 0xf7c249851309ca 0xf3424140cd8036 0x2dd42e386d90822 0x299c17f830504d6))))) (q (q (q (q (w 0x144c113822b00ce 0x1812115c1030022 0x30d4102438f87a6 0x1e8c2ce80bf0c7a) (w 0x81600d87bb0f9a 0x242422f8b2b0e41 0x236c12f83371216 0x68c0fd818704ea)) (q (w 0x87c67186070caa 0xf7c2728537094e 0x1f842158262830f 0x8140c3822b0f4a) (w 0x30d408e41878036 0x6c1ef801b017e 0x9b2102c7bb0f46 0x20b443d8275017e))) (q (q (w 0xf7c08187e10f6e 0x186418182f68457 0x1ee17a80ad00f6 0x1b8434180630c82) (w 0x2dc05e83d31046 0xabc4d587ad0eba 0x10ac157425f8856 0x8ac12f87a504c7)) (q (w 0x61e0c382050036 0x19c102c3d30dc9 0x6c05f825c8457 0x6a12ec1870f46) (w 0xfcc31985e110f2 0x1f8a136c1030f6e 0x6c12f87a5028a 0x61c12e826d028b)))) (q (q (q (w 0x9766078cb6830f 0x1f341438c35021d 0x1e8c14b84430f46 0x9b60a387bb0f9a) (w 0x2aca12ec3cf04b9 0x2f940c7827f84fe 0x338c5ae8715142e 0xc1417e42f7892e)) (q (w 0x26d431784f105da 0x40c43c80bf0bee 0x1a0c12281c28823 0x10ac3c2443589e2) (w 0x10ee41687b10e5e 0xbf6208846705f9 0x21ac406843513a1 0x1b843908467060a))) (q (q (w 0xbf43d687b711b6 0xbf600d843b0036 0x158433288db0fdd 0x2462a8633017e) (w 0x13c02582ed0c12 0xdc411b81db03ea 0xbfc24a81b111fa 0x2ca427785c117ca)) (q (w 0x15ec17e8287024e 0x9b408183cf14f2 0xd1417b801b07a6 0x208a025c187028e) (w 0x1f8443c85f50cf2 0x9b400d804b0f4a 0x13e61a86808097 0x27c455581c70ba9)))))) (q (q (q (q (q (w 0x18a4428831106aa 0x10f407e85710c82 0x90c45c86830cfa 0x6c61a804f08ca) (w 0xa5c3e687610f86 0x61c3dd87cf0f46 0x10343dc404f8096 0x2c845f241279076)) (q (w 0x63c53c83ed02a6 0x125c5ae8715142e 0x71412187b882a7 0x1a041ca867a831f) (w 0x71e08188db08ca 0x1e943f1833f0fc1 0x71e0e387b084db 0xc1c0e380bf07c9))) (q (q (w 0x27aa0e3c103031e 0x1f8417bc0bf0856 0x40c0a981c70f4a 0x12c0c3801b009e) (w 0x9b4187812682a7 0x54c008801b009e 0xf4c375404b8096 0x203a0a9c067009f)) (q (w 0x27c431388a51046 0x1f5440782c30036 0x12c3e087ab04ea 0xdc45c489c8830f) (w 0xa1c603877111fa 0xd1400d87f50632 0x1f543e0814702d2 0x61e0c3804b0f56)))) (q (q (q (w 0x20440e3c3430035 0x1f5440787ab030e 0x1b52025c04b0f82 0x3a2025c04b028e) (w 0x10ac00d40e980c6 0x1ecc5e78334830f 0xa5c29a426d8096 0x212a17ecc350f9a)) (q (w 0x4b435885fd0812 0xa9a18cc2750ba6 0xc0c1808319057e 0x40c253824d00e2) (w 0xfec13242a784ea 0x6c1ef82af03f6 0x14a425387b704ea 0x99613682fd0a5a))) (q (q (w 0x118c45888e91165 0x19e40328063016e 0x236c41189ab066e 0xb0c461875d0036) (w 0xc6617e8103094e 0x1b8419ac4e10035 0x6c2158c3a867f 0x9341aa863f114a)) (q (w 0x31b218cc319067e 0x2ac43a8721014e 0x236c1ef89ab1216 0xb0c166867f0036) (w 0x133400d433f8572 0xbf41328319067e 0x1eaa132c26d0a52 0x9b6407880b066a))))) (q (q (q (q (w 0x9960af804b04ca 0x1e9418cc2630035 0x1f6a19fc7bb0faa 0x119402c852900be) (w 0x13a429680111226 0x1f7419f865900de 0x9943ea87bb0fc2 0x1f22132c04b028e)) (q (w 0x17217ec04b05fa 0x12c3d9842f1866 0x176c1c9433f85fa 0xd6c231848f0606) (w 0xfee3c1881b091a 0x27c0bb8c4901e1 0xc1c18281270c1e 0x3c616682b91752))) (q (q (w 0x27c0bb802f0ac5 0xcac175860f04de 0xfec1e689a101e2 0xafc15d82cd0036) (w 0x18bc08181470572 0x17d433c86390bee 0x285c38a869f1096 0x1edc217852d0022)) (q (w 0x99424b833f05fa 0x1bd41e6836e824f 0x9bc126838912da 0x231c4f38355034a) (w 0x212c2fa8639024e 0x99424b87b7085e 0x49e19f82fd0206 0x190417a8b3b06b5)))) (q (q (q (w 0x1b84247868300c6 0x19aa17ac75d0f5a 0xcae12388231106 0xcac4358a990e41) (w 0x2ac05e82f501e2 0x6c46d867f00ba 0xb2c3d6875f00f2 0xae416182cd0592)) (q (w 0x49c19f82fd0206 0x99424b8715142e 0x3c646d853480bb 0x9bc59288510c89) (w 0x21e433481a50bf2 0x125c078842f118e 0xfe217ac01b0206 0xcfc09382f500ba))) (q (q (w 0x346202ec26505fa 0x138407841278586 0xcfc683801b024e 0x12c136805d0096) (w 0x10bc172801a80bb 0x1e943f087bb0faa 0x1f6a02ec05d01e3 0x5040eb41278a52)) (q (w 0x268424b8b250712 0x75e0af805c8283 0x125c599827f17c9 0x23bc02283c484db) (w 0x6c4136823507a2 0x4404f83cd0282 0x310c489852d0056 0x51c4248151092e))))))) (q (q (q (q (q (q (w 0x75c02587dd04ca 0x75c3ee812700ba 0x64c1d740458096 0xaec31985d30bc2) (w 0x12e124824504a2 0x1760ab83670919 0x208a093c15706cd 0x2dfa0a0c63f114a)) (q (w 0x320c13d415781e6 0xf9c66783f28363 0x22439a827701e6 0x1edc13a801b017e) (w 0x1141d183cf0f9a 0x28442fc8a8083af 0x1e8c00d80bf0252 0x19a211ac3a3186a))) (q (q (w 0x9dc13a82c301e6 0x99618384130f72 0x10ac563843d0f71 0x117c46c826504db) (w 0xf3c00d86c50246 0x75c02282350746 0x1cd45c7847883af 0x48c00d80bf0112)) (q (w 0x1f343db82750d8a 0x2fc09442358746 0xeb467b87b88253 0x203433e81290f66) (w 0x99622f801b0856 0xe8c13286c50245 0x75e02281d7046a 0x148c50b85150319)))) (q (q (q (w 0xa40eb84970f2e 0x28420c6c0450746 0x6c21580bf03b2 0xe8c0c687e10f4a) (w 0x2ea4024418d808a 0x75e24b89a307d2 0x1b140ecc4790245 0x212448983a307a2)) (q (w 0x6360c68045028e 0x49a11ac80d0f99 0x29e2093c8150eee 0x9960888c4f07d6) (w 0x12741328a170d3d 0x196c134427f8052 0x3fc310808d015a 0x9d41a980710c72))) (q (q (w 0xbf6341848c85eb 0x914195c3d30de9 0x19e404382fc867f 0x185c1d785f50bfa) (w 0x14dc19f85db0ba6 0x20ec05f87831036 0xcfe3db82bb057e 0xcfc03880fb05e9)) (q (w 0xc1c3db8783057e 0x9fc41d8bd71076 0x6c05f80890e6a 0x1edc2988cd304ea) (w 0x63425387cd105a 0xbfc4b1427f808a 0x1b0c1eb82350b32 0x4a4523863d0cfa))))) (q (q (q (q (w 0x58c0fa801b017e 0x1f3a0b1cc350052 0x334c0b18135826a 0x1f1c61a87a3052e) (w 0x58e13f8045031a 0x1c841328a170ebd 0x8d6014849d060a 0x654056801717c1)) (q (w 0x18e40ef81e30bea 0x5e07a835314ce 0x2f401f835f00d9 0x17f42f18be105da) (w 0x3d441186830c82 0x1d7c03c82650e42 0xb0c3ae87ad0052 0x14c46698235142e))) (q (q (w 0x58c00d82c30f62 0x1140c6849d04fe 0x10ac05f8112815b 0x5041a841138f62) (w 0x95a11ac01b046a 0x10ac11a81298252 0x2b40898cd30036 0x9fc02281630036)) (q (w 0xdf410840ad831a 0x208c4e4868f0cfa 0x84621585670a6e 0xf3c01a82591831) (w 0x2ac07680eb02ee 0x129c3af809f0422 0xc1c136867f0052 0x10ac3dc87070e42)))) (q (q (q (w 0xb0c3d88cd3142e 0x58c00d82b9059a 0x63424e827f008a 0x4a43dc4035815a) (w 0xd4076c42b109a 0x9fc0b1801b015a 0x20b42948832806b 0x44c294827a815b)) (q (w 0x6c50b80ad0586 0xd468c8cad0d4e 0x114014818d093a 0x3d44f5403582be) (w 0xe32094c0bf0856 0x122c03b8679011a 0x21cc1d7407784ea 0x117c09f81770dca))) (q (q (w 0xbfc18585d300ee 0xb1408880bf0856 0x1c9404f82c7057a 0x1de3b287d70252) (w 0x9d44d9867b1045 0x1dc384408d8ace 0x2340a687a50fc2 0x1c9413287e30ace)) (q (w 0x1d9c00d842b0252 0x1e9413a8cd3142e 0x1eec0228029093a 0xd40c687db0fc2) (w 0x115a03bc1470daa 0x1dc68a408d87d6 0xd60c680350fb6 0x5c30b806506f5)))))) (q (q (q (q (q (w 0x9c415f81df03c6 0x5542ff853104e6 0x2fc07a83050112 0x1a7c1bb88fc802f) (w 0x301c1a28973172e 0x1de014813108f6 0x11640ed80f30bfd 0x29e42a283e9046e)) (q (w 0x1a7c0da83770982 0x334c1e7847912e6 0x1cd403b883b060e 0x14dc00d80bf002e) (w 0x1f343c1881b028e 0xa43db818d105a 0x51c5c080ad008a 0x38203bc035031a))) (q (q (w 0x2bac415857b0126 0xf3c46c83cb14f2 0x13ac0614093808a 0x20341ac899d0d06) (w 0xa74141409f860e 0x1a3c3c98565082e 0x13041b784c507d2 0xddc0da83cf076a)) (q (w 0x11c439089730ebe 0x6c669809f08be 0x1ec446d87b90cfe 0x27e01487a30f5a) (w 0x2fc21580e71019 0x11640798242815b 0x39e1f48a788187 0x90c079812988b2)))) (q (q (q (w 0x6c056845f0856 0x634049809f0586 0x24e022803500ee 0x27e049818d1a31) (w 0x32b41a1810f0691 0x27c16180ad08be 0x1dc0c6801b0856 0x1de0af8093006a)) (q (w 0x17f45f086130e49 0x30c22f880d0d06 0x6c21580bf01ce 0x1eec01a85290fba) (w 0x1e940c687db0fc2 0x85201ac04500ee 0xd4489852907a6 0x6340a380770fb6))) (q (q (w 0x32b407a8326806b 0x112a022c413096e 0x1de3e080f7182e 0x1dc049c2310071) (w 0x1e8c2ce86391162 0xe5c63189510f9a 0xd424d88990746 0x30e23382f2813f)) (q (w 0x1edc3d5825f0035 0x39e24d88990746 0x167440780c30e69 0x3dc17788650c72) (w 0x40c611801a8263 0x22641cb895103b6 0x24c407414d8936 0x39c13a8131029a))))) (q (q (q (q (w 0x76c1cb83a3013e 0x126c63189511132 0xd46134093806a 0xd454b409f8126) (w 0x24c01a81d281cf 0x4cc21980e88263 0x279c1e989dd0dde 0x1ddc40a82750586)) (q (w 0x6a41d240e98206 0x1884432888505de 0x50e05381428267 0xeac1b7804d00a2) (w 0x1361e783cb152a 0x186426583830c79 0xf742e98433005a 0x277437480630326))) (q (q (w 0x1341e483d306e2 0x14bc38788130ee6 0x279c06a826301d2 0xc0417f82750586) (w 0x3641828c290606 0x174a016cc2b0206 0x10431c81930c32 0x207c1e986ef0266)) (q (w 0xc0413a88150eee 0x10608180d90606 0x174c03686390c31 0x1dcc177819310ca) (w 0x14bc27883991026 0x2ec05a802d0082 0x3644f383010606 0xb0c6158bb70206)))) (q (q (q (w 0x9d4049803501ce 0x6a016c09f0262 0x1060e982c30226 0x18bc355809b05dd) (w 0x165c21984a0809b 0x18ec35d83550b32 0x11ec2e28565009a 0xbfc1808303120a)) (q (w 0x1dcc161827501b2 0x10ac348404d8a5e 0x6c23d83db017e 0x1340798911189e) (w 0x74c16180410a5e 0x39c29b8035028e 0xb6049809f005a 0x1060168035185d))) (q (q (w 0x40c1c688050ba5 0x36c18c80de809b 0xb401a8041187e 0x146126861e8083) (w 0xdc400d8c330fdd 0xe8c5c7894f12be 0x199c2f1836280db 0x9d419a806d171e)) (q (w 0x126c61f8c2f01be 0x180401680350082 0x174a016c035005a 0x16d46204041871a) (w 0x219445888df0eea 0x24e18386390c76 0x18ac0818bf307e5 0x16da04dc7cd101e)))))))) (q (q (q (q (q (w 0x219446f82ed169e 0xefa04fc6390c76 0x16dc22f845b01e6 0x18cc43285e10d92) (w 0x2c6458e87b704a2 0x141428381db013e 0xc1c04d83a309f6 0x20943e6883b0a66)) (q (w 0x139401a849b1036 0x214451e85968137 0x16c4283848d0cfa 0x119411c86d108ca) (w 0x159c2328297108e 0x16bc618841e813f 0x6c61a80bf01ca 0x27c3e082970f46))) (q (q (w 0xb404d87cf0ace 0x26c0a28810813f 0x61205ac09f005a 0xfc0fc88590596) (w 0x19cc04989270f5a 0x40c232877f0802 0x11ca06ac3070ace 0x300407c86390956)) (q (w 0x159c40387ab0586 0xc3c06a40d9860e 0xd405a80d901ab 0x27c016809b09ca) (w 0xb0c076801a816b 0x3961e7827681b3 0x178c17680f3090a 0x2e9418385b30da6)))) (q (q (q (w 0x141c0ed80d90f72 0x2b041d184fb0a0a 0x126c04d809f016a 0x36a04dc02d006a) (w 0x27e01a8c3f01aa 0x327c04f849b06d1 0x139404d8035185e 0xb4612809b805a)) (q (w 0x26c54b402d806a 0x26cc093409f806a 0x3fc07d837f0176 0x21345eb89270c76) (w 0xb0c600840101f2 0x27c2b381d304ea 0x26c613802d060e 0x18c0c2402d806a))) (q (q (w 0x27e28389248137 0xe8c3ea814d0f49 0xd424d8c591132 0x2d601687e30f76) (w 0x3560798b7f026d 0xd401680b518ad 0xd406a8c58816b 0xfc53940d9805a)) (q (w 0xbbc4e785b10176 0x178c51a86c90292 0x1ac4357891f0bfa 0xb140c2403f88ca) (w 0x2b6417789cf008e 0x19e431485e31162 0x24d418583090d06 0x12bc246846504ea))))) (q (q (q (w 0x7841f1803f0a9e 0x1d9423287a504ea 0x14bc2b387bb0fae 0x16c201fc7d90a66) (w 0xbbc22f88650d92 0x141c3d282751592 0xe8c28284fb03b6 0x126c06c803f0faa)) (q (w 0x1f8405a85670f76 0xb601a802d18b2 0xefa01fc1a91109 0x1e8c2ce86390bea) (w 0x1ee031807a808f 0x2d664c828f0565 0x64c041803f0ba5 0x40407e80b50176))) (q (q (w 0xe412c8684807f 0x3da041c7a30696 0x2cbc023808307ce 0x309c61787cd005a) (w 0xd43e285330022 0x20e2328ade808f 0xd4442c8311007d 0x1f04041863f0c4e)) (w 0x1f143d187610f86 0x309c0798b7f0f9a 0x7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,12953190433),(3,1058472918911279137),(5,1139532212364083233),(6,131954348638238),(7,657604719695413264),(8,1425454),(9,4422040718790443498027869976911897),(10,319901650141486706518945949616596683268118),(11,152464280833480436460616143366516151410717),(13,1523798),(14,1139544860841803964),(15,131956093378672),(16,1728663),(19,16108011713),(20,1794187),(21,1058472918911172641),(22,9150449853950691901471),(23,534853874597391432382569152657),(24,15704342561),(25,1080944732324888602),(26,1117019714067316767),(27,1179681),(28,5132046387853694033956232042569760),(29,567608602161276513951392656056229189337105),(30,34760011924705551143452694),(31,337598327063287477832829835934291227566107),(32,2028387053007461865898507810070534),(33,1414163272303001611),(34,343044507442738791097651472728267088453654),(35,626472620363605955680967852063),(36,8671010161618616205426),(37,86062899969516624201809365889015948418143135778086922),(38,4421711386238358975924283461820422),(39,132505781616656),(40,508957339790278673),(41,1139547609687883890),(42,864793393640194081),(43,9150449838560012820544),(44,1135012669817847841),(45,1581159),(46,7139717695721011308950481501503494),(47,9335110952774326689825),(48,127008157278374),(54,846827460579956787004122284144),(55,442401),(56,284745856294081232413839851546),(57,1139547610627752038),(58,1080992564033282071),(59,104580127014836858540998687),(61,435581536260639390488881671469936356237318),(62,247603725516224686323537100806),(63,255045873415242229076319330314),(64,4766938253766190357717882698653718),(66,1058456975187476648),(67,123323420671525002588905504),(68,2398342469450127876118),(70,8117553797861941133459),(72,1670871199909281824),(73,794795288396242611798003900447),(76,594269253126008633380261519386),(77,2150183021712667094620374799998993),(78,5111707018196643132216373019934742),(79,71633467020638500919115808),(80,837756402310529057),(81,131952066846832),(82,284754017687187867269845041178),(84,792357796619918106011787673632),(86,299615947287513796977222746143),(97,3357640723525651480605),(99,981871590386647073),(100,1080966172868739123),(101,1121520566727778418),(102,23112760260770772661324886643764691572728921538592),(103,8707845090874372104222),(104,1121530463406276722),(105,86871150297118),(106,8670834508030820999195),(107,3624255518),(109,131956832157786),(110,539798075204637204262395568150),(111,16108011574),(112,1139544860908740754),(113,2332702436106670095721047907311638),(114,1085487920276807834),(120,74961444461316533528035359),(123,981886983817388059),(130,14942272559708702466054),(131,9187500967539676381337),(132,2535600816706494298560097637646368),(133,15705055338),(135,626464155262989642046372241440),(138,1035952173807517870),(140,4612095881731566403616),(141,4868318102953192130084776423186457),(142,3247018815224801386518),(145,1058466873409618054),(148,1085488471173447794),(149,12618090910408166268950),(150,4125806661722910743014263376384913609589063714),(151,36573216069575573567225887),(154,623977999315073766983045939232),(155,8043645209524696244251),(156,9335174025712856965339),(157,797233352923136033),(158,299609298158612430018610200607),(160,176479737143328),(161,66498779238543056822280332),(165,115460667252850),(169,1085487363003899935),(170,26296534919090934823247901),(171,15772377115),(172,37783174906860529969782809),(176,39881261899389527615064919489227513878),(178,105563586428961),(179,86745039725303814443991066),(180,139104395567159),(182,1035933477075992609),(184,837756402578964513),(185,309519769796358256334014242838),(186,76171477279255116050219122),(189,5050914268418786449174309932097562),(190,4482947376886669760739649415938182),(195,12483240025),(196,131956228046992),(197,91819019944070),(198,9150643533478849101855),(199,76171476779276382641578010),(200,124804368777350),(202,14905419600110310195234),(203,1121523314097201198),(204,95117554827398),(205,8671014676762310541426),(209,194620672491619),(215,252569993078376515249381892130),(216,594282251329396560897841717360),(219,1040455772025503878),(220,106113476214814),(222,139102986346675),(223,10505725098022843752266862011004689251791003705370),(224,95668115750942),(225,71946777714161043026866710741162213408),(226,138555109113945),(227,56219662843069977011347488),(229,9187564045975429071022),(232,11437229051170372370439),(233,15705358390),(234,309504657079788835163043348512),(235,8671010166568230797426),(236,8670956114025980862598),(242,1393949039022681677936019624959045249339228186),(245,1080990367292309537),(246,63145470000320874737934851022581620768),(247,58035080966592741018812449),(248,1058470170803527819),(249,9335174026811630264434),(250,1053944578930204810),(253,2332739577330310856679650824142879),(254,4612082370932684226592),(255,2332739577330310879197648960995359),(256,103371201069098900751310918),(257,8633729306720517627951),(258,132504036573200),(259,136127570041059605016476238961535510323222),(261,72846451637444374567305330),(262,37782289566731082144350240),(263,1058470170803470504),(266,1080969474289303585),(267,1581163),(268,986374640459890742),(269,71636972226331059042861204),(270,76473265746556739791331473),(272,6369444173129812637842476311650351),(277,1085473067607908383),(279,86),(281,1558295504352665629),(286,117269494144196338226946082),(287,96723215802784978410266656),(288,3772919410091599896727660362203158),(289,3247018800379179819034),(295,224307486441571),(297,589389831027239135962893374267281216110614),(298,9187564043225642967215),(301,37361029557394780168056576227783341733437218488351),(302,9335137998015013798062),(304,9335174030106943537182),(307,66796509210442440751923222),(308,93695994163116321102151711),(309,5132063720829809632165550032658547),(316,11289920813158069854226),(318,102816485367922),(320,842271545871089778),(321,102266662445202),(322,3894532165485191338377676878995488),(323,139104395960477),(324,5111781286136519531242363084562464),(328,1117024664418984023),(330,114859759342597481028821024),(331,1116998273186873401),(335,74962256118040385196130334),(336,39881586242154792994153252340772364314),(337,8117400657879807271056),(338,1441253589946597408),(339,11601224276475768768470177866736542921750614166983051638464529),(340,136904768463029),(341,3200501320853966764643850474150350518963355670),(343,284753715345052498620269723679),(359,2028399433919380983149711151349784),(360,1053968767245803543),(361,708172432675330182576534642719),(362,1824012830304206920),(364,708177872841491392723920617503),(365,1121528811319795827),(369,4422025854442142955601773635821590),(370,36573363742609552995246102),(371,8671010155020405497970),(378,86062534449152447851824828839845156601116689093091346),(379,4464503909244010225690),(381,9335174027361318961352),(382,28991782944),(390,1769933346462318598),(397,9150566947543890231354),(398,14942272545964605792262),(399,9335174030109896605854),(400,75262495293066586417733690),(401,284755831075917288663650066470),(402,284752505349182113926925770781),(403,131957100085276),(404,2535600816705977789725482202652727),(405,136355616063504),(406,24898142240),(411,2332739578539273610330769465819168),(417,37783396366871905090068512),(419,74962255757701284964335647),(420,138554573144188),(421,9335137998011993661554),(422,9187564045425672831090),(423,9187564045975429071021),(428,37783396461462342550913056),(430,1121520566324584562),(432,94909347827387610566189106),(434,15089702383366206349318),(435,1837537374155546696),(436,1135039063265132763),(441,1468229558448218118),(448,29232854128485828233783320460177899056432838877216),(450,14228750535),(452,127008761258150),(455,132506856046623),(456,9335174019113974956146),(457,1837523629521952844),(458,126035128862779262621941786),(461,623997044324473749823011897524),(471,963203790936997240536834424849),(473,1017933374499733618),(477,562982392370028573),(480,4462657536922256616090412386558096),(481,1139547608681250930),(483,8671010166566418759794),(490,12618090910408098897945),(491,11806461178467179749408),(492,11622286466206425931802),(494,1747451637243011144),(498,4612095878431219376150),(499,139104396075227),(500,120410819158130),(502,117112149532786),(503,120410684416114),(506,11806208971389616259097),(507,1540278906819895321),(510,126035128894303908177338399),(514,76170960220905473531322400),(515,4868318102952823195200553453092895),(516,14351814606019314769937),(521,1135012671697158205),(526,132504037294113),(535,102258272624663),(536,9335174030107346280562),(539,1139547611097555176),(542,36573400636101000828477472),(544,326710122738502948880034163708071736770591),(550,1414162721943183386),(551,97024377391581003019190294),(553,12987642854854053068816),(554,20871577632),(555,990912328639242394),(564,235851149991961),(565,26297162157928485549760538),(571,1139539913039519859),(572,121510733349021),(584,4464634533977927385120),(587,129208120270962),(588,15705358563),(589,15436898419),(590,15705333875),(591,203424281813093),(593,277331515939561726010775109666),(603,19647258430245742634549270),(607,1040455769877454919),(620,995313111915511830),(621,105563317084184),(622,1085494518957547689),(624,4464621020428722692128),(627,1139547610694869106),(628,299616249518986732075724759071),(635,10604445719),(636,1302631),(645,76473745650166570851860680),(646,579393721486876025016562384936),(648,26217079568659766978847567880934142224057002803217),(654,131951999467550),(656,1062978719843885228),(657,1058470171944370350),(658,9298244509318241452204),(668,1139547609419415733),(669,4612194975766842581024),(671,132506923581645),(676,1139547609688113266),(684,767549120744280908782603853851),(685,9335174000970690699378),(687,134155586650226),(692,139104932995288),(693,129758144454826),(697,9335174029561348718773),(698,139104933027954),(699,136905641074802),(700,75263971181233261386203250),(701,139104664330354),(709,138553096110173),(713,1139543212648267964),(718,792358098593123057195991621664),(719,139104932995265),(724,2398324453952576544793),(735,27506087995559712257204246),(740,7969898751338826875028),(742,15436693638),(744,71032472535632734613201010),(745,14315123789751604543522),(749,15089887040847405711394),(750,3449143),(751,139102919434355),(752,3514655),(753,3547451),(754,37782916774058281973399612),(762,3383583),(766,3547423),(767,18136064199188913963876374),(768,16108044518),(769,14794739135668052885538),(774,8707921672960638042284),(776,1139547611097555148),(778,61356343022191452939870230),(784,3383607),(786,19260997664),(788,3547447),(789,1135043460169924701),(790,102266997989522),(791,3416379),(795,9298280541956302848047),(800,3547457),(801,3187043),(803,1765472633694765102),(804,15827824379233628250182),(807,3219811),(809,11806208971389213605905),(811,1139547611298889960),(812,704545),(815,136349643120727),(817,34760011924706101771370518),(818,3514711),(820,26296202859679909463449626),(822,1085496718316478578),(824,1558296054712647751),(827,711649014735487006),(831,1777718),(832,1585335794418778144),(834,837768498281513018),(835,1080944184179867760),(840,42041297796418856933272514776873041942),(841,16108011567),(843,123616834470152191827386402),(848,1053922586415644778),(849,391851652568793113),(850,1121528813870096557),(851,16108044462),(852,1080950781652107311),(853,3416435),(854,3449203),(858,131957100593242),(859,11585118278274758623261),(862,126454038577241),(866,15503802503),(867,1544765462204956694),(869,284753715345052498620337020950),(870,98968060395688),(871,616566986089566315569319870664),(874,132504037343265),(878,11806208973589243494429),(895,869281599701917720),(899,37783396492985339039973405),(900,136352327991353),(906,129207784300683),(921,9187564043224837718169),(926,128653061865561),(930,129207784603850),(937,9335174025161289031864),(940,1080950782457413665),(941,9298240006262598221958),(945,837749804301860922),(947,864771402066083904),(948,1085496717980688557),(949,98967590625448),(950,1139547609419391129),(952,981883686357368922),(954,94905288935630121780789279),(956,37781108803955435071840278),(960,1950089428668399638),(965,37782289566731082144284704),(968,139103993176234),(970,4612095881731566338080),(973,1044962122311000233),(974,26296534905579585715691551),(975,37782916774043986778521632),(980,1062978719844040904),(997,97318390079534),(1001,1121528813870055576),(1007,1540278906014588953),(1015,1540347076943732806),(1018,119852807479319),(1021,102264782659642),(1040,12618550336945597931607),(1041,193522167373856),(1045,1139531116543623282),(1051,1139547610090717298),(1054,129207314882764),(1060,105563720744993),(1061,10551947470165694996502),(1062,309521584070535900715809177632),(1064,3449209),(1066,1058473471284658290),(1069,544999332492279840),(1071,8486484160886587252763),(1072,2892063),(1074,3383611),(1078,129207382008018),(1079,1139547609218121885),(1080,1121530463808970968),(1082,1736849),(1084,86441553801713007995387935),(1085,86441553801716306798895135),(1087,14564360390),(1089,282280554095039643588122443794),(1090,11437526296992653131814),(1091,11806479192865622130736),(1093,74959267578856266007511130),(1094,139104596893867),(1097,37781330205429911647502367),(1099,1139547609016713330),(1100,1139543212648317130),(1101,1058466322378612893),(1106,3514721),(1109,414366903805804573),(1111,707150362641645626),(1112,3383643),(1114,2842939),(1115,2580767),(1116,4464634533977860276256),(1119,2629943),(1120,1445686270402805782),(1122,26297162157928486757777430),(1123,16926990787607296603275286),(1124,3449175),(1125,86446239720617418101612566),(1126,26599578080260235488083990),(1127,3383639),(1129,2547999),(1130,86871821705350),(1132,139103053766856),(1133,16643727414),(1135,3416445),(1137,277331515939561726011110653986),(1138,864777997994369054),(1141,1135026963468754974),(1142,1139547610090455154),(1144,124259646742642),(1148,1139547610493419634),(1149,86742604520875811462660118),(1151,131957100101662),(1152,8486484121853924925523),(1156,98967590600758),(1157,3357703783266283421725),(1158,1058470171004756141),(1161,105563720646689),(1165,11806208971939372072977),(1167,3383667),(1168,3039553),(1169,616566985867709920896671514656),(1171,37783211921949166198521888),(1176,8855419042361449373723),(1179,9298275992726473170974),(1182,9150639008432972570679),(1183,13651153631026661179442),(1184,11437499272096421175318),(1185,1116976274834137143),(1186,1121515066619011186),(1188,16174973132),(1191,15772377286),(1193,1666466560019808306),(1195,8458391268877788209022059355234330),(1196,1139544862318485724),(1199,1139531116342493384),(1200,1121528813870317752),(1206,124259109585010),(1209,990912325082046578),(1210,129207314825370),(1211,215421213946507966182341214239),(1212,15906537674),(1214,26296534905579585715617823),(1220,127558852329607),(1221,9298280537014675341427),(1226,9335151511563212128460),(1229,12987642854854590390304),(1232,1058472920589369458),(1233,1017933926604423282),(1234,136905573990569),(1235,79168461463583),(1238,157786093322272),(1245,1099007517198532722),(1247,1139547610761887858),(1248,136904701657289),(1254,9187564043225643262066),(1256,27808651554915339658027039),(1257,3394610785512663023642),(1258,35063091961364546388115530),(1260,1139539913509396685),(1261,139103993348301),(1262,3394610777814940999711),(1268,23624097824),(1269,396334361475235862),(1270,28790423584),(1271,1121523315305160857),(1272,11437373169657520209951),(1275,27649605664),(1278,32040297801453765893636102),(1279,131956630470770),(1285,15906537672),(1286,10551929453568162258970),(1287,792352958149339777467081490464),(1288,66196141802109452939427862),(1290,1139544860908757149),(1291,127008761045127),(1292,12952453150),(1293,1121523315976298665),(1295,75264524660127114651353202),(1297,1058466873409683661),(1300,23624130592),(1303,73752592536779443454320793),(1304,981886976972283931),(1305,1121530461929537689),(1306,3514715),(1313,9187523502581048737944),(1315,1072108970797933207916078432278),(1317,9298280537015010918515),(1320,27808651527870649867649046),(1322,1540342129074257942),(1326,5050894460773731803735194545209366),(1328,571996609764109550677863374870),(1329,284752808613717738307371589657),(1334,19647073926779507122053142),(1335,4243161012903637942294),(1340,1974484),(1342,120960977551387),(1343,16644776141),(1346,74962293205216308182843485),(1354,139103053611165),(1355,136355147202680),(1358,1558357077675171922),(1360,65289853522526062886723734),(1362,1139547609688113333),(1365,13872496536164938293303),(1367,76171477279255118197964914),(1369,1139534962686836850),(1373,9150395803062139101241),(1374,129207784661162),(1375,65289853400915678606860438),(1376,1085496717980950733),(1377,931039717331005828323848421453),(1379,37783396492987540009615392),(1382,414348759984717846),(1384,75263491412736369298186390),(1385,1139534963089514610),(1386,990912328773484659),(1387,777500097263769101223275757627),(1388,11437499272096421175334),(1389,47833453682713),(1390,66498779238544706291048588),(1392,1080962878159519856),(1395,1080990917853495440),(1396,986399379404505203),(1398,1121528813870399654),(1401,1044962122310992040),(1402,1139544862318362829),(1403,136901546647641),(1404,76171514199764863649734771),(1405,111829881506892948957519927),(1406,9335137963375833579550),(1407,1053941280395296874),(1408,9298244509318241558704),(1409,1121528814004502732),(1410,9298280541962477576307),(1411,810742502202261534),(1412,864790096045736000),(1413,136903761952921),(1415,9298280541963484373107),(1416,1810649),(1418,1135035763588415581),(1420,11806479192865622130720),(1421,1058472919313989746),(1422,11806479192865622065184),(1423,9187564043226314375342),(1425,76171514199766513923932334),(1426,1058473471284396146),(1429,1139539913106366621),(1431,9335169526511208620205),(1432,1139539913509134509),(1433,1139539913509036205),(1435,1139539913509339336),(1441,616566985867709920896671506464),(1442,8892141388779454971934),(1444,1121528814138777714),(1448,136904768684089),(1450,76473745654662473360932978),(1452,1085496716369961130),(1454,1085496717980590253),(1456,9335174009766783688818),(1457,1121528814205984944),(1458,128658296782878),(1460,921139219441970303187357958226),(1462,21542666272),(1466,1139544862318485692),(1467,131951998918686),(1468,1058472916629209118),(1469,116010960453811),(1471,15772377242),(1474,16106569775),(1476,1117012560395837527),(1479,15772377289),(1481,9298240006267967209642),(1483,1116991675178483832),(1485,1116998271307816990),(1486,8670987640871700512906),(1488,124806650757288),(1489,98967590600871),(1490,1116961434917298230),(1492,1058472916428152946),(1493,1544798451580813362),(1496,1040418382992457758),(1497,105563317993505),(1498,96768433111086),(1499,15705358383),(1500,8043645190834743615543),(1501,9187564043226314031272),(1504,1139547610493157490),(1507,11437373169657520111647),(1508,1139543209829310579),(1509,11806208974138932191257),(1510,123617129618052973334986786),(1514,1139535513248047272),(1515,309519768837001462063827255318),(1516,284753715308032908034016804895),(1519,102266595254418),(1520,1288061931101593622),(1524,193522435842080),(1525,129207382007955),(1527,1080947480969535511),(1531,9335137998015349399721),(1532,9150566947541339070491),(1533,1135043456009175133),(1534,1121530463808970936),(1535,711652309981650974),(1536,96718677800160054364004384),(1537,86871620321313),(1539,1139531664151781490),(1540,9187537021625127215218),(1542,9335173996571838972018),(1544,9298140900131283918875),(1545,708167595791243854139286085654),(1546,623996740063548215489028571168),(1549,128655745876015),(1551,131951596798041),(1553,284753715308100463677694885914),(1554,138554170458236),(1555,128658297012282),(1556,128658296766492),(1557,128658297274458),(1558,1581169),(1559,131956831895610),(1561,136355548889177),(1562,136351924822074),(1563,1117012562409136157),(1564,981871590654828571),(1565,193519952322577),(1567,136355549855864),(1568,12765561280206010277919),(1569,105563720712225),(1575,1139531116342124698),(1576,1035933478015516705),(1579,131956831944768),(1580,128658297061440),(1581,1139539913509404845),(1582,15705358495),(1583,126456319918127),(1584,138553901154351),(1585,626472622171607639805522198643),(1586,9150670557278186627245),(1588,126456722620463),(1589,309521584070553927759105056800),(1592,1135012669683376192),(1594,1302574),(1595,36557907971070132391120708948521549968),(1599,136354877866031),(1600,129207314743450),(1601,8670956105228142829683),(1602,1581102),(1603,27808651527885493341773846),(1605,981890282486972449),(1608,1531950),(1609,27918041120),(1610,75264524651112766155096154),(1613,138553901154417),(1614,16108011679),(1615,138554573111420),(1616,1139543212648112304),(1620,777474102996887604790609461278),(1621,11807033183448947097632),(1622,131957100331066),(1625,1121523864255864985),(1630,15200680102428179562528),(1631,9187564045425672847533),(1633,52174349017582079009859655311515041832),(1635,104581233684353502224728123),(1640,864774697177841687),(1641,1425515),(1643,131956831666206),(1644,1558366973212639306),(1646,126456790499358),(1649,9335137998015349252265),(1654,1974477),(1655,104576326557677776622018591),(1657,131953878057007),(1658,5111736738430579021288643240517664),(1660,129207314342035),(1662,8633940996796946661425),(1663,9187564043223227007144),(1666,1932094823784398922),(1672,8458391237142673787398800298926106),(1675,131957100380224),(1676,16108044342),(1679,132494775410719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5c01f82f70035 0x1f3402387cf0f46 0x256201fc02d006a 0x328453c8a950af6) (w 0xd2c5cb804784b2 0x6c312887a8107 0xf9c40787b7186e 0x4463280830e6a)) (q (w 0x20ec61f8a970a66 0xf4c3764083904a 0x2ee2998067016b 0xec64940d98022) (w 0x1dc2073c30508ce 0x28c41a5803904b2 0x1c82074c10301ee 0x2aea073c6e101ce))) (q (q (w 0x1eac073834b008e 0xf4c272821f0586 0x1d7403d86e0808f 0x2fc05b80bd0c82) (w 0x216c4f58683094a 0xf4c023842b1046 0x2cbc016803f01d2 0xb92023c01b006a)) (q (w 0x6c0238c2b05a2 0xd1401a803f028e 0x138404c4047828e 0x20c0a3801b0522) (w 0x40c01a80df005a 0x20c02380db007e 0x11e01a802d007e 0x11c608818f0035)))) (q (q (q (w 0x1ee079844e808f 0x166414183db0295 0x1b0c4b98c070d22 0x554523845f1852) (w 0x6c168842b015a 0x7d40a381d30586 0xf9c24c8115165e 0xd401f80830052)) (q (w 0x37a04cc02d008e 0x19e4467806d09c2 0x264300801b1046 0x11c01a803f0106) (w 0x15645064047805a 0x18a43dc82c307ae 0x208c34186410bfa 0xd404180470036))) (q (q (w 0x324a023c03f005a 0x11c183806d87fa 0x20e407802d007e 0x20a04cc0bf1599) (w 0x20e02385ab0c56 0x18ea036c46500d9 0x238a056cc0107fa 0x1e2c1ac89d10762)) (q (w 0xb243d5875d08ca 0x10ac18382cb0586 0x8341a187aa81d3 0x1394041842b01d2) (w 0x6c29b803f008e 0x119421e81d28107 0x6c0418a971856 0xfc0238307006a))))) (q (q (q (q (w 0xc1c05680de8107 0x30fc06d803f008e 0x20e01680350106 0x7e42db85db010d) (w 0x19e42808b1d0a0e 0xaec0ed88df0c72 0x17fc2fb85f5057e 0x6c05f8a0d096e)) (q (w 0xe8c5bf80f30f6e 0xc1c40d8783152e 0x1ee03d84b6815b 0x3a60a480f31421) (w 0x7e400080ff05d9 0x2f413c88830c3a 0x2c7466180e9016e 0x1a0c32085fd0bc6))) (q (q (w 0x1eb43ae88db1046 0xc1c16582c30592 0x2832000c3a309ca 0x50458c40b782ae) (w 0x2b410f801b0002 0xb401f80470106 0x601a80d9006a 0x6c21582d100f5)) (q (w 0x40e98c010586 0xc1c01a8147015a 0x6041803f008e 0x18fc45288230035) (w 0xfc0e380de8107 0xd40008c3f008e 0x173201fc0f10003 0x1e92023c3a30ba2)))) (q (q (q (w 0x21b400d83db08d6 0x11c53c88750312 0x2dfc4a780f306e2 0x401681470746) (w 0x462c803f006a 0xb60af8001806a 0x401686d518ad 0xdba000c147006a)) (q (w 0x92c1aa402d8b02 0x2c141b7403f857e 0x18bc14682ea808f 0x12dc1c985f70d2e) (w 0x2d8a056c9eb0292 0xc1c15c8565013e 0x1ee44b0887104aa 0x14a43bb409f8cfe))) (q (q (w 0x136185804c817b 0x3a206cc1b31745 0xcec1e340e990c2 0x3c62bb8a3281db) (w 0x1ee207cc2170f61 0x254390895f0e0e 0x2e3c1bb8219024a 0x3e41d1894f16fe)) (q (w 0xa40a387b711b6 0x3e610b810a812b 0xddc07984d90245 0x3e41d1894f16fe) (w 0x25600d8095017e 0xf6c249836108b9 0x44e1d185510a9e 0x25604a80ed01f1)))))) (q (q (q (q (q (w 0x3a2076c2170f8d 0x3a61d188230856 0x6c3d180bf01da 0x66a04ac0950f9a) (w 0x203a093c4d109ba 0x4c62a788110ace 0x90a099cc2d0f65 0x4429689311866)) (q (w 0x29fc4d041458036 0x232c2c589ac8297 0x2b6c1b88a60829b 0x2fc5fc81030e16) (w 0xcec0a241578486 0xf02099c0950266 0xf2c1e98bc9065e 0x1c843dc817914f2))) (q (q (w 0x274c485845f08ca 0x28c412083df09ee 0x51c3d188db0f56 0xabc0a941458036) (w 0x2fdc5428ba082a7 0xa24643816918c6 0x54c5c4842b07be 0xcec0088cd30216)) (q (w 0x4cc0a280bf028e 0x29ba0a9c01b012a 0x2fc0a987c1186a 0x4cc04a801b028a) (w 0x4cc68f8010828b 0x2ea409f41538676 0x12209fc3570c5a 0x3aa010c021011e)))) (q (q (q (w 0x25b40bc80a7027e 0x55c047c49711e2 0x97405f8095029a 0x14fc1b7896d0042) (w 0x125c099866d079e 0x29e0a28cd30216 0x10ac32f808f1829 0x25b41378021014e)) (q (w 0x97429f83cf06de 0x334c085866d092e 0xcec0a28133028e 0x25b2053c01b02a6) (w 0xdbc047c08f0042 0x5429f83cf0e06 0x1f043e684970296 0x2fc076831b186a))) (q (q (w 0x51c00d80a70f46 0x560a28133012a 0x44353852d0361 0x29e19d80958052) (w 0x17dc6438d111069 0x2fc43c83df02e6 0x24c440587c90036 0xcec008852d0f66)) (q (w 0x2be443640a7814e 0x3ae6768b0f107a 0x167c24e833b1645 0x1eac0b987b881db) (w 0xbbc02682e88267 0x6ac0d388110ada 0x2bec2a781830452 0x1774099827504d2))))) (q (q (q (q (w 0x17dc2fc862f0d56 0x33b465984f71826 0xf4c2cf81470036 0x1fec27b809c809b) (w 0x6c676804d1966 0x3ac0088af30926 0x167c0a380ed0676 0x5405382db099e)) (q (w 0x27fc29186a6809b 0x24c40bd40a78676 0x4429687b301db 0xcec00a804d014e) (w 0x334c1a6810a8267 0x54099804d0676 0x19844ab8834802b 0x117c619812b08ca))) (q (q (w 0x20cc498880b09d2 0x2fc04a852d0f92 0x4400a865900de 0x2b4443f80ee809b) (w 0x130c0db80250046 0x2fc11688c48047 0x3be3148268804b 0x124c57d86b1045a)) (q (w 0xb7401283710046 0x1d641ef815b0dfe 0x14b43e480c91016 0x1bc32c8151028e) (w 0x2540268011002a 0x2e23d800a8047 0x25d4601808b0b91 0x11e4088838b07a2)))) (q (q (q (w 0x8a012ccf902a2 0x334c01840238676 0x22e1e98036809b 0x1132011c023002a) (w 0x29a064c6230c5e 0x125c04740a78046 0x18b414e802e811f 0x26841d982830092)) (q (w 0x1c4c49883cd0066 0x1a9c296815b0006 0x5440a3801113fe 0x29c19d8023002a) (w 0xbe24b81268007 0x125c0eb8ac106dd 0x3dc04780c68067 0x19b401981470206))) (q (q (w 0xbc24b853f06de 0xc0118015009a 0x32411682b6814f 0xdbc4b6826f014e) (w 0x196403780bf0a7e 0x13401784970022 0xcec0118003002a 0x29e02680148007)) (q (w 0x31e0018cf30021 0x31c336808f10e9 0x5743718023014e 0x540a381710142) (w 0xbba001c33b0006 0x9d428281db07b2 0x9a00ac3a30936 0x17441bc40238006))))))) (q (q (q (q (q (q (w 0x9e5c7894f06de 0x44299852310bd 0x23ec0a4408f8936 0x3e413a808f085e) (w 0x23e001833b0022 0x2092050cb7f10bd 0x18da053c0e91692 0x164a063c59f07ca)) (q (w 0x11943968827065e 0x209409e845f08ce 0x6c0538807018e 0xc047842f0a66) (w 0xcec00880f90046 0x29e29987ae811f 0xc19d8011011e 0x4429980b4811f))) (q (q (w 0x8c001815d0676 0x16c3e24023811e 0x2bea001c0230006 0x1f3a011c0c113fa) (w 0x48a02dc7c117d2 0xc006408f8312 0xcf407c83e7016b 0x3260018cdc818f)) (q (w 0x19e42f1891f0225 0x1d5449b88230d06 0x9d406480eb0036 0x6e400180b50e82) (w 0xcf406380f90006 0x3262898520818f 0x6c067842b066d 0x126c2538bf717aa)))) (q (q (q (w 0x13943a487390192 0xc2cf87550a26 0xc05a81690372 0x3262158108816b) (w 0xc3a487390036 0x32cc5ff410b89ca 0x133c00d8ced066e 0x3374253810b0eaa)) (q (w 0x1d5c27287490e72 0x23ac0dc8003001a 0x3e400180c7016a 0x360018a19067a) (w 0x2408f83a915d1 0x9d457d8130816b 0x23e362808e818f 0x20da07cca170d0d))) (q (q (w 0x2042085c8ed16f6 0x42089c71907aa 0x6d4008411f83ce 0x4c610f8344824f) (w 0x42099c21f0d4d 0x87c50f413d921a 0x51610f8af2827f 0x6da0a3c21f163d)) (q (w 0x2d14008414d843e 0x55e5ae801082a7 0x18320adc21f1775 0x3024008415d843e) (w 0x5c610f8c6282c7 0x320a0bbc21f0a45 0x87c12e4179843e 0x61610f8b2282f7))))) (q (q (q (q (w 0x420c7ca470021 0x2ccc00841939436 0x6ae38a8010834f 0x72a0d8c79b0021) (w 0x87c5ce41b3843e 0x6de12a8010836b 0x7020dcca170021 0x87c08a41c1843e)) (q (w 0x4ee09d8010822b 0x420cdc21f0335 0x338c008405f80be 0x72e10f8380838f) (w 0x1320f0c21f078d 0x87c04a404d843e 0x78e10f826a812b 0xba0f3c21f071d))) (q (q (w 0x3e4008402f843e 0x4604f801081f3 0x3429680d3006d 0x1692001c003190a) (w 0xa006c4d5005a 0x2bec24b4003867a 0x10b4117409f8926 0xc0008cd681a7)) (q (w 0x416082819483eb 0xa2c0d681a90606 0x54c56c82e905de 0x18e401c862110ca) (w 0x244c061859d0e36 0x1ce41f383d30e92 0x76c13a87430e96 0x5c444c84fd072e)))) (q (q (q (w 0x1d343aa87410936 0x144c00180011736 0x54c01c40c383ea 0xc1401d40398696) (w 0xe438d8c3908ce 0x18ec29983d30db6 0xf9c3a486d50b3a 0xc3a1874109ca)) (q (w 0x1d343aa81f50186 0x196201cc0030002 0x1d2447589270652 0x8ba01dc757060e) (w 0x30e31f88a51046 0x1d045cd87551632 0x1b5400180010e86 0x43a887570006))) (q (q (w 0x1d3401c852b0006 0x315a01cc0030002 0x327401c41538006 0x6a663a803882e3) (w 0x257c1b888cf0fdd 0x208c5c7894f0cf2 0x31a20d6c42b0746 0x16720fac1a90006)) (q (w 0x5c40fa82118186 0x5b210bc1a918fe 0x6a400183d30a66 0xe20b6c171042e) (w 0x50436e403989f2 0x300210bc2c30e6e 0x6a46308c5f0186 0x5c404581f502da)))))) (q (q (q (q (q (w 0x30c01c88248187 0xc06a8a0c8073 0x19a407980a08187 0x5423d8a7c8143) (w 0xaac0a440158746 0x5442f88071202 0x35611780bf0e5a 0x1cc400a844102c1)) (q (w 0x2fc04480d50a56 0x561178c2f04ea 0x11ec4158979137d 0xbfc02940d58746) (w 0x217c64384b708be 0x225c1ed80d501b6 0x554050872d04de 0x35605f8c2f0072))) (q (q (w 0x1c3a0b6c3bd03e5 0x35415c82c116c2 0x24c425b40d58072 0x14c2a482ff107a) (w 0x5c423d80ec82e3 0x2fc61781550e62 0x55601c816d045e 0xae41608b610e25)) (q (w 0x5b406a852b02aa 0xe466b8015045e 0x31d400181eb02a6 0xc0618742802b) (w 0x5634980148187 0x1d0a061cc750185 0x31d43a040d598ea 0x640c1804082ab)))) (q (q (q (w 0x8ba00cc269141a 0x10666b82750142 0x224c20381db1579 0x1042958835060e) (w 0x30bc13a849b002a 0x10666b800318ae 0x1c2050c3a303b1 0x36c42f84650a76)) (q (w 0xc62b83070a56 0x1041b484411936 0x540018c5719ae 0x1a4c63a8c2f0936) (w 0x10400181ea8083 0x8ba020c69318ea 0x1a5c043416d817e 0x19e415d8b1d0a76))) (q (q (w 0x5242fa84b70c72 0x5b41178b7f01e6 0xc1c29587731026 0x288c1ed846a8293) (w 0x3cc092847906e2 0x2e3c4a78027045e 0xa40a4801f16fe 0x5464f80410a3a)) (q (w 0x9c03680da804f 0x54c28e8c9f060e 0x560208015185e 0x52013c2c10419) (w 0x335a00ac69318ea 0xc62b815f193a 0x276c3084015802a 0xc44032807c8083))))) (q (q (q (q (w 0x237c5e58653052a 0x19ec08080fd0c82 0x11942468acd0d06 0x108a036c703015e) (w 0x19e446788b10ce2 0x13ec58286ce80fb 0x126c02083a3107a 0xf7c03e848c81b7)) (q (w 0x2fc06d87c108ca 0x1f3c3a083cb045e 0xe400a849b0082 0x30441ef81be8203) (w 0x9d43ab88271022 0x5260b987d4824b 0x54e43c88b70ee9 0x13f41cb85070bc9))) (q (q (w 0x2fc0a4416d8a0a 0x161464a41498e86 0x1c2c58585a50b4e 0x54c3858b0b008e) (w 0x2fc0ac8bd70572 0x1b240f6404784ea 0x18cc43288a50c72 0x5c60ed816c82b3)) (q (w 0x1d241ef815905d2 0xc1c0ab804711d6 0x8bc06d81250292 0x10427280030796) (w 0x9d401c80150936 0x33d43ec41258202 0x4040928533022a 0x5424d80410006)))) (q (q (q (w 0x2cc04e41018072 0x49611787030ff6 0x199c16080b30f01 0x198a089c1130e32) (w 0x31d40804157885a 0xba411187948203 0x9d4183846502b2 0x1f143ec8827100e)) (q (w 0x1040808533022a 0xe400a80030936 0x40663a820a8083 0x2c2c0788b030b4d) (w 0x176c1c988cc822b 0x231c13883030962 0x5ce05f8669096e 0xae416081150e31))) (q (q (w 0x194c566846302e6 0x304405f85f50c72 0x209c40882d90dee 0x1f8c40e87570f0e) (w 0xe400a80030f9e 0x63c17e4173845e 0xae416f8685023e 0x545858945022a)) (q (w 0x1b400187bb0072 0x1f043718465017e 0x1d843e187bb0e82 0x2f1a036c22f0006) (w 0x7dc31089f100fe 0x12dc3b8863901fe 0x45415c82df1632 0xc1c4028b0b128a)))))))) (q (q (q (q (q (q (q (w 0x10b4103407f817e 0x2fc03f870b1772 0x1d243b78805100e 0x4dc04c407f8faa) (w 0x119411780030e86 0x45415c81188133 0xb04216820c822b 0x45427b83e50df6)) (q (w 0x40463a822f0132 0x1fc01c80150796 0xf4c080817300da 0x8bc308800318ea) (w 0xe400a80410796 0x1c3c35e802680db 0x1f645a48807022a 0x1b431b85330f8a))) (q (q (w 0xc02083cb0c22 0x244a013c039002a 0x1061e9803998ea 0x56013808b0029) (w 0x2f5a013c2ff16e9 0x27c2036c2c10166 0x1de203fc351117e 0x30c117408b817e)) (q (w 0x1d54215829e8133 0x540c6822f18ea 0x945f540c38006 0x1d5449b803a804b) (w 0x2124015802500be 0x1d5447280c31226 0x540c687430e82 0x1d5a012cc750006)))) (q (q (q (w 0x23940c3884d0422 0x6343a187410eaa 0x1672015c003002a 0x21343ab803b8282) (w 0x1d54472822f0856 0x6343a086d50e86 0x31d40128003002a 0x1f7202fccf3004b)) (q (w 0xc01280c38a5a 0x2aac0d284be8283 0x2144442841b013e 0x18f431088cf123e) (w 0x89419141738c72 0xc0411e86430346 0xf7c0b983d706aa 0xb0c13a84a709ca))) (q (q (w 0x5cc0d6880a82e7 0x8bc619884d106a 0xb0c296877b102e 0x50402f8015004a) (w 0x17c296883280bf 0x1c5bb405f804a 0xc00a818d004a 0x884443405f80be)) (q (w 0xc1c32086290bc6 0x2bec4f686ae8283 0x5ec24983e70faa 0x60e0c380030f76) (w 0x3961d1810d01c9 0xa1438387d50e4a 0x61c11781830fc6 0x1eec02f802509ca))))) (q (q (q (q (w 0x540c687430fc2 0x3343e041838006 0x4d4001817b07ce 0xc3e68297186a) (w 0x159401382e8819b 0x247c442854f0452 0x167431c862110ca 0x72c663402784ea)) (q (w 0x1ac43578641146a 0x8bc40783df15f6 0x5ec249802707ce 0x9402f80cd0306) (w 0x2042013c0150006 0x71410b817301ca 0x3961178787103a 0x50420c86b1127d))) (q (q (w 0x8bc072884d17ae 0xac13a80150586 0x222c64040e5804a 0x111401483cf02f2) (w 0x21940218022826b 0x50431c80b90d62 0xc1c13a8b1917ae 0x8f4287879e8047)) (q (w 0x1a3432182d50bb6 0xcb406340438d16 0xafc15d80430346 0xcdc21384290046) (w 0x8bc09a880f0c56 0x3943c1881b1076 0x139406680270056 0x60c02f8015094e)))) (q (q (q (w 0x1c02a4025804a 0xae06081d0804f 0x17c01280070da9 0x2de2012c0150006) (w 0x54001818d18ea 0xdc40a64043804a 0x17e05580c50842 0xdac0cf84e30335)) (q (w 0x1241d983f10506 0x125c29680a302ee 0x2ae001818d16f2 0x94021849702f6) (w 0x2ac63a4043802a 0x540c6802516f2 0xa0c0ba40ab8006 0x13441f78145033e))) (q (q (w 0x125c0eb8033155e 0xc0c68b7918ea 0x51404b8bde8067 0x159426289bb0abe) (w 0x10ac24b88b90b36 0x1c940b78abe812f 0x29e44b6826f0d6e 0x25c15c870900be)) (q (w 0x19f42f188cf10a2 0x119434086830cf2 0x1eec3f187d50856 0x31d40a5822f092e) (w 0xcc001818d16f2 0x67c1f6828280bf 0x13142b281451376 0x10ac1618aab0b32)))))) (q (q (q (q (q (w 0x5424b896d045e 0x8941584097804a 0x1b0c320862906aa 0x125c4b6826f012e) (w 0x940c68b7918ea 0x29e41618003002a 0x5401280ab00be 0x774082405f8086)) (q (w 0x219401582e905d6 0xafc15d89f70c42 0x25b413781190057 0x206c41d830714f2) (w 0x18ac3e687e10f06 0x2ac019805f101e 0x10c63a822f092e 0x94001818d16f2))) (q (q (w 0x13145924033802a 0x18b45504043834a 0x17e24b896d0092 0x25e0a88ba9029d) (w 0x8404b805f0839 0x54424b8a7912da 0x52c001818d16f2 0x5401280ab0066)) (q (w 0x1c9423d8a148043 0xc3dd822f064a 0x8ba012c0210b06 0x94019c1370cd2) (w 0x9600187bb04ea 0x20f411780130e09 0x14e421289db1616 0x69c58480250572)))) (q (q (q (w 0x5401080030326 0x1ac42fe8098804b 0x1c940798c4e80bf 0xf6c11783250cd2) (w 0x1eec13a805f0aa6 0x9d401984930006 0x1692019c0030f76 0x153c2b28477107a)) (q (w 0x1eec13a802100be 0x8ba02fc4930006 0xae402f87d503fe 0x9d401284930066) (w 0x4c427287bb0e86 0xe8c04240258006 0x17e585876c8067 0x25e55281391485))) (q (q (w 0x64c019805f107a 0x544ec8131034e 0x1dc204cc0030042 0x17a055c68517b2) (w 0x30601080b993b6 0xc3fd80130e05 0xfc0964013845e 0x18e4402876f007f)) (q (w 0x188418181030d56 0x250403f86690c46 0xa2c060801304ea 0x8bc05f81610156) (w 0x16ac2c884a709ca 0x69c00a80210326 0x13dc21686ca8157 0x276c02f822f0df6))))) (q (q (q (q (w 0x2ac3a08b070e92 0x69c0c980250132 0xc01080150262 0xcc41e85388133) (w 0x69c0c989d90042 0xc01080150262 0x2141ef86148157 0x4a042c6850ee2)) (q (w 0x3042128bb9055e 0x8bc05f80850a72 0x5401081930006 0x1bea042c2b9034e) (w 0x2ac0428b070172 0x69c04c82b90582 0x8400a81310326 0x15aa042c0250006))) (q (q (w 0x17c019851b023e 0x146c17d40998042 0x25c521803309aa 0x4c423b8099107a) (w 0xce0018021002a 0x160404bc37506dd 0xcc0cb883d134a 0x8400a813108ee)) (q (w 0x13cc4bc40338006 0xbfc07b85c310de 0x266010807f0cd2 0x17c171847f1429) (w 0x8bc3e0801307be 0x2a5450a40ab8b06 0x109426a82af0e56 0x26415c85390b46)))) (q (q (q (w 0x160c05582750112 0x214019822f017e 0x2ae0108015004a 0x1dc1ef8cd91655) (w 0x254c04c40778f82 0x19d4358807704ea 0x8bc05f8493031e 0x47c28d8501072e)) (q (w 0x4c40128033010a 0xffc2a640998006 0x23243568b690256 0x180c1ef866f0d66) (w 0x1d843e187c100ee 0x169a03bc1f70b56 0x16fa006cb0b001a 0x1e440068bb907be))) (q (q (w 0xae415f82bb00ee 0x47c28083970132 0x2fc24985910a36 0x940428033045e) (w 0xc01080150262 0x27bc212811c80ef 0x843e0801307be 0x4e11780bf002a)) (q (w 0xc0c18086ab0259 0x1fc31188050ede 0x4c13a89410102 0x16ac2c884a709ca) (w 0xdc40dd822f017e 0x20600a8021032e 0x4c10082751755 0x168c2d38565084a))))))) (q (q (q (q (q (q (w 0x65c1b880810572 0x2ac03b8ba109ae 0x8400a8131045e 0x21424980250006) (w 0x14642e140138066 0x1de2c1833100be 0x2060cb882113dd 0xccc0678a9d0a01)) (q (w 0x2045d0851b023e 0x32a41fb86fb00ee 0x1abc2f18665146a 0x8bc04f83df0d62) (w 0x4c3a0874904ea 0x4c401280850066 0x4e0018021002a 0x71c67f85830cad))) (q (q (w 0x4c26781690a26 0x5401080030262 0x9600180c28027 0x14b405181790d0d) (w 0xce0098c75016a 0x12f425d81cd0ea5 0x2fbc071408589ae 0x202c02f8713183e)) (q (w 0x21429687c915c2 0x54010815d0a32 0x2232012c22f004a 0x13f41db84d5005a) (w 0x146c62d820f028a 0x31d401281a1033a 0xcc01080150026 0x2e844f489ee804b)))) (q (q (q (w 0x8cc389873100ee 0x199451a88a507ee 0x202c1ef8afb0d5e 0x8bc249852d0f92) (w 0x94010801518ea 0x2caa016c0130066 0x229411987311452 0xf7c57d86af146a)) (q (w 0xb429687c91016 0xcc0128493045e 0x10da009c01318ea 0x540108013099e) (w 0x9600381308027 0x1dc584815f160d 0x64c0d38c431092 0xc012402d98ea))) (q (q (w 0x84001802d002a 0x41a016c013002a 0x11dc005800d1656 0x47c10e400b80ee) (w 0x19940408ba10a36 0x2c645809f0d5e 0x310c424807703de 0xc63a80551226)) (q (w 0x4c32c80150042 0x1eec04f87d48017 0x2a019c0150006 0x54001802d004a) (w 0xc1c174400b8026 0x3ac00583688027 0x9600a800b0042 0xc3a08055016d))))) (q (q (q (q (w 0xb402a8624805b 0x12cc525402d8006 0x20f43628123129e 0x8400580250746) (w 0xf340474025802a 0x17e00a80250742 0xe8402f8b0f15a9 0x54010802506da)) (q (w 0x9c5f440258016 0xf7c22388b10cf2 0xc3e787c108ca 0x1f8a013c00b002a) (w 0x3044611405f8292 0x1d2203bc7571022 0x91c00c408597d2 0xafc0428a0d1262))) (q (q (w 0x18e424f8b19163a 0x178445285dd0d5a 0xba4319863110ca 0xc02f8077060e) (w 0x8bc01382750016 0x76c3b5828b18ea 0x2c0108b930326 0x204200cc025002a)) (q (w 0xbd203bc75703fe 0x154c04383e10a76 0xafc34186b104b6 0x1fd403f82530576) (w 0x202c40287490ede 0x2161838275045e 0x27c3a8853b0121 0x1394042815308ca)))) (q (q (q (w 0x124c13a822f094e 0x139402f8077060e 0x23e2498275045e 0x2c001801918ea) (w 0x8bc1cb8027002a 0x22d41744019804a 0x1d0c4758307088e 0xf7c13a8c230206)) (q (w 0x1abc4758d048123 0x13f4249809f03f6 0x1641ef809103b6 0x31d413a84e51916) (w 0xc1cb80270032 0x8bc00a80250016 0x19e44678a548033 0x554048c0bf091a))) (q (q (w 0xf7c00587cf08ca 0x15204cc22f0f82 0xc04c805598ea 0x1d0c2f180128133) (w 0xf7c04f81fb0d62 0x31d403b808f1916 0x124c0ed809904ea 0x8bc00c84fb0a02)) (q (w 0x9400a84e50006 0xc72009c00b0a4e 0x1d042178acd00ca 0xd4c1888c75032a) (w 0x1a0c15d82bf0c82 0x119402d8051049a 0x1f243e787c10dc6 0xc3b087c30f76)))))) (q (q (q (q (q (w 0xc04787448033 0x641cf836d002a 0x2c0128013079a 0x21412d824e8033) (w 0x202c40288110ede 0x31d400c405b845e 0x4c00183cd0072 0x9d401580228027)) (q (w 0x8bc00cc465060e 0x205c3ee88351016 0xc679852d0ef6 0x2c00a84a709ca) (w 0xae29682148047 0xc01180070006 0x940098007802a 0x25844f783208027))) (q (q (w 0x9400581251616 0x54010801319da 0x11c4758b428047 0x191c32781a300ee) (w 0x129c272800300be 0x33b429b80250016 0x540098021045e 0xe463a802304ea)) (q (w 0xe6009800307a6 0x33fa023c4651685 0x2c2c4b089ef05ae 0x26608987e2810b) (w 0x1c14668846502ad 0x1bf400c40a38faa 0x28c036870b0e1a 0x8bc13a80850132)))) (q (q (q (w 0x13940018ced0046 0x4c012800b094e 0x6601c80150042 0x6467680850839) (w 0x8400a80030026 0xeec08887248027 0x1f8c06a827516fe 0x66400580030f76)) (q (w 0x5400983a30d8a 0x22439b40198052 0x1d5c5bf80bf0222 0x1e7c183853a8047) (w 0x6401682750046 0x48c117801f08be 0x1b142838c750332 0x5401483a30a02))) (q (q (w 0x66009811f0016 0x1eec1178c7500bd 0x8e00c800b0006 0xf7c01383970121) (w 0x119463a8741045e 0x6400587cf0f82 0x294421483dc804f 0x40c15780bf0c86)) (q (w 0x1dc3ab83df0346 0xb613a881d1022 0x54c03f82bb00b5 0xe6183822f04ea) (w 0x1d2447583df02d9 0x129c01683070072 0x23c1178013023e 0x6401384e50046))))) (q (q (q (q (w 0x31d400180150016 0x6404a80068033 0xae43208a0e8033 0x2c2c24689610d06) (w 0x1f3c3e0812508ca 0x2c07580030f76 0x8241098ced0a2e 0x540108019197e)) (q (w 0x119419640238026 0xc3f187d50066 0x258432082a4804f 0x44c04f8b0b0d62) (w 0x162a016c2751022 0x2d0c023870b0286 0xc1c036807101e6 0x2c3c0118027005a))) (q (q (w 0xd3c11c8213045e 0x32fc3528ced14f2 0x8400c80eb0a2e 0x66009800b002a) (w 0x2ed433a81a501dd 0xf7c09d87431882 0x1f8c3ea8c7508ca 0x196400580030f76)) (q (w 0x4c08f80250032 0x9e00180548047 0x124c25a8b510645 0x2c2c5da81a502da) (w 0x23ac1ef83cd060e 0x322c48980590276 0x136c0af811f0cb2 0x8c0138c7502d6)))) (q (q (q (w 0x2c01080150006 0x8e01280190026 0x2c3c5d98add02c9 0x1a9453c83d30426) (w 0xc0118007197e 0x4c00580150042 0x1e012801902a2 0xd742bc813d06dd)) (q (w 0x58c0dc81ab0eb6 0x2e24b89c106d2 0xdba009c52d1069 0x26004835d036a) (w 0x6841b6852702b9 0x1241d9828307e2 0xda44e0800b0012 0x54010849709ce))) (q (q (w 0x15dc1c24009800e 0x133c06888550a7e 0x8400384970012 0x263008007802a) (w 0x5600380031a2d 0x23fa00cc5df0a15 0xc01a802198ea 0xfa011c0070012)) (q (w 0xc0418186ab0c72 0x27c403f86230c42 0xf34377402584ea 0x16ac2ef86b5054e) (w 0x32b401188ff0b22 0x1ddc40a8009002a 0x1c42013c0070a52 0xae401382c1001a))))))))) (q (q (q (q (q (q (q (q (w 0x14a440a8777004a 0x8bc2c885ab094e 0x2400a8cad0046 0xa82012c00711fe) (w 0x2a5400c86b51262 0x1d40128089064e 0x8bc24e89c111fe 0x5465682750046)) (q (w 0x6663a80070012 0x6463a815f11fd 0x101200cc007002a 0x1e434182f5010e) (w 0x2054350825304b6 0xafc15d80bd0a52 0x9613a830700fe 0x94014801f01f1))) (q (q (w 0x1d40a986b50052 0x127447f81b9045e 0x641a48009094e 0x1c68b8cad04ea) (w 0x85200ccc750006 0x96018852918ea 0x4cc00380190006 0x40aa4019800e)) (q (w 0xa6c2b940278006 0x6400388ed0216 0xce0038cac805b 0x35201acc750ea1) (w 0x8a01cc0030002 0x2652011c0070266 0xfe1e88a95079a 0x30ea024c3b912f1)))) (q (q (q (w 0x117c4528549084a 0x1461aa80510c7e 0x135c199833115fd 0x14415c8bc10ab6) (w 0xfc29486ef19fa 0xb424c85750006 0xd4a016c019000e 0x189431c846f015a)) (q (w 0x8bc05f8a0d0bea 0x20543bb80f5060a 0xcc0168529064e 0xb600a8023000e) (w 0x8201fc0f110e9 0x122010c007005a 0x3844df89951056 0xb62ba801f08f6))) (q (q (w 0x8463a80ed0ea1 0x1cc2024c0190046 0xcc024802d002e 0x8bc41488170ef6) (w 0x31d43a880030fba 0x6401180070042 0x4cc0038003004a 0x31d43ab4021800e)) (q (w 0x10e41f48a2e805b 0x12643a857708ea 0x14601080070691 0x2294377806500b9) (w 0x18fc07d80ff0092 0xc58c84b7008a 0x205401080bd060e 0x144294822f017e))))) (q (q (q (q (w 0x640198023002a 0xd945064045800e 0x18e403283670bea 0x33f43778b1d0f3e) (w 0xae415f850d007e 0xc2148427008a 0x14a41178815017a 0xcc011801500a2)) (q (w 0x2c6202ac0070032 0x7f202cc30700f6 0x16415c803f19fa 0x15415d8044807f) (w 0x2fc001803f0852 0x540288529045e 0x1c00c80330046 0x17d429d8cbc807f))) (q (q (w 0x1c00182d3162a 0x162022c529060e 0xfc39e87110582 0x8bc01080bf008a) (w 0xcc00a80510a52 0x14ec4554021800e 0x2ec201fc30708e2 0x64294802118ea)) (q (w 0xe7457340218012 0xc9c36281270092 0x7c01480170d0e 0x8bc41488170ef6) (w 0x21e42328166802f 0x8bc00b86b51262 0xc1c00480230032 0x20a400a803300a2)))) (q (q (q (w 0x8ba004c0070042 0x2bc08d80d300b2 0xcc00487130582 0xd40108051002a) (w 0x2600381330042 0xc00481330049 0x14c401c4009800e 0x5600180070fb6)) (q (w 0x1b7200bc287021d 0x5c38d801996da 0x1d045cd8755030e 0x2400a80030002) (w 0x24001804118ea 0x8e298874e8043 0x5e416893d002d 0x61c00b80190e5d))) (q (q (w 0x14c43e3893d105a 0x5400480070006 0x84003804d0042 0x6f41e18390802b) (w 0x23b408582990536 0x73400687d2802f 0x12f40d9815b0a3e 0x31d41304019899e)) (q (w 0x2b6415c8bfc8043 0x12f467f81a50b06 0x133c0b4849d0326 0x9d44f8822e804b) (w 0x15a42128c2708aa 0x540038499002e 0x2edc0b480210012 0xce0048015000e)))))) (q (q (q (q (q (w 0x177c40482af0041 0xb043888b0b045e 0x15a421280170066 0x2edc0398c270a5e) (w 0x1c001849918b2 0x5e00a800902d2 0x1c0c05986c70fbd 0x189c324870a8043)) (q (w 0x8bc010802514c6 0xe1c15c82d7003a 0xaa44388bfd084a 0x6941b88cff0b06) (w 0x12f400c84bb0362 0x133c0b48007093a 0x2d5200cc009002a 0x225c03084031622))) (q (q (w 0x27c45e3826f034a 0x133c5e082b911f2 0x31d457e8455045e 0x23e4212859102d2) (w 0x2400b84cf0032 0xb5c606401d802a 0x2cc13787110862 0xae40b482b50562)) (q (w 0x246c10186ee8043 0x84310863906aa 0x7429887db045a 0x645e082b9045e) (w 0x1c0018017099e 0x1ca00bc0150012 0x5400380310a5e 0x6600c801d802e)))) (q (q (q (w 0x310a010cb1115e9 0x84042804d18ea 0x133c00c857511f2 0x5a400a8017003a) (w 0x5600480070006 0x400bcc7516c9 0x660038bb70006 0x2f5c63a82d1045d)) (q (w 0x316400a8c25176e 0x760038c270006 0x18e43108269045d 0x18c0254021963a) (w 0x153c57b81fc804b 0x8431c84af123e 0x207c3778025163a 0x9d45db88150eee))) (q (q (w 0x9140ea40218572 0xeba012c30703be 0x6bc20482b711a6 0x204c37680250ba6) (w 0x2edc010852f0ee6 0x5c15f82bb04ea 0x6400483d3003a 0x30940018c59184e)) (q (w 0x5e0038bb7002a 0x1342978c7518a1 0x1c00180170062 0x240658a78802f) (w 0x6400380170932 0x7e4124809a802f 0x40c13882ed03ca 0x30ac58a81590eea))))) (q (q (q (q (w 0x14dc40a86ef002e 0x309c00a8c25060e 0x641e9800318b2 0x760048007176e) (w 0x1dd458c82ad1095 0xe540ac863b0bee 0x5c615885f08ca 0x3094183801d0a5e)) (q (w 0x1c62c8c27002a 0x317200bc0190006 0x1c00b8b65000e 0x5e00483d3006e) (w 0xb200cc04d0081 0x760018001002a 0x2e6c3aa80831631 0x9c00e80030002))) (q (q (w 0x20b200ecc750072 0x7429880a90106 0x640018015000e 0x660018009000e) (w 0x44446283db08ad 0x62c1b88b0f0e4a 0x12ec1dd8029034a 0x9d40a48aed0372)) (q (w 0x2fc3f184cf093a 0x262200ec22f0e86 0x11e44b94021824e 0x960148767079e) (w 0x1c945f080f50a21 0x1f54012841318e2 0x1b9405f801d07ca 0xc3dd87e30e86)))) (q (q (q (w 0xf4c29b8007002a 0x642678021045e 0x252200ec0170012 0x1d8c012c3cb011a) (w 0x12ec2228029115e 0x1c24e8b0f099e 0x5c0048019002a 0xf42768a5c804f)) (q (w 0x1f04212846507be 0x1d0405f8027013a 0x8bc00a87c70f9e 0x12ec1b88aed034a) (w 0x642678007093a 0x86a013c009002e 0x10545b185251602 0x109443881b71316))) (q (q (w 0x1994506842101e6 0x2fc13486270bc2 0x12ec1b88aed034a 0x92016c4cf093a) (w 0x1d2401486770222 0x9c0168757008e 0x12ec00e8021045e 0x6424e8b0f099e)) (q (w 0x1c0048015002e 0x1c8c23889228043 0x6400b80090f9e 0x9600180150826) (w 0x1d5c39b80bf0111 0x1be415c8732804f 0x2d0a016c08b00fe 0x1b4016871b08e2))))))) (q (q (q (q (q (q (w 0x104c0128275004e 0x5400183cb0042 0x5c0048019045e 0x10e44e64021803a) (w 0x31da013ca791336 0xa8c1cd82e1033a 0x6400b80150012 0x9a016c0030302)) (q (w 0x18fc43288a515ae 0x104c01283510c72 0x100c5fe82b9005a 0x15dc2058439081e) (w 0x841e58a79139a 0xc1e9822f003a 0x5c0048019002a 0xc020401d98ea))) (q (q (w 0x4a200ec01d0012 0x11c43978131021a 0x2d0c24e880908be 0x1f6c3e3882f008e) (w 0x74298804d030a 0x6400a80070006 0x1cfc003c0170012 0x2663a80030002)) (q (w 0x1ee200ac00701bd 0x28446c8721007e 0x1b141d18123171e 0x5e68c87b30746) (w 0xb5c55284f704cd 0x1f2c25a8bb48033 0x64484811f034e 0x16042d285a1134a)))) (q (q (q (w 0x1cfc1e683d106de 0x2a545528908803b 0x860c989c1034e 0x232459580811211) (w 0x374337845f09ee 0xc3d28cef13ba 0x1eac1ef873f0f46 0x1c02012c007045e)) (q (w 0x1a8c2d3890905be 0x6241b884b31656 0x8401283970792 0x8bc1ef801d01ce) (w 0x34643d985291462 0x1e8c39f80170f56 0x5433f80030f4a 0x14e200ec0070012))) (q (q (w 0xf7c518801d0032 0x5c33f87ab045e 0xc3d287a30e7e 0x6600380150012) (w 0x119429d80931639 0x1eac00c87b9060e 0x1e8c3d9873f002e 0x5400380030f4a)) (q (w 0x139c005401798ea 0x2c0038d188017 0x1bc0048015002e 0xf2c06d4009800e) (w 0x11940b880a48017 0x2c3d58a3107be 0x1e8c3dc83070036 0x1c308849b0f4a))))) (q (q (q (q (w 0x2400180010796 0xf92005c0070e7e 0x4043d5811509ee 0x1ee43d187a50016) (w 0x1cfc00083cb0c22 0x31d400380090006 0x33b430880108017 0x1e8c00187a50012)) (q (w 0x35a005c00b000e 0xc00580018002 0x1c0e9400b800e 0x15a4008400b8016) (w 0x1e9400480010cfe 0x2c00387a30006 0x1d32000c00700de 0x1c05340098a66))) (q (q (w 0x14b4000400b8002 0x31aa008c0070f66 0xf9c09187b908be 0x1e9400081790746) (w 0x1edc0c387a30006 0x248411f4015800e 0x15941e982ff0a9a 0x5ec4ac81e30926)) (q (w 0x119c3dc845f0e42 0x1eac084833707be 0x129c000801b002a 0x1d7400187a509ca) (w 0x1c3db800b030e 0x88c0e18682802b 0xc1c3c586810476 0x7840bd87ab0f72)))) (q (q (q (w 0x1e940008015092e 0x61c3d687a30006 0x4400387b70016 0x1ec429880008017) (w 0x2e0058015800e 0x2a00bc5310f61 0x1842005c00700de 0x19b409f401999da)) (q (w 0x7600c800a8037 0x6c02380eb0f55 0x400e80a70f72 0x1e8c00187a50016) (w 0x1bc0088015000e 0xe13e8001800e 0x2003c1e90001 0x484000400b8502))) (q (q (w 0x5608b80008023 0x200ecc910001 0xbe400040218682 0x9e19c8000804b) (w 0x2016c2f10001 0x7c4000403195a6 0xd644d80008067 0x201bcb310001)) (q (w 0x11c456340018ed2 0x1edc3dc872111b6 0xf6349801c8073 0xf401fc0bb0039) (w 0x114a004c01d0012 0x2edc00e404187a6 0x740f38132808b 0x1d1a023c01d0046)))))) (q (q (q (q (q (w 0x167431f88a51046 0x9c3a1816915fa 0x12600e8b77008e 0x9c025c0c30039) (w 0x25f2028c019009b 0x16a4389800d0572 0x1aa41e6822d044e 0x8bc00c80510a5a)) (q (w 0x1240048047003a 0x1462968346801b 0x9c00e822b0099 0x14400e404d8092) (w 0x156026800d0092 0x89c15a88bf1955 0x167202cc943045a 0x8b419582c31182))) (q (q (w 0x2fc026805500ce 0x74024800d045e 0x14b400e400d808e 0x11c1e987b2808f) (w 0x74006873f134e 0x4e009801c801b 0x642023c05900ad 0xda400f894f06ee)) (q (w 0x233c4fb401f8052 0xcdc21483730846 0x3f4186865108ca 0x1dec00e806b00d2) (w 0x12640583df017e 0xf7c024846514a1 0x8bc05f801f1016 0x129c00e84e50a5a)))) (q (q (q (w 0x4cc004800d0026 0x20f40be4013803a 0x29e446a812302fe 0x2dfc1bb83d30796) (w 0xe8c1e78035129e 0x1261e986d6803f 0x2c2c000849314b9 0x13c1ef8049010a)) (q (w 0x33b407582050b52 0x12611780bf099e 0x2400e801f008d 0x1f8c097883a803f) (w 0x1f5406487e0808f 0x4bc407404d8eca 0x19c03e8040809f 0x18ac16189768083))) (q (q (w 0x13402783df0082 0x12400f80bf008e 0x8b4113822f017e 0x4c272801d00ce) (w 0x123200fc009001a 0x1652020c0e917f6 0x4400740478392 0x253c5bf837707a6)) (q (w 0x9c00f400f8052 0x1f6c49e897c8023 0x8bc298822d044e 0x7424e8185003f) (w 0x24008800d0026 0x2ddc00e4011804e 0x1a5456140138022 0xc5c0e48bcd0946))))) (q (q (q (q (w 0x12442d885950526 0x11c446f8851158e 0x208c38d867b0cfa 0x24dc3aa80350856) (w 0x129c07583cf0e8e 0x343ab874b0e72 0x14dc27280110012 0xe5c5ac40298026)) (q (w 0x124c2b2800713aa 0x21c437d8007810a 0x10940698ced028e 0x23ac06483370eaa) (w 0x1d5c39c84a7003a 0x4c2728009001a 0xa43a4874707be 0x7400880230022))) (q (q (w 0x445c2801c8023 0x22e402382ce8027 0xc4c18b831510a2 0xe4058867d08e2) (w 0xd407488230e42 0xf3c3db8ba511b6 0x1ee43d6875d01d6 0x1c3804023845e)) (q (w 0x34c676814710e2 0x3241ef83370f6e 0x7401187ab08ca 0x8bc3dc875d094e) (w 0x4c00b84e50cfe 0x2400680110e7e 0xe9c0194007803a 0x36015801c8013)))) (q (q (q (w 0x1c36a8027000e 0x166a003c021004e 0x18a435c82b50086 0xdc43ef8667119e) (w 0x46216849714c2 0xdd41c480d90299 0x2acc4b68037166e 0x4e003801d092e)) (q (w 0x2c366837705cd 0x4c0188009006e 0xf4009c007092e 0x1cfc01d87548047) (w 0x641178c690176 0x6600e80130046 0x64011c1330039 0xae60d801c8053))) (q (q (w 0x100c029802d112d 0xc7c1c5843f1622 0xaa014c029000e 0x89c3ce402b8032) (w 0x70400e8017003a 0x8bc00c801d0056 0x310c00380290e12 0xa624b83688033)) (q (w 0x307c234863f07e9 0x12c5c2852d0e26 0x4cc003801d16f2 0x6c0f3402b803a) (w 0xac0e08007003a 0x2d2200dc007003a 0x31a400e402b800e 0x8b4536402d8036)))))))) (q (q (q (q (w 0x14cc3878031844e 0xb405384f7003a 0x1f6a00dc01d0036 0x7411785310022) (w 0x2bc00d87e10e12 0x1d0c38280070f4a 0xa2008c01d18d2 0x25a007c007001e)) (q (w 0x74005814d12da 0x73c366400b800e 0xecc42a8b1b0006 0x14fc005800506ee) (w 0xc43d840018002 0x2001c5310e22 0x125c00780018012 0xd1c27b80670006))) (q (q (w 0x6c00c801d0a5a 0x740e080070022 0x2bc0184003800e 0x7429987af0e1e) (w 0x72001c0030022 0xc002c0070382 0x102001c0211886 0x2600a85f50cf2)) (q (w 0x25b2001c0270005 0xa2005c9a3004a 0xdba007c0070026 0x2c00e8ac1005e) (w 0xf40078007092e 0x2da007c02b0017 0xf9c05f8b7f0012 0x3c0058005045e)))) (q (q (q (w 0x2468f873e8013 0x1ea2004c01d0016 0x3442bb89c11416 0x743498007092e) (w 0x74028804a8017 0x1a4c0038b790016 0x125c000400b803a 0x60058009000e)) (q (w 0x14000803f0015 0x244c1e9800d0003 0x27344a440018002 0xc00383cb1616) (w 0xe00080450046 0x4001801f0039 0x704000801d002e 0x9c0108007003a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h48 h55 h59 h61 h91 h95 h97 h103 h104 h107 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u48 Z2435 48)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4122 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3489⟩,⟨(R u1 Z421 1),Z1280,(R Z2376 u112 112),Z3763⟩,⟨Z633,Z1501,(R (R Z2750 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨(R Z828 u112 112),(R u34 Z1815 34),Z3003,Z4012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4154,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨Z489,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3820⟩,⟨Z663,Z1534,Z2794,(R Z3944 u91 91)⟩,⟨(R u82 Z910 82),Z1886,(R (R Z3118 u123 123) u128 128),Z4033⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1191,(R (R Z2272 u107 107) u112 112),Z3619⟩,⟨Z532,Z1400,(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨Z721,(R u127 (R u95 Z1595 95) 127),(R u104 Z2897 104),Z3965⟩,⟨(R u18 Z974 18),(R u104 (R u98 Z1944 98) 104),(R (R Z3224 u125 125) u128 128),Z4055⟩⟩,⟨⟨(R Z298 u66 66),Z1224,(R u48 Z2330 48),Z3718⟩,⟨Z600,(R Z1441 u91 91),(R Z2697 u114 114),(R Z3901 u91 91)⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z1038,Z2080,Z3337,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3496⟩,⟨(R u65 Z440 65),(R Z1287 u91 91),(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3769⟩,⟨Z645,Z1507,Z2755,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z3013 u114 114),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 Z1142 55),(R u48 Z2228 48),Z3579⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),(R u55 Z2600 55),Z3833⟩,⟨Z671,Z1539,(R u63 (R u55 Z2808 55) 63),(R Z3950 u107 107)⟩,⟨Z926,Z1898,(R Z3123 u128 128),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨(R u65 Z225 65),Z1199,(R (R Z2299 u47 47) u61 61),Z3637⟩,⟨(R (R Z562 u91 91) u107 107),Z1407,Z2664,Z3873⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2912,Z3971⟩,⟨(R u18 Z985 18),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R Z3229 u128 128),Z4061⟩⟩,⟨⟨(R u7 Z314 7),Z1228,Z2339,Z3730⟩,⟨Z613,(R (R Z1469 u31 31) u61 61),(R u55 Z2703 55),(R Z3907 u107 107)⟩,⟨(R u48 Z795 48),(R u98 Z1735 98),Z2969,Z3991⟩,⟨Z1058,Z2096,Z3412,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u82 Z1113 82),(R u98 Z2160 98),Z3521⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3794⟩,⟨Z651,Z1515,Z2776,Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z3071,(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,(R u95 Z1157 95),(R u48 Z2235 48),Z3593⟩,⟨Z519,(R (R Z1363 u31 31) u59 59),(R u55 Z2613 55),Z3841⟩,⟨Z702,Z1545,(R u63 (R u55 Z2821 55) 63),Z3957⟩,⟨Z950,(R u34 Z1911 34),(R (R Z3198 u61 61) u64 64),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1210,Z2309,Z3644⟩,⟨Z571,Z1420,Z2679,Z3878⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z3977⟩,⟨(R u82 Z1007 82),(R u104 (R u103 Z2044 103) 104),Z3321,Z4065⟩⟩,⟨⟨Z393,Z1236,(R u48 Z2345 48),Z3738⟩,⟨Z617,(R u95 Z1474 95),(R u55 Z2716 55),Z3914⟩,⟨Z805,Z1746,Z2978,Z3998⟩,⟨Z1069,(R (R Z2112 u97 97) u107 107),Z3452,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4147,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1120 82),Z2174,Z3547⟩,⟨Z455,(R u82 Z1316 82),(R (R Z2537 u97 97) u114 114),Z3813⟩,⟨Z656,Z1529,Z2787,Z3939⟩,⟨(R u82 Z902 82),Z1872,(R (R Z3094 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4166,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1182,Z2265,Z3614⟩,⟨Z528,Z1394,Z2636,Z3858⟩,⟨Z717,(R u127 (R u95 Z1583 95) 127),(R u55 Z2860 55),Z3961⟩,⟨(R Z967 u91 91),(R u98 Z1937 98),Z3220,(R Z4049 u91 91)⟩⟩,⟨⟨Z275,Z1215,(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨Z594,Z1437,Z2690,Z3896⟩,⟨Z783,(R u95 Z1637 95),Z2948,Z3981⟩,⟨(R u82 Z1012 82),(R (R u104 Z2063 104) u112 112),Z3327,Z4073⟩⟩,⟨⟨Z406,Z1259,Z2364,Z3758⟩,⟨Z628,(R u95 Z1485 95),Z2745,Z3918⟩,⟨Z815,(R (R Z1796 u97 97) u107 107),Z2995,Z4008⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3463,(R Z4118 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),(R u98 Z2145 98),Z3491⟩,⟨(R u1 Z423 1),(R Z1282 u91 91),(R Z2377 u112 112),Z3764⟩,⟨Z634,Z1502,(R Z2751 u125 125),Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1824 u40 40),Z3004,Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u55 Z1133 55),(R (R Z2196 u47 47) u59 59),Z3574⟩,⟨Z492,(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3821⟩,⟨Z664,Z1535,(R Z2802 u114 114),Z3945⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u103 Z1892 103),(R (R Z3119 u123 123) u128 128),(R Z4034 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R (R Z2274 u107 107) u112 112),Z3620⟩,⟨Z539,Z1401,(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨Z722,(R u127 (R u95 Z1599 95) 127),(R u104 Z2901 104),Z3966⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u7 Z302 7),Z1225,(R u48 Z2331 48),Z3719⟩,⟨Z601,(R Z1442 u91 91),(R Z2699 u114 114),Z3902⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨Z1043,Z2083,Z3339,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),(R u98 Z2154 98),Z3498⟩,⟨(R u65 Z441 65),Z1288,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3773⟩,⟨Z646,Z1509,Z2767,Z3930⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 (R u98 Z1836 98) 104),(R Z3015 u114 114),Z4018⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4159,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u55 (R u7 Z1145 7) 55),(R u48 Z2229 48),Z3582⟩,⟨Z512,Z1337,(R u55 Z2601 55),Z3835⟩,⟨Z674,Z1540,(R u63 (R u55 Z2811 55) 63),Z3951⟩,⟨Z934,(R Z1903 u97 97),Z3177,(R Z4040 u91 91)⟩⟩,⟨⟨(R u65 Z226 65),Z1200,(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨(R (R Z563 u91 91) u107 107),Z1412,Z2667,Z3874⟩,⟨(R u95 Z756 95),Z1620,Z2922,Z3973⟩,⟨(R u82 Z997 82),(R u104 (R u103 Z2040 103) 104),Z3317,Z4062⟩⟩,⟨⟨(R u7 Z317 7),Z1229,(R u48 Z2341 48),Z3733⟩,⟨Z614,(R (R Z1470 u31 31) u61 61),(R u55 Z2704 55),Z3908⟩,⟨(R u48 Z796 48),(R u98 Z1736 98),Z2971,(R Z3995 u107 107)⟩,⟨Z1059,Z2097,Z3417,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4141,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1114 82),(R u98 Z2161 98),Z3524⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),Z2488,Z3799⟩,⟨Z652,Z1516,Z2781,Z3936⟩,⟨(R u18 Z890 18),(R u98 Z1840 98),Z3087,Z4024⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,(R u95 Z1160 95),(R u48 Z2240 48),Z3595⟩,⟨Z522,(R (R Z1364 u31 31) u59 59),Z2623,Z3847⟩,⟨Z705,Z1546,(R u63 (R u55 Z2824 55) 63),Z3958⟩,⟨Z953,(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64),(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z239 65),Z1211,Z2320,Z3651⟩,⟨Z588,Z1432,Z2680,Z3879⟩,⟨Z778,(R (R Z1630 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z3978⟩,⟨(R u82 Z1009 82),(R u104 (R u103 Z2047 103) 104),Z3323,(R Z4068 u107 107)⟩⟩,⟨⟨(R u104 Z395 104),Z1247,Z2361,Z3739⟩,⟨Z618,(R u95 Z1476 95),Z2732,Z3915⟩,⟨Z808,(R Z1769 u39 39),Z2991,Z4005⟩,⟨Z1070,(R (R Z2114 u97 97) u107 107),Z3456,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R (R Z2191 u47 47) u59 59),Z3553⟩,⟨(R Z483 u2 2),(R u82 Z1319 82),(R (R Z2538 u97 97) u114 114),Z3816⟩,⟨Z657,Z1530,Z2788,Z3940⟩,⟨(R u82 Z903 82),(R Z1875 u39 39),(R (R Z3096 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4167,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1184,Z2269,Z3615⟩,⟨Z529,Z1395,(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨Z718,(R u127 (R u95 Z1588 95) 127),(R u55 Z2863 55),Z3962⟩,⟨Z970,(R u98 Z1938 98),Z3221,Z4050⟩⟩,⟨⟨Z287,Z1216,(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨Z595,Z1438,Z2691,Z3897⟩,⟨(R u48 Z784 48),(R Z1658 u128 128),Z2958,Z3982⟩,⟨Z1023,Z2064,Z3328,Z4074⟩⟩,⟨⟨(R u1 Z411 1),Z1260,Z2365,Z3759⟩,⟨Z630,(R u95 Z1487 95),(R (R Z2747 u119 119) u125 125),Z3919⟩,⟨Z817,Z1799,Z2997,Z4009⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3465,(R Z4119 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u98 Z2148 98),Z3493⟩,⟨(R u1 Z426 1),(R Z1283 u91 91),(R Z2381 u112 112),Z3765⟩,⟨Z637,Z1503,(R (R Z2752 u119 119) u125 125),Z3925⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u98 Z1826 98) 104),Z3007,Z4014⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u55 Z1136 55),Z2223,Z3575⟩,⟨Z497,(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z665,Z1536,(R Z2804 u114 114),Z3946⟩,⟨Z917,(R u103 Z1893 103),(R (R Z3120 u123 123) u128 128),(R Z4035 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1196,Z2276,Z3632⟩,⟨Z543,Z1403,Z2647,Z3866⟩,⟨Z723,(R u95 (R Z1600 u91 91) 95),(R u104 Z2904 104),Z3967⟩,⟨(R u18 Z982 18),(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u7 Z305 7),Z1226,(R u48 Z2332 48),Z3722⟩,⟨Z605,Z1447,Z2700,Z3903⟩,⟨(R u48 Z792 48),(R u34 Z1719 34),Z2965,Z3987⟩,⟨Z1046,Z2086,Z3341,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),(R u98 Z2157 98),Z3500⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3774⟩,⟨Z648,Z1510,Z2768,Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 (R u98 Z1837 98) 104),(R Z3016 u114 114),Z4019⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,(R u55 (R u7 Z1148 7) 55),(R u48 Z2230 48),Z3589⟩,⟨Z513,Z1344,(R u55 Z2606 55),Z3837⟩,⟨Z694,Z1541,(R u63 (R u55 Z2815 55) 63),Z3955⟩,⟨Z937,Z1905,Z3194,(R Z4042 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1202,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨(R (R Z564 u91 91) u107 107),Z1413,Z2670,Z3875⟩,⟨(R u95 Z762 95),(R Z1627 u31 31),(R (R Z2933 u59 59) u61 61),Z3975⟩,⟨(R u82 Z998 82),(R u104 (R u103 Z2041 103) 104),Z3318,Z4063⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1234,(R u48 Z2343 48),Z3735⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),(R u55 Z2712 55),Z3912⟩,⟨(R u48 Z797 48),(R u98 Z1739 98),Z2972,(R Z3996 u107 107)⟩,⟨Z1064,Z2100,Z3437,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1115 82),(R u98 Z2163 98),Z3525⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),Z2511,Z3800⟩,⟨Z653,Z1519,Z2782,Z3937⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u95 Z1166 95),(R u48 Z2242 48),Z3596⟩,⟨Z524,(R (R Z1366 u31 31) u59 59),Z2624,Z3849⟩,⟨Z714,Z1547,(R u55 (R Z2829 u39 39) 55),Z3959⟩,⟨Z962,(R u104 (R u98 Z1932 98) 104),(R (R Z3200 u61 61) u64 64),(R Z4047 u91 91)⟩⟩,⟨⟨(R Z244 u71 71),Z1212,(R (R Z2323 u111 111) u125 125),Z3654⟩,⟨Z590,Z1433,Z2681,Z3881⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),Z2946,Z3979⟩,⟨(R u82 Z1010 82),(R u104 Z2053 104),Z3324,Z4069⟩⟩,⟨⟨(R u104 Z399 104),Z1248,Z2362,Z3741⟩,⟨Z621,Z1478,Z2733,Z3916⟩,⟨Z811,(R u103 Z1778 103),Z2992,Z4006⟩,⟨Z1074,(R (R Z2116 u97 97) u107 107),Z3460,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4151,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R Z2192 u47 47),Z3559⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨Z658,Z1532,Z2789,Z3942⟩,⟨(R u82 Z906 82),(R u103 Z1880 103),Z3111,Z4031⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1187,(R (R Z2270 u107 107) u112 112),Z3616⟩,⟨Z530,Z1398,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨Z719,(R u127 (R u95 Z1589 95) 127),(R u55 Z2866 55),Z3963⟩,⟨(R u18 Z971 18),(R u104 (R u98 Z1942 98) 104),Z3222,Z4051⟩⟩,⟨⟨Z288,Z1222,(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z597,Z1439,Z2692,Z3899⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3983 u91 91)⟩,⟨Z1025,Z2070,Z3333,Z4075⟩⟩,⟨⟨(R u1 Z414 1),Z1268,Z2374,Z3760⟩,⟨Z631,Z1490,(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨Z820,(R u34 Z1802 34),Z2998,Z4010⟩,⟨(R u18 Z1082 18),(R u34 Z2128 34),Z3467,(R Z4120 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u98 Z2151 98),Z3495⟩,⟨(R u65 Z437 65),Z1286,(R u48 Z2448 48),Z3767⟩,⟨Z638,Z1504,Z2753,Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3010,Z4015⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 (R u7 Z1139 7) 55),(R u48 Z2224 48),Z3578⟩,⟨Z498,(R u82 Z1331 82),Z2594,Z3829⟩,⟨Z670,Z1538,(R Z2805 u114 114),Z3947⟩,⟨Z922,(R u103 Z1894 103),(R (R Z3122 u123 123) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨(R u1 Z213 1),Z1197,(R (R Z2297 u47 47) u61 61),Z3633⟩,⟨(R (R Z561 u91 91) u107 107),Z1404,Z2652,Z3868⟩,⟨Z724,Z1606,(R (R Z2907 u119 119) u128 128),(R Z3970 u107 107)⟩,⟨(R u18 Z983 18),(R u104 (R u103 Z1985 103) 104),(R (R Z3227 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u7 Z308 7),Z1227,(R u48 Z2333 48),Z3724⟩,⟨Z612,Z1453,(R u55 Z2701 55),Z3904⟩,⟨(R u48 Z793 48),(R u34 (R Z1729 u2 2) 34),Z2966,Z3988⟩,⟨Z1053,Z2089,Z3385,Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),(R u98 Z2158 98),Z3505⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64),Z3793⟩,⟨Z650,Z1513,Z2773,Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1838 98) 104),(R Z3017 u114 114),Z4020⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,Z1156,Z2233,Z3591⟩,⟨Z518,(R Z1362 u31 31),(R u55 Z2607 55),Z3840⟩,⟨Z695,Z1542,(R u63 (R u55 Z2817 55) 63),Z3956⟩,⟨Z940,(R u34 Z1910 34),Z3196,(R Z4044 u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1205,Z2307,Z3642⟩,⟨Z565,Z1415,Z2678,Z3877⟩,⟨(R (R Z772 u71 71) u111 111),(R (R Z1628 u31 31) u64 64),(R (R Z2934 u59 59) u61 61),Z3976⟩,⟨(R u82 Z1000 82),(R u104 (R u103 Z2043 103) 104),Z3319,Z4064⟩⟩,⟨⟨Z391,Z1235,(R u48 Z2344 48),Z3737⟩,⟨Z616,(R (R Z1473 u31 31) u61 61),(R u55 Z2713 55),Z3913⟩,⟨Z804,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2977,Z3997⟩,⟨Z1065,Z2109,Z3439,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1119 82),Z2166,Z3546⟩,⟨(R u65 Z452 65),(R u18 Z1305 18),Z2525,Z3810⟩,⟨Z654,Z1520,Z2783,Z3938⟩,⟨(R u82 Z901 82),Z1852,(R (R Z3093 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R (R Z1178 u71 71) u119 119),Z2247,Z3613⟩,⟨Z525,(R (R Z1367 u31 31) u59 59),Z2630,Z3854⟩,⟨Z716,Z1548,Z2859,Z3960⟩,⟨(R Z964 u91 91),(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64),(R Z4048 u91 91)⟩⟩,⟨⟨Z262,Z1214,(R Z2324 u111 111),Z3661⟩,⟨Z593,Z1436,Z2682,Z3895⟩,⟨(R u48 Z781 48),(R u95 Z1633 95),Z2947,Z3980⟩,⟨(R u82 Z1011 82),(R u104 Z2056 104),Z3325,Z4071⟩⟩,⟨⟨(R Z400 u71 71),Z1256,Z2363,Z3756⟩,⟨Z622,(R u95 Z1484 95),Z2736,Z3917⟩,⟨Z814,(R u103 Z1791 103),Z2994,Z4007⟩,⟨Z1076,Z2117,Z3462,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z486,(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3818⟩,⟨Z659,Z1533,Z2793,Z3943⟩,⟨(R u82 Z907 82),(R u103 Z1881 103),Z3112,Z4032⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1190,(R (R Z2271 u107 107) u112 112),Z3618⟩,⟨Z531,Z1399,(R Z2643 u119 119),Z3861⟩,⟨Z720,(R u127 (R u95 Z1594 95) 127),(R (R Z2885 u40 40) u64 64),(R Z3964 u91 91)⟩,⟨(R u18 Z972 18),(R u104 (R u98 Z1943 98) 104),Z3223,(R Z4054 u107 107)⟩⟩,⟨⟨(R Z296 u66 66),Z1223,Z2329,Z3716⟩,⟨Z599,Z1440,(R Z2696 u114 114),Z3900⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3984 u91 91)⟩,⟨Z1032,Z2076,Z3335,Z4076⟩⟩,⟨⟨(R u1 Z417 1),Z1271,Z2375,Z3762⟩,⟨Z632,Z1500,(R Z2749 u119 119),Z3922⟩,⟨(R Z827 u112 112),(R u34 Z1813 34),Z3001,Z4011⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3488,(R Z4121 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
